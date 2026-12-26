# Problem 5.1: the whole argument

> [!IMPORTANT]
> **Historical working draft — December 22, 2026**
>
> This document predates the completed Lean 4 formalization.
> It is preserved as a record of the mathematical approach
> and its development. Some internal file references and
> verification status descriptions are outdated.
>
> The authoritative formal results are in `Final.lean` and
> `FC.lean`. See `REBUILD.txt` and `axioms.txt` for the
> reported verification results.

Draft, fourth version, 22 Dec 2026. The first version was reviewed by Astra 6.3 (`../astra-audit/P51-audit.md`). The review found no counterexample to any theorem, but three mistakes in the argument: a wrong count in Appendix A.4, a missing exception in ST (section 3), and a search program for section 10 that left out cases. All three were repaired in the second version. The third version needs only graphs with up to 20 vertices instead of 26 (sections 4 to 9), and Lemma 7 has a new proof. Astra reviewed that version too (`../astra-audit-v3/P51-v3-audit.md`) and found one gap, in the new proof of Lemma 7. This fourth version closes it. Section 12 lists all changes.

The argument is computer-assisted: the short even cycles (section 9) and several finite tables rest on programs, and each of these was confirmed by a second program. Claude wrote the argument, except for the part of section 10 that is by Astra. **No human has checked it.** In Lean there are so far section 1, the edge cuts with 2 edges (section 2), and the length 10 case of section 9. The last one still assumes KC, ST and the results of sections 4 to 6.

**Theorem 1.** If a finite cubic graph has a 2-homogeneous colouring with any number of colours, then it has one with at most 4 colours. (Problem 5.1 of Lužar and Soták, arXiv:2511.02892.)

**Theorem 2.** A connected bridgeless cubic graph with more than 22 vertices has a 2-homogeneous colouring with at most 4 colours. (This answers Problem 5.2.)

A colouring is *2-homogeneous* if it is proper and every open neighbourhood contains exactly two colours.

## 0. Plan

1. Both theorems follow from a statement B′ about graphs with maximum degree 3 (section 1).
2. A smallest counterexample to B′ is a cubic graph K, 3-connected, with at least 22 vertices (sections 2 to 4). The main tool is a theorem KC on *marked* graphs.
3. Edge cuts of K with 3 edges cut off a vertex or a triangle, and small cuts with 4 edges are excluded with one exception (sections 5 and 6).
4. Let L be the length of a shortest even cycle of K. Around such a cycle one colours a region R first and the rest by KC. This is done for every value of L (sections 7 to 10). So K does not exist.

## 1. Reduction to B′

A **frame** is a finite simple graph with maximum degree at most 3. Vertices of degree 3 are *constrained*, the others are *free*. A **good colouring** is a proper colouring with 4 colours in which every constrained vertex sees exactly two colours. For cubic graphs this is a 2-homogeneous colouring.

**B′.** Every 2-connected frame has a good colouring, except eight graphs: K4, P_x (7 vertices), O10_0, O10_1, O10_2 (10 vertices), GP(7,2), O16 and O22. (graph6 strings in `../reduction.md`, section 1.)

P_x has one free vertex, the other seven are cubic. O10_0, O10_1, GP(7,2) and K4 are the 3-connected cubic ones. *None of the eight has a colouring of this kind with any number of colours.* For K4 and the three graphs O10_2, O16, O22 and for P_x this has a short proof (`../theory.md`, Lemma 2.11 and Corollary 2.12). For all eight it was also checked by exhaustive search.

**Bridge lemma.** Let xy be a bridge of a frame G. If both components of G − xy have good colourings, so has G.
*Proof.* In its component x has degree at most 2. If x is constrained in G, its two inner neighbours show one colour a, and then c(y) must avoid c(x) and a, or two colours, and then c(y) must be one of them. So x allows a set of two colours for y, not containing c(x). The same holds for y. If a vertex is free, any two-element set that does not contain its colour will do. The pairs (c(x), a colour allowed by x) and (a colour allowed by y, c(y)) both consist of two different colours, so a permutation of the colours on one side makes them equal. ∎

**B′ implies Theorems 1 and 2.** Let G be connected and cubic with a 2-homogeneous colouring c. Delete all bridges. A component is a single vertex or a 2-connected frame, since a cut vertex of a graph of maximum degree 3 lies on a bridge. Every vertex that is still constrained sees the same colours as before, so c shows that the component is not one of the eight graphs. By B′ all components have good colourings, and the bridge lemma puts them together. A disconnected G is treated component by component. For Theorem 2, G itself is a 2-connected frame and has more vertices than any of the eight. ∎

**From now on H is a counterexample to B′ with as few vertices as possible.**

## 2. Edge cuts with 2 edges

**Block tool.** For every nonempty X ⊆ V(H), the frame H − X has a good colouring.
*Proof.* Delete the bridges of H − X. A component B with more than one vertex has at least two vertices with an edge of H leaving B, since H is 2-connected. These are free in B. The eight graphs have at most one free vertex. So B has a good colouring by minimality, and the bridge lemma applies. ∎

**Lemma 2.** H is a simple 3-connected cubic graph K in which some edges are subdivided by one free vertex each.
*Proof:* `../theory.md`, Lemmas 2.14 and 2.15. The cut {a1a2, b1b2} is glued along the possible pairs of port states, of which there are 7 types. The only incompatible pairs of types are {1,7}, {2,7} and {3,6}. The gluings that fail are exactly O10_2, O16 and O22. The finite tables behind this were recomputed by a second program (`../theorem-a-check/README.md`). If H has fewer than four branch vertices, it has none and is a cycle, or it has two and is three paths with common ends. Free vertices are never adjacent (Lemma 2.15), so in the second case H is K4 minus an edge or K2,3. All these have good colourings (`../proof-review/small.py`), so H has at least four branch vertices and K is a simple 3-connected graph. ∎

## 3. Marked graphs: KC and ST

Colours are F3 ∪ {∞}. Three elements of F3 show exactly two colours iff their sum is not 0.

A **marked graph** W is a simple graph with maximum degree 3 in which a vertex of degree 3 − k has k *marks*. A mark stands for an outside neighbour coloured ∞ whose own condition is taken care of. A colouring of W is *good* if it is proper, no vertex with a mark is ∞, and every vertex sees exactly two colours, marks included. W is *bad* if it has none.

For a set X of vertices let ∂(X) = 3|X| − 2e(X), the number of marks and edges leaving X.

**P3.** Every proper subset X of V(W) that contains a cycle has ∂(X) ≥ 3.

Every proper induced subgraph of a 3-connected cubic graph has P3, and P3 passes on to induced subgraphs.

A *thread* is a path of vertices of degree 2 between two branch vertices; its length is the number of its vertices, 0 for a plain edge.

**Theorem KC.** Let W be 2-connected with P3 and with at least one mark. Then W is good unless it is one of these:
1. an odd cycle;
2. a theta with thread lengths 0, 2a, 2b, where a, b ≥ 1;
3. Q8: K4 with two opposite plain edges and one mark on each of the other four;
4. B_k, k ≥ 1: the prism with one mark on one triangle edge and 2k marks on the rung at the third vertex of that triangle;
5. D_k, k ≥ 0: branch vertices 0, …, 5, plain edges 02, 05, 14, 15, 25, one mark on each of 03, 23, 34, and a second thread from 1 to 4 with 2k + 1 marks;
6. K4 with one mark on each of two edges with a common vertex. (It has two marks in all. So it can only be the whole of W, and never occurs in the applications below.)

*Proof.* Appendix A.

**ST (connected marked graphs).** Let W be connected with P3 and ∂(W) ≥ 3. Delete the bridges. The components, called *nodes*, are single vertices and 2-connected blocks, and they form a tree. A node is attached to its neighbours by bridges. For a piece X hanging on y by a bridge xy say that X gives y the label
- O, if X has a good colouring with a mark at x;
- N, if it has none, but has a good colouring with c(x) in F3 and without a condition at x;
- M, otherwise.

W is bad iff every node is bad under its marks (counted as M) and labels, where
- a single vertex is bad iff it has three M;
- an odd cycle with 2h + 1 vertices is bad iff it has no O and, in the cyclic order 0, 2, 4, …, some h consecutive vertices have M;
- a block of type 2 to 5 is bad iff all its labels are M;
- every other block is good.

If W is bad, every single vertex and every block of type 2 to 5 gives the label N to every neighbour.

*Why ∂(W) ≥ 3.* The graph of type 6 has only 2 marks, so it is a bad connected graph with ∂(W) = 2. By P3 it cannot be a proper part of W, so it is the only exception to ST among the connected graphs with P3 and one or two marks. (Without marks there is also K itself, for example K4.) The condition holds in all applications. A component B of K − R (section 7) is left by at least 3 edges, since K is 3-connected and R is not empty. A component of a proper induced subgraph of a graph with P3 has ∂ ≥ 3 too: by P3 if it contains a cycle, and otherwise because a tree with n vertices has ∂ = n + 2.

*Proof:* `../st-and-theorem-d-check/README.md`, section 1. Tested there on all 358,891 connected graphs of maximum degree 3 with at most 14 vertices (the program had type 6 on its list, the statement did not mention it). Astra went through this proof again (`../astra-audit/P51-audit.md`, section 1).

**Consequences.** In a bad W, single vertices and blocks of types 2 to 5 are adjacent only to odd cycles. A tree with at least two vertices is good. A single vertex is bad iff it has three marks.

## 4. K is plain

**Theorem 3.** H = K: no edge is subdivided. K is 3-connected and cubic and has at least 22 vertices.
*Proof.* Suppose w is a free vertex of H, and let W = H − w, with every vertex of degree 2 marked. W is 2-connected and has P3 (`../kc-check/README.md`, section 4). A good colouring of W with w coloured ∞ would be a good colouring of H, since marks are extra conditions at the other free vertices. So W is bad, and by KC it has at most 6 branch vertices. The branch vertices of W are the vertices of K other than the two neighbours of w, so |K| ≤ 8. All 17,465 ways to subdivide a nonempty set of edges of the 3-connected cubic graphs with 4, 6 and 8 vertices were checked: only P_x has no good colouring. So H is cubic.

All 3-connected cubic graphs with at most 20 vertices were coloured by computer (396,150 of them have 20). The only ones without a good colouring are K4, O10_0, O10_1 and GP(7,2). Three colouring programs and two generators, snarkhunter and geng, agree (`../theorem-a-check/README.md`, section 4, and `../sonnet-review/README.md`). ∎

(The same is true for 22 to 26 vertices, but the proof does not use it. The graphs with 22 vertices were checked with both generators, those with 24 and 26 only with snarkhunter.)

## 5. Edge cuts with 3 edges

A set P of vertices of K is a *piece* if every vertex of P has at most one neighbour outside and every vertex outside has at most one in P. It is *universal* if it can be coloured for every boundary condition: for each leaving edge p_i o_i, the colour c_i of o_i and a set of two colours, without c_i, that o_i allows for p_i.

**Lemma 4.** K has no universal piece P. *Proof.* Colour K − P by the block tool, read off the boundary condition and colour P. ∎

**Lemma 5 (gluing).** Let a_i z_i, i = 1, 2, 3, be a cut with a_i in X and z_i in Z. Suppose z1, z2, z3 are pairwise non-adjacent, the marked graph Z − {z1, z2, z3} is good, and X + z (Z contracted to z) is good. Then K is good.
*Proof.* Permute the colours so that z has colour ∞. Then a1, a2, a3 have colours in F3 with a1 + a2 + a3 ≠ 0. Give z1, z2, z3 the colour ∞. Let s_i be the sum of the other two neighbours of z_i. Applying x ↦ εx + t to the colouring of Z − {z1, z2, z3}, ε = ±1, we need a_i + εs_i + 2t ≠ 0 for i = 1, 2, 3. For fixed ε this fails for every t only if the three numbers a_i + εs_i are different, and then their sum is 0. If this happens for both ε, adding the two equations gives a1 + a2 + a3 = 0. ∎ (In Theorem 6, X + z is cubic, 3-connected, smaller than K and has at least 18 vertices. So it is good.)

**Theorem 6.** If an edge cut of K with 3 edges has at least two vertices on each side, one side is a triangle.
*Proof:* `../three-cuts/README.md`, Theorem D, with the shortcut from `../st-and-theorem-d-check/README.md` and the changes for the smaller bound in `../three-cuts/bound22.md`, section 1. In short:
- Sides with 5 to 19 vertices were computed (all 3-connected cubic graphs G and all vertices t, side G − t). With 13 or more vertices every side is universal. The others are universal, or accept everything that a single vertex or a triangle accepts, so they can be replaced by something smaller, or they are the *house*, a triangle and a 4-cycle with a common edge. So let Y be a side with at most 11 vertices that accepts everything a vertex or a triangle accepts, and is neither a triangle nor a house. The number of vertices of a side is odd. The other side has at least 22 − 11 = 11 vertices, and not 13 or 15, since those sides are universal.
  - If the other side has at least 17 vertices, replace Y by the vertex or the triangle. The new graph is cubic, 3-connected, smaller than K and has at least 18 vertices. It is none of the eight exceptions, so it is good, and so is K.
  - If the other side has 11 vertices, Y has 11 too. In the table every side with 11 vertices is universal or accepts everything that a triangle accepts. Replace Y by a triangle. The new graph is cubic and 3-connected and has 14 vertices and a triangle. The only 3-connected exception with 14 vertices is GP(7,2), which has no triangle. So the new graph is good, and so is K.
- If both sides are neither a triangle nor a house, both have at least 17 vertices. Take the smallest such side Z. Its ports are pairwise non-adjacent. By Lemma 5 the graph Z − {z1, z2, z3} is bad. It has 6 leaving edges. If it is connected, ST bounds its size by 16. If not, it has two components with 3 leaving edges each, and by the choice of Z each of them is a vertex, a triangle or a house. So |Z| ≤ 19 in both cases, and Z is universal, against Lemma 4.
- The house is excluded by a start (section 7) with T of size 3 and 4 leaving edges. ∎

Astra computed the sides with 5 to 19 vertices again, with its own generator of the graphs, and read the argument (`../astra-audit/P51-audit.md`, section 3).

So K arises from a cyclically 4-edge-connected cubic graph by replacing some vertices by triangles.

## 6. Small sides of edge cuts with 4 edges

**Lemma 7.** Let X be a set of 6 to 12 vertices of K with exactly 4 leaving edges. Then X is a 4-cycle with one corner replaced by a triangle.
*Proof.* This proof uses Theorem 6, the bound of 22 vertices and the minimality of K. KC and ST enter only through these two theorems.

1. *Shape.* At least 22 − 12 = 10 vertices lie outside X. The four leaving edges have different ends in X and different ends y1, …, y4 outside: otherwise one could move a vertex across the cut and get a cut with at most 3 edges and at least 5 vertices on each side, against Theorem 6. In the same way, every set of at least 2 vertices inside X with at most 3 leaving edges is a triangle. X and K − X are connected, because a component of either of them is left by at least 3 of the 4 edges. There are 1,005 graphs X of this shape: 4, 16, 99 and 886 with 6, 8, 10 and 12 vertices.
2. *Boundary states.* Colour K − X somehow, and let y_i have the colour c_i. The other two neighbours of y_i are in K − X. So y_i forbids exactly two colours to its neighbour in X, namely c_i and one more colour z_i. The state of the boundary is the list of the four pairs (c_i, z_i), and X *accepts* it if X can be coloured to match.
3. *Replacing X by a frame.* Let Y be a connected frame with fewer vertices than X and with four places where edges leave, such that after deleting any vertex r of Y every other vertex of Y is still joined to a leaving edge. Let K′ be K with Y in place of X. Then K′ is a 2-connected frame: a bridge outside Y would give a cut of K with at most 1 edge, and a bridge inside Y would cut off a part of Y without leaving edges. If K′ is good and X accepts all states that Y accepts, then K is good. K′ is smaller than K, so it is good unless it is one of the eight exceptions. If Y has a free vertex, K′ is no exception, because the only exception with a free vertex has 7 vertices. *Result:* 981 of the 1,005 pieces have such a Y with a free vertex. For 975 of them the path x, m, y with two leaving edges at x and two at y will do. For 16 of the other pieces we use a Y all of whose vertices have degree 3 in K′. For seven of them these are two adjacent vertices. For nine it is a triangle with a pendant vertex, called a *paw* here: two edges leave the pendant vertex, one leaves each of the two triangle vertices that are not joined to it. (For eight of the nine neither two adjacent vertices nor a 4-cycle would do.)
4. *Replacing X by two edges.* The eight pieces that are left have 6 or 8 vertices. For seven of them there is a pairing such that X accepts every state that is accepted by two new edges between the paired ends y_i. The eighth is the exception in the lemma. If two paired ends are adjacent in K, then X with these two ends is a piece with 2 more vertices, and it is not the exception, which has 6. So work downwards: the pieces with 12 and 10 vertices are excluded by point 3 and point 5, then those with 8, then those with 6. If the paired ends are not adjacent, the new graph K′ is a simple cubic graph. It is 2-connected: a bridge of K′ would split K − X into two parts with 3 leaving edges each, and by Theorem 6 each part would be a vertex or a triangle, but K − X has at least 10 vertices.
5. *The exceptions.* In the 7 + 9 + 7 cases with a cubic K′, K′ can be one of the seven cubic exceptions. Then K arises from it by replacing two adjacent vertices, a paw or two disjoint edges by X, and the four edges that leave this place have different outer ends.
   - *Paws.* The exception has at least 22 − 12 + 4 = 14 vertices. GP(7,2) has no triangle, and O22 has no paw with four different outer ends. O16 has exactly three, in the numbering of `../reduction.md`: {1,5,7,12}, {1,7,11,12} and {1,7,12,13}. The sets A = {0,2,6,8,10,11} and B = {3,4,5,9,14,15} are each left by only two edges of O16. The first paw is disjoint from A, the second from B, the third from both. So A or B is still left by only two edges in K, and K is not 3-connected, a contradiction.
   - *Two adjacent vertices, two edges.* 7,560 and 132,048 graphs with at least 22 vertices arise, over all 24 orders of the ends. They all have a good colouring. (So do the 576 graphs from the paws.) ∎

The idea of this proof is from a review by another thread (`../sonnet-review/lemma7/`), and the table of replacements was computed by two programs (`../lemma7-check/frames/`, `../lemma7-check/version3/`). **The third version of this text had a gap here.** It said that the 16 replacements are two adjacent vertices or a 4-cycle, and two of the programs for point 5, `../lemma7-check/frames/glue.cpp` and `../lemma7-check/version3/frames.cpp`, looked for those shapes and left out the paws. (The older `../sonnet-review/bound22/glue.py` includes them.) Astra found this and gave the argument above (`../astra-audit-v3/P51-v3-audit.md`, section 1). Two programs written after that by two Claude threads confirm the nine paws, the three places in O16 and all 140,184 graphs (`../lemma7-check/paw/README.md`, `../proof-review/lemma7.md`). An older proof with KC and ST, which does not use this table, is in `../three-cuts/README.md`, Lemma E, and `../three-cuts/bound22.md`, section 2.

## 7. Starts

A **start** in K is a pair of disjoint vertex sets T and I, not both empty, such that I is independent and every edge leaving R = T ∪ I starts in I. All vertices of I with a neighbour outside R get the colour ∞. R is **completable** if for every choice of colours in F3 for the neighbours of I outside R, the other vertices of R can be coloured so that every vertex of R is satisfied. (A vertex of I with all three neighbours in R may take any colour.)

**Lemma 8.** If R is completable and no component of the marked graph K − R is bad, then K is good.
*Proof.* The neighbours of I outside R have marks, so they get colours in F3. Complete R. ∎

A component B of K − R is a proper induced subgraph of K. So P3 holds. At least 3 edges leave B, because K is 3-connected and R is not empty. So ST describes when B is bad.

**Lemma 9 (first signs).** Suppose K has no even cycle shorter than 8, and let B be a bad component of K − R. Then B contains one of
- K1: a vertex with three marks;
- A1: a path w, u, x with exactly 2, 0 and 1 marks;
- A2: a path w, u, u′, w′ with exactly 2, 0, 0 and 2 marks;
- B4: a path of four vertices with exactly one mark each;
- T2: a triangle with exactly one mark at each of two of its vertices. (Nothing is said about the third vertex. It may have a mark, or a neighbour anywhere.)

*Proof.* By ST every node of B is bad. Q8, B_k and D_k contain an even cycle of length 4 or 6. Item 6 of KC contains a 4-cycle, and it cannot be a node, because only 2 edges leave it. So the nodes are single vertices, odd cycles, and thetas 0, 2a, 2b with 2a, 2b ≥ 6. If B has no cycle, B is a single vertex with three marks. Otherwise take the smallest subtree of the tree of nodes that contains all nodes with a cycle, and an end Q of it. At most one vertex of Q has a bridge towards another node with a cycle. Everything else attached to Q is a tree of single vertices, and since single vertices are adjacent only to odd cycles, it is one vertex w with two marks. So all vertices of degree 2 in Q except at most one are *covered*: they have a mark, or a neighbour w with two marks. On a theta there is no such w.
If Q is a triangle, take two covered vertices; if Q is a longer odd cycle or a theta, take four consecutive ones. If all of them have a mark, this is T2 or B4. Otherwise some u among them has a neighbour w with two marks and is adjacent to a covered vertex x. If x has a mark this is A1, otherwise A2. ∎

The next lemma says what a complete list has to run through. It holds for every L.

**Lemma 9a (ends).** Let B be a bad component of K − R. Then either B is a single vertex with three marks, or B contains an *end*: a block Q of B from the list in KC, all of whose vertices of degree 2, except at most one, are covered. *Covered* means that the vertex has a mark or, only if Q is an odd cycle, a neighbour w outside Q with two marks. If Q is an odd cycle with 2h + 1 vertices, then in the cyclic order 0, 2, 4, … some h consecutive vertices each have a mark or are the exceptional vertex. If there is no exceptional vertex, B consists of Q and the vertices w.
*Proof.* This is the first part of the proof of Lemma 9, which does not use L ≥ 8. The condition on odd cycles is the one in ST: a vertex w with two marks gives the label N and not M. If no vertex of Q is exceptional, nothing else is attached to Q. ∎

**Lemma 9b (sizes).** Let b edges leave R. Let an end Q of B, with its vertices w, have q vertices and m marks, and put r = b − m.
1. If there is no exceptional vertex, then r is not 1 or 2. If r = 0, then |K| = |R| + q. If r = 3, then |K| ≤ |R| + q + 3. The same holds if B is a single vertex with three marks (q = 1, m = 3).
2. If there is an exceptional vertex, then r ≥ 2, and for r = 2, 3, 4, 5 we have |K| ≤ |R| + q + 3, 10, 13, 16.

*Proof.* 1. Exactly r edges leave R ∪ B. K is 3-connected, and by Theorem 6 the other side of a cut with 3 edges is a vertex or a triangle.
2. Let B′ be the part of B behind the bridge at the exceptional vertex, and let it have r′ marks. Then r′ + 1 edges leave B′, so r′ ≥ 2. Its label is not O, because Q is bad, so B′ is bad if the bridge is replaced by a mark. If r′ = 2, B′ is a vertex or a triangle by Theorem 6. If r′ = 3, 4 or 5, ST gives |B′| ≤ 10, 13, 16. To see this, sum ∂ − 2 over the nodes of B′. The sum is r′ − 1. A node has ∂ − 2 vertices plus 0 (single vertex), 2 (odd cycle), 4 (theta), 6 (Q8) or 8 (B_k and D_k). Type 6 does not occur, because only 2 edges leave it. B_1 does not occur, since it would be a side with 9 vertices of a cut with 3 edges. So nodes of types 2 to 5 have ∂ ≥ 4, and two of them are never adjacent. The largest cases are D_0 alone and D_0 with one or two triangles. The rest of K is joined to R by r − r′ edges, so it is empty or r − r′ ≥ 3. For r ≤ 5 the second case means r − r′ = 3 and r′ = 2, and then the rest has at most 3 vertices and B′ too. ∎ (The bounds for r′ = 2, 3 and 4 were also found by brute force over all connected graphs with at most 14 vertices, `../astra-check/round7/sizes.cpp`.)

If one of these bounds is below 22, the case cannot occur (Theorem 3), and the list skips it.

## 8. The search

Fix L and suppose that K has no even cycle shorter than L. A **state** is a graph P with maximum degree 3, thought of as a subgraph of K. A vertex of degree less than 3 is *open*.

For a state P choose a set T0 of its vertices, and follow all edges of K at T0. This gives T and I in one graph c containing P, unless an unknown edge joins two vertices that are already there. T can be larger than T0 for two reasons. A vertex of T0 without a neighbour in T0 would see only ∞, so its first new neighbour is also put into T, and its edges are followed too. And if a component of c − (T ∪ I) has no open vertex, it is known completely, and it is added to T. I consists of the other neighbours of T. Each way in which this can fail is a larger state:
- an unknown edge joins two known vertices while T0 is being closed, or joins two vertices of I;
- K − R has a bad component. If L ≥ 8, either a first sign (Lemma 9) sits on c in some way, with known or new vertices and edges, or, for regions with at most 15 leaving edges, one goes through all ends of bad components instead (Lemmas 9a and 9b). For L = 4 and 6 one always uses the ends (`../large-class/cycles-4-and-6.md`).

The complete list of ends for a region with b leaving edges is finite: an end has at most b marks, so Q has at most b + 1 vertices of degree 2. For each of them one lists all ways to place it on c, where each vertex and each edge is known or new.

For some states with L = 8, with up to 15 leaving edges, this list is gone through as a tree. An end is built up piece by piece, and each node of the tree is the state c together with the pieces built so far. If that graph is impossible, or contains a settled state (both are defined below), then the same is true for every way to complete it, so the whole branch is finished at once. Otherwise the branch goes on until the end is complete. (The complete list without a tree is used for up to 13 leaving edges.)

Each line of the result says which of the three ways it uses: first signs, the complete list, or the complete list as a tree.

**Lemma 10.** Let P be a state with a set T0 whose region R is completable. If K contains P, then K is good or contains one of the listed larger states. ∎ (Lemmas 8, 9, 9a and 9b.)

A listed state is **impossible** if
- it contains an even cycle shorter than L;
- it contains a vertex set that Theorem 6 or Lemma 7 excludes. For a set X with 3 leaving edges, at least 4 vertices, and not a triangle, one has to know that at least 4 vertices lie outside X. This is so if |X| ≤ 18, since K has at least 22 vertices, or if 4 such vertices are in the state;
- K would have fewer than 22 vertices (Theorem 3);
- or at most three edge ends are missing. With one missing end, K would have a bridge. With two, they belong to one edge, since K has no cut with 2 edges. With three, the rest of K is a single vertex or a triangle (Theorem 6; the state itself is neither, since every state contains a cycle of length at least 4). So K itself is known, up to these two choices, and it is coloured directly. The same holds if nothing is missing.

Vertices of degree at most 1 may be deleted from a state. This only forgets information.

A state is **settled** if every K without an even cycle shorter than L that contains it is good. By Lemma 10, P is settled if each of its listed states is impossible or contains a settled state. The search works through the states depth-first and notes a state as settled only after all states below it. The result is a list of lines "state, T0". The order of the lines in the files is not part of the argument (for L = 10 the cycle comes first). What the argument needs, and what is checked, is that the dependencies contain no circle: the lines can be accepted one after the other, each one resting only on accepted ones, until the cycle itself is accepted. **If the cycle of length L is settled, K has no cycle of length L.**

The repair rule of `../large-class/repair-lemma.md` is *not* used for the results below.

## 9. Short even cycles

| L | steps | list | first program | second program |
|---|---|---|---|---|
| 4 | 40,716 | `len4-list.txt.gz` | settled | all pass |
| 6 | 25,666 | `len6-list.txt.gz` | settled | all pass |
| 8 | 120,232 (48 + eleven parts) | `len8-graph0-list.txt.gz` for the first part, `../runs/t8final/` for the others | settled | all pass |
| 10 | 585 | `len10-0.txt` to `len10-13.txt`, `len10-R.txt` | settled | all pass |

All of this holds with and without triangles. The files are in `../three-cuts/out/bound22/` unless a folder is given, and the programs in its folder `src/` (first program `cert3.cpp`, second program `verify8e.cpp`; no common code). For the ten other parts of L = 8 the first program ran with the bound 20 in place of 22, which allows less.

A step is a state P with its set T0, see Lemma 10. For L = 8 the 8-cycle is settled if eleven graphs are, each an 8-cycle with one more path (a theta graph). For L = 10 the 10-cycle is settled if fourteen such graphs are. Each part may use the parts before it and nothing else.

*A third check.* The first version of this proof used the bound 28 and other lists: 34,146 steps for L = 4, 22,234 for L = 6, 120,218 for L = 8 and 594 for L = 10. Astra 6.3 wrote programs of its own for the starts, the lists of failures and the dependencies, and all lines of these lists passed, together with those for L = 12 to 18 without triangles (`../astra-audit/P51-audit.md`, section 2). For L = 8 and L = 10 the new lists are nearly the same as the old ones. In its second review Astra checked the new lists as well: all steps for L = 4, 6, 8 and 10 pass (`../astra-audit-v3/P51-v3-audit.md`, sections 5 and 6). The old lists for L = 4 and L = 6 do not pass with the smaller bound. Another thread ran the second program again on all new lists and confirmed that they are not circular (`../sonnet-review/README.md`).

*In Lean.* For L = 10 a checking program was written in Lean and proved correct. The Lean kernel accepted all steps of the older list with 594 steps, with a certificate for every one of them (`../lean/`, theorem `no_cycle_10`). The theorem assumes the statements of sections 3 to 7 that the steps use, and that there is no cycle of length 4, 6 or 8.

What the second check does: for every step it lists all ways the start can fail with its own program and its own list of bad components, and tests that each one is impossible or contains a graph proved earlier. It also tests that no graph is used in its own proof.

*A control.* The argument must not exclude the known exceptions. With the bound lowered to 14 vertices, the proof for L = 6 breaks: finished graphs without a colouring appear, and all of them are GP(7,2) (`control-size-bound/README.md`).

*A warning for readers of the files.* One version of the search program (version 9) had a bug that made it skip failures. All its output is in `../runs/invalid-v9/` and is not used. The proof for L = 10 comes from version 8 (part 9 from version 7), before the bug.

## 10. Even cycles of length at least 12

Every 3-connected cubic graph has an even cycle: a longest path ends in a vertex whose three neighbours are all on the path, and two of the three positions have the same parity.

**No triangles.**
- L = 12: 109 states by the method of section 8, with a second program (`../large-class/cycles-12-to-18.md`, `../cycles-check/README.md`). The same note covers L = 14, 16 and 18.
- L ≥ 14: a proof by Astra 6.3, sections 1, 3 and 4 of `../astra-check/Plain-Cubic-Reductions.md`. One step for L ≥ 22 with a chord was wrong and has been repaired (`../astra-check/README.md`).

*Idea.* The vertices of the cycle C are labelled so that every I is followed by Z or by Y Y. A Y takes its neighbour off C into I. A Z takes its neighbour p off C into T and the other two neighbours of p into I. The resulting conditions run round the cycle, and because its length is even they can always be satisfied. Short paths between vertices of C (*ears*) could spoil this. They have odd length together with their arc, so they are rare, and a labelling that avoids all of them exists. A bad component of the rest would give a short even cycle.

**With triangles.** C is now a shortest cycle longer than 3 that meets a triangle. Its length n need not be L, and it can be odd. Among these shortest cycles take one with the most edges in triangles (this is used for L = 14, n = 13). A triangle that meets C has an edge on C, and the detour over its third vertex makes C longer by 1. So C or the detour is an even cycle, and n ≥ L − 1. The sources cover all these n. For L = 12, 14, 16 and 18 they treat n = L − 1, …, 18 one by one and all n ≥ 19 together. For L ≥ 20 one always has n ≥ 19.
- L ≥ 20: Astra, section 5 of the same report. The triangle on C gives enough freedom to finish for either parity.
- L = 14: for n = 13 and 14 by `../astra-check/round3/j14.cpp`, which leaves no family open. For n ≥ 15 by `../three-cuts/README.md`, confirmed in `../astra-check/round2`. (The older programs `joint14b.cpp` and `joint14c.cpp` left out cases in which two marks come from the same vertex of C. The proof does not use them.)
- L = 16, 18: `../three-cuts/README.md`, confirmed in `../astra-check/round2`.
- L = 12: `../astra-check/round5` (`j12.cpp` for n = 11 to 18, `longc.cpp` for n ≥ 19). The first version of the argument is in `../three-cuts/README.md`.
- `j12.cpp` and `j14.cpp` were read and tested once more for n ≤ 14 by a third thread, with planted failures (`../triangle-listing-check/README.md`). None was missed.
- Astra read these programs, ran them and `longc.cpp` again with the same results, and counted the families and proved the closing lemma with programs of its own (`../astra-audit/P51-audit.md`, section 4).

## 11. End of the proof

K has a shortest even cycle, of length L. L = 4, 6, 8 and 10 are excluded by section 9, L ≥ 12 by section 10. So there is no counterexample to B′, and Theorems 1 and 2 follow. ∎

## 12. Changes

**Second version: after Astra's review**

| Place | What was wrong | Repair | Does a result change? |
|---|---|---|---|
| Appendix A.4 | "at most 4 nodes" counted the nodes of ST. Marks inside the rest can be nodes of their own, so there can be more | the count is made in the skeleton of the rest, and the extra nodes are described separately. New direct test that the programs list everything | no |
| Section 3, ST | K4 with two marked edges at a common vertex (type 6) is a bad connected graph that ST did not mention. Two consequences hold only in bad graphs | ST now assumes ∂(W) ≥ 3, and the words "in a bad W" are added. All uses were checked | no |
| Section 10, L = 14 with triangles | the older search program left out cases | the proof uses only the later program, which lists them | no |
| Appendix A.3 | only sketched | written out | no |
| Appendix A.4, programs | `c4h.cpp` was named for case (a), but the right program is `c4g.cpp`. In `c4h.cpp` the rule for leaving out pieces was too generous in one place | names corrected, and all three cases were run again without the doubtful step | no |
| Section 8 | the text said that every line rests on earlier lines of the file | wording corrected | no |

After these repairs a second Claude thread read section 3 and Appendix A again and rebuilt all finite checks of Appendix A with programs of its own (`../proof-review/appendix-a.md`, `../astra-check/round8/`). It found no gap. Five sentences in Appendix A were made more precise.

In that review Astra did not check Lemma 2, the list of the eight exceptions, the list of small graphs in Theorem 3, and Lemma 7. Lemma 2 and the statement that the eight graphs have no good colouring are now formalised in Lean (`../lean/`, files `TwoCutsEnd.lean` and `Exceptions.lean`).

**Third version: smaller graphs are enough**

| Place | What is new |
|---|---|
| Theorem 3 | 22 vertices instead of 28. The graphs with 22 to 26 vertices, of which those with 24 and 26 come from a single generator, are no longer needed |
| Theorem 6 | one new case, two sides with 11 vertices |
| Lemma 7 | a new proof that does not use KC and ST directly |
| Lemma 9b, section 8 | the numbers 28 and 24 became 22 and 18 |
| Section 9 | new lists for L = 4 and L = 6, 14 more steps for L = 8, a slightly shorter list for L = 10. For L = 10 a check in Lean |

The other thread that read this version (`../sonnet-review/README.md`) found no gap. It did not rebuild the enumerations for the cases (a), (b), (c) in Appendix A.4, it ran the search programs of section 9 again but wrote none of its own, and it did not look at section 10 with triangles, L = 12 and Lemmas 9 to 9b.

**Fourth version: after Astra's second review** (`../astra-audit-v3/P51-v3-audit.md`)

| Place | What was wrong | Repair | Does a result change? |
|---|---|---|---|
| Section 6, Lemma 7, points 3 and 5 | nine of the 16 cubic replacements are a triangle with a pendant vertex, not a 4-cycle. The programs for the exceptions left these cases out | the shape is corrected, and a cut with two edges in O16 excludes the cases. All graphs were also coloured | no |
| Section 3, ST | "the only exception with fewer than 3 marks" is wrong for graphs without marks | now "with one or two marks" | no |
| Section 10, with triangles | the choice of the cycle with the most triangle edges, which the program for L = 14 uses, was only in a note | now in the text | no |
| Appendix A.3 (V) | the numbers 32 and 576 were described wrongly | described correctly, with the full test of 94,864 rings | no |

Astra also checked the new lists for L = 4 and L = 6 and the new parts for L = 8 and L = 10 with programs of its own, and they all passed. It did not check Lemma 2, that the eight exceptions have no colouring with more colours, and the Lean files. For the long cycles in section 10 it relied on its first review.

## Appendix A. Proof of KC

First written in `../large-class/kc-argument.md` and `../kc-check/README.md`. This version replaces both. It includes the corrections from `../astra-audit/P51-audit.md`, section 1. The programs named here are in `../kc-check/src/` and `../explore-src/kc/` (two independent sets) and in `kc-a4/` (written for this revision).

**Threads.** As a relation between the ends, all threads of even length ≥ 2 are the same, all of odd length ≥ 3 are the same, and the relation of length 3 contains that of length 1. The marks on a thread of length ≥ 2 alternate between two colours, which gives this for all lengths. So a thread of length ≥ 4 may be shortened by 2. This keeps P3: a proper subset with a cycle and ∂ ≤ 2 in the shortened graph would be left by exactly two edges and have no marks, so it contains no shortened thread, and the same set of vertices violates P3 before the shortening. The list in KC is closed under lengthening. So all threads may be taken of length at most 3.

**Induction.** Let W be a bad graph with the smallest number of vertices that is not on the list. Then KC and ST hold for all components of proper induced subgraphs. Let G be the cubic multigraph of the branch vertices of W, the *skeleton*. When a vertex is deleted, its neighbours get a mark for each lost edge.

**A.1. G empty.** Even cycles are good, odd ones are on the list.

**A.2. G a theta.** All lengths up to 3 by computer: only 0, 2, 2 is bad.

**A.3. G has a cut with 2 edges**, with at least two branch vertices on each side. The two cut threads run from x1 to z1 and from x2 to z2. Let X and Z be the two sides with their own threads; the marks on the two cut threads belong to neither side. Then x1 ≠ x2 and z1 ≠ z2, because W has no bridge. Let X_1 be the marked graph X − x1, in which x2 has a mark in place of its cut thread, and let X_2, Z_1, Z_2 be defined in the same way.

*(I) X_1 or Z_2 is bad, and X_2 or Z_1 is bad.* Suppose X_1 and Z_2 are good. Take good colourings and give x1 and z2 the colour ∞. In X_1 the vertex x2 has a colour p in F3 and a mark. If the thread from x2 to z2 is a plain edge, the mark is z2 itself. Otherwise replace the mark by a finite colour q ≠ p that x2 allows. (If the other two neighbours of x2 have the same colour, take the third one. If not, one of them is ∞, and q is the colour of the other.) Then colour the thread q, p, q, … towards z2. Do the same from z1 towards x1. Now only the conditions at x1 and z2 are open. Each of them excludes at most 2 of the 6 permutations of F3 on the side of Z. So W is good, a contradiction. The other half follows by exchanging the indices.

*(II) Shape of a bad X_1.* X with an additional edge x1x2 is 2-connected, so X − x1 is connected. In the skeleton three edges leave it: two to x1 and the cut edge at x2. Delete its bridges, and let r(U) be the number of edges of G that leave a component U. Then r(U) ≥ 2, since G has no bridge, and the sum of r(U) − 2 over all components is 3 − 2 = 1. So one component has r = 3, and the others have r = 2 and form chains between it and the three exits. By ST the component with r = 3 is a single vertex, an odd cycle or a special block (types 2 to 5) with three *roots*, the vertices where a thread leaves. A component with r = 2 is an odd cycle with two roots, that is, a *digon* (two branch vertices joined by two threads), or a special block with two roots. Type 6 has only two marks and does not occur, by P3. In the same way, if Z with marks at z1 and z2 is bad, Z is a chain of components with r = 2. (ST applies to Z: Z contains a cycle, so ∂(Z) ≥ 3 by P3.)

*(III) There is a digon side Q*, with neighbours c1 and c2 in the skeleton. Its two threads are not both plain, so Q minus a branch vertex is a path with at least two vertices, all marked, and it is good. Let Z be the other side, so that Z_1 is Z − c1 with a mark at c2, and Z_2 is Z − c2 with a mark at c1. By (I) both are bad.
- c1 lies in no other digon. Otherwise, after deleting c1, the other branch vertex of that digon and a mark next to it are two adjacent single vertices, and in a bad graph this does not happen.
- c1 is not a root of a special block S with two roots. S − c1, with a mark at the other root, is good (table `facts.cpp`). So either S − c1 is all that is left, which is then good, or it gives the label O to the next node. Both contradict that Z_1 is bad.

So no digon is adjacent to another digon or to a special block with two roots. By ST two special blocks are not adjacent either, and a mark on a thread between two nodes needs odd cycles at both ends. Hence each chain in (II) has at most one component. If it is a special block S, then S is a side of W with two exits. This is excluded in (IV). So W consists of c1 and one component with three roots, joined by three arms. Each arm is a thread, or a thread, a digon and a thread. All these graphs were checked: only D_0 and D_1 are bad (`c3x.cpp`, and `c3b.cpp` with 521,172 graphs).

*(IV) A side is a special block S with two roots s1, s2.* Let M be the set of the pairs (∞, e) and N the set of the pairs (a, e) with a ≠ e, where a and e are in F3. A pair at a root s stands for the colour of s and the colour that s sees along its outer edge. For every such S one of the products M × M, M × N, N × M is accepted completely: every choice of a pair at s1 and a pair at s2 extends to S (table `facts.cpp`, 236 cases).
Suppose the other side Z is good with marks at z1 and z2. At an end with M, z sees ∞, as in its colouring. If the thread is not plain, replace the mark at z by a finite colour and alternate along the thread as in (I), up to s, which is ∞. At an end with N do the same, and continue the alternation to s, or, on a plain edge, give s the finite colour allowed by z. In each case s and the colour it sees form a pair in M or N, and S accepts all of them. So W is good, a contradiction.
So Z is bad with marks at z1 and z2, and by (II) it is a chain of digons and special blocks with two roots. The first one is adjacent to S. By (III) it is not a digon, so it is special. It has no special neighbour by ST and no digon as a neighbour by (III). So Z is one special block. All rings of two such blocks are good (`c3x.cpp`, `c3c.cpp`).

*(V) Neither (III) nor (IV).* Now no component with r = 2 exists. So a bad X_1 is one component R with three roots, two of them joined to x1 by threads. R is not a single vertex, since x1 and R would form a digon. If X_1 and X_2 are both bad, X is one of 32 cases (the lengths of the two threads and the behaviour of R with its roots in order), and each of them accepts M × M completely. As in (IV), Z is then bad with marks at z1 and z2, so it contains a component with r = 2, a contradiction. The same holds for Z. So exactly one of X_1, X_2 is bad and exactly one of Z_1, Z_2. By (I) these are X_1 and Z_1, or X_2 and Z_2. So both sides consist of a vertex and a component with three roots, and all combinations are good by computer. There are 77 behaviours of such a side, as ordered relations between its two ends. `../astra-check/round8/a3.cpp` tests all 77² · 4² = 94,864 rings. `c3x.cpp` tests only the 6 relations that are minimal under inclusion, which gives 6² · 4² = 576 rings. This is enough, because a side that accepts more can replace one that accepts less (`c3d.cpp` agrees).

**A.4. G is 3-connected.** K4, K3,3 and the prism: all lengths up to 3 by computer (28,233 patterns). Let G be another graph. It is simple, and every nonempty proper subset of its vertices is left by at least 3 edges.

*Moves.* A move is a pair of sets T and I in W. I consists of branch vertices. No two of them are adjacent or joined by a thread outside T, and every edge leaving D = T ∪ I starts in I. D is completable as in section 7. If W − D were good, W would be good. So some component of W − D is bad. Let b be the number of edges of G that leave the set D_G of branch vertices in D.

| Case | T | I | b |
|---|---|---|---|
| (a) a thread of length 2 or 3 between x and y | its marks | x, y | 4 |
| (b) all threads have length ≤ 1, and one with a mark ends in a vertex v that is in no triangle | v and the marks next to it | the three neighbours of v in G | 6 |
| (c) not (a) or (b), and some triangle has a mark on an edge, or both a plain leg and a marked leg | two vertices i, j of the triangle and the marks next to them | the third vertex and the outer neighbours of i and j | 5 |
| (d) none of these | a triangle and the marks on its three legs | the three outer neighbours | 6 |

*The moves exist.* (a) and (b) are clear. In (c), 26 patterns of marks on the three edges and the two legs at i and j are completable, and every pattern on a triangle and its legs that belongs to (c) contains such a pair i, j (`d1.py`, `kc-a4/pairs.py`, and `../astra-audit/review/moves.py`). The outer neighbours o_i and o_j are different, and neither is adjacent to the third vertex of the triangle, since otherwise four vertices of G would be left by at most 2 edges. They must also not be adjacent. At most one pair of outer neighbours is adjacent, because with two such pairs at most two edges would leave the six vertices. So there is a problem only if exactly one pair i, j is possible and o_i, o_j are adjacent. In all those patterns (there are three) both legs at i and j are marked. Since (b) does not hold, o_i and o_j lie in triangles. If the edge o_i o_j is in such a triangle, at most two edges leave the two triangles together. If not, o_i has two edges in its triangle, one to i and one to o_j, which is one too many. In (d) some thread vw has a mark. By (b) v and w lie in triangles, and vw is not in a triangle by (c), so it is a leg of both. By (c) all legs of these triangles are marked, and so on. So G arises from a cubic graph G′ by replacing each vertex by a triangle, exactly the old edges have a mark, and G′ is simple. The move (d) is completable (`../astra-check/round8/a3.cpp`).

*W − D is connected in cases (a) to (c).* It is enough to look at G − D_G. (a) G is 3-connected. (c) Two parts would need 6 edges to D_G, and there are 5. (b) Suppose G − D_G is not connected. Then it has two parts C1 and C2 with 3 edges each, and each neighbour of v sends one edge to each of them, since otherwise C1 or C2 with one neighbour of v would be left by 2 edges. Let w be the other end of the marked thread at v, and c1, c2 its neighbours in C1 and C2. Then w is in no triangle, and w can take the place of v. If C1 has more than one vertex, then c1 has two neighbours in C1, as otherwise C1 − c1 would be left by 2 edges. So C1 − c1 is left by 4 edges, two of them to the other two neighbours x, y of v, and it is connected. The same holds for C2. If C1 and C2 are both single vertices, G is K3,3. Otherwise x and y are both joined to C1 − c1 or to C2 − c2, and x, y and these sets form a connected graph, which is G minus w and its neighbours.

*The number of components (corrected).* In cases (a) to (c) let Y = W − D and Y_G = G − D_G. Both are connected, and b edges of G leave Y_G. Delete the bridges **of Y_G**. For a component U let r(U) ≥ 3 be the number of edges of G that leave U. If there are t components, there are t − 1 bridges, so the sum of r(U) over all U is b + 2(t − 1). Hence

  Σ (r(U) − 2) = b − 2, and so t ≤ b − 2.

This counts branch vertices and blocks of the skeleton, not the nodes of Y in the sense of ST. Y can have more nodes, because a mark on a bridge, or on a thread that leads to D, is a node of its own. (An earlier version of this proof overlooked this. Astra gave an example with b = 6 and seven nodes.) But these extra nodes are under control. Y is bad, so ST gives:
- a component U is a single branch vertex, an odd cycle or a special block of type 2 to 5. Its r(U) roots are branch vertices of G on it, and the marks between them are the threads of W;
- two single vertices are never adjacent. So a bridge of Y_G, or a thread from Y_G to D, has at most one mark in Y. If it has one, every end of it in Y_G is on an odd cycle.

So Y belongs to a finite list: a tree of t ≤ b − 2 components from the list with Σ (r(U) − 2) = b − 2, neighbours not both different from odd cycles, at most 3 marks between two roots (at most 1 in cases (b) and (c)), and at most one mark on each bridge between two odd cycles and on each outer edge at an odd cycle. This is what the programs list.

*Check of the lists.* The two sets of programs have the same components (compared up to isomorphism for 3 to 6 roots). In addition all connected graphs Y_G with b outer edges and few branch vertices were listed without using ST, with all possible marks, and coloured directly (`kc-a4/`). For b = 6 and up to 8 branch vertices, b = 5 and up to 9, and b = 4 and up to 6 with threads up to length 3, there are 4,920, 3,121 and 5,944 bad ones, and all of them are on the lists. The other graphs on the lists are good (the lists contain all odd cycles, also those that the condition in ST makes good).

*Results.*
- (a) All ways to join a thread of length 2 or 3 to all Y with b = 4, without leaving out anything: 9,106,038 graphs, and the bad ones are B_1 and the prism with one thread of length 3 on a triangle edge (`kc-a4/thr.cpp`; the same result with `c4g.cpp`, and in Astra's run of it without a filter). The second graph violates P3.
- (b) and (c): no bad graph (`case4.cpp`; `c4h.cpp`). These programs do not run through all Y. They keep only pieces whose set of accepted boundary colourings is minimal under inclusion. This is allowed here, because no failure is found: if a piece can be completed, so can every piece that accepts more. `c4h.cpp` applied this rule also between a piece with a mark on the bridge and one without, and these cannot always replace each other. A corrected version (`kc-a4/c4h2.cpp`) and Astra's version without the rule found no bad graph either.

*Case (d).* Let B be a bad component of W − D and suppose B contains a triangle Δ′ of G that does not meet D. All its edges are plain and each of its legs has one mark, which is in B. If Δ′ is a node of B, its three neighbours are single vertices, so it has three labels N and is good. Otherwise Δ′ is a triangle in a special block. A single vertex is not adjacent to a special block, so the legs of Δ′ belong to the block, with one mark each. No block of type 2 to 5 has such a triangle. So B has only vertices of the three triangles next to the chosen one, and marks. Each of these triangles has two vertices left, whose marked legs lead to vertices of B. Since G′ is simple, B contains all three, and G′ = K4. This is one graph with 18 vertices, and it is good by computer. ∎

**Independent evidence.** KC was checked directly for all thread lengths on every 2-connected cubic skeleton with at most 10 branch vertices, and for all 14,942,151 marked graphs with thread lengths 0 and 1 on the 57 3-connected skeletons with 12.

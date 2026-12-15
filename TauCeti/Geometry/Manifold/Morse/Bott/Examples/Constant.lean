/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.BettiNumber
public import TauCeti.Geometry.Manifold.Morse.Bott.Count
import TauCeti.AlgebraicTopology.Singular.Sublevel

/-!
# The constant function as a Morse–Bott function

A constant function `f = c` on a locally connected boundaryless manifold `M` is the extreme case
of a Morse–Bott function. Every point is critical, the critical submanifolds are the connected
components `C` of `M`, each embedded as an open subset (`TauCeti.isMorseBottFamily_ofOpens_const`),
their normal spaces are zero (`TauCeti.SmoothEmbedding.subsingleton_normalSpace_ofOpens`), and
the Morse index vanishes everywhere (`TauCeti.manifoldMorseIndex_const`). Unless `M` is empty or
zero-dimensional, `f` is not a Morse function (`TauCeti.isMorse_const_iff`): its Hessian vanishes,
so its critical points are degenerate.

In the Morse–Bott inequalities a critical submanifold `C` of index `λ` contributes, in degree `j`,
its homology in degree `j - λ` twisted by the orientation sheaf of its negative normal bundle to the
relative homology of the band around its critical level. When that bundle is orientable, or over
`𝔽₂`, this is the shifted Betti number `bⱼ₋λ(C)`. For the constant function there is a single
critical level `c`, crossing it passes from the empty sublevel to all of `M`, and every index is
`0`, so the negative normal bundle is zero and no twist arises. For the constant function `f = c` on
any topological space `X` and over any ring `k`, the relative homology `Hⱼ({f ≤ b}, {f ≤ a}; k)` of
the band, for `a < c ≤ b`, is the homology of `X`, so its dimension is `bⱼ(X; k)`
(`TauCeti.finrank_singularHomology_sublevelPair_const_eq_bettiNumber`): the contribution of the
critical set is the Betti polynomial of the space itself. On a compact boundaryless manifold `M`
and over a division ring `k` this is the sum of the `bⱼ(C; k)` over the components
(`TauCeti.finrank_singularHomology_sublevelPair_const`), as the Morse–Bott contribution of the
critical submanifolds `C` is computed. Accordingly the Morse–Bott count of the components in degree
`j`, the sum of the `bⱼ(C; k)`, is `bⱼ(M; k)` whenever `Hⱼ(M; k)` is finite-dimensional
(`TauCeti.IsMorseBottFamily.morseBottCount_ofOpens_const`), in particular on a compact
boundaryless manifold (`TauCeti.IsMorseBottFamily.morseBottCount_ofOpens_const_of_compactSpace`):
the Morse–Bott polynomial of a constant function on a compact boundaryless manifold is the Poincaré
polynomial of the manifold.

## Main results

* `TauCeti.finrank_singularHomology_sublevelPair_const_eq_bettiNumber`: the relative homology
  across the level of a constant function has dimension the Betti number of the space.
* `TauCeti.finrank_singularHomology_sublevelPair_const`: on a compact manifold, the same dimension
  is the sum of the Betti numbers of the components.
* `TauCeti.IsMorseBottFamily.morseBottCount_ofOpens_const`: the Morse–Bott count of the components
  of `M` for a constant function is the Betti number of `M`.
* `TauCeti.IsMorseBottFamily.morseBottCount_ofOpens_const_of_compactSpace`: the same on a compact
  boundaryless manifold, with no finite-dimensionality hypothesis.

## References

* R. Bott, *Nondegenerate critical manifolds*, Annals of Mathematics 60 (1954), 248–261.
-/

public section

open Module
open scoped ContDiff Manifold

universe u

namespace TauCeti

/-- **The critical level of a constant function contributes the Betti numbers of the space.** For
the constant function `f = c` on a topological space `X` and `a < c ≤ b`, the relative homology
`Hⱼ({f ≤ b}, {f ≤ a}; k)` has dimension `bⱼ(X; k)`: crossing the level `c` passes from the empty
sublevel to all of `X`. -/
theorem finrank_singularHomology_sublevelPair_const_eq_bettiNumber {X : Type u}
    [TopologicalSpace X] (k : Type u) [Ring k] {a b c : ℝ} (ha : a < c) (hb : c ≤ b) (j : ℕ) :
    finrank k ((sublevelPair (fun _ : X ↦ c) (ha.le.trans hb)).singularHomology
        (ModuleCat.of k k) j : ModuleCat k) = bettiNumber k X j := by
  rw [bettiNumber_def, (singularHomologyIsoSublevelPair (ha.le.trans hb) (fun _ ↦ ha) (fun _ ↦ hb)
    (ModuleCat.of k k) j).toLinearEquiv.finrank_eq]

section MorseBottCount

open AlgebraicTopology

variable {E H : Type*} {M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [LocallyConnectedSpace M]
  [Finite (ConnectedComponents M)] {n : ℕ∞ω} [IsManifold I n M]

/-- **The Morse–Bott count of a constant function is the Betti number of the space.** Let the
inclusions of the finitely many connected components `C` of a locally connected manifold `M`
exhibit the constant function `f = c` as a Morse–Bott function
(`TauCeti.isMorseBottFamily_ofOpens_const`), and let `k` be a division ring. Every component has
index `0`, so the Morse–Bott count in degree `j` is `∑_C bⱼ(C; k)`, which is `bⱼ(M; k)` when
`Hⱼ(M; k)` is finite-dimensional, for instance on a compact boundaryless manifold
(`TauCeti.IsMorse.finite_singularHomology`). -/
theorem IsMorseBottFamily.morseBottCount_ofOpens_const {c : ℝ}
    (h : IsMorseBottFamily
      (fun C : ConnectedComponents M ↦ SmoothEmbedding.ofOpens (I := I) (n := n) C.opens)
      fun _ ↦ c)
    (k : Type u) [DivisionRing k] (j : ℕ)
    [Module.Finite k (((singularHomologyFunctor (ModuleCat.{u} k) j).obj (ModuleCat.of k k)).obj
      (TopCat.of M))] :
    h.morseBottCount k j = bettiNumber k M j := by
  have := Fintype.ofFinite (ConnectedComponents M)
  rw [h.morseBottCount_const, bettiNumber_eq_sum_connectedComponents j, Nat.cast_sum]

end MorseBottCount

variable {E H : Type*} {M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [FiniteDimensional ℝ E]
  [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [LocallyConnectedSpace M]
  [Fintype (ConnectedComponents M)]

variable (I) in
include I in
/-- **The critical level of a constant function contributes the Betti numbers of the manifold.**
Let `M` be a compact boundaryless manifold and `k` a division ring. For the constant function
`f = c` and `a < c ≤ b`, the relative homology `Hⱼ({f ≤ b}, {f ≤ a}; k)` has dimension the sum,
over the connected components `C` of `M`, of `bⱼ(C; k)`. The components are the critical
submanifolds of `f` (`TauCeti.isMorseBottFamily_ofOpens_const`), all of index `0`, so this is the
Morse–Bott contribution of the level `c`. It equals `bⱼ(M; k)`
(`TauCeti.finrank_singularHomology_sublevelPair_const_eq_bettiNumber`). -/
theorem finrank_singularHomology_sublevelPair_const (k : Type u) [DivisionRing k] {a b c : ℝ}
    (ha : a < c) (hb : c ≤ b) (j : ℕ) :
    finrank k ((sublevelPair (fun _ : M ↦ c) (ha.le.trans hb)).singularHomology
        (ModuleCat.of k k) j : ModuleCat k) =
      ∑ C : ConnectedComponents M, bettiNumber k C.opens j := by
  rw [finrank_singularHomology_sublevelPair_const_eq_bettiNumber k ha hb,
    bettiNumber_eq_sum_connectedComponents_of_compactSpace I k j]

omit [Fintype (ConnectedComponents M)] in
/-- **The Morse–Bott count of a constant function on a compact manifold is the Betti number.** Let
the inclusions of the connected components `C` of a compact boundaryless manifold `M` exhibit the
constant function `f = c` as a Morse–Bott function (`TauCeti.isMorseBottFamily_ofOpens_const`), and
let `k` be a division ring. Then the Morse–Bott count in degree `j` is `bⱼ(M; k)`: the Morse–Bott
polynomial of `f` is the Poincaré polynomial of `M`. Unlike
`TauCeti.IsMorseBottFamily.morseBottCount_ofOpens_const`, no finite-dimensionality hypothesis is
needed, since the homology of a compact manifold is finite-dimensional. -/
theorem IsMorseBottFamily.morseBottCount_ofOpens_const_of_compactSpace
    [Finite (ConnectedComponents M)] {n : ℕ∞ω} [IsManifold I n M] {c : ℝ}
    (h : IsMorseBottFamily
      (fun C : ConnectedComponents M ↦ SmoothEmbedding.ofOpens (I := I) (n := n) C.opens)
      fun _ ↦ c)
    (k : Type u) [DivisionRing k] (j : ℕ) :
    h.morseBottCount k j = bettiNumber k M j := by
  have := Fintype.ofFinite (ConnectedComponents M)
  rw [h.morseBottCount_const, bettiNumber_eq_sum_connectedComponents_of_compactSpace I k j,
    Nat.cast_sum]

end TauCeti

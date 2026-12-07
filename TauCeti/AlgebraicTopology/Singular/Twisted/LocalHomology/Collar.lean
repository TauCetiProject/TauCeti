/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import TauCeti.AlgebraicTopology.Singular.Twisted.Triple
public import TauCeti.Geometry.Manifold.Boundary.Collar.Deformation
import TauCeti.AlgebraicTopology.Singular.Twisted.HomotopyInvariance.Relative
import TauCeti.AlgebraicTopology.Singular.Twisted.LocalHomology.Compact
import TauCeti.Geometry.Manifold.Boundary.Collar.Topological
import TauCeti.Geometry.Manifold.Boundary.Interior
import TauCeti.Geometry.Manifold.Boundary.Invariance

/-!
# Homology relative to a collared boundary with local coefficients

Let `X` be a compact space and `U ⊆ X` an open set which is a topological `n`-manifold without
boundary, whose complement `∂X = X ∖ U` is the image of a collared map `f : N → X`
(`TauCeti.IsCollared`), as for a compact manifold with boundary and its interior. For every local
coefficient system `L` of modules on `X`, which need not be constant, the homology of `X` relative
to its boundary vanishes above the dimension: `Hₖ(X, ∂X; L) = 0` for `k > n`
(`TauCeti.LocalCoefficientSystem.isZero_twistedHomology_ofSubset_compl_of_isCollared`). In
particular, for a compact Hausdorff manifold `M` modelled on the half-space `𝓡∂ (n + 1)`,
`Hₖ(M, ∂M; L) = 0` for `k > n + 1`
(`TauCeti.LocalCoefficientSystem.isZero_twistedHomology_ofSubset_boundary`).

This is the vanishing above the dimension that the twisted relative fundamental class
`[M, ∂M] ∈ H_{n+1}(M, ∂M; or_M)` of a nonorientable manifold and twisted Poincaré–Lefschetz
duality rest on. For constant coefficients the comparison of `Hₖ(X, ∂X)` with local homology
along a compact subset of the interior is
`TauCeti.IsCollar.isIso_localHomologyRestriction_compl_collarPart`.

## The proof

Let `C = c(N × [0, 1))` be the image of a collar `c` of `f`. It is an open neighbourhood of `∂X`,
and the collar coordinates deform it onto `∂X` relative to `∂X`
(`TauCeti.IsCollar.collarDeformation`), so `Hₖ(C, ∂X; L) = 0` in every degree
(`TopPair.isZero_twistedHomology_ofInclusion_of_homotopyRel`). By the long exact sequence of the
triple `(X, C, ∂X)`, `Hₖ(X, ∂X; L) ≅ Hₖ(X, C; L)`, and likewise for the collar
`Cₜ = c(N × [0, t))` of any positive depth
(`TauCeti.IsCollar.isIso_twistedHomologyTotalToOuter_collarPart`). The complement `K = X ∖ C` is a
compact subset of the open set `U`, so excision identifies `Hₖ(X, X ∖ K; L)` with
`Hₖ(U, U ∖ K; L|U)`, which vanishes for `k > n` by the vanishing of local homology of compact sets
of a manifold with twisted coefficients
(`TauCeti.LocalCoefficientSystem.isZero_twistedHomology_ofSubset_compl_of_isCompact`).

## References

* A. Hatcher, *Algebraic Topology*, Section 3.3, Proposition 3.29 and the proof of Theorem 3.43
  (the collar comparison for manifolds with boundary), and Section 3.H (local coefficients).
-/

public section

noncomputable section

open CategoryTheory Limits Module Set Topology
open scoped Manifold

universe u v w

namespace TauCeti.IsCollar

variable {X : Type v} [TopologicalSpace X] {N : Type*} [TopologicalSpace N] {f : N → X}
  {c : N × Ico (0 : ℝ) 1 → X} {R : Type u} [Ring R]

/-- The twisted homology of the collar `Cₜ` of positive depth relative to the boundary `f(N)`
vanishes: the collar coordinates deform `Cₜ` onto `f(N)` relative to `f(N)`. -/
private lemma isZero_twistedHomology_ofInclusion_collarPart (hc : IsCollar f c) {t : ℝ}
    (ht : 0 < t) (L : LocalCoefficientSystem.{u, v, max v w} R
      (TopPair.ofInclusion (X := TopCat.of X) (hc.range_subset_collarPart ht)).fst) (k : ℕ) :
    IsZero ((TopPair.ofInclusion (X := TopCat.of X) (hc.range_subset_collarPart ht)).twistedHomology
      L k) :=
  TopPair.isZero_twistedHomology_ofInclusion_of_homotopyRel _ (hc.collarRetraction t)
    (hc.collarDeformation ht) L k

/-- **Twisted homology relative to the boundary is twisted homology relative to a collar.** For
`0 < t` and every local coefficient system `L` on `X`, the quotient `Hₖ(X, f(N); L) ⟶ Hₖ(X, Cₜ; L)`
from homology relative to the boundary `f(N)` to homology relative to the collar
`Cₜ = c(N × [0, t))` is an isomorphism, by the long exact sequence of the triple `(X, Cₜ, f(N))`.
This is the twisted counterpart of
`TauCeti.IsCollar.isIso_localHomologyRestriction_compl_collarPart`. -/
theorem isIso_twistedHomologyTotalToOuter_collarPart (hc : IsCollar f c) {t : ℝ} (ht : 0 < t)
    (L : LocalCoefficientSystem.{u, v, max v w} R (TopCat.of X)) (k : ℕ) :
    IsIso ((TopTriple.ofSubset (X := TopCat.of X)
      (hc.range_subset_collarPart ht)).twistedHomologyTotalToOuter L k) :=
  TopTriple.isIso_twistedHomologyTotalToOuter_of_isZero
    (TopTriple.ofSubset (X := TopCat.of X) (hc.range_subset_collarPart ht)) L k
    (isZero_twistedHomology_ofInclusion_collarPart hc ht _ k) fun m _ ↦
      isZero_twistedHomology_ofInclusion_collarPart hc ht _ m

end TauCeti.IsCollar

namespace TauCeti.LocalCoefficientSystem

variable {X : Type u} [TopologicalSpace X] {R : Type u} [Ring R]
  (L : LocalCoefficientSystem.{u, u, u} R (TopCat.of X))

/-- **Homology relative to a collared boundary vanishes above the dimension, with local
coefficients.** Let `X` be a compact space and `U ⊆ X` an open set which is a Hausdorff space
modelled on a real normed space of finite dimension `n`, whose complement is the image of a
collared map `f`. For every local coefficient system `L` of modules on `X`,
`Hₖ(X, X ∖ U; L) = 0` for `k > n`. -/
theorem isZero_twistedHomology_ofSubset_compl_of_isCollared [CompactSpace X] {U : Set X}
    (hU : IsOpen U) [T2Space U] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E U] {N : Type*} [TopologicalSpace N] {f : N → X}
    (hf : IsCollared f) (hfU : range f = Uᶜ) {n : ℕ} (hn : finrank ℝ E = n) {k : ℕ}
    (hk : n < k) :
    IsZero ((TopPair.ofSubset (Uᶜ : Set (TopCat.of X))).twistedHomology L k) := by
  obtain ⟨c, hc⟩ := isCollared_iff.1 hf
  have hfC : range f ⊆ collarPart c 1 := hc.range_subset_collarPart one_pos
  -- The complement of the collar is a compact subset of `U`.
  have hK : IsClosed (collarPart c 1)ᶜ := (hc.isOpen_collarPart 1).isClosed_compl
  have hKU : (collarPart c 1)ᶜ ⊆ U := compl_subset_comm.1 (hfU ▸ hfC)
  have hKc : IsCompact (Subtype.val ⁻¹' (collarPart c 1)ᶜ : Set U) :=
    IsInducing.subtypeVal.isCompact_preimage' hK.isCompact (by rwa [Subtype.range_coe])
  -- Local homology of `X` along the complement of the collar is local homology of `U`, by
  -- excision, which vanishes above the dimension.
  have houter : IsZero ((TopPair.ofSubset (collarPart c 1 : Set (TopCat.of X))).twistedHomology
      L k) := by
    have := TopPair.isIso_twistedHomologyMap_excisionMap_of_isClosed_subset.{u, u, u} L hU hK
      hKU k
    rw [← compl_compl (collarPart c 1)]
    refine IsZero.of_iso ?_ (asIso (TopPair.twistedHomologyMap
      (TopPair.excisionMap (X := TopCat.of X) U (collarPart c 1)ᶜᶜ) L k)).symm
    rw [TopPair.pullback_obj_fst_excisionMap]
    exact isZero_twistedHomology_ofSubset_compl_of_isCompact _ hn hKc hk
  rw [← hfU]
  -- By the triple `(X, C, ∂X)`, relative homology modulo `∂X` is relative homology modulo `C`.
  -- Instance search does not see the total pair of the triple as `(X, ∂X)`, so the instance is
  -- passed explicitly.
  exact houter.of_iso
    (@asIso _ _ _ _ _ (hc.isIso_twistedHomologyTotalToOuter_collarPart one_pos L k))

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]

/-- **Homology of a compact manifold relative to its boundary vanishes above the dimension, with
local coefficients.** For a compact Hausdorff space `M` modelled on the half-space `𝓡∂ (n + 1)` and
a local coefficient system `L` of modules on `M`, `Hₖ(M, ∂M; L) = 0` for `k > n + 1`. -/
theorem isZero_twistedHomology_ofSubset_boundary [CompactSpace M] [T2Space M]
    (L : LocalCoefficientSystem.{u, u, u} R (TopCat.of M)) {k : ℕ} (hk : n + 1 < k) :
    IsZero ((TopPair.ofSubset ((𝓡∂ (n + 1)).boundary M : Set (TopCat.of M))).twistedHomology L
      k) := by
  rw [← ModelWithCorners.compl_interior]
  exact isZero_twistedHomology_ofSubset_compl_of_isCollared L
    ((𝓡∂ (n + 1)).isOpen_interior_of_finiteDimensional M)
    isCollared_subtypeVal_boundary_of_compactSpace
    (by rw [Subtype.range_coe, ModelWithCorners.compl_interior]) (finrank_euclideanSpace_fin) hk

end TauCeti.LocalCoefficientSystem

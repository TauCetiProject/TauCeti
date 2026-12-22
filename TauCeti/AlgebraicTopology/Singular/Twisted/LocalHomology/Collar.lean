/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import TauCeti.AlgebraicTopology.Singular.Twisted.LocalHomology.Interior
public import TauCeti.AlgebraicTopology.Singular.Twisted.LocalHomology.Section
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

In the top degree, a locally represented section of twisted local homology over the interior `M°`
of a compact manifold with corners whose boundary is collared is the family of interior local
images of exactly one class of `Hₙ(M, ∂M; L)`, written as the local homology `Hₙ(M, M ∖ M°; L)`
(`TauCeti.LocalCoefficientSystem.existsUnique_twistedHomologyComplRestriction_interior_eq`). It
rests on the collar comparison: for `U` the complement of a collared boundary and `0 < t`, the
restriction `Hₖ(X, X ∖ U; L) ⟶ Hₖ(X, X ∖ Kₜ; L)` to the local homology along the complement `Kₜ`
of the collar of depth less than `t` is an isomorphism
(`TauCeti.IsCollar.isIso_twistedHomologyComplRestriction_compl_collarPart`).

The twisted relative fundamental class `[M, ∂M] ∈ H_{n+1}(M, ∂M; or_M)` of a nonorientable
manifold (`TauCeti.twistedFundamentalClassRel`) and twisted Poincaré–Lefschetz duality rest on this
vanishing and this gluing. For constant coefficients the comparison of `Hₖ(X, ∂X)` with local
homology along a compact subset of the interior is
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
(`TauCeti.LocalCoefficientSystem.isZero_twistedHomology_ofSubset_compl_of_isCompact`). In the top
degree a section over the interior glues along each compact set `Kₜ = X ∖ Cₜ` to exactly one class
of `Hₙ(X, X ∖ Kₜ; L) ≅ Hₙ(X, ∂X; L)`, by Hatcher's Lemma 3.27(a) with local coefficients on the
interior; every interior point lies in `Kₜ` for small `t`, and these classes are compatible as `t`
decreases.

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

/-- **Restriction to the complement of a collar is an isomorphism, with local coefficients.** Let
`U` be the complement of the boundary `f(N)`, such as the interior of a manifold with boundary. For
`0 < t` and every local coefficient system `L` on `X`, the restriction
`Hₖ(X, X ∖ U; L) ⟶ Hₖ(X, X ∖ Kₜ; L)` from the local homology along `U` to the local homology along
the complement `Kₜ = X ∖ Cₜ` of the collar of depth less than `t` is an isomorphism, by the triple
`(X, Cₜ, f(N))`. This is the twisted counterpart of
`TauCeti.IsCollar.isIso_localHomologyRestriction_compl_collarPart`. -/
theorem isIso_twistedHomologyComplRestriction_compl_collarPart (hc : IsCollar f c) {U : Set X}
    (hfU : range f = Uᶜ) {t : ℝ} (ht : 0 < t)
    (L : LocalCoefficientSystem.{u, v, max v w} R (TopCat.of X)) (k : ℕ) :
    IsIso (L.twistedHomologyComplRestriction
      (compl_subset_comm.1 (hfU.symm.trans_subset (hc.range_subset_collarPart ht))) k) := by
  rw [LocalCoefficientSystem.twistedHomologyComplRestriction_eq_twistedHomologyTotalToOuter]
  -- The pairs of the triple are `X ∖ U` and `X ∖ Kₜ`, equal to `f(N)` and `Cₜ` only up to
  -- `hfU` and the double complement, so the collar comparison is transported along these
  -- equalities.
  have key : ∀ (A B : Set (TopCat.of X)) (hAB : A ⊆ B), A = range f → B = collarPart c t →
      IsIso ((TopTriple.ofSubset hAB).twistedHomologyTotalToOuter L k) := by
    rintro A B hAB rfl rfl
    exact hc.isIso_twistedHomologyTotalToOuter_collarPart ht L k
  exact key _ _ _ hfU.symm (compl_compl _)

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

section Gluing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {M : Type u} [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M] [CompactSpace M] {n : ℕ} {R : Type u} [Ring R]
  (L : LocalCoefficientSystem.{u, u, u} R (TopCat.of M)) {c : I.boundary M × Ico (0 : ℝ) 1 → M}

/-- A locally represented section over the interior glues along the complement `Kₜ` of the
collar of depth less than `t`, a compact subset of the interior. -/
private lemma exists_twistedHomologyComplRestriction_compl_collarPart_eq (hn : finrank ℝ E = n)
    (hc : IsCollar ((↑) : I.boundary M → M) c)
    {s : ∀ x : I.interior M, L.twistedLocalHomology {x.val} n}
    (hs : L.IsLocallyRepresentedSection n (I.interior M) s) {t : ℝ}
    (hKI : (collarPart c t)ᶜ ⊆ I.interior M) :
    ∃ β : L.twistedLocalHomology (collarPart c t)ᶜ n, ∀ x (hx : x ∈ (collarPart c t)ᶜ),
      L.twistedHomologyComplRestriction (singleton_subset_iff.2 hx) n β = s ⟨x, hKI hx⟩ := by
  classical
  -- Extend the section by zero off the interior.
  let α (x : M) : L.twistedLocalHomology {x} n := if hx : x ∈ I.interior M then s ⟨x, hx⟩ else 0
  have hα (x : M) (hx : x ∈ I.interior M) : α x = s ⟨x, hx⟩ := by
    simp only [α, hx, ↓reduceDIte]
  obtain ⟨β, hβ⟩ := exists_twistedHomologyComplRestriction_eq_of_subset_interior I L hn
    (hc.isOpen_collarPart t).isClosed_compl.isCompact hKI α fun x hx ↦ by
      obtain ⟨B, hB, hBI, β, hβ⟩ := (isLocallyRepresentedSection_def L).1 hs ⟨x, hKI hx⟩
      exact ⟨B, mem_nhdsWithin_of_mem_nhds hB, β, fun y hy _ ↦ (hβ y hy).trans (hα y _).symm⟩
  exact ⟨β, fun x hx ↦ (hβ x hx).trans (hα x _)⟩

/-- **Classes relative to a collared boundary with prescribed interior local classes, with local
coefficients.** Let `M` be a compact Hausdorff charted space modelled with corners on a real normed
space of finite dimension `n`, whose boundary `∂M` is collared, such as a compact manifold with
boundary (`TauCeti.isCollared_subtypeVal_boundary_of_compactSpace`), and let `L` be a local
coefficient system of modules on `M`, which need not be constant. A locally represented section `s`
of twisted local homology in degree `n` over the interior `M°` is the family of interior local
images of exactly one class of `Hₙ(M, ∂M; L)`, written as the local homology
`Hₙ(M, M ∖ M°; L)` along `M°`: its restriction to `Hₙ(M, M ∖ {x}; L)` is `s x` at every interior
point `x`. This is the twisted counterpart of
`TauCeti.existsUnique_localHomologyRestriction_range_eq_of_invariant`. -/
theorem existsUnique_twistedHomologyComplRestriction_interior_eq (hn : finrank ℝ E = n)
    (hf : IsCollared ((↑) : I.boundary M → M))
    {s : ∀ x : I.interior M, L.twistedLocalHomology {x.val} n}
    (hs : L.IsLocallyRepresentedSection n (I.interior M) s) :
    ∃! γ : L.twistedLocalHomology (I.interior M) n,
      ∀ x : I.interior M,
        L.twistedHomologyComplRestriction (singleton_subset_iff.2 x.property) n γ = s x := by
  obtain ⟨c, hc⟩ := isCollared_iff.1 hf
  have hKI {t : ℝ} (ht : 0 < t) : (collarPart c t)ᶜ ⊆ I.interior M := by
    simpa only [Subtype.range_coe] using
      hc.compl_collarPart_subset_range (ι := ((↑) : I.interior M → M))
        I.range_subtypeVal_interior ht
  have hbd : range ((↑) : I.boundary M → M) = (I.interior M)ᶜ := by
    rw [Subtype.range_coe, ModelWithCorners.compl_interior]
  -- Classes along `Kₜ` are determined by their local images.
  have hext {t : ℝ} (ht : 0 < t) {γ γ' : L.twistedLocalHomology (collarPart c t)ᶜ n}
      (h : ∀ x (hx : x ∈ (collarPart c t)ᶜ),
        L.twistedHomologyComplRestriction (singleton_subset_iff.2 hx) n γ =
          L.twistedHomologyComplRestriction (singleton_subset_iff.2 hx) n γ') : γ = γ' :=
    twistedLocalHomology_ext_of_subset_interior I L hn
      (hc.isOpen_collarPart t).isClosed_compl.isCompact (hKI ht) h
  have hglue {t : ℝ} (ht : 0 < t) :=
    exists_twistedHomologyComplRestriction_compl_collarPart_eq I L hn hc hs (hKI ht)
  -- Work at depth `1`, where `r : Hₙ(M, ∂M; L) ⟶ Hₙ(M, M ∖ K₁; L)` is an isomorphism.
  set r := L.twistedHomologyComplRestriction (hKI one_pos) n
  have := hc.isIso_twistedHomologyComplRestriction_compl_collarPart hbd one_pos L n
  obtain ⟨β, hβ⟩ := hglue one_pos
  refine ⟨inv r β, fun x ↦ ?_, fun γ hγ ↦ ?_⟩
  · -- The interior point `x` lies in `Kₜ` for some `t ≤ 1`.
    obtain ⟨t, ht, hxt⟩ := hc.exists_notMem_collarPart (x := x.val) (by
      rw [Subtype.range_coe, ← ModelWithCorners.compl_interior, mem_compl_iff, not_not]
      exact x.property)
    have hs₁ : 0 < min t 1 := lt_min ht one_pos
    have hxs : x.val ∈ (collarPart c (min t 1))ᶜ :=
      fun h ↦ hxt (collarPart_mono (min_le_left _ _) h)
    have hK₁ : (collarPart c 1)ᶜ ⊆ (collarPart c (min t 1))ᶜ :=
      compl_subset_compl.2 (collarPart_mono (min_le_right _ _))
    obtain ⟨β', hβ'⟩ := hglue hs₁
    -- The restriction `Hₙ(M, M ∖ Kₜ) ⟶ Hₙ(M, M ∖ K₁)` is an isomorphism, since both restrictions
    -- from `Hₙ(M, ∂M)` are, and it carries both `β'` and the image of `inv r β` to `β`.
    have hρ := L.twistedHomologyComplRestriction_comp hK₁ (hKI hs₁) n
    have := hc.isIso_twistedHomologyComplRestriction_compl_collarPart hbd hs₁ L n
    have := IsIso.of_isIso_fac_left hρ
    have key : L.twistedHomologyComplRestriction (hKI hs₁) n (inv r β) = β' := by
      refine ConcreteCategory.injective_of_mono_of_preservesPullback
        (L.twistedHomologyComplRestriction hK₁ n) ?_
      rw [← ConcreteCategory.comp_apply, hρ, ← ConcreteCategory.comp_apply, IsIso.inv_hom_id,
        ModuleCat.id_apply]
      exact hext one_pos fun y hy ↦ by
        rw [hβ y hy, twistedHomologyComplRestriction_comp_apply, hβ' y (hK₁ hy)]
    rw [← twistedHomologyComplRestriction_comp_apply L (singleton_subset_iff.2 hxs) (hKI hs₁), key]
    exact hβ' x hxs
  · -- The image of `γ` in `Hₙ(M, M ∖ K₁)` has the local images of `β` along `K₁`.
    have : r γ = β := hext one_pos fun y hy ↦ by
      rw [hβ y hy, twistedHomologyComplRestriction_comp_apply]
      exact hγ ⟨y, hKI one_pos hy⟩
    rw [← this, ← ConcreteCategory.comp_apply, IsIso.hom_inv_id, ModuleCat.id_apply]

end Gluing

end TauCeti.LocalCoefficientSystem

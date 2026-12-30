/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.PoincarePairing.StarConvex
public import TauCeti.Geometry.Manifold.DeRham.PoincarePairing.MayerVietoris
public import TauCeti.Geometry.Manifold.DeRham.PoincarePairing.DisjointUnion
public import TauCeti.Geometry.Manifold.MayerVietoris
public import TauCeti.Geometry.Manifold.Orientation.Pullback
public import TauCeti.Geometry.Manifold.Orientation.OpenSubset
public import TauCeti.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.LinearAlgebra.Dimension.ErdosKaplansky
import TauCeti.Geometry.Manifold.Metrizable

/-!
# Poincaré duality

Let `M` be an oriented boundaryless Hausdorff σ-compact smooth manifold of finite dimension
`n = k + l`; `M` need not be compact. The Poincaré pairing
`H^k_dR(M) → (H^l_c(M))^*`, `[φ] ↦ ([ψ] ↦ ∫_M φ ∧ ψ)` (`TauCeti.poincarePairing`), is a linear
isomorphism (`TauCeti.bijective_poincarePairing`).

The proof is Mayer–Vietoris induction over convex chart domains
(`TauCeti.mayerVietoris_induction_extChartAt`), applied to the property of an open subset that the
pairing is bijective on it in all complementary degrees:

* it holds on the empty set, a union of the empty family;
* on a convex chart domain `(chartAt H x).source ∩ (extChartAt I x)⁻¹' C`, the extended chart is
  a diffeomorphism onto `C ∩ interior (range I)` (all points of `M` being interior points), an
  open convex subset of the model space, on which duality holds
  (`StarConvex.bijective_poincarePairing`); duality transfers along diffeomorphisms
  preserving orientation (`TauCeti.bijective_poincarePairing_iff_of_diffeomorph`), since they
  intertwine the pairings (`TauCeti.poincarePairing_map_map`);
* it passes from `U`, `V` and `U ∩ V` to `U ∪ V` by the five lemma
  (`TauCeti.bijective_poincarePairing_sup`), and to countable disjoint unions
  (`TauCeti.bijective_poincarePairing_iSup_of_pairwise_disjoint`).

## Main results

* `TauCeti.bijective_poincarePairing`: **Poincaré duality**, `H^k_dR(M) ≃ (H^l_c(M))^*`.
* `TauCeti.Manifold.Orientation.deRhamCohomologyEquivDual`: on a compact manifold Poincaré duality
  is a linear equivalence `H^k_dR(M) ≃ (H^l_dR(M))^*`, given on classes of closed forms by
  `∫_M φ ∧ ψ` (`TauCeti.Manifold.Orientation.deRhamCohomologyEquivDual_mk_mk`).
* `TauCeti.Manifold.Orientation.finiteDimensional_deRhamCohomology`: the de Rham cohomology of a
  compact oriented manifold of dimension `k + l` is finite-dimensional in degree `k`.
* `TauCeti.Manifold.Orientation.finrank_deRhamCohomology_eq_finrank_deRhamCohomology`: on such a
  manifold `dim H^k_dR(M) = dim H^l_dR(M)`.
* `TauCeti.deRhamCohomology.map_subtypeVal_eq_zero_of_forall_poincarePairing_mk_eq_zero`: a class
  whose pairings with the forms supported in `U` vanish restricts to zero on `U`.

## References

* R. Bott and L. W. Tu, *Differential Forms in Algebraic Topology*, GTM 82, §5 (Poincaré duality
  by Mayer–Vietoris induction).
* John M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Problems 18-6 to 18-8 (Poincaré
  duality for de Rham cohomology).
-/

public section

noncomputable section

open Set Function TopologicalSpace Module
open scoped ContDiff Manifold

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [T2Space M] {k l : ℕ}

/-- **Poincaré duality on a convex chart domain.** On an oriented boundaryless manifold, the
Poincaré pairing is bijective on a nonempty open subset
`(chartAt H x).source ∩ (extChartAt I x)⁻¹' C` for a convex open `C` with `C ∩ range I` in the
target of the chart. -/
private theorem bijective_poincarePairing_of_convex_chart
    (o : Manifold.Orientation I M (Fin (k + l))) (x : M) {C : Set E} {U : Opens M}
    (hC : IsOpen C) (hCc : Convex ℝ C) (hCt : C ∩ range I ⊆ (extChartAt I x).target)
    (hU : (U : Set M) = (chartAt H x).source ∩ extChartAt I x ⁻¹' C) (hne : (U : Set M).Nonempty)
    [SigmaCompactSpace U] : Bijective (poincarePairing I U (o.restrict U)) := by
  -- Shrink `C` to the interior of the range of `I`, which contains the chart image of `U`.
  let C' : Opens E := ⟨C ∩ interior (range I), hC.inter isOpen_interior⟩
  have hC' : (C' : Set E) ⊆ (extChartAt I x).target :=
    fun z hz ↦ hCt ⟨hz.1, interior_subset hz.2⟩
  have hint : ∀ y ∈ (chartAt H x).source, extChartAt I x y ∈ interior (range I) := fun y hy ↦
    interior_mono (extChartAt_target_subset_range x)
      ((I.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) (chart_mem_atlas H x) hy).mp
        BoundarylessManifold.isInteriorPoint)
  have hU' : (U : Set M) = (chartAt H x).source ∩ extChartAt I x ⁻¹' C' := by
    rw [hU]
    ext y
    exact ⟨fun hy ↦ ⟨hy.1, hy.2, hint y hy.1⟩, fun hy ↦ ⟨hy.1, hy.2.1⟩⟩
  obtain ⟨y, hy⟩ := hne
  rw [hU'] at hy
  -- Transport the duality of the convex set `C'` along the chart.
  let Ψ := extChartAtRestrictDiffeomorph ∞ x hC' hU'
  have hdf : ∀ z, (mfderiv 𝓘(ℝ, E) I Ψ.symm z).IsInvertible :=
    Ψ.symm.isLocalDiffeomorph.isInvertible_mfderiv (by simp)
  let oC := (o.restrict U).pullback (Ψ.symm.contMDiff.of_le (by simp)) hdf (o.restrict U).card_eq
  exact (bijective_poincarePairing_iff_of_diffeomorph oC (o.restrict U) Ψ.symm
    (Manifold.Orientation.isOrientationPreservingAt_pullback _ _ _ _)).mp
    (((hCc.inter I.convex_range.interior).starConvex hy.2).bijective_poincarePairing hy.2 oC)

variable [SigmaCompactSpace M] in
/-- **Poincaré duality.** On an oriented boundaryless Hausdorff σ-compact smooth manifold `M` of
finite dimension `k + l`, with no compactness hypothesis, the Poincaré pairing
`H^k_dR(M) → (H^l_c(M))^*`, `[φ] ↦ ([ψ] ↦ ∫_M φ ∧ ψ)`, is a linear isomorphism. -/
theorem bijective_poincarePairing (o : Manifold.Orientation I M (Fin (k + l))) :
    Bijective (poincarePairing I M o) := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : SecondCountableTopology H := I.secondCountableTopology
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  -- Duality on an open subset, in all complementary degrees.
  let P : Opens M → Prop := fun U ↦ ∀ k' l' (h : k' + l' = k + l),
    Bijective (poincarePairing (k := k') (l := l') I U
      ((o.reindex (finCongr h.symm)).restrict U))
  have hP : ∀ U, P U := by
    refine mayerVietoris_induction_extChartAt I P ?_ ?_ ?_ ?_
    · -- The empty set is the union of the empty family.
      intro k' l' h
      have h₀ := bijective_poincarePairing_iSup_of_pairwise_disjoint
        (s := fun i : Empty ↦ i.elim) (o.reindex (finCongr h.symm)) (fun i ↦ i.elim)
        (fun i ↦ i.elim)
      rwa [iSup_of_empty] at h₀
    · exact fun x C U hC hCc hCt hU hne k' l' h ↦
        bijective_poincarePairing_of_convex_chart (o.reindex (finCongr h.symm)) x hC hCc hCt hU hne
    · exact fun U V hU hV hUV ↦ bijective_poincarePairing_sup o hU hV hUV
    · intro s hs hsP k' l' h
      exact bijective_poincarePairing_iSup_of_pairwise_disjoint _ (fun i j hij ↦ hs i j hij)
        fun i ↦ hsP i k' l' h
  have h := hP ⊤ k l rfl
  simp only [finCongr_refl, Manifold.Orientation.reindex_refl] at h
  exact (bijective_poincarePairing_iff_of_diffeomorph (o.restrict ⊤) o (Diffeomorph.ofTop ⊤ rfl)
    fun x ↦ by
      rw [Diffeomorph.coe_ofTop]
      exact o.isOrientationPreservingAt_restrict ⊤ x).mp h

section CompactSpace

variable [CompactSpace M]

/-- **Poincaré duality on a compact manifold.** On a compact oriented boundaryless manifold of
dimension `k + l`, the Poincaré pairing identifies `H^k_dR(M)` with the dual of `H^l_dR(M)`: every
de Rham class is compactly supported, so `H^l_c(M) = H^l_dR(M)`. -/
def Manifold.Orientation.deRhamCohomologyEquivDual (o : Manifold.Orientation I M (Fin (k + l))) :
    deRhamCohomology I M k ≃ₗ[ℝ] Dual ℝ (deRhamCohomology I M l) :=
  (LinearEquiv.ofBijective _ (bijective_poincarePairing o)).trans
    (LinearEquiv.ofBijective _ (compactlySupportedDeRhamCohomology.toDeRhamCohomology_bijective I
      (M := M) l)).symm.dualMap

/-- The Poincaré duality equivalence of a compact manifold evaluates the Poincaré pairing: its value
at `x` on the image of a compactly supported class `y` is the pairing of `x` with `y`. -/
@[simp]
theorem Manifold.Orientation.deRhamCohomologyEquivDual_apply_toDeRhamCohomology
    (o : Manifold.Orientation I M (Fin (k + l))) (x : deRhamCohomology I M k)
    (y : compactlySupportedDeRhamCohomology I M l) :
    o.deRhamCohomologyEquivDual x (compactlySupportedDeRhamCohomology.toDeRhamCohomology I M l y) =
      poincarePairing I M o x y := by
  rw [deRhamCohomologyEquivDual, LinearEquiv.trans_apply, LinearEquiv.dualMap_apply,
    LinearEquiv.ofBijective_symm_apply_apply, LinearEquiv.ofBijective_apply]

/-- On the classes of two closed forms, the Poincaré duality equivalence of a compact manifold is
`∫_M φ ∧ ψ`. -/
@[simp]
theorem Manifold.Orientation.deRhamCohomologyEquivDual_mk_mk
    (o : Manifold.Orientation I M (Fin (k + l))) (φ : closedForms I M k) (ψ : closedForms I M l) :
    o.deRhamCohomologyEquivDual (deRhamCohomology.mk I k φ) (deRhamCohomology.mk I l ψ) =
      integralTopForm o (RoughForm.wedge (φ.val : RoughForm I M ℝ k) ψ.val.val) := by
  have hψ : ψ.val ∈ compactlySupportedClosedForms I M l :=
    (mem_compactlySupportedClosedForms I).2 ⟨by simp [compactlySupportedForms_eq_top], ψ.property⟩
  rw [← poincarePairing_mk o φ ⟨ψ.val, hψ⟩, ← deRhamCohomologyEquivDual_apply_toDeRhamCohomology,
    compactlySupportedDeRhamCohomology.toDeRhamCohomology_mk]

/-- **The de Rham cohomology of a compact oriented manifold is finite-dimensional**, for a
boundaryless manifold of dimension `k + l` in degree `k`. By Poincaré duality in the degrees `k` and
`l` (`TauCeti.Manifold.Orientation.deRhamCohomologyEquivDual`), the space `H^k_dR(M)` is
isomorphic to its double dual, and the dimension of an infinite-dimensional space is strictly less
than that of its dual. No metric is needed. -/
theorem Manifold.Orientation.finiteDimensional_deRhamCohomology
    (o : Manifold.Orientation I M (Fin (k + l))) :
    FiniteDimensional ℝ (deRhamCohomology I M k) := by
  let e := o.deRhamCohomologyEquivDual
  let e' := (o.reindex (finCongr (add_comm k l))).deRhamCohomologyEquivDual
  rw [FiniteDimensional, ← Module.rank_lt_aleph0_iff]
  by_contra! hk
  have h₁ := lift_rank_lt_rank_dual hk
  rw [Cardinal.lift_uzero, ← e'.rank_eq] at h₁
  have h₂ := lift_rank_lt_rank_dual (hk.trans h₁.le)
  rw [Cardinal.lift_uzero, ← e.rank_eq] at h₂
  exact h₁.not_gt h₂

/-- **Poincaré duality for de Rham Betti numbers.** On a compact oriented manifold of dimension
`k + l` without boundary, `dim H^k_dR(M) = dim H^l_dR(M)`. -/
theorem Manifold.Orientation.finrank_deRhamCohomology_eq_finrank_deRhamCohomology
    (o : Manifold.Orientation I M (Fin (k + l))) :
    finrank ℝ (deRhamCohomology I M k) = finrank ℝ (deRhamCohomology I M l) := by
  rw [o.deRhamCohomologyEquivDual.finrank_eq, Subspace.dual_finrank_eq]

end CompactSpace

variable [SigmaCompactSpace M] in
/-- **Classes orthogonal to an open subset restrict to zero.** On an oriented boundaryless
manifold, a de Rham class whose Poincaré pairing with every compactly supported closed form
supported in the open subset `U` vanishes restricts to zero on `U`, by Poincaré duality on `U`. -/
theorem deRhamCohomology.map_subtypeVal_eq_zero_of_forall_poincarePairing_mk_eq_zero
    (o : Manifold.Orientation I M (Fin (k + l))) {U : Opens M} {x : deRhamCohomology I M k}
    (hx : ∀ φ : compactlySupportedClosedForms I M l,
      _root_.tsupport (α := E [⋀^Fin l]→L[ℝ] ℝ) φ.val.val ⊆ U →
        poincarePairing I M o x (compactlySupportedDeRhamCohomology.mk I l φ) = 0) :
    deRhamCohomology.map ((↑) : U → M) contMDiff_subtypeVal k x = 0 := by
  have := Manifold.sigmaCompactSpace_opens I U
  refine (bijective_poincarePairing (o.restrict U)).1 (LinearMap.ext fun y ↦ ?_)
  obtain ⟨φ, rfl⟩ := compactlySupportedDeRhamCohomology.mk_surjective I l y
  rw [← poincarePairing_extendByZeroTop, compactlySupportedDeRhamCohomology.extendByZeroTop_mk,
    map_zero, LinearMap.zero_apply]
  -- The extension by zero of `φ`, read on `M`, is supported in `U`.
  let Φ : (⊤ : Opens M) ≃ₘ⟮I, I⟯ M := Diffeomorph.ofTop ⊤ rfl
  let ψ := compactlySupportedClosedForms.mpullback Φ.symm Φ.symm.contMDiff
    Φ.symm.toHomeomorph.isProperMap l
    (compactlySupportedClosedForms.extendByZero (le_top : U ≤ ⊤) l φ)
  have hψ : ψ.val.val = mpullback I I Φ.symm (RoughForm.extendByZero ⊤ φ.val.val) :=
    (compactlySupportedClosedForms.coe_coe_mpullback _ _ _ l _).trans
      (congrArg _ (compactlySupportedClosedForms.coe_extendByZero _ l φ))
  exact hx ψ ((congrArg (_root_.tsupport (α := E [⋀^Fin l]→L[ℝ] ℝ)) hψ).trans_subset
    (RoughForm.tsupport_mpullback_ofTop_symm_extendByZero_subset
      ((mem_compactlySupportedForms I).mp
        ((mem_compactlySupportedClosedForms I).mp φ.property).1)))

end TauCeti

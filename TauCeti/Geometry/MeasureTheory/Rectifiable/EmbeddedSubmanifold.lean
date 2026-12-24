/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.NormDet
public import TauCeti.Geometry.Manifold.EmbeddedSubmanifold.Parametrization
public import TauCeti.Geometry.MeasureTheory.Rectifiable.Basic
import TauCeti.Analysis.Calculus.FDeriv.Measurable
import TauCeti.Analysis.InnerProductSpace.NormDet.Basic
import TauCeti.Geometry.MeasureTheory.Rectifiable.Bilipschitz
import TauCeti.MeasureTheory.Function.AreaFormula.Basic

/-!
# Hausdorff measure on an embedded submanifold of a Euclidean space

Let `S` be a subset of a Euclidean space `E` that is, near each of its points, a `C^r` embedded
`k`-submanifold with `r ≥ 1` (`TauCeti.IsEmbeddedSubmanifoldAt`). It need not be closed.

* The `k`-dimensional Hausdorff measure of `S` is locally finite at the points where `S` is a
  submanifold, in particular at the points of `S`
  (`TauCeti.IsEmbeddedSubmanifoldAt.exists_mem_nhds_euclideanHausdorffMeasure_inter_lt_top`),
  although it can be infinite on compact neighbourhoods of limit points of `S` outside `S`.
* It charges every neighbourhood of every point of `S`
  (`TauCeti.IsEmbeddedSubmanifoldAt.euclideanHausdorffMeasure_inter_pos`), so `S` lies in the
  support of `μHE[k]⌞S`.
* `S` is a countable union of images of local parametrizations
  (`TauCeti.exists_countable_cover_isLocalParametrization`), hence a Borel set
  (`TauCeti.measurableSet_of_forall_isEmbeddedSubmanifoldAt`, for every `r`) and countably
  `k`-rectifiable (`TauCeti.countablyRectifiable_of_forall_isEmbeddedSubmanifoldAt`).
-/

public section

open Filter Function MeasureTheory Measure Metric Set Topology
open scoped ContDiff ENNReal Manifold

namespace TauCeti

section Parametrization

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {r : ℕ∞ω} {S O : Set E} {ψ : F → E} {ρ : E → F}
  {T s : Set F}

/-- The area formula in a local parametrization. -/
theorem IsLocalParametrization.euclideanHausdorffMeasure_image [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]
    (h : IsLocalParametrization ℝ r ψ ρ T O S) (hr : r ≠ 0) (hs : MeasurableSet s) (hsT : s ⊆ T) :
    μHE[Module.finrank ℝ F] (ψ '' s) =
      ∫⁻ t in s, ENNReal.ofReal (fderiv ℝ ψ t).toLinearMap.normDet :=
  (lintegral_normDet_fderiv_eq_euclideanHausdorffMeasure_image hs
    (fun _ ht ↦ h.injective_fderiv hr (hsT ht)) (h.injOn.mono hsT)).symm

/-- The density `normDet (dψ)` of a local parametrization is positive. -/
theorem IsLocalParametrization.normDet_pos (h : IsLocalParametrization ℝ r ψ ρ T O S)
    (hr : r ≠ 0) {t : F} (ht : t ∈ T) : 0 < (fderiv ℝ ψ t).toLinearMap.normDet :=
  (LinearMap.normDet_nonneg _).lt_of_ne'
    (((fderiv ℝ ψ t).toLinearMap.normDet_ne_zero_tfae.out 1 5).2 (h.injective_fderiv hr ht))

/-- The density `normDet (dψ)` of a local parametrization is continuous. -/
theorem IsLocalParametrization.continuousOn_normDet (h : IsLocalParametrization ℝ r ψ ρ T O S)
    (hr : r ≠ 0) : ContinuousOn (fun t ↦ (fderiv ℝ ψ t).toLinearMap.normDet) T :=
  ContinuousLinearMap.continuous_normDet.comp_continuousOn
    (h.contDiffOn.continuousOn_fderiv_of_isOpen h.isOpen_source
      (ENat.one_le_iff_ne_zero_withTop.2 hr))

end Parametrization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {r : ℕ∞ω} {k : ℕ} {S N : Set E} {x : E}

/-- **The Hausdorff measure of a submanifold is finite near each of its points.** -/
theorem IsEmbeddedSubmanifoldAt.exists_mem_nhds_euclideanHausdorffMeasure_inter_lt_top
    (h : IsEmbeddedSubmanifoldAt 𝓘(ℝ, E) r k S x) (hr : r ≠ 0) :
    ∃ N ∈ 𝓝 x, μHE[k] (S ∩ N) < ⊤ := by
  by_cases hx : x ∈ S
  swap
  · obtain ⟨L, φ, -, hxφ, hφ, -, -⟩ := isEmbeddedSubmanifoldAt_iff.1 h
    obtain ⟨N, hN, hNS⟩ := hφ.exists_mem_nhds_disjoint L.isClosed_of_finiteDimensional hxφ hx
    exact ⟨N, hN, by simp [hNS.symm.inter_eq]⟩
  obtain ⟨ψ, ρ, O, ε, hxO, -, hψ⟩ := h.exists_isLocalParametrization hx univ_mem
  have hρx : ρ x ∈ ball (ρ x) ε := hψ.mapsTo_retraction hxO
  obtain ⟨K, hK, hxK, hKT⟩ := exists_compact_subset isOpen_ball hρx
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn ((hψ.continuousOn_normDet hr).mono hKT)
  refine ⟨O ∩ ρ ⁻¹' interior K, inter_mem (hψ.isOpen_target.mem_nhds hxO)
    ((hψ.contDiffAt_retraction hxO).continuousAt.preimage_mem_nhds
      (isOpen_interior.mem_nhds hxK)), ?_⟩
  refine (measure_mono (t := ψ '' K) fun y (hy : y ∈ S ∩ (O ∩ ρ ⁻¹' interior K)) ↦
    ⟨ρ y, interior_subset hy.2.2, hψ.apply_retraction ⟨hy.1, hy.2.1⟩⟩).trans_lt ?_
  have harea := hψ.euclideanHausdorffMeasure_image hr hK.measurableSet hKT
  rw [finrank_euclideanSpace_fin] at harea
  rw [harea]
  exact (setLIntegral_mono measurable_const fun t ht ↦ ENNReal.ofReal_le_ofReal
    ((le_abs_self _).trans (hC t ht))).trans_lt <| by
      rw [setLIntegral_const]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.measure_lt_top

/-- **The Hausdorff measure of a submanifold charges every neighbourhood of every point.** -/
theorem IsEmbeddedSubmanifoldAt.euclideanHausdorffMeasure_inter_pos
    (h : IsEmbeddedSubmanifoldAt 𝓘(ℝ, E) r k S x) (hr : r ≠ 0) (hx : x ∈ S) (hN : N ∈ 𝓝 x) :
    0 < μHE[k] (S ∩ N) := by
  obtain ⟨ψ, ρ, O, ε, hxO, hON, hψ⟩ := h.exists_isLocalParametrization hx hN
  have hT : volume (ball (ρ x) ε) ≠ 0 :=
    (isOpen_ball.measure_pos volume ⟨_, hψ.mapsTo_retraction hxO⟩).ne'
  refine lt_of_lt_of_le ?_ (measure_mono
    (hψ.image_eq.trans_subset (inter_subset_inter_right S hON)))
  have harea := hψ.euclideanHausdorffMeasure_image hr measurableSet_ball Subset.rfl
  rw [finrank_euclideanSpace_fin] at harea
  rw [harea, setLIntegral_pos_iff (measurable_normDet_fderiv ψ).ennreal_ofReal]
  refine (pos_iff_ne_zero.2 hT).trans_le (measure_mono fun t ht ↦ ⟨?_, ht⟩)
  simpa using hψ.normDet_pos hr ht

/-- A set that is an embedded submanifold near each of its points is a Borel set. -/
theorem measurableSet_of_forall_isEmbeddedSubmanifoldAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] {r : ℕ∞ω}
    {k : ℕ} {S : Set E} (h : ∀ x ∈ S, IsEmbeddedSubmanifoldAt 𝓘(ℝ, E) r k S x) :
    MeasurableSet S := by
  obtain ⟨I, ψ, ρ, O, ε, -, hI, hS, -, hψ⟩ := exists_countable_cover_isLocalParametrization h
  rw [← inter_eq_left.2 hS, inter_iUnion₂]
  refine .biUnion hI fun x hx ↦ ?_
  -- `S ∩ O x` is the zero set of `y ↦ y - ψ x (ρ x y)` in `O x`, so it is closed in `O x`.
  have hc : ContinuousOn (fun y ↦ y - ψ x (ρ x y)) (O x) := continuousOn_id.sub
    ((hψ x hx).contDiffOn.continuousOn.comp (hψ x hx).contDiffOn_retraction.continuousOn
      (hψ x hx).mapsTo_retraction)
  have hO := (hψ x hx).isOpen_target
  convert hO.measurableSet.diff
    (hc.isOpen_inter_preimage hO (isOpen_compl_singleton (x := 0))).measurableSet using 1
  ext y
  simp only [mem_inter_iff, Set.mem_sdiff, mem_preimage, mem_compl_iff, mem_singleton_iff, not_and,
    not_not, sub_eq_zero]
  exact ⟨fun hy ↦ ⟨hy.2, fun _ ↦ (((hψ x hx).mem_iff hy.2).1 hy.1).symm⟩,
    fun hy ↦ ⟨((hψ x hx).mem_iff hy.1).2 (hy.2 hy.1).symm, hy.1⟩⟩

/-- A set that is a `k`-dimensional embedded submanifold near each of its points is countably
`k`-rectifiable. -/
theorem countablyRectifiable_of_forall_isEmbeddedSubmanifoldAt (hr : r ≠ 0)
    (h : ∀ x ∈ S, IsEmbeddedSubmanifoldAt 𝓘(ℝ, E) r k S x) : CountablyRectifiable k S := by
  obtain ⟨I, ψ, ρ, O, ε, -, hI, hS, -, hψ⟩ := exists_countable_cover_isLocalParametrization h
  have := hI.to_subtype
  rw [← IsLocalParametrization.iUnion_image_eq (fun x : I ↦ hψ x x.property) (by simpa using hS)]
  exact .iUnion fun x ↦ .of_hasFDerivWithinAt fun t ht ↦
    (((hψ x x.property).contDiffAt ht).differentiableAt hr).hasFDerivAt.hasFDerivWithinAt

end TauCeti

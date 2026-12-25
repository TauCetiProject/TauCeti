/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.Laplacian.Energy
import TauCeti.Analysis.Complex.UpperHalfPlane.Measure
import TauCeti.Analysis.Complex.UpperHalfPlane.Topology
import TauCeti.Analysis.Sobolev.WeakDeriv.Connected
import TauCeti.Analysis.Sobolev.WeakDeriv.Limit
import TauCeti.Analysis.Sobolev.WeakDeriv.Local
import TauCeti.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Limits of functions on `ℍ` whose Dirichlet energy tends to zero

If `u i` are functions of class `C¹` on `ℍ` that converge to `v` in `L²` on every compact set, and
their Dirichlet energies `∫_K y² (|∂ₓ u i|² + |∂ᵧ u i|²) dμ` tend to zero on every compact set `K`,
then `v` is almost everywhere equal to a constant: its weak partial derivatives are limits of those
of the `u i`, hence vanish, and `ℍ` is connected.

## Main declarations

* `TauCeti.UpperHalfPlane.exists_ae_eq_const_of_tendsto_dirichletIntegrand`: such a limit is almost
  everywhere constant.
-/

public section

open Complex Filter MeasureTheory Set Topology
open UpperHalfPlane hiding I
open scoped ENNReal

namespace TauCeti.UpperHalfPlane

/-- The squared partial derivatives of `u` are at most `y⁻²` times its Dirichlet integrand. -/
private theorem enorm_fderiv_basisOneI_sq_le (u : ℍ → ℂ) {w : ℂ} (hw : 0 < w.im) (j : Fin 2) :
    ‖fderiv ℝ (u ∘ ofComplex) w (basisOneI j)‖ₑ ^ 2 ≤
      ENNReal.ofReal (w.im ^ 2)⁻¹ * ‖dirichletIntegrand u u (ofComplex w)‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_mul (by positivity), norm_dirichletIntegrand_self,
    ofComplex_apply_of_im_pos hw]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [UpperHalfPlane.mk_im, UpperHalfPlane.coe_mk, inv_mul_cancel_left₀ (by positivity)]
  fin_cases j <;> simp

/-- A limit, in `L²` on compact sets, of functions of class `C¹` on `ℍ` whose Dirichlet energies
tend to zero on compact sets has vanishing weak partial derivatives. -/
private theorem hasWeakLineDerivOn_zero_of_tendsto_dirichletIntegrand {ι : Type*}
    {l : Filter ι} [l.NeBot] {u : ι → ℍ → ℂ} {v : ℍ → ℂ} (hv : LocallyIntegrable v)
    (hu : ∀ i, ContDiffOn ℝ 1 (u i ∘ ofComplex) upperHalfPlaneSet)
    (hL2 : ∀ K : Set ℍ, IsCompact K →
      Tendsto (fun i ↦ ∫⁻ z in K, ‖u i z - v z‖ₑ ^ 2) l (𝓝 0))
    (hE : ∀ K : Set ℍ, IsCompact K →
      Tendsto (fun i ↦ ∫⁻ z in K, ‖dirichletIntegrand (u i) (u i) z‖ₑ) l (𝓝 0)) (j : Fin 2) :
    HasWeakLineDerivOn volume upperHalfPlaneOpens (v ∘ ofComplex) 0 (basisOneI j) := by
  refine hasWeakLineDerivOn_iff_forall_isCompact_closure.2 fun V hVc hVU ↦ ?_
  rw [coe_upperHalfPlaneOpens] at hVU
  have hVU' : (V : Set ℂ) ⊆ upperHalfPlaneSet := subset_closure.trans hVU
  have hVm : MeasurableSet (V : Set ℂ) := V.isOpen.measurableSet
  have hK : IsCompact (UpperHalfPlane.coe ⁻¹' closure (V : Set ℂ)) :=
    isOpenEmbedding_coe.isInducing.isCompact_preimage' hVc fun w hw ↦ ⟨⟨w, hVU hw⟩, rfl⟩
  have hVK : UpperHalfPlane.coe ⁻¹' (V : Set ℂ) ⊆ UpperHalfPlane.coe ⁻¹' closure (V : Set ℂ) :=
    preimage_mono subset_closure
  have hVfin : volume (V : Set ℂ) ≠ ⊤ :=
    ((measure_mono subset_closure).trans_lt hVc.measure_lt_top).ne
  -- On `V`, where `im` is bounded, invariant integrals control Lebesgue integrals.
  obtain ⟨M, hM⟩ := hVc.isBounded.exists_norm_le
  have hCle := setLIntegral_comp_ofComplex_le hVm hVU' fun w hw ↦
    (im_le_norm w).trans (hM w (subset_closure hw))
  -- `v` is integrable on `V`.
  have hvm : AEStronglyMeasurable (v ∘ ofComplex) (volume.restrict V) :=
    (aestronglyMeasurable_comp_ofComplex hv.aestronglyMeasurable).mono_measure
      (Measure.restrict_mono hVU' le_rfl)
  have hvi : IntegrableOn (v ∘ ofComplex) V := by
    refine ⟨hvm, (hCle fun z ↦ ‖v z‖ₑ).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)⟩
    exact (lintegral_mono_set hVK).trans_lt (hv.integrableOn_isCompact hK).2
  -- So the weak derivative of `v` on `V` is the limit in `L¹(V)` of those of the `u i`.
  refine hasWeakLineDerivOn_of_tendsto_lintegral_enorm_sub (l := l)
    (u := fun i ↦ u i ∘ ofComplex)
    (u' := fun i w ↦ fderiv ℝ (u i ∘ ofComplex) w (basisOneI j))
    hvi.locallyIntegrableOn locallyIntegrableOn_zero
    (fun i ↦ (((hu i).mono hVU').hasWeakFDerivOn_fderiv).hasWeakLineDerivOn _) ?_ ?_
  -- The `u i` converge to `v` in `L¹(V)`.
  · refine MeasureTheory.tendsto_setLIntegral_enorm_of_tendsto_setLIntegral_ofReal_norm_sq hVfin
      (.of_forall fun _ ↦ le_rfl) (.of_forall fun i ↦
        (((hu i).continuousOn.mono hVU').aestronglyMeasurable hVm).sub hvm) ?_
    simp only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    have h0 := ENNReal.Tendsto.const_mul (hL2 _ hK)
      (Or.inr (ENNReal.ofReal_ne_top (r := M ^ 2)))
    rw [mul_zero] at h0
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ ↦ zero_le)
      fun i ↦ (hCle fun z ↦ ‖u i z - v z‖ₑ ^ 2).trans
        (mul_le_mul_right (lintegral_mono_set hVK) _)
  -- The derivatives of the `u i` tend to `0` in `L¹(V)`, being bounded by the energies.
  · simp only [Pi.zero_apply, sub_zero]
    refine MeasureTheory.tendsto_setLIntegral_enorm_of_tendsto_setLIntegral_ofReal_norm_sq hVfin
      (.of_forall fun _ ↦ le_rfl) (.of_forall fun i ↦
        ((((hu i).continuousOn_fderiv_of_isOpen isOpen_upperHalfPlaneSet le_rfl).clm_apply
          continuousOn_const).mono hVU').aestronglyMeasurable hVm) ?_
    simp only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hE _ hK)
      (fun _ ↦ zero_le) fun i ↦ ?_
    refine (setLIntegral_mono' hVm fun w hw ↦
      enorm_fderiv_basisOneI_sq_le (u i) (hVU' hw) j).trans ?_
    rw [← setLIntegral_preimage_coe hVm hVU' fun z ↦ ‖dirichletIntegrand (u i) (u i) z‖ₑ]
    exact lintegral_mono_set hVK

/-- **A limit of functions whose Dirichlet energy tends to zero is constant.** Let `u i` be
functions of class `C¹` on `ℍ` that converge to a locally integrable function `v` in `L²` on every
compact set, and whose Dirichlet energies `∫_K y² (|∂ₓ u i|² + |∂ᵧ u i|²) dμ` tend to zero on every
compact set `K`. Then `v` is almost everywhere equal to a constant. -/
theorem exists_ae_eq_const_of_tendsto_dirichletIntegrand {ι : Type*} {l : Filter ι} [l.NeBot]
    {u : ι → ℍ → ℂ} {v : ℍ → ℂ} (hv : LocallyIntegrable v)
    (hu : ∀ i, ContDiffOn ℝ 1 (u i ∘ ofComplex) upperHalfPlaneSet)
    (hL2 : ∀ K : Set ℍ, IsCompact K →
      Tendsto (fun i ↦ ∫⁻ z in K, ‖u i z - v z‖ₑ ^ 2) l (𝓝 0))
    (hE : ∀ K : Set ℍ, IsCompact K →
      Tendsto (fun i ↦ ∫⁻ z in K, ‖dirichletIntegrand (u i) (u i) z‖ₑ) l (𝓝 0)) :
    ∃ c : ℂ, ∀ᵐ z : ℍ, v z = c := by
  obtain ⟨c, hc⟩ := basisOneI.exists_ae_eq_const_of_hasWeakLineDerivOn_zero
    (hasWeakLineDerivOn_zero_of_tendsto_dirichletIntegrand hv hu hL2 hE) (by
    rw [coe_upperHalfPlaneOpens]
    exact convex_halfSpace_im_gt 0 |>.isPreconnected)
  -- Transfer the equality from the Lebesgue measure to the invariant measure of `ℍ`.
  refine ⟨c, ?_⟩
  rw [coe_upperHalfPlaneOpens, ae_restrict_iff' isOpen_upperHalfPlaneSet.measurableSet] at hc
  have h : ∀ᵐ z : ℍ, (z : ℂ) ∈ upperHalfPlaneSet → (v ∘ ofComplex) z = c :=
    mem_ae_iff.2 (volume_preimage_coe_null (mem_ae_iff.1 hc))
  filter_upwards [h] with z hz
  simpa using hz z.im_pos

end TauCeti.UpperHalfPlane

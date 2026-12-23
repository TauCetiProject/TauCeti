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

/-- On a set of finite measure, convergence to zero in `L²` implies convergence to zero in `L¹`. -/
private theorem tendsto_setLIntegral_enorm_of_sq {ι : Type*} {l : Filter ι} {V : Set ℂ}
    (hV : volume V ≠ ⊤) {f : ι → ℂ → ℂ}
    (hf : ∀ i, AEStronglyMeasurable (f i) (volume.restrict V))
    (h : Tendsto (fun i ↦ ∫⁻ x in V, ‖f i x‖ₑ ^ 2) l (𝓝 0)) :
    Tendsto (fun i ↦ ∫⁻ x in V, ‖f i x‖ₑ) l (𝓝 0) := by
  refine MeasureTheory.tendsto_setLIntegral_enorm_of_tendsto_setLIntegral_ofReal_norm_sq
    (A := fun _ ↦ V) hV (.of_forall fun _ ↦ le_rfl) (.of_forall hf) ?_
  simpa only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] using h

/-- On a bounded part `V` of the upper half-plane the Lebesgue integral is at most a constant times
the invariant one. -/
private theorem exists_setLIntegral_comp_ofComplex_le {V : Set ℂ} (hVm : MeasurableSet V)
    (hV : V ⊆ upperHalfPlaneSet) (hVb : Bornology.IsBounded V) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ F : ℍ → ℝ≥0∞,
      ∫⁻ w in V, F (ofComplex w) ≤ C * ∫⁻ z in UpperHalfPlane.coe ⁻¹' V, F z := by
  obtain ⟨M, hM⟩ := hVb.exists_norm_le
  refine ⟨ENNReal.ofReal (M ^ 2), ENNReal.ofReal_ne_top, fun F ↦ ?_⟩
  rw [setLIntegral_preimage_coe hVm hV, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' hVm fun w hw ↦ ?_
  have him : 0 < w.im := hV hw
  rw [← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg M)]
  refine le_mul_of_one_le_left' (ENNReal.one_le_ofReal.2 ?_)
  rw [← div_eq_mul_inv, one_le_div (by positivity)]
  exact pow_le_pow_left₀ him.le (((le_abs_self _).trans (abs_im_le_norm w)).trans (hM w hw)) 2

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
  obtain ⟨C, hC, hCle⟩ := exists_setLIntegral_comp_ofComplex_le hVm hVU'
    (hVc.isBounded.subset subset_closure)
  -- `v` is integrable on `V`.
  have hvm : AEStronglyMeasurable (v ∘ ofComplex) (volume.restrict V) :=
    (aestronglyMeasurable_comp_ofComplex hv.aestronglyMeasurable).mono_measure
      (Measure.restrict_mono hVU' le_rfl)
  have hvi : IntegrableOn (v ∘ ofComplex) V := by
    refine ⟨hvm, (hCle fun z ↦ ‖v z‖ₑ).trans_lt (ENNReal.mul_lt_top hC.lt_top ?_)⟩
    exact (lintegral_mono_set hVK).trans_lt (hv.integrableOn_isCompact hK).2
  -- So the weak derivative of `v` on `V` is the limit in `L¹(V)` of those of the `u i`.
  refine hasWeakLineDerivOn_of_tendsto_lintegral_enorm_sub (l := l)
    (u := fun i ↦ u i ∘ ofComplex)
    (u' := fun i w ↦ fderiv ℝ (u i ∘ ofComplex) w (basisOneI j))
    hvi.locallyIntegrableOn locallyIntegrableOn_zero
    (fun i ↦ (((hu i).mono hVU').hasWeakFDerivOn_fderiv).hasWeakLineDerivOn _) ?_ ?_
  -- The `u i` converge to `v` in `L¹(V)`.
  · refine tendsto_setLIntegral_enorm_of_sq hVfin
      (fun i ↦ (((hu i).continuousOn.mono hVU').aestronglyMeasurable hVm).sub hvm) ?_
    have h0 := ENNReal.Tendsto.const_mul (hL2 _ hK) (Or.inr hC)
    rw [mul_zero] at h0
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ ↦ zero_le)
      fun i ↦ (hCle fun z ↦ ‖u i z - v z‖ₑ ^ 2).trans
        (mul_le_mul_right (lintegral_mono_set hVK) C)
  -- The derivatives of the `u i` tend to `0` in `L¹(V)`, being bounded by the energies.
  · simp only [Pi.zero_apply, sub_zero]
    refine tendsto_setLIntegral_enorm_of_sq hVfin (fun i ↦ ((((hu i).continuousOn_fderiv_of_isOpen
      isOpen_upperHalfPlaneSet le_rfl).clm_apply continuousOn_const).mono
        hVU').aestronglyMeasurable hVm) ?_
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
  rw [coe_upperHalfPlaneOpens, ← range_coe, ← measurableEmbedding_coe.map_comap,
    measurableEmbedding_coe.ae_map_iff, comap_coe_volume_eq_withDensity,
    ae_withDensity_iff (by fun_prop)] at hc
  filter_upwards [hc] with z hz
  simpa using hz (by simp [z.im_ne_zero])

end TauCeti.UpperHalfPlane

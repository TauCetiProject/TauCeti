/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Interpolation.Lorentz

/-!
# The normed weak Lebesgue space

For `1 < p < ∞`, the real interpolation space `(L¹, L^∞)_{1 - 1/p, ∞}` realizes weak `Lᵖ`.
Its elements are represented by a.e. equivalence classes of functions. Its norm dominates the
weak Lorentz gauge and is bounded above by `p/(p - 1)` times that gauge.

## Main declarations

* `TauCeti.WeakLp`: weak Lebesgue space as the real interpolation space of `L¹` and `L^∞`.
* `TauCeti.WeakLp.exists_ae_eq_iff_memLorentz`: identification with the weak Lorentz class.
* `TauCeti.WeakLp.eNorm_eq_iSup_lintegral`: the norm as a supremum of weighted integrals
  of the decreasing rearrangement.

## References

* P. van den Bosch, *The Grothendieck property of Weak Lp spaces and Marcinkiewicz spaces*,
  TU Delft master's thesis, 2019, Definitions 3.6 and 3.28 and Lemma 3.31.
  <https://resolver.tudelft.nl/uuid:fbb37593-56dd-46ce-af07-92689af74d77>
-/

public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

open CompatibleCouple

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : ℝ}

/-- Weak `Lᵖ` for `1 < p`, with the norm from real interpolation of `(L¹, L^∞)`.
The interpolation parameter is `1 - p⁻¹`. -/
abbrev WeakLp (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (p : ℝ)
    (μ : Measure α) := (lebesgue ℝ E μ 1 ∞).KMethodSpace (1 - p⁻¹) ∞

namespace WeakLp

/-- Coerce to the a.e. equivalence class of a representative. -/
def toAEEqFun : WeakLp E p μ →ₗ[ℝ] α →ₘ[μ] E :=
  (L1AddLinfty.toAEEqFun ℝ).comp
    ((lebesgue ℝ E μ 1 ∞).sumSpaceEmbed.toLinearMap.comp KMethodSpace.toSumₗ)

theorem toAEEqFun_injective : Function.Injective (toAEEqFun : WeakLp E p μ → α →ₘ[μ] E) :=
  L1AddLinfty.toAEEqFun_injective.comp
    ((lebesgue ℝ E μ 1 ∞).sumSpaceEmbed_injective.comp KMethodSpace.toSumₗ_injective)

private theorem interpolationParameter_mem_Ioo (hp : 1 < p) : 1 - p⁻¹ ∈ Ioo (0 : ℝ) 1 :=
  ⟨sub_pos.2 (inv_lt_one_of_one_lt₀ hp), sub_lt_self _ (inv_pos.2 (zero_lt_one.trans hp))⟩

private theorem inverse_exponent_eq (hp : 0 < p) :
    (ENNReal.ofReal p)⁻¹ = ENNReal.ofReal (1 - (1 - p⁻¹)) := by
  rw [sub_sub_cancel, ENNReal.ofReal_inv_of_pos hp]

/-- A function belongs to weak `Lᵖ` exactly when it is a representative of an element of
`WeakLp`. This identifies the bundled normed space with the weak Lorentz class. -/
theorem exists_ae_eq_iff_memLorentz (hp : 1 < p) {f : α → E} :
    (∃ u : WeakLp E p μ, ⇑(toAEEqFun u) =ᵐ[μ] f) ↔ MemLorentz f (ENNReal.ofReal p) ∞ μ := by
  rw [← exists_mem_kMethod_lebesgue_one_top_iff_memLorentz (𝕜 := ℝ)
    (interpolationParameter_mem_Ioo hp) (inverse_exponent_eq (zero_lt_one.trans hp)) le_top]
  exact ⟨fun ⟨u, hu⟩ ↦ ⟨KMethodSpace.toSumₗ u, KMethodSpace.toSumₗ_mem u, hu⟩,
    fun ⟨v, hv, hf⟩ ↦ ⟨KMethodSpace.mk v hv, by
      simpa only [toAEEqFun, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
        KMethodSpace.toSumₗ_mk] using hf⟩⟩

/-- The interpolation norm is the Marcinkiewicz norm for the power gauge `t ^ (1 - 1/p)`. -/
theorem eNorm_eq_iSup_lintegral (u : WeakLp E p μ) :
    ‖u‖ₑ = ⨆ t > 0, ENNReal.ofReal (t ^ (p⁻¹ - 1)) *
      ∫⁻ s in Ioc 0 t, μ.decreasingRearrangement (‖(toAEEqFun u) ·‖ₑ) s := by
  rw [← ofReal_norm, KMethodSpace.norm_def,
    ENNReal.ofReal_toReal (mem_kMethod_iff.1 (KMethodSpace.toSumₗ_mem u)).ne, kMethodENorm_def,
    eLpNorm_exponent_top (aestronglyMeasurable_rpow_neg_mul_kFunctional _ _),
    eLpNormEssSup_eq_essSup_eNorm]
  have hcont : ContinuousOn (fun t : ℝ ↦
      t ^ (-(1 - p⁻¹)) * (lebesgue ℝ E μ 1 ∞).kFunctional t (KMethodSpace.toSumₗ u)) (Ioi 0) :=
    (continuousOn_id.rpow_const fun _ ht ↦ Or.inl (ne_of_gt ht)).mul
      (continuousOn_kFunctional _)
  rw [essSup_multHaar_eq_iSup_Ioi fun t ht ↦
    (hcont.eNorm t ht).mono (Ici_subset_Ioi.2 ht)]
  refine iSup_congr fun t ↦ iSup_congr fun ht ↦ ?_
  rw [Real.eNorm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht.le _) (kFunctional_nonneg ht.le)),
    ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _), neg_sub,
    ← kFunctional_l1Linfty_sumSpaceEmbed ht.le]
  change _ * ENNReal.ofReal ((l1Linfty ℝ E μ).kFunctional t
    ((lebesgue ℝ E μ 1 ∞).sumSpaceEmbed (KMethodSpace.toSumₗ u))) = _
  congr 1
  exact
    ofReal_kFunctional_l1Linfty (f := toAEEqFun u) Filter.EventuallyEq.rfl ht.le

/-- The weak Lorentz gauge is bounded above by the bundled norm. -/
theorem eLorentzNorm_le_eNorm (hp : 1 < p) (u : WeakLp E p μ) :
    eLorentzNorm (toAEEqFun u) (ENNReal.ofReal p) ∞ μ ≤ ‖u‖ₑ := by
  rw [← ofReal_norm, KMethodSpace.norm_def,
    ENNReal.ofReal_toReal (mem_kMethod_iff.1 (KMethodSpace.toSumₗ_mem u)).ne]
  exact eLorentzNorm_le_kMethodENorm_lebesgue_one_top (interpolationParameter_mem_Ioo hp)
    (inverse_exponent_eq (zero_lt_one.trans hp)) Filter.EventuallyEq.rfl

/-- The bundled norm is bounded by `p / (p - 1)` times the weak Lorentz gauge. -/
theorem eNorm_le_mul_eLorentzNorm (hp : 1 < p) (u : WeakLp E p μ) :
    ‖u‖ₑ ≤ ENNReal.ofReal (p / (p - 1)) * eLorentzNorm (toAEEqFun u) (ENNReal.ofReal p) ∞ μ := by
  rw [← ofReal_norm, KMethodSpace.norm_def,
    ENNReal.ofReal_toReal (mem_kMethod_iff.1 (KMethodSpace.toSumₗ_mem u)).ne]
  have heq : (1 - p⁻¹)⁻¹ = p / (p - 1) := by
    field_simp [show p ≠ 0 from (zero_lt_one.trans hp).ne', (sub_pos.2 hp).ne']
  rw [← heq]
  exact kMethodENorm_lebesgue_one_top_le_eLorentzNorm (interpolationParameter_mem_Ioo hp)
    (inverse_exponent_eq (zero_lt_one.trans hp)) le_top Filter.EventuallyEq.rfl

end WeakLp

end TauCeti

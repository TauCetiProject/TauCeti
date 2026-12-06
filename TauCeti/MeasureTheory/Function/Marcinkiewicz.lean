/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.FunctionNorm
public import TauCeti.MeasureTheory.Function.DecreasingRearrangement

/-!
# The Marcinkiewicz function norm

The Marcinkiewicz norm takes the supremum of the weighted integrals of the decreasing
rearrangement over intervals `(0,t]`. The usual gauge `ψ` gives the weight `1 / ψ(t)`.
The function-norm axioms and the Fatou property only require the weight to be positive.
Therefore `FunctionNorm.completeSpace_space` gives the corresponding real Banach lattice.

## Main declarations

* `TauCeti.FunctionNorm.marcinkiewicz`: the weighted integrated rearrangement as a function norm.
* `TauCeti.FunctionNorm.hasFatouProperty_marcinkiewicz`: its Fatou property.

## References

* P. van den Bosch, *The Grothendieck property of Weak Lp spaces and Marcinkiewicz spaces*,
  TU Delft master's thesis, 2019, Definition 3.28.
* P. van den Bosch, *GrothendieckMarcinkiewicz*, `GM.marcNorm` (Apache-2.0).
  <https://github.com/pascalvdbosch/GrothendieckMarcinkiewicz/tree/d21e468561467f1c8944006c718fea52ce016e4b>
-/

public noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace TauCeti.FunctionNorm

variable {α : Type*} [MeasurableSpace α] (μ : Measure α) (w : ℝ → ℝ≥0∞)

private def rearrangementIntegral (f : α →ₘ[μ] ℝ≥0∞) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ s in Ioc 0 t, μ.decreasingRearrangement f s

private theorem rearrangementIntegral_mono {f g : α →ₘ[μ] ℝ≥0∞} (h : f ≤ g) (t : ℝ) :
    rearrangementIntegral μ f t ≤ rearrangementIntegral μ g t :=
  lintegral_mono fun s ↦ μ.decreasingRearrangement_mono_ae (AEEqFun.coeFn_le.2 h) s

private theorem rearrangementIntegral_add_le (f g : α →ₘ[μ] ℝ≥0∞) (t : ℝ) :
    rearrangementIntegral μ (f + g) t ≤
      rearrangementIntegral μ f t + rearrangementIntegral μ g t := by
  unfold rearrangementIntegral
  rw [μ.decreasingRearrangement_congr_ae (AEEqFun.coeFn_add f g)]
  exact μ.lintegral_decreasingRearrangement_add_le f.aemeasurable g.aemeasurable t

private theorem rearrangementIntegral_smul (c : ℝ≥0) (f : α →ₘ[μ] ℝ≥0∞) (t : ℝ) :
    rearrangementIntegral μ (c • f) t = c * rearrangementIntegral μ f t := by
  unfold rearrangementIntegral
  rw [μ.decreasingRearrangement_congr_ae (AEEqFun.coeFn_smul c f)]
  change (∫⁻ s in Ioc 0 t, μ.decreasingRearrangement (fun x ↦ (c : ℝ≥0∞) * f x) s) = _
  simp_rw [μ.decreasingRearrangement_const_mul]
  exact lintegral_const_mul _ (μ.measurable_decreasingRearrangement f)

private theorem eq_zero_of_rearrangementIntegral_eq_zero {f : α →ₘ[μ] ℝ≥0∞}
    (h : ∀ t > 0, rearrangementIntegral μ f t = 0) : f = 0 := by
  have hzero (t : ℝ) (ht : 0 < t) : μ.decreasingRearrangement f t = 0 := by
    have hbound := μ.mul_decreasingRearrangement_le_setLIntegral_Ioc f t
    have he : ENNReal.ofReal t * μ.decreasingRearrangement f t = 0 :=
      nonpos_iff_eq_zero.1 (hbound.trans_eq (h t ht))
    exact (mul_eq_zero.1 he).resolve_left (ENNReal.ofReal_pos.2 ht).ne'
  have he : μ.decreasingRearrangement f =ᶠ[𝓝[>] (0 : ℝ)] fun _ ↦ 0 := by
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with t ht
    exact hzero t ht
  have hs : essSup (⇑f) μ = 0 :=
    tendsto_nhds_unique (μ.tendsto_decreasingRearrangement_nhdsGT_zero f)
      (tendsto_const_nhds.congr' he.symm)
  apply AEEqFun.ext
  filter_upwards [ENNReal.ae_le_essSup (f := ⇑f), AEEqFun.coeFn_zero (μ := μ) (β := ℝ≥0∞)]
    with x hx h0
  rw [h0]
  exact nonpos_iff_eq_zero.1 (hs ▸ hx)

private def rearrangementGauge (f : α →ₘ[μ] ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ t > 0, w t * rearrangementIntegral μ f t

/-- The weighted integrated decreasing rearrangement defines a function norm for any weight
that is positive on the positive half-line. Adapted from `GM.marcNorm` in
P. van den Bosch’s formalization. -/
def marcinkiewicz (hw : ∀ t > 0, w t ≠ 0) : FunctionNorm μ where
  toFun := rearrangementGauge μ w
  eq_zero_iff' f := by
    constructor
    · intro hf
      apply eq_zero_of_rearrangementIntegral_eq_zero μ
      intro t ht
      have h := le_iSup₂ (f := fun t (_ : t > 0) ↦ w t * rearrangementIntegral μ f t) t ht
      exact (mul_eq_zero.1 (nonpos_iff_eq_zero.1 (h.trans_eq hf))).resolve_left (hw t ht)
    · rintro rfl
      have hzero : (⇑(0 : α →ₘ[μ] ℝ≥0∞)) =ᵐ[μ] 0 := AEEqFun.coeFn_zero
      simp only [rearrangementGauge, rearrangementIntegral,
        μ.decreasingRearrangement_congr_ae hzero, Measure.decreasingRearrangement_zero_left,
        lintegral_zero, mul_zero]
      exact iSup₂_eq_bot.2 fun _ _ ↦ rfl
  add_le' f g := by
    refine iSup₂_le fun t ht ↦ ?_
    calc
      _ ≤ w t * rearrangementIntegral μ f t + w t * rearrangementIntegral μ g t := by
        rw [← mul_add]
        exact mul_le_mul_right (rearrangementIntegral_add_le μ f g t) _
      _ ≤ _ := add_le_add
        (le_iSup₂ (f := fun t (_ : t > 0) ↦ w t * rearrangementIntegral μ f t) t ht)
        (le_iSup₂ (f := fun t (_ : t > 0) ↦ w t * rearrangementIntegral μ g t) t ht)
  smul' c f := by
    simp only [rearrangementGauge, rearrangementIntegral_smul, ENNReal.mul_iSup]
    simp only [mul_left_comm]
  mono' _ _ h := iSup₂_mono fun t _ ↦ mul_le_mul_right (rearrangementIntegral_mono μ h t) _

/-- The value of the Marcinkiewicz function norm on a nonnegative function class. -/
theorem marcinkiewicz_apply (hw : ∀ t > 0, w t ≠ 0) (f : α →ₘ[μ] ℝ≥0∞) :
    marcinkiewicz μ w hw f = ⨆ t > 0, w t * ∫⁻ s in Ioc 0 t, μ.decreasingRearrangement f s := by
  simp only [← toFun_eq_coe, marcinkiewicz, rearrangementGauge, rearrangementIntegral]

/-- Increasing a.e. limits commute with the Marcinkiewicz function norm. -/
theorem hasFatouProperty_marcinkiewicz (hw : ∀ t > 0, w t ≠ 0) :
    (marcinkiewicz μ w hw).HasFatouProperty := by
  rw [hasFatouProperty_iff]
  intro f g hmono hg
  have hmono' : ∀ᵐ x ∂μ, Monotone fun n ↦ f n x := by
    simp only [Monotone, ae_all_iff]
    exact fun i j h ↦ AEEqFun.coeFn_le.2 (hmono h)
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x)) := by
    filter_upwards [hmono', hg] with x hx hx'
    rw [hx']
    exact tendsto_atTop_iSup hx
  have he (t : ℝ) : rearrangementIntegral μ g t = ⨆ n, rearrangementIntegral μ (f n) t :=
    tendsto_nhds_unique
      (μ.tendsto_lintegral_decreasingRearrangement_of_monotone hmono' hlim
        (volume.restrict (Ioc 0 t)))
      (tendsto_atTop_iSup fun _ _ hmn ↦ rearrangementIntegral_mono μ (hmono hmn) t)
  simp only [marcinkiewicz_apply]
  change rearrangementGauge μ w g = ⨆ n, rearrangementGauge μ w (f n)
  simp_rw [rearrangementGauge, he, ENNReal.mul_iSup]
  exact le_antisymm (iSup₂_le fun t ht ↦ iSup_le fun n ↦
    le_iSup_of_le n
      (le_iSup₂ (f := fun t (_ : t > 0) ↦ w t * rearrangementIntegral μ (f n) t) t ht))
    (iSup_le fun n ↦ iSup₂_le fun t ht ↦
      le_iSup₂_of_le t ht (le_iSup (fun i ↦ w t * rearrangementIntegral μ (f i) t) n))

end TauCeti.FunctionNorm

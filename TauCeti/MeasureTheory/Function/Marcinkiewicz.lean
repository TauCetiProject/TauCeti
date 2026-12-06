/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.FunctionNorm
public import TauCeti.MeasureTheory.Function.DecreasingRearrangement
import TauCeti.MeasureTheory.Function.AEEqFun

/-!
# The Marcinkiewicz function norm

The Marcinkiewicz norm takes the supremum of the weighted integrals of the decreasing
rearrangement over intervals `(0,t]`. The usual gauge `ψ` gives the weight `1 / ψ(t)`.
The weight must be nonzero at some positive cutoff. The Fatou property gives a complete
norm on the corresponding real Banach lattice.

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

private def rearrangementGauge (f : α →ₘ[μ] ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ t > 0, w t * μ.integratedDecreasingRearrangement f t

private theorem le_rearrangementGauge (f : α →ₘ[μ] ℝ≥0∞) {t : ℝ} (ht : 0 < t) :
    w t * μ.integratedDecreasingRearrangement f t ≤ rearrangementGauge μ w f :=
  le_iSup_of_le t (le_iSup (fun _ : 0 < t ↦ w t * μ.integratedDecreasingRearrangement f t) ht)

/-- The weighted integrated decreasing rearrangement defines a function norm when the
weight is nonzero at some positive cutoff. Adapted from `GM.marcNorm` in
P. van den Bosch’s formalization. -/
def marcinkiewicz (hw : ∃ t > 0, w t ≠ 0) : FunctionNorm μ where
  toFun := rearrangementGauge μ w
  eq_zero_iff' f := by
    constructor
    · intro hf
      obtain ⟨t, ht, hwt⟩ := hw
      have h := le_rearrangementGauge μ w f ht
      have hz := (mul_eq_zero.1 (nonpos_iff_eq_zero.1 (h.trans_eq hf))).resolve_left hwt
      exact AEEqFun.ext (((μ.integratedDecreasingRearrangement_eq_zero_iff ht).1 hz).trans
        AEEqFun.coeFn_zero.symm)
    · rintro rfl
      simp only [rearrangementGauge,
        μ.integratedDecreasingRearrangement_congr_ae AEEqFun.coeFn_zero,
        Measure.integratedDecreasingRearrangement_apply, Measure.decreasingRearrangement_zero_left,
        lintegral_zero, mul_zero]
      exact iSup₂_eq_bot.2 fun _ _ ↦ rfl
  add_le' f g := by
    refine iSup₂_le fun t ht ↦ ?_
    have h : μ.integratedDecreasingRearrangement (f + g : α →ₘ[μ] ℝ≥0∞) t ≤
        μ.integratedDecreasingRearrangement f t + μ.integratedDecreasingRearrangement g t := by
      rw [μ.integratedDecreasingRearrangement_congr_ae (AEEqFun.coeFn_add f g)]
      simpa only [Measure.integratedDecreasingRearrangement_apply] using
        μ.lintegral_decreasingRearrangement_add_le f.aemeasurable g.aemeasurable t
    exact (mul_le_mul_right h _).trans <| by
      rw [mul_add]
      exact add_le_add (le_rearrangementGauge μ w f ht) (le_rearrangementGauge μ w g ht)
  smul' c f := by
    have h (t : ℝ) : μ.integratedDecreasingRearrangement (c • f : α →ₘ[μ] ℝ≥0∞) t =
        c * μ.integratedDecreasingRearrangement f t := by
      rw [μ.integratedDecreasingRearrangement_congr_ae (AEEqFun.coeFn_smul c f)]
      have hsmul : (c • ⇑f : α → ℝ≥0∞) = fun x ↦ (c : ℝ≥0∞) * f x := by
        funext x
        simp only [Pi.smul_apply, ENNReal.smul_def, smul_eq_mul]
      rw [hsmul, μ.integratedDecreasingRearrangement_const_mul]
    simp only [rearrangementGauge, h, ENNReal.mul_iSup, mul_left_comm]
  mono' _ _ h := iSup₂_mono fun t _ ↦
    mul_le_mul_right (μ.integratedDecreasingRearrangement_mono_ae (AEEqFun.coeFn_le.2 h) t) _

private theorem marcinkiewicz_eq_rearrangementGauge (hw : ∃ t > 0, w t ≠ 0)
    (f : α →ₘ[μ] ℝ≥0∞) : marcinkiewicz μ w hw f = rearrangementGauge μ w f := by
  simp only [← toFun_eq_coe, marcinkiewicz]

/-- The value of the Marcinkiewicz function norm on a nonnegative function class. -/
@[simp]
theorem marcinkiewicz_apply (hw : ∃ t > 0, w t ≠ 0) (f : α →ₘ[μ] ℝ≥0∞) :
    marcinkiewicz μ w hw f = ⨆ t > 0, w t * ∫⁻ s in Ioc 0 t, μ.decreasingRearrangement f s := by
  simp only [marcinkiewicz_eq_rearrangementGauge, rearrangementGauge,
    Measure.integratedDecreasingRearrangement_apply]

theorem le_marcinkiewicz (hw : ∃ t > 0, w t ≠ 0) (f : α →ₘ[μ] ℝ≥0∞) {t : ℝ} (ht : 0 < t) :
    w t * μ.integratedDecreasingRearrangement f t ≤ marcinkiewicz μ w hw f :=
  (marcinkiewicz_eq_rearrangementGauge μ w hw f).symm ▸ le_rearrangementGauge μ w f ht

theorem marcinkiewicz_le_iff (hw : ∃ t > 0, w t ≠ 0) (f : α →ₘ[μ] ℝ≥0∞) {C : ℝ≥0∞} :
    marcinkiewicz μ w hw f ≤ C ↔ ∀ t > 0, w t * μ.integratedDecreasingRearrangement f t ≤ C := by
  rw [marcinkiewicz_eq_rearrangementGauge, rearrangementGauge, iSup₂_le_iff]

/-- The norm is monotone under domination of the integrated rearrangements. -/
theorem marcinkiewicz_le_of_integratedDecreasingRearrangement_le (hw : ∃ t > 0, w t ≠ 0)
    {f g : α →ₘ[μ] ℝ≥0∞} (h : ∀ t > 0,
      μ.integratedDecreasingRearrangement f t ≤ μ.integratedDecreasingRearrangement g t) :
    marcinkiewicz μ w hw f ≤ marcinkiewicz μ w hw g :=
  (marcinkiewicz_le_iff μ w hw f).2 fun t ht ↦
    (mul_le_mul_right (h t ht) _).trans (le_marcinkiewicz μ w hw g ht)

/-- Increasing a.e. limits commute with the Marcinkiewicz function norm. -/
theorem hasFatouProperty_marcinkiewicz (hw : ∃ t > 0, w t ≠ 0) :
    (marcinkiewicz μ w hw).HasFatouProperty := by
  rw [hasFatouProperty_iff]
  intro f g hmono hg
  have hmono' := AEEqFun.ae_monotone_coeFn hmono
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x)) := by
    filter_upwards [hmono', hg] with x hx hx'
    rw [hx']
    exact tendsto_atTop_iSup hx
  have he (t : ℝ) : μ.integratedDecreasingRearrangement g t =
      ⨆ n, μ.integratedDecreasingRearrangement (f n) t := by
    have hconv : Tendsto (fun n ↦ μ.integratedDecreasingRearrangement (f n) t) atTop
        (𝓝 (μ.integratedDecreasingRearrangement g t)) := by
      simpa only [Measure.integratedDecreasingRearrangement_apply] using
        μ.tendsto_lintegral_decreasingRearrangement_of_monotone hmono' hlim
          (volume.restrict (Ioc 0 t))
    exact tendsto_nhds_unique hconv
      (tendsto_atTop_iSup fun _ _ hmn ↦
        μ.integratedDecreasingRearrangement_mono_ae (AEEqFun.coeFn_le.2 (hmono hmn)) t)
  simp_rw [marcinkiewicz_eq_rearrangementGauge, rearrangementGauge, he, ENNReal.mul_iSup]
  exact (iSup_congr fun _ ↦ iSup_comm).trans iSup_comm

instance completeSpace_marcinkiewicz (hw : ∃ t > 0, w t ≠ 0) :
    CompleteSpace (marcinkiewicz μ w hw).space :=
  completeSpace_space (hasFatouProperty_marcinkiewicz μ w hw)

end TauCeti.FunctionNorm

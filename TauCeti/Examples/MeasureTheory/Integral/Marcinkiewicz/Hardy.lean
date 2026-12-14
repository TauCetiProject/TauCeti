/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.Marcinkiewicz.Quantitative
import TauCeti.Analysis.SpecialFunctions.Pow.Integral

/-!
# The Hardy averaging operator: the weak Marcinkiewicz constant `p'` is attained

Marcinkiewicz interpolation between weak type `(1, 1)` with constant `A` and `L^∞` with constant
`B` gives, for `1 < p < ∞`, the weak-type bound
`‖T f‖_{p, ∞} ≤ p' A ^ (1 / p) B ^ (1 / p') ‖f‖_{p, ∞}` with `p' = p / (p - 1)`
(`TauCeti.eLorentzNorm_top_le_of_mul_meas_lt_le_of_le_eLpNormEssSup_of_memLorentz`). This file
tests it on the Hardy averaging operator on `(0, ∞)`,

`hardyAverage g x = x⁻¹ ∫⁻_{(0, x]} ‖g‖ₑ`,

and on the power `t ↦ t ^ (-1 / p)`, which lies in weak `Lᵖ` but not in `Lᵖ`. The integral is the
lower Lebesgue integral in `ℝ≥0∞`, so `hardyAverage g` is defined for every `g` and vanishes for
`x ≤ 0`.

* `hardyAverage` is subadditive when the first summand is a.e. measurable on `(0, ∞)`
  (`hardyAverage_add_le`), of weak type `(1, 1)` with constant `1`
  (`mul_meas_lt_hardyAverage_le_lintegral`), since `hardyAverage g x ≤ x⁻¹ ‖g‖₁`, and bounded on
  `L^∞` with constant `1` (`hardyAverage_ae_le_eLpNormEssSup`). So `A = B = 1`, and the weak bound
  reads `‖hardyAverage f‖_{p, ∞} ≤ p' ‖f‖_{p, ∞}` (`eLorentzNorm_hardyAverage_le`).
* The power `t ↦ t ^ (-1 / p)` has weak `Lᵖ` gauge `1` (`TauCeti.eLorentzNorm_rpow_neg_inv_Ioi`)
  and infinite `Lᵖ` norm (`TauCeti.eLpNorm_rpow_neg_inv_smul_Ioi`), so the strong form does not
  apply to it (`TauCeti.not_memLp_rpow_neg_inv_smul_Ioi`), while the weak form does
  (`TauCeti.memLorentz_rpow_neg_inv_smul_Ioi`).
* `hardyAverage` maps it to `p'` times itself (`hardyAverage_rpow_neg_inv`), so its image has weak
  gauge exactly `p'` (`eLorentzNorm_hardyAverage_rpow_neg_inv`), and `p'` is the least constant
  in the weak bound for `hardyAverage` (`isLeast_eLorentzNorm_hardyAverage_le`).

Hence the factor `p'` in the weak Marcinkiewicz bound cannot be lowered at `A = B = 1`, for any
`1 < p < ∞`. On `Lᵖ` the strong form gives `‖hardyAverage f‖_p ≤ p' ‖f‖_p`, which is Hardy's
inequality (`TauCeti.hardy_le`), with optimality proved in `TauCeti.hardy_sharp`.

## References

* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Graduate Texts in Mathematics 249, Springer,
  2014, Theorem 1.3.2 (the Marcinkiewicz interpolation theorem).
* G. H. Hardy, J. E. Littlewood, and G. Pólya, *Inequalities*, 2nd ed., Cambridge University
  Press, 1952, Chapter IX (Hardy's inequality).
-/

open MeasureTheory Set
open scoped ENNReal

public noncomputable section

namespace TauCeti.Examples.MarcinkiewiczHardy

/-- The **Hardy averaging operator** `g ↦ (x ↦ x⁻¹ ∫⁻_{(0, x]} ‖g‖ₑ)`, with values in `ℝ≥0∞`.
The integral is the lower Lebesgue integral of `‖g‖ₑ` over `(0, x]`, so it is defined for every
`g : ℝ → ℝ`, measurable or not. For `x ≤ 0` the factor `ENNReal.ofReal x⁻¹` vanishes, and so does
`hardyAverage g x`. -/
def hardyAverage (g : ℝ → ℝ) (x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal x⁻¹ * ∫⁻ t in Ioc 0 x, ‖g t‖ₑ

theorem hardyAverage_def (g : ℝ → ℝ) (x : ℝ) :
    hardyAverage g x = ENNReal.ofReal x⁻¹ * ∫⁻ t in Ioc 0 x, ‖g t‖ₑ :=
  (rfl)

/-- The Hardy average of any function is measurable: its integral factor is monotone. -/
theorem measurable_hardyAverage (g : ℝ → ℝ) : Measurable (hardyAverage g) := by
  have hmono : Monotone fun x : ℝ => ∫⁻ t in Ioc 0 x, ‖g t‖ₑ := fun x y hxy =>
    lintegral_mono_set (Ioc_subset_Ioc_right hxy)
  exact measurable_inv.ennreal_ofReal.mul hmono.measurable

variable {g h : ℝ → ℝ} {p : ℝ}

/-- An a.e. measurable function on `(0, ∞)` is a.e. measurable on each `(0, x]`. -/
private theorem aemeasurable_restrict_Ioc (hg : AEMeasurable g (volume.restrict (Ioi 0)))
    (x : ℝ) : AEMeasurable g (volume.restrict (Ioc 0 x)) :=
  hg.mono_measure (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl)

/-- The Hardy averaging operator is subadditive when the first summand `g` is a.e. measurable on
`(0, ∞)`; this measurability is needed for the lower Lebesgue integral to split the sum. -/
theorem hardyAverage_add_le (hg : AEMeasurable g (volume.restrict (Ioi 0))) (x : ℝ) :
    hardyAverage (g + h) x ≤ hardyAverage g x + hardyAverage h x := by
  simp only [hardyAverage_def, ← mul_add]
  gcongr
  calc ∫⁻ t in Ioc 0 x, ‖(g + h) t‖ₑ ≤ ∫⁻ t in Ioc 0 x, (‖g t‖ₑ + ‖h t‖ₑ) :=
        lintegral_mono fun t => eNorm_add_le (g t) (h t)
    _ = _ := lintegral_add_left' (aemeasurable_restrict_Ioc hg x).eNorm _

/-- For `0 < y`, `ENNReal.ofReal y⁻¹ * ENNReal.ofReal y = 1`. -/
private theorem ofReal_inv_mul_ofReal {y : ℝ} (hy : 0 < y) :
    ENNReal.ofReal y⁻¹ * ENNReal.ofReal y = 1 := by
  rw [ENNReal.ofReal_inv_of_pos hy]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hy).ne' ENNReal.ofReal_ne_top

/-- On `(0, ∞)`, the Hardy average at `x` is at most `x⁻¹ ‖g‖₁`. -/
private theorem hardyAverage_le_mul_lintegral (g : ℝ → ℝ) (x : ℝ) :
    hardyAverage g x ≤ ENNReal.ofReal x⁻¹ * ∫⁻ t in Ioi 0, ‖g t‖ₑ := by
  rw [hardyAverage_def]
  gcongr
  exact Ioc_subset_Ioi_self

/-- **The Hardy averaging operator is of weak type `(1, 1)` with constant `1`** on `(0, ∞)`:
`c |{hardyAverage g > c}| ≤ ‖g‖₁`. -/
theorem mul_meas_lt_hardyAverage_le_lintegral (g : ℝ → ℝ) (c : ℝ≥0∞) :
    c * volume.restrict (Ioi 0) {y | c < hardyAverage g y} ≤ ∫⁻ t in Ioi 0, ‖g t‖ₑ := by
  set I := ∫⁻ t in Ioi 0, ‖g t‖ₑ
  rcases eq_or_ne c 0 with rfl | hc0
  · simp
  rcases eq_or_ne c ∞ with rfl | hctop
  · simp
  rcases eq_or_ne I ∞ with hI | hI
  · simp [hI]
  -- Above the height `c`, the bound `hardyAverage g y ≤ y⁻¹ I` forces `y ≤ I / c`.
  have hsub : {y | c < hardyAverage g y} ∩ Ioi 0 ⊆ Ioc 0 (I / c).toReal := by
    rintro y ⟨hy, hy0 : 0 < y⟩
    refine ⟨hy0, (ENNReal.ofReal_le_iff_le_toReal (ENNReal.div_ne_top hI hc0)).1 ?_⟩
    rw [ENNReal.le_div_iff_mul_le (Or.inl hc0) (Or.inl hctop), mul_comm]
    calc c * ENNReal.ofReal y ≤ ENNReal.ofReal y⁻¹ * I * ENNReal.ofReal y := by
          gcongr
          exact (mem_ofPred_eq ▸ hy).le.trans (hardyAverage_le_mul_lintegral g y)
      _ = I := by
          rw [mul_right_comm, ofReal_inv_mul_ofReal hy0, one_mul]
  calc c * volume.restrict (Ioi 0) {y | c < hardyAverage g y}
      ≤ c * volume (Ioc 0 (I / c).toReal) := by
        rw [Measure.restrict_apply' measurableSet_Ioi]
        exact mul_le_mul_right (measure_mono hsub) _
    _ = I := by
        rw [Real.volume_Ioc, sub_zero, ENNReal.ofReal_toReal (ENNReal.div_ne_top hI hc0),
          ENNReal.mul_div_cancel hc0 hctop]

/-- **The Hardy averaging operator is bounded on `L^∞` with constant `1`** on `(0, ∞)`. -/
theorem hardyAverage_ae_le_eLpNormEssSup (g : ℝ → ℝ) :
    hardyAverage g ≤ᵐ[volume.restrict (Ioi 0)]
      fun _ => eLpNormEssSup g (volume.restrict (Ioi 0)) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
  set M := eLpNormEssSup g (volume.restrict (Ioi 0))
  have hle : ∫⁻ t in Ioc 0 y, ‖g t‖ₑ ≤ M * ENNReal.ofReal y := by
    calc ∫⁻ t in Ioc 0 y, ‖g t‖ₑ ≤ ∫⁻ _ in Ioc 0 y, M :=
          lintegral_mono_ae (ae_mono (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl)
            ae_le_eLpNormEssSup)
      _ = M * ENNReal.ofReal y := by rw [setLIntegral_const, Real.volume_Ioc, sub_zero]
  calc hardyAverage g y ≤ ENNReal.ofReal y⁻¹ * (M * ENNReal.ofReal y) := by
        rw [hardyAverage_def]
        gcongr
    _ = M := by
        rw [mul_left_comm, ofReal_inv_mul_ofReal hy, mul_one]

/-- **The weak Marcinkiewicz bound for the Hardy averaging operator.** For `1 < p < ∞` and
`g ∈ L^{p, ∞}(0, ∞)`, `‖hardyAverage g‖_{p, ∞} ≤ p' ‖g‖_{p, ∞}` with `p' = p / (p - 1)`: the
constants of weak type `(1, 1)` and of `L^∞` are both `1`. -/
theorem eLorentzNorm_hardyAverage_le (hp : 1 < p)
    (hf : MemLorentz g (ENNReal.ofReal p) ∞ (volume.restrict (Ioi 0))) :
    eLorentzNorm (hardyAverage g) (ENNReal.ofReal p) ∞ (volume.restrict (Ioi 0)) ≤
      ENNReal.ofReal (p / (p - 1)) *
        eLorentzNorm g (ENNReal.ofReal p) ∞ (volume.restrict (Ioi 0)) := by
  have h := eLorentzNorm_top_le_of_mul_meas_lt_le_of_le_eLpNormEssSup_of_memLorentz (A₀ := 1)
    (B := 1) (T := hardyAverage)
    (fun g h hg _ => .of_forall (hardyAverage_add_le hg.aestronglyMeasurable.aemeasurable))
    (fun g _ c => by simpa only [one_mul] using mul_meas_lt_hardyAverage_le_lintegral g c)
    (fun g _ => by simpa only [ENNReal.ofReal_one, one_mul] using
      hardyAverage_ae_le_eLpNormEssSup g)
    hf (measurable_hardyAverage g).aemeasurable hp zero_le_one ENNReal.one_ne_top
  simpa only [Real.one_rpow, mul_one, ENNReal.one_rpow] using h

/-- The Hardy average of `t ↦ t ^ (-1 / p)` is `p' = p / (p - 1)` times the same power. -/
theorem hardyAverage_rpow_neg_inv (hp : 1 < p) {x : ℝ} (hx : 0 < x) :
    hardyAverage (fun t => t ^ (-p⁻¹)) x = ENNReal.ofReal (p / (p - 1) * x ^ (-p⁻¹)) := by
  have hs : -1 < -p⁻¹ := neg_lt_neg (inv_lt_one_of_one_lt₀ hp)
  have hint : ∫⁻ t in Ioc 0 x, ‖t ^ (-p⁻¹)‖ₑ = ∫⁻ t in Ioo 0 x, ENNReal.ofReal (t ^ (-p⁻¹)) := by
    rw [setLIntegral_congr Ioo_ae_eq_Ioc.symm]
    exact setLIntegral_congr_fun measurableSet_Ioo fun t ht =>
      Real.eNorm_of_nonneg (Real.rpow_nonneg ht.1.le _)
  rw [hardyAverage_def, hint, lintegral_ofReal_rpow_Ioo hs hx.le,
    ← ENNReal.ofReal_mul (inv_nonneg.2 hx.le), Real.rpow_add_one hx.ne']
  congr 1
  have hp1 : (-p⁻¹ + 1) = (p - 1) / p := by field_simp; ring
  rw [hp1]
  field_simp

/-- **The Hardy average of `t ↦ t ^ (-1 / p)` has weak `Lᵖ` gauge exactly `p'`**, while the power
itself has weak gauge `1`: the weak Marcinkiewicz bound `eLorentzNorm_hardyAverage_le` is an
equality for it. -/
theorem eLorentzNorm_hardyAverage_rpow_neg_inv (hp : 1 < p) :
    eLorentzNorm (hardyAverage fun t => t ^ (-p⁻¹)) (ENNReal.ofReal p) ∞
      (volume.restrict (Ioi 0)) = ENNReal.ofReal (p / (p - 1)) := by
  have hp0 : 0 < p := one_pos.trans hp
  have hae : hardyAverage (fun t => t ^ (-p⁻¹)) =ᵐ[volume.restrict (Ioi 0)]
      fun x => ENNReal.ofReal (p / (p - 1)) * ‖x ^ (-p⁻¹)‖ₑ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
    rw [hardyAverage_rpow_neg_inv hp hx, Real.eNorm_of_nonneg (Real.rpow_nonneg hx.le _),
      ENNReal.ofReal_mul (div_pos hp0 (sub_pos.2 hp)).le]
  have hmeas : AEStronglyMeasurable (fun t : ℝ => t ^ (-p⁻¹)) (volume.restrict (Ioi 0)) :=
    (measurable_id.pow_const _).aestronglyMeasurable
  have h : eLorentzNorm (fun t : ℝ => t ^ (-p⁻¹)) (ENNReal.ofReal p) ∞
      (volume.restrict (Ioi 0)) = 1 := by
    simpa only [ENNReal.toReal_inv, ENNReal.toReal_ofReal hp0.le] using
      eLorentzNorm_rpow_neg_inv_Ioi (ENNReal.ofReal_pos.2 hp0).ne' ENNReal.ofReal_ne_top
  rw [eLorentzNorm_congr_ae hae, eLorentzNorm_const_mul_ennreal _ hmeas.eNorm.aestronglyMeasurable,
    eLorentzNorm_eNorm hmeas, h, mul_one]

/-- **The weak Marcinkiewicz constant is attained.** For `1 < p < ∞`, `p' = p / (p - 1)` is the
least constant `C` with `‖hardyAverage f‖_{p, ∞} ≤ C ‖f‖_{p, ∞}` for every `f ∈ L^{p, ∞}(0, ∞)`.
Since `hardyAverage` has weak type `(1, 1)` and `L^∞` constants `1`, the factor `p'` of
`TauCeti.eLorentzNorm_top_le_of_mul_meas_lt_le_of_le_eLpNormEssSup_of_memLorentz` cannot be lowered
at `A = B = 1`.
The extremal function `t ↦ t ^ (-1 / p)` is not in `Lᵖ`. -/
theorem isLeast_eLorentzNorm_hardyAverage_le (hp : 1 < p) :
    IsLeast {C : ℝ≥0∞ | ∀ f : ℝ → ℝ,
        MemLorentz f (ENNReal.ofReal p) ∞ (volume.restrict (Ioi 0)) →
        eLorentzNorm (hardyAverage f) (ENNReal.ofReal p) ∞ (volume.restrict (Ioi 0)) ≤
          C * eLorentzNorm f (ENNReal.ofReal p) ∞ (volume.restrict (Ioi 0))}
      (ENNReal.ofReal (p / (p - 1))) := by
  refine ⟨fun f hf => eLorentzNorm_hardyAverage_le hp hf, fun C hC => ?_⟩
  have hp0 : 0 < p := one_pos.trans hp
  have h : eLorentzNorm (fun t : ℝ => t ^ (-p⁻¹)) (ENNReal.ofReal p) ∞
      (volume.restrict (Ioi 0)) = 1 := by
    simpa only [ENNReal.toReal_inv, ENNReal.toReal_ofReal hp0.le] using
      eLorentzNorm_rpow_neg_inv_Ioi (ENNReal.ofReal_pos.2 hp0).ne' ENNReal.ofReal_ne_top
  have hf : MemLorentz (fun t : ℝ => t ^ (-p⁻¹)) (ENNReal.ofReal p) ∞
      (volume.restrict (Ioi 0)) := by
    rw [memLorentz_iff, h]
    exact ENNReal.one_lt_top
  simpa only [eLorentzNorm_hardyAverage_rpow_neg_inv hp, h, mul_one] using hC _ hf

end TauCeti.Examples.MarcinkiewiczHardy

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Analysis.Complex.Poisson.Dilation
public import TauCeti.MeasureTheory.Integral.Kernel.Energy
import TauCeti.Analysis.SpecialFunctions.Pow.StroockVaropoulos
import TauCeti.MeasureTheory.Integral.ContinuousMap

/-!
# Energy inequalities for Poisson dilation

The defect of Poisson dilation has a symmetric difference-kernel representation.
For continuous nonnegative data this gives the Stroock–Varopoulos inequality with
constant `4 * (q - 1) / q²`. It compares the energy of the power `u ^ (q / 2)`
with the pairing of the defect of `u` against `u ^ (q - 1)`.

These estimates apply before taking a generator limit, so no differentiability of
the data is required. They are the nonlocal energy inequalities used when deriving
hypercontractivity from a logarithmic Sobolev inequality.

The scalar estimate is `Real.mul_sq_rpow_div_two_sub_rpow_div_two_le`; the passage
to the operator uses `integral_mul_sub_kernel_eq_half_integral`.

## References

* F. B. Weissler, *Logarithmic Sobolev inequalities and hypercontractive estimates on
  the circle*, J. Funct. Anal. **37** (1980), 218–234.
* N. Th. Varopoulos, *Hardy–Littlewood theory for semigroups*, J. Funct. Anal.
  **63** (1985), 240–260.
-/

public section

open MeasureTheory
open scoped ComplexConjugate Convolution

namespace TauCeti

/-- The pairing with the defect of Poisson dilation is half the product integral
of the corresponding differences, including at the identity radius. -/
theorem integral_mul_sub_poissonDilation_eq_half_integral
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) {f g : UnitAddCircle → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    (∫ x, f x * (g x - poissonDilation ρ g x) ∂AddCircle.haarAddCircle) =
      (∫ z : UnitAddCircle × UnitAddCircle,
        poissonKernel 0 (ρ : ℂ) (AddCircle.toCircle (z.1 - z.2)) *
          (f z.1 - f z.2) * (g z.1 - g z.2)
        ∂AddCircle.haarAddCircle.prod AddCircle.haarAddCircle) / 2 := by
  by_cases hρ : ρ = 1
  · subst ρ
    simp [poissonKernel_def]
  have hr : ‖(ρ : ℂ)‖ < 1 :=
    (Complex.norm_of_nonneg hρ0).trans_lt (lt_of_le_of_ne hρ1 hρ)
  have hk := continuous_poissonKernel_toCircle (T := (1 : ℝ)) hr
  have hK : Continuous (fun z : UnitAddCircle × UnitAddCircle ↦
      poissonKernel 0 (ρ : ℂ) (AddCircle.toCircle (z.1 - z.2))) :=
    hk.comp (continuous_fst.sub continuous_snd)
  have hsymm (x y : UnitAddCircle) :
      poissonKernel 0 (ρ : ℂ) (AddCircle.toCircle (x - y)) =
        poissonKernel 0 (ρ : ℂ) (AddCircle.toCircle (y - x)) := by
    rw [← neg_sub x y, Real.poissonKernel_toCircle_neg]
  have hmass (x : UnitAddCircle) :
      ∫ y, poissonKernel 0 (ρ : ℂ) (AddCircle.toCircle (x - y))
        ∂AddCircle.haarAddCircle = 1 := by
    exact (integral_sub_left_eq_self
      (fun t : UnitAddCircle ↦ poissonKernel 0 (ρ : ℂ) (AddCircle.toCircle t))
      AddCircle.haarAddCircle x).trans (integral_poissonKernel_toCircle hr)
  have hd : Integrable (fun z : UnitAddCircle × UnitAddCircle ↦
      poissonKernel 0 (ρ : ℂ) (AddCircle.toCircle (z.1 - z.2)) * (f z.1 * g z.1))
      (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle) :=
    (hK.mul ((hf.comp continuous_fst).mul (hg.comp continuous_fst))).integrable_of_compactSpace
  have hc : Integrable (fun z : UnitAddCircle × UnitAddCircle ↦
      poissonKernel 0 (ρ : ℂ) (AddCircle.toCircle (z.1 - z.2)) * (f z.1 * g z.2))
      (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle) :=
    (hK.mul ((hf.comp continuous_fst).mul (hg.comp continuous_snd))).integrable_of_compactSpace
  simpa only [poissonDilation_eq_convolution hρ, convolution_lsmul_swap, smul_eq_mul] using
    integral_mul_sub_kernel_eq_half_integral
      (Filter.Eventually.of_forall (fun z ↦ hsymm z.1 z.2))
      (Filter.Eventually.of_forall hmass) hd hc

/-- **Stroock–Varopoulos for Poisson dilation.** For continuous nonnegative `u` and
`q ≥ 1`, the constant `4 * (q - 1) / q²` times the energy of `u ^ (q / 2)` is
bounded by the pairing of the defect of `u` with `u ^ (q - 1)`. At `q = 1`, the
constant vanishes and the inequality asserts nonnegativity of the pairing. -/
theorem mul_integral_rpow_sub_poissonDilation_le
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) {u : UnitAddCircle → ℝ}
    (hu : Continuous u) (hu0 : ∀ x, 0 ≤ u x) {q : ℝ} (hq : 1 ≤ q) :
    4 * (q - 1) / q ^ 2 *
        (∫ x, u x ^ (q / 2) *
          (u x ^ (q / 2) - poissonDilation ρ (fun y ↦ u y ^ (q / 2)) x)
          ∂AddCircle.haarAddCircle) ≤
      ∫ x, u x ^ (q - 1) * (u x - poissonDilation ρ u x)
        ∂AddCircle.haarAddCircle := by
  have hv := hu.rpow_const (p := q / 2) (fun _ ↦ Or.inr (by positivity))
  have hw := hu.rpow_const (p := q - 1) (fun _ ↦ Or.inr (by linarith))
  rw [integral_mul_sub_poissonDilation_eq_half_integral hρ0 hρ1 hv hv,
    integral_mul_sub_poissonDilation_eq_half_integral hρ0 hρ1 hw hu]
  by_cases hρ : ρ = 1
  · subst ρ
    simp [poissonKernel_def]
  have hr : ‖(ρ : ℂ)‖ < 1 :=
    (Complex.norm_of_nonneg hρ0).trans_lt (lt_of_le_of_ne hρ1 hρ)
  have hk := (continuous_poissonKernel_toCircle (T := (1 : ℝ)) hr).comp
    (continuous_fst.sub continuous_snd)
  have hvd := (hv.comp continuous_fst).sub (hv.comp continuous_snd)
  have hwd := (hw.comp continuous_fst).sub (hw.comp continuous_snd)
  have hud := (hu.comp continuous_fst).sub (hu.comp continuous_snd)
  have hi := ((hk.mul hvd).mul hvd).integrable_of_compactSpace
    (μ := AddCircle.haarAddCircle.prod AddCircle.haarAddCircle)
  have hj := ((hk.mul hwd).mul hud).integrable_of_compactSpace
    (μ := AddCircle.haarAddCircle.prod AddCircle.haarAddCircle)
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by norm_num : (0 : ℝ) ≤ 2)
  rw [← integral_const_mul]
  apply integral_mono (hi.const_mul _) hj
  intro z
  have hk0 : 0 ≤ poissonKernel 0 (ρ : ℂ) (AddCircle.toCircle (z.1 - z.2)) :=
    poissonKernel_nonneg (by simpa using hr.le)
  have h := mul_le_mul_of_nonneg_left
    (Real.mul_sq_rpow_div_two_sub_rpow_div_two_le (hu0 z.2) (hu0 z.1) hq) hk0
  dsimp only [Pi.mul_apply, Pi.sub_apply, Function.comp_apply]
  convert h using 1 <;> ring

end TauCeti

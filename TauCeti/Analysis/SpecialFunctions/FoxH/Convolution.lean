/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.MellinTransform.Convolution
public import TauCeti.Analysis.SpecialFunctions.FoxH.Contour
import Mathlib.NumberTheory.Harmonic.GammaDeriv
import TauCeti.Analysis.MellinInversion
import TauCeti.Analysis.MellinTransform
import TauCeti.Analysis.SpecialFunctions.Bessel.PositiveAxisK
import TauCeti.Analysis.SpecialFunctions.FoxH.Mellin
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Basic
import TauCeti.Analysis.SpecialFunctions.MacdonaldIntegral

/-!
# The Mellin convolution of two Fox H-functions

The Mellin convolution `(f ⋆ g)(x) = ∫₀^∞ f(y) g(x/y) dy/y` of two Fox `H`-functions is again a Fox
`H`-function, and its parameters are those of the two factors put together. If some vertical line
has all left poles of `P` and `Q` strictly to its left and all their right poles strictly to its
right, then for `|Im w₁| < π Δ_P / 2`, `|Im w₂| < π Δ_Q / 2` and `x > 0`

`(H_P(e^{w₁} ·) ⋆ H_Q(e^{w₂} ·))(x) = H_{P ⊕ Q}(e^{w₁ + w₂} x)`

(`TauCeti.FoxHParams.mellinConv_foxHLog`), where `P ⊕ Q` is `TauCeti.FoxHParams.append P Q`. The
reason is that the Mellin transform turns the convolution into the product of the two kernels,
which is the kernel of the concatenated parameters. For unit weights this is the classical integral
of a product of two Meijer `G`-functions.

The examples treat `e^{-x}`, whose kernel is `Γ(s)`: its Mellin convolution with itself is the
Macdonald function `2 K₀(2√x)`, and the kernel `Γ(s)²` has double poles.

## References

* A. P. Prudnikov, Yu. A. Brychkov, O. I. Marichev, *Integrals and Series*, vol. 3, Gordon and
  Breach, 1990, 2.24.1.1, p. 346.
-/

public section

noncomputable section

open Complex MeasureTheory Set
open scoped Real

namespace TauCeti.FoxHParams

/-- **The convolution theorem for Fox `H`-functions.** If `|Im w₁| < π Δ_P / 2`,
`|Im w₂| < π Δ_Q / 2` and the line `Re s = c` lies strictly between all left poles and all right
poles of `P` and `Q`, then for `x > 0` the Mellin convolution of `y ↦ H_P(e^{w₁} y)` and
`y ↦ H_Q(e^{w₂} y)` at `x` is `H(e^{w₁ + w₂} x)` for the concatenated parameters. The hypotheses
on `w₁` and `w₂` force `Δ_P` and `Δ_Q` to be positive. -/
theorem mellinConv_foxHLog {P Q : FoxHParams} {w₁ w₂ : ℂ} (hw₁ : |w₁.im| < π / 2 * P.delta)
    (hw₂ : |w₂.im| < π / 2 * Q.delta) {c : ℝ}
    (hl : ∀ p ∈ P.leftPoles ∪ Q.leftPoles, p.re < c)
    (hr : ∀ p ∈ P.rightPoles ∪ Q.rightPoles, c < p.re) {x : ℝ} (hx : 0 < x) :
    mellinConv (fun y : ℝ ↦ P.foxHLog (w₁ + Real.log y))
        (fun y : ℝ ↦ Q.foxHLog (w₂ + Real.log y)) x =
      (P.append Q).foxHLog (w₁ + w₂ + Real.log x) := by
  have hw : |(w₁ + w₂).im| < π / 2 * (P.append Q).delta := by
    rw [add_im, delta_append, mul_add]
    exact (abs_add_le _ _).trans_lt (add_lt_add hw₁ hw₂)
  have hP (t : ℝ) := hasMellin_foxHLog_add_log (s := c + t * I) hw₁
    (by simpa using fun p hp ↦ hl p (.inl hp)) (by simpa using fun p hp ↦ hr p (.inl hp))
  have hlQ (p) (hp : p ∈ Q.leftPoles) := hl p (.inr hp)
  have hrQ (p) (hp : p ∈ Q.rightPoles) := hr p (.inr hp)
  rw [mellinConv_congr (eqOn_refl _ _)
      (fun y hy ↦ foxHLog_add_log_eq_mellinInv hw₂ hlQ hrQ hy) hx,
    MellinConvergent.mellinConv_mellinInv (by simpa using (hP 0).1)
      (integrable_foxHIntegrand_line hw₂ (lineAvoidsPoles_of_forall_re_lt hlQ hrQ)) hx,
    foxHLog_add_log_eq_mellinInv hw (by simpa using hl) (by simpa using hr) hx]
  refine mellinInv_congr_ae (.of_forall fun t ↦ ?_)
  rw [(hP t).2, foxHIntegrand_append, P.foxHIntegrand_def w₁, mul_comm (cexp _)]

/-! ### Examples: the exponential function -/

/-- The parameters of `e^{-z}`, whose kernel is `Γ(s)`. -/
private abbrev expParams : FoxHParams := ⟨[], [], [(0, 1)], [], by simp⟩

private theorem foxHKernel_expParams (s : ℂ) : expParams.foxHKernel s = Gamma s := by
  simp [foxHKernel_def]

private theorem delta_expParams : expParams.delta = 1 := by simp [delta_def]

private theorem leftPoles_expParams_re_lt {c : ℝ} (hc : 0 < c) :
    ∀ p ∈ expParams.leftPoles, p.re < c :=
  forall_leftPoles_re_lt_iff.mpr (by simpa using hc)

private theorem foxHLog_expParams {x : ℝ} (hx : 0 < x) :
    expParams.foxHLog (Real.log x) = Real.exp (-x) := by
  have h := foxHLog_add_log_eq_mellinInv (P := expParams) (w₀ := 0) (c := 1)
    (by simp [delta_expParams, Real.pi_pos]) (leftPoles_expParams_re_lt one_pos) (by simp) hx
  rw [zero_add] at h
  rw [h, ← mellinInv_Gamma one_pos hx]
  exact mellinInv_congr_ae (.of_forall fun t ↦ by
    simp [foxHIntegrand_def, foxHKernel_expParams])

private theorem foxHKernel_append_expParams (s : ℂ) :
    (expParams.append expParams).foxHKernel s = Gamma s ^ 2 := by
  rw [foxHKernel_append, foxHKernel_expParams, sq]

/-- The constant `Δ` adds up: it is `2` for the kernel `Γ(s)²`. -/
example : (expParams.append expParams).delta = 2 := by
  rw [delta_append, delta_expParams]; norm_num

/-- The kernel `Γ(s)²` has the same left poles as `Γ(s)`: the pole families are sets of points. -/
example : (expParams.append expParams).leftPoles = expParams.leftPoles := by simp

/-- The Mellin convolution of `e^{-x}` with itself is the Fox `H`-function with kernel `Γ(s)²`. -/
example {x : ℝ} (hx : 0 < x) :
    mellinConv (fun y ↦ Real.exp (-y)) (fun y ↦ Real.exp (-y)) x =
      (expParams.append expParams).foxHLog (Real.log x) := by
  have h := mellinConv_foxHLog (P := expParams) (Q := expParams) (w₁ := 0) (w₂ := 0) (c := 1)
    (by simp [delta_expParams, Real.pi_pos]) (by simp [delta_expParams, Real.pi_pos])
    (by simpa only [union_self] using leftPoles_expParams_re_lt one_pos) (by simp) hx
  simp only [zero_add] at h
  rw [← h]
  exact mellinConv_congr (fun y hy ↦ (foxHLog_expParams hy).symm)
    (fun y hy ↦ (foxHLog_expParams hy).symm) hx

/-- In terms of the Macdonald function, that convolution is `2 K₀(2√x)`. -/
example {x : ℝ} (hx : 0 < x) :
    mellinConv (fun y ↦ Real.exp (-y)) (fun y ↦ Real.exp (-y)) x =
      2 * positiveAxisBesselK 0 (2 * √x) := by
  have hx' : 0 < 2 * √x := by positivity
  rw [positiveAxisBesselK_eq_integral_cosh 0 hx', integral_exp_neg_mul_cosh_mul_cosh_Ioi hx',
    mellinConv_def]
  have h4 : (2 * √x) ^ 2 / 4 = x := by rw [mul_pow, Real.sq_sqrt hx.le]; ring
  simp only [h4, neg_zero, cpow_zero, ← mul_assoc, zero_sub, cpow_neg_one]
  norm_num
  refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
  simp only [Complex.exp_add]
  ring

/-- The left pole `0` of `Γ(s)²` is a double pole, and the residue of `Γ(s)² e^{-sw}` there is
`-w - 2γ`, although `0` occurs only once in the set of left poles. -/
example (w : ℂ) : Contour.residue ((expParams.append expParams).foxHIntegrand w) 0 =
    -w - 2 * Real.eulerMascheroniConstant := by
  -- `Γ(s)² e^{-sw} = g(s) / s²` with `g(s) = Γ(s + 1)² e^{-sw}` analytic at `0`.
  have hg : AnalyticAt ℂ (fun s ↦ Gamma (s + 1) ^ 2 * cexp (-(s * w))) 0 := by
    have hΓ : AnalyticAt ℂ Gamma (0 + 1) := analyticAt_Gamma fun m hm ↦ by
      have := congrArg re hm
      simp at this
      linarith [m.cast_nonneg (α := ℝ)]
    exact ((hΓ.comp (f := fun s : ℂ ↦ s + 1) (by fun_prop)).pow 2).mul (by fun_prop)
  have hd : HasDerivAt (fun s ↦ Gamma (s + 1) ^ 2 * cexp (-(s * w)))
      (-w - 2 * Real.eulerMascheroniConstant) 0 := by
    have hΓ : HasDerivAt (fun s ↦ Gamma (s + 1)) (-Real.eulerMascheroniConstant : ℂ) 0 :=
      HasDerivAt.comp_add_const 0 1 (by simpa using hasDerivAt_Gamma_one)
    refine ((hΓ.fun_pow 2).fun_mul
      ((hasDerivAt_id' (0 : ℂ)).mul_const w).fun_neg.cexp).congr_deriv ?_
    simp
    ring
  have hres := Contour.residue_div_sub_pow_of_analyticAt hg 1
  rw [iteratedDeriv_one, hd.deriv, Nat.factorial_one, Nat.cast_one, div_one] at hres
  rw [← hres]
  refine Contour.residue_congr_nhdsNE ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ 0)
  rw [foxHIntegrand_def, foxHKernel_append_expParams, Gamma_add_one s hs]
  field_simp
  simp

/-- The convolution in the theorem is the multiplicative one: the additive convolution
`∫₀ˣ e^{-y} e^{-(x-y)} dy = x e^{-x}` is a different function on `(0, ∞)`. -/
example : ¬ EqOn (mellinConv (fun y ↦ Real.exp (-y)) (fun y ↦ Real.exp (-y)))
    (fun x ↦ ∫ y in (0 : ℝ)..x, (Real.exp (-y) : ℂ) * Real.exp (-(x - y))) (Ioi 0) := by
  intro h
  -- At `s = 2` the transform of the left side is `Γ(2)² = 1` and that of `x e^{-x}` is `Γ(3) = 2`.
  have hadd (x : ℝ) : ∫ y in (0 : ℝ)..x, (Real.exp (-y) : ℂ) * Real.exp (-(x - y)) =
      (x : ℂ) ^ (1 : ℂ) • (Real.exp (-x) : ℂ) := by
    simp_rw [← ofReal_mul, ← Real.exp_add, ← neg_add, add_sub_cancel]
    simp
  have h₂ := hasMellin_exp_neg (z := 2) (by simp)
  have hconv := (hasMellin_mellinConv h₂.1 h₂.1).2
  have heq := setIntegral_congr_fun (μ := volume) measurableSet_Ioi fun (x : ℝ) hx ↦
    congrArg (fun z : ℂ ↦ (x : ℂ) ^ ((2 : ℂ) - 1) • z) ((h hx).trans (hadd x))
  have h₃ := (hasMellin_exp_neg (z := 2 + 1) (by norm_num)).2
  rw [← mellin_cpow_smul] at h₃
  have hΓ := (hconv.symm.trans heq).trans h₃
  rw [h₂.2, Gamma_add_one 2 two_ne_zero, show Gamma (2 : ℂ) = 1 by simp] at hΓ
  norm_num at hΓ

end TauCeti.FoxHParams

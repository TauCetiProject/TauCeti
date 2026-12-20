/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Analysis.SpecialFunctions.Gamma.CriticalLine.Phase
public import TauCeti.Analysis.SpecialFunctions.ParabolicCylinder.Functions
public import TauCeti.Analysis.SpecialFunctions.ParabolicCylinder.RealSolutions
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.SpecialFunctions.Gamma.CriticalLine.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# The real solution `W(a, x)` of the oscillatory Weber equation through `U`

For real `a` and `x`, the real solution `W(a, x)` (`Real.parabolicCylinderW`) of the oscillatory
Weber equation `w'' + (x²/4 − a) w = 0` is a combination of Weber's function `U`
(`TauCeti.parabolicCylinderU`) on the two rotated lines (DLMF 12.14.4):

`W(a, x) = √(k/2) e^{πa/4} (e^{iρ} U(ia, x e^{−iπ/4}) + e^{−iρ} U(−ia, x e^{iπ/4}))`,

with `k = √(1 + e^{2πa}) − e^{πa}` and `ρ = π/8 + φ₂(a)/2` (DLMF 12.14.5–12.14.6), where
`φ₂(a) = ph Γ(½ + ia)` is the continuous phase `gammaHalfPhase` (DLMF 12.14.7).

## Main results

* `Real.parabolicCylinderW_eq`: the connection formula DLMF 12.14.4.
* `Real.inv_sqrt_one_add_exp_sub_exp`: `1/k = √(1 + e^{2πa}) + e^{πa}` (DLMF 12.14.5).

## Implementation notes

Both sides are combinations of the even and odd solutions `u₁(−ia, e^{iπ/4} x)` and
`u₂(−ia, e^{iπ/4} x)`, so only the coefficients have to be compared. Those of the right side are the
real parts of `v = e^{iρ} U(ia, 0)` and `v' = e^{iρ} e^{−iπ/4} U′(ia, 0)`. The duplication and
reflection formulas of `Γ` give `v² = r (e^{πa/2} + i e^{−πa/2})` and `v v' = −s` with `r, s > 0`.
The first determines `(Re v)²`, and shows that `Re v` is never `0`; it is positive at `a = 0`, hence
for every `a`. The second gives `Re v'` from `Re v`, as `W(a, 0) W′(a, 0) = −½` gives `W′(a, 0)`
from `W(a, 0)`.

## References

* *NIST Digital Library of Mathematical Functions*, [§12.14(iv)](https://dlmf.nist.gov/12.14.iv),
  equations 12.14.4–12.14.7.

The proof follows `parabolicCylinderW_connection` in
`DLMF/ParabolicCylinder/Weber/Representations.lean` of B. Braams, `lean-DLMF`
(<https://github.com/bjbraams/lean-DLMF>), with the comparison of the coefficients simplified.
-/

public section

noncomputable section

open Complex TauCeti
open scoped Real ComplexConjugate

namespace Real

/-! ### The constants -/

/-- **DLMF 12.14.5**: the reciprocal of `k = √(1 + e^{2πa}) − e^{πa}` is
`√(1 + e^{2πa}) + e^{πa}`. -/
theorem inv_sqrt_one_add_exp_sub_exp (a : ℝ) :
    (√(1 + Real.exp (2 * π * a)) - Real.exp (π * a))⁻¹ =
      √(1 + Real.exp (2 * π * a)) + Real.exp (π * a) := by
  have hE : Real.exp (2 * π * a) = Real.exp (π * a) ^ 2 := by
    rw [← Real.exp_natCast_mul]
    ring_nf
  have h := Real.sq_sqrt (show 0 ≤ 1 + Real.exp (2 * π * a) by positivity)
  refine inv_eq_of_mul_eq_one_right ?_
  linear_combination h + hE

/-- The coefficient `v = e^{iρ} U(ia, 0)` of the even solution in DLMF 12.14.4. -/
private def weberCoeff (a : ℝ) : ℂ :=
  cexp (I * (π / 8 + gammaHalfPhase a / 2 : ℝ)) *
    (√π * (2 : ℂ) ^ (-(I * a / 2 + 1 / 4)) * (Complex.Gamma (3 / 4 + I * a / 2))⁻¹)

/-- The coefficient `v' = e^{iρ} e^{−iπ/4} U′(ia, 0)` of the odd solution in DLMF 12.14.4. -/
private def weberCoeff' (a : ℝ) : ℂ :=
  cexp (I * (π / 8 + gammaHalfPhase a / 2 : ℝ)) * (cexp (-(π * I / 4)) *
    -(√π * (2 : ℂ) ^ (-(I * a / 2 - 1 / 4)) * (Complex.Gamma (1 / 4 + I * a / 2))⁻¹))

/-- The duplication formula at `¼ + ia/2`, with the phase of `Γ(½ + ia)`. -/
private theorem Gamma_quarter_mul_Gamma_three_quarters (a : ℝ) :
    Complex.Gamma (1 / 4 + I * a / 2) * Complex.Gamma (3 / 4 + I * a / 2) =
      ‖Complex.Gamma (1 / 2 + a * I)‖ * cexp (gammaHalfPhase a * I) * 2 ^ (1 / 2 - I * a) * √π := by
  have h := Complex.Gamma_mul_Gamma_add_half (1 / 4 + I * a / 2)
  rw [show (1 / 4 + I * a / 2 + 1 / 2 : ℂ) = 3 / 4 + I * a / 2 by ring,
    show (2 * (1 / 4 + I * a / 2) : ℂ) = 1 / 2 + a * I by ring,
    show (1 - (1 / 2 + a * I) : ℂ) = 1 / 2 - I * a by ring] at h
  rw [h, ← Gamma_one_half_add_mul_I]

private theorem Gamma_quarter_ne_zero (a : ℝ) : Complex.Gamma (1 / 4 + I * a / 2) ≠ 0 :=
  Gamma_ne_zero_of_re_pos (by simp)

private theorem Gamma_three_quarters_ne_zero (a : ℝ) : Complex.Gamma (3 / 4 + I * a / 2) ≠ 0 :=
  Gamma_ne_zero_of_re_pos (by simp)

private theorem norm_Gamma_half_pos (a : ℝ) : 0 < ‖Complex.Gamma (1 / 2 + a * I)‖ :=
  norm_pos_iff.2 (Gamma_ne_zero_of_re_pos (by simp))

/-- `v² = √π / (2 |Γ(½ + ia)|) · e^{iπ/4} Γ(¼ + ia/2) / Γ(¾ + ia/2)`. -/
private theorem weberCoeff_sq (a : ℝ) :
    weberCoeff a ^ 2 = (√π / (2 * ‖Complex.Gamma (1 / 2 + a * I)‖) : ℝ) *
      (cexp (π * I / 4) *
        (Complex.Gamma (1 / 4 + I * a / 2) / Complex.Gamma (3 / 4 + I * a / 2))) := by
  have h₃ := Gamma_three_quarters_ne_zero a
  have hn : (‖Complex.Gamma (1 / 2 + a * I)‖ : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 (norm_Gamma_half_pos a).ne'
  have he : cexp (I * (π / 8 + gammaHalfPhase a / 2 : ℝ)) ^ 2 =
      cexp (π * I / 4) * cexp (gammaHalfPhase a * I) := by
    rw [← Complex.exp_natCast_mul, ← Complex.exp_add]
    push_cast
    ring_nf
  have h2 : (2 : ℂ) * ((2 : ℂ) ^ (-(I * a / 2 + 1 / 4))) ^ 2 = 2 ^ (1 / 2 - I * a) := by
    nth_rw 1 [← cpow_one (2 : ℂ)]
    rw [← cpow_nat_mul, ← cpow_add _ _ two_ne_zero]
    push_cast
    ring_nf
  rw [eq_div_of_mul_eq h₃ (Gamma_quarter_mul_Gamma_three_quarters a), ← h2, weberCoeff, mul_pow, he]
  push_cast
  generalize Complex.Gamma (3 / 4 + I * a / 2) = g at h₃ ⊢
  generalize (‖Complex.Gamma (1 / 2 + a * I)‖ : ℂ) = n at hn ⊢
  field_simp

/-- `v v' = −√π / (√2 |Γ(½ + ia)|)`. -/
private theorem weberCoeff_mul_weberCoeff' (a : ℝ) :
    weberCoeff a * weberCoeff' a = (-(√2 * (√π / (2 * ‖Complex.Gamma (1 / 2 + a * I)‖))) : ℝ) := by
  have h₁ := Gamma_quarter_ne_zero a
  have h₃ := Gamma_three_quarters_ne_zero a
  have hn : (‖Complex.Gamma (1 / 2 + a * I)‖ : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 (norm_Gamma_half_pos a).ne'
  have he : cexp (I * (π / 8 + gammaHalfPhase a / 2 : ℝ)) ^ 2 * cexp (-(π * I / 4)) =
      cexp (gammaHalfPhase a * I) := by
    rw [← Complex.exp_natCast_mul, ← Complex.exp_add]
    push_cast
    ring_nf
  have h2 : (√2 : ℂ) * ((2 : ℂ) ^ (-(I * a / 2 + 1 / 4)) * 2 ^ (-(I * a / 2 - 1 / 4))) =
      2 ^ (1 / 2 - I * a) := by
    rw [← cpow_add _ _ two_ne_zero, Real.sqrt_eq_rpow, ofReal_cpow zero_le_two, ofReal_ofNat,
      ← cpow_add _ _ two_ne_zero]
    push_cast
    ring_nf
  have hs : (√2 : ℂ) * √2 = 2 := by
    rw [← ofReal_mul, Real.mul_self_sqrt zero_le_two, ofReal_ofNat]
  have hG := Gamma_quarter_mul_Gamma_three_quarters a
  rw [← h2, ← he] at hG
  have hπ : (√π : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
  rw [weberCoeff, weberCoeff', ofReal_neg, ofReal_mul, ofReal_div, ofReal_mul, ofReal_ofNat]
  generalize Complex.Gamma (3 / 4 + I * a / 2) = g₃ at h₃ hG ⊢
  generalize Complex.Gamma (1 / 4 + I * a / 2) = g₁ at h₁ hG ⊢
  generalize (‖Complex.Gamma (1 / 2 + a * I)‖ : ℂ) = n at hn hG ⊢
  generalize cexp (I * (π / 8 + gammaHalfPhase a / 2 : ℝ)) = e at hG ⊢
  generalize (2 : ℂ) ^ (-(I * a / 2 + 1 / 4)) = p at hG ⊢
  generalize (2 : ℂ) ^ (-(I * a / 2 - 1 / 4)) = q at hG ⊢
  generalize cexp (-(π * I / 4)) = e' at hG ⊢
  field_simp
  linear_combination √2 * hG + n * e ^ 2 * e' * p * q * √π * hs

/-- `e^{iπ/4} Γ(¼ + ia/2) / Γ(¾ + ia/2)` is a positive multiple of `e^{πa/2} + i e^{−πa/2}`. -/
private theorem exists_Gamma_quotient_eq (a : ℝ) : ∃ c : ℝ, 0 < c ∧
    cexp (π * I / 4) * (Complex.Gamma (1 / 4 + I * a / 2) / Complex.Gamma (3 / 4 + I * a / 2)) =
      c * (Real.exp (π * a / 2) + I * Real.exp (-(π * a / 2))) := by
  have h₃ := Gamma_three_quarters_ne_zero a
  have h₁ := Gamma_quarter_ne_zero a
  set S := Complex.sin (π * (1 / 4 + I * a / 2))
  have hrefl : Complex.Gamma (1 / 4 + I * a / 2) * conj (Complex.Gamma (3 / 4 + I * a / 2)) =
      π / S := by
    rw [← Complex.Gamma_mul_Gamma_one_sub, ← Gamma_conj]
    simp only [map_add, map_div₀, map_mul, conj_I, conj_ofReal, map_ofNat]
    ring_nf
  have hS : S ≠ 0 := fun h ↦ by
    rw [h, div_zero] at hrefl
    exact mul_ne_zero h₁ ((map_ne_zero _).2 h₃) hrefl
  -- `e^{iπ/4} conj (sin (π/4 + iπa/2)) = (e^{πa/2} + i e^{−πa/2}) / 2`
  have hconj : cexp (π * I / 4) * conj S =
      (Real.exp (π * a / 2) + I * Real.exp (-(π * a / 2))) / 2 := by
    have hc : conj S = Complex.sin (π * (1 / 4 - I * a / 2)) := by
      rw [← Complex.sin_conj]
      simp only [map_add, map_div₀, map_mul, conj_I, conj_ofReal, map_ofNat, map_one]
      ring_nf
    have e₁ : cexp (π * I / 4) * cexp (-(π * (1 / 4 - I * a / 2)) * I) = cexp (-(π * a / 2)) := by
      rw [← Complex.exp_add]
      congr 1
      linear_combination (π * a / 2 : ℂ) * I_sq
    have e₂ : cexp (π * I / 4) * cexp (π * (1 / 4 - I * a / 2) * I) = I * cexp (π * a / 2) := by
      rw [show I * cexp (π * a / 2) = cexp (π / 2 * I) * cexp (π * a / 2) by
        rw [exp_pi_div_two_mul_I], ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      linear_combination (-(π * a / 2) : ℂ) * I_sq
    rw [hc, Complex.sin]
    push_cast
    linear_combination (I / 2) * e₁ - (I / 2) * e₂ - cexp (π * a / 2) / 2 * I_sq
  refine ⟨π / (2 * normSq (Complex.Gamma (3 / 4 + I * a / 2)) * normSq S), ?_, ?_⟩
  · have := normSq_pos.2 h₃
    have := normSq_pos.2 hS
    positivity
  have h₃' : conj (Complex.Gamma (3 / 4 + I * a / 2)) ≠ 0 := (map_ne_zero _).2 h₃
  have hS' : conj S ≠ 0 := (map_ne_zero _).2 hS
  rw [eq_div_of_mul_eq h₃' hrefl, show (Real.exp (π * a / 2) + I * Real.exp (-(π * a / 2)) : ℂ) =
    2 * (cexp (π * I / 4) * conj S) by rw [hconj]; ring]
  push_cast
  rw [← mul_conj, ← mul_conj]
  field_simp

/-- `v² = r (e^{πa/2} + i e^{−πa/2})` with `r > 0`. -/
private theorem exists_weberCoeff_sq_eq (a : ℝ) : ∃ r : ℝ, 0 < r ∧
    weberCoeff a ^ 2 = r * (Real.exp (π * a / 2) + I * Real.exp (-(π * a / 2))) := by
  obtain ⟨c, hc, h⟩ := exists_Gamma_quotient_eq a
  have := norm_Gamma_half_pos a
  refine ⟨√π / (2 * ‖Complex.Gamma (1 / 2 + a * I)‖) * c, by positivity, ?_⟩
  rw [weberCoeff_sq, h, ofReal_mul, mul_assoc]

/-- `Re v > 0`. -/
private theorem weberCoeff_re_pos (a : ℝ) : 0 < (weberCoeff a).re := by
  have hcont : Continuous fun a ↦ (weberCoeff a).re := by
    have hφ : Continuous gammaHalfPhase :=
      continuous_iff_continuousAt.2 fun a ↦ (hasDerivAt_gammaHalfPhase a).continuousAt
    have hΓ : Continuous fun a : ℝ ↦ Complex.Gamma (3 / 4 + I * a / 2) :=
      continuous_iff_continuousAt.2 fun a ↦
        (Complex.differentiableAt_Gamma _ fun m h ↦ by
          have := congrArg Complex.re h
          simp at this
          linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]).continuousAt.comp (by fun_prop)
    have hΓ' := hΓ.inv₀ Gamma_three_quarters_ne_zero
    have h2 : Continuous fun a : ℝ ↦ (2 : ℂ) ^ (-(I * a / 2 + 1 / 4)) :=
      Continuous.const_cpow (by fun_prop) (.inl two_ne_zero)
    exact continuous_re.comp (((by fun_prop : Continuous fun a : ℝ ↦
      cexp (I * (π / 8 + gammaHalfPhase a / 2 : ℝ)))).mul ((continuous_const.mul h2).mul hΓ'))
  have hne (a : ℝ) : (weberCoeff a).re ≠ 0 := fun h ↦ by
    obtain ⟨r, hr, hsq⟩ := exists_weberCoeff_sq_eq a
    have hB := (Real.exp_pos (-(π * a / 2))).ne'
    generalize Real.exp (-(π * a / 2)) = B at hB hsq
    generalize Real.exp (π * a / 2) = A at hsq
    have him := congrArg Complex.im hsq
    simp [sq, h, hr.ne', hB] at him
  have h0 : 0 < (weberCoeff 0).re := by
    have h : weberCoeff 0 = (√π * 2 ^ (-(1 / 4 : ℝ)) * (Real.Gamma (3 / 4))⁻¹ : ℝ) *
        cexp ((π / 8 : ℝ) * I) := by
      rw [weberCoeff, gammaHalfPhase_zero]
      push_cast [ofReal_cpow zero_le_two, ← Complex.Gamma_ofReal]
      ring_nf
    rw [h, re_ofReal_mul, exp_ofReal_mul_I_re]
    have := Real.cos_pos_of_mem_Ioo (x := π / 8) ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
    have := Real.Gamma_pos_of_pos (s := 3 / 4) (by norm_num)
    positivity
  by_contra ha
  obtain ⟨b, hb⟩ := mem_range_of_exists_le_of_exists_ge hcont ⟨a, not_lt.1 ha⟩ ⟨0, h0.le⟩
  exact hne b hb

/-- `|v|² = √2 √π / |Γ(½ + ia)| · W(a, 0)²`. -/
private theorem normSq_weberCoeff (a : ℝ) : normSq (weberCoeff a) =
    2 * √2 * (√π / (2 * ‖Complex.Gamma (1 / 2 + a * I)‖)) * parabolicCylinderWZero a ^ 2 := by
  have h2 : ((2 : ℝ) ^ (-3 / 4 : ℝ)) ^ 2 * (2 * √2) = 1 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast zero_le_two, ← Real.rpow_one_add' zero_le_two
      (by norm_num), ← Real.rpow_add two_pos]
    norm_num
  have he : ‖cexp (π * I / 4)‖ = 1 := by
    rw [show (π * I / 4 : ℂ) = (π / 4 : ℝ) * I by push_cast; ring, norm_exp_ofReal_mul_I]
  have hm : 0 ≤ √π / (2 * ‖Complex.Gamma (1 / 2 + a * I)‖) := by positivity
  rw [normSq_eq_norm_sq, ← norm_pow, weberCoeff_sq, norm_mul, norm_mul, he, norm_real,
    Real.norm_of_nonneg hm, parabolicCylinderWZero_def, mul_pow, Real.sq_sqrt (norm_nonneg _)]
  linear_combination (-(√π / (2 * ‖Complex.Gamma (1 / 2 + a * I)‖) *
    ‖Complex.Gamma (1 / 4 + I * a / 2) / Complex.Gamma (3 / 4 + I * a / 2)‖)) * h2

/-- `√2 √π / |Γ(½ + ia)| = √(e^{πa} + e^{−πa})`, since `|Γ(½ + ia)|² = π / cosh (πa)`. -/
private theorem two_mul_sqrt_two_mul_sqrt_pi_div (a : ℝ) :
    2 * √2 * (√π / (2 * ‖Complex.Gamma (1 / 2 + a * I)‖)) =
      √(Real.exp (π * a) + Real.exp (-(π * a))) := by
  have hG := norm_Gamma_sq_of_re_eq_one_half (z := 1 / 2 + a * I) (by simp)
  have hn := norm_Gamma_half_pos a
  have := (Real.cosh_pos (π * a)).ne'
  rw [eq_comm, Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), mul_pow, mul_pow, div_pow,
    mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt pi_pos.le, hG]
  simp only [add_im, div_ofNat_im, one_im, zero_div, mul_im, ofReal_re, I_im, mul_one,
    ofReal_im, I_re, mul_zero, add_zero, zero_add]
  field_simp
  rw [Real.cosh_eq]
  ring

/-- The coefficient of the even solution: `W(a, 0) = √(k/2) e^{πa/4} · 2 Re v`. -/
private theorem parabolicCylinderWZero_eq (a : ℝ) : parabolicCylinderWZero a =
    √((√(1 + Real.exp (2 * π * a)) - Real.exp (π * a)) / 2) * Real.exp (π * a / 4) *
      (2 * (weberCoeff a).re) := by
  obtain ⟨r, hr, hsq⟩ := exists_weberCoeff_sq_eq a
  have hre := weberCoeff_re_pos a
  have hV := normSq_weberCoeff a
  have hk := inv_sqrt_one_add_exp_sub_exp a
  have hkpos : 0 < √(1 + Real.exp (2 * π * a)) - Real.exp (π * a) := by
    rw [← inv_pos, hk]
    positivity
  set k := √(1 + Real.exp (2 * π * a)) - Real.exp (π * a)
  set A := Real.exp (π * a / 2) with hA
  set B := Real.exp (-(π * a / 2)) with hB
  have hA0 : 0 < A := Real.exp_pos _
  have hAB : A * B = 1 := by rw [hA, hB, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hA2 : Real.exp (π * a) = A ^ 2 := by rw [hA, ← Real.exp_natCast_mul]; ring_nf
  have hB2 : Real.exp (-(π * a)) = B ^ 2 := by rw [hB, ← Real.exp_natCast_mul]; ring_nf
  have hA4 : Real.exp (2 * π * a) = A ^ 4 := by rw [hA, ← Real.exp_natCast_mul]; ring_nf
  have hA' : Real.exp (π * a / 4) ^ 2 = A := by rw [hA, ← Real.exp_natCast_mul]; ring_nf
  have hAN : A * √(A ^ 2 + B ^ 2) = √(1 + A ^ 4) := by
    rw [← Real.sqrt_sq hA0.le, ← Real.sqrt_mul (sq_nonneg A), Real.sqrt_sq hA0.le]
    congr 1
    linear_combination (A * B + 1) * hAB
  rw [two_mul_sqrt_two_mul_sqrt_pi_div, hA2, hB2] at hV
  have hnorm : normSq (weberCoeff a) = r * √(A ^ 2 + B ^ 2) := by
    rw [normSq_eq_norm_sq, ← norm_pow, hsq, norm_mul, norm_real, Real.norm_of_nonneg hr.le,
      mul_comm I, norm_add_mul_I]
  have hW : parabolicCylinderWZero a ^ 2 = r := by
    refine mul_left_cancel₀ (a := √(A ^ 2 + B ^ 2)) (by positivity) ?_
    rw [← hV, hnorm, mul_comm]
  have hre2 : 2 * (weberCoeff a).re ^ 2 = r * √(A ^ 2 + B ^ 2) + r * A := by
    have h := congrArg Complex.re hsq
    rw [sq, mul_re, re_ofReal_mul, add_re, ofReal_re, mul_comm I, re_ofReal_mul, I_re] at h
    rw [← hnorm, normSq_apply]
    linear_combination h
  refine (pow_left_inj₀ (parabolicCylinderWZero_pos a).le (by positivity) two_ne_zero).1 ?_
  rw [hW, mul_pow, mul_pow, Real.sq_sqrt (by positivity), hA', mul_pow]
  have hk' := inv_mul_cancel₀ hkpos.ne'
  rw [hk, hA4, hA2, ← hAN] at hk'
  linear_combination (-r) * hk' - k * A * hre2

/-- The coefficient of the odd solution: `W′(a, 0) = √(k/2) e^{πa/4} · 2 Re v'`. -/
private theorem parabolicCylinderWDerivZero_eq (a : ℝ) : parabolicCylinderWDerivZero a =
    √((√(1 + Real.exp (2 * π * a)) - Real.exp (π * a)) / 2) * Real.exp (π * a / 4) *
      (2 * (weberCoeff' a).re) := by
  have h₀ := parabolicCylinderWZero_eq a
  have hpos := parabolicCylinderWZero_pos a
  have hV := normSq_weberCoeff a
  have hm : 0 < √π / (2 * ‖Complex.Gamma (1 / 2 + a * I)‖) := by
    have := norm_Gamma_half_pos a
    positivity
  have hVV := weberCoeff_mul_weberCoeff' a
  set m := √π / (2 * ‖Complex.Gamma (1 / 2 + a * I)‖)
  set K := √((√(1 + Real.exp (2 * π * a)) - Real.exp (π * a)) / 2) * Real.exp (π * a / 4)
  have hre : normSq (weberCoeff a) * (weberCoeff' a).re = -(√2 * m) * (weberCoeff a).re := by
    have h := congrArg (fun z ↦ (conj (weberCoeff a) * z).re) hVV
    simp only [← mul_assoc, ← normSq_eq_conj_mul_self, re_ofReal_mul, re_mul_ofReal, conj_re] at h
    rw [h, mul_comm]
  have hW := parabolicCylinderWZero_mul_parabolicCylinderWDerivZero a
  refine mul_left_cancel₀ (a := 2 * √2 * m * parabolicCylinderWZero a ^ 2) (by positivity) ?_
  rw [← hV]
  linear_combination (-2 * K) * hre - √2 * m * h₀ +
    2 * √2 * m * parabolicCylinderWZero a * hW + parabolicCylinderWDerivZero a * hV

/-! ### The connection formula -/

/-- **DLMF 12.14.4**: with `k = √(1 + e^{2πa}) − e^{πa}` and `ρ = π/8 + φ₂(a)/2`,
`W(a, x) = √(k/2) e^{πa/4} (e^{iρ} U(ia, x e^{−iπ/4}) + e^{−iρ} U(−ia, x e^{iπ/4}))` for all real
`a` and `x`. -/
theorem parabolicCylinderW_eq (a x : ℝ) :
    let k := √(1 + Real.exp (2 * π * a)) - Real.exp (π * a)
    let ρ := π / 8 + gammaHalfPhase a / 2
    (parabolicCylinderW a x : ℂ) = √(k / 2) * Real.exp (π * a / 4) *
      (cexp (I * ρ) * parabolicCylinderU (I * a) (x * cexp (-(π * I / 4))) +
        cexp (-(I * ρ)) * parabolicCylinderU (-(I * a)) (x * cexp (π * I / 4))) := by
  intro k ρ
  have hr : I * (x * cexp (-(π * I / 4))) = cexp (π * I / 4) * x := by
    rw [show cexp (π * I / 4) = cexp (π / 2 * I) * cexp (-(π * I / 4)) by
      rw [← Complex.exp_add]; ring_nf, exp_pi_div_two_mul_I]
    ring
  -- `u₁` and `u₂` at `(ia, x e^{−iπ/4})` through their values at `(−ia, e^{iπ/4} x)`
  have hE := parabolicCylinderEven_neg_I_mul (I * a) (x * cexp (-(π * I / 4)))
  have hO := parabolicCylinderOdd_neg_I_mul (I * a) (x * cexp (-(π * I / 4)))
  rw [hr] at hE hO
  -- the coefficients of the second term are the conjugates of those of the first
  have hv : conj (weberCoeff a) = cexp (-(I * ρ)) * (√π * (2 : ℂ) ^ (-(-(I * a) / 2 + 1 / 4)) *
      (Complex.Gamma (3 / 4 + -(I * a) / 2))⁻¹) := by
    simp only [weberCoeff, map_mul, map_inv₀, ← Complex.exp_conj, ← ofNat_cpow_conj, ← Gamma_conj,
      map_neg, map_add, map_div₀, conj_I, conj_ofReal, map_one, map_ofNat, neg_mul, ρ]
  have hv' : conj (weberCoeff' a) = cexp (-(I * ρ)) * (cexp (π * I / 4) *
      -(√π * (2 : ℂ) ^ (-(-(I * a) / 2 - 1 / 4)) * (Complex.Gamma (1 / 4 + -(I * a) / 2))⁻¹)) := by
    simp only [weberCoeff', map_mul, map_inv₀, ← Complex.exp_conj, ← ofNat_cpow_conj, ← Gamma_conj,
      map_neg, map_add, map_sub, map_div₀, conj_I, conj_ofReal, map_one, map_ofNat, neg_mul,
      mul_neg, neg_div, neg_neg, ρ]
  have h4 : cexp (π * I / 4) * cexp (-(π * I / 4)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have h4' : cexp (-(π * I / 4)) ^ 2 = -I := by
    rw [← Complex.exp_natCast_mul, ← exp_neg_pi_div_two_mul_I]
    push_cast
    ring_nf
  have hre (z : ℂ) : (2 : ℂ) * z.re = z + conj z := by rw [add_conj, ofReal_mul, ofReal_ofNat]
  rw [ofReal_parabolicCylinderW, parabolicCylinderWZero_eq, parabolicCylinderWDerivZero_eq,
    parabolicCylinderU_def, parabolicCylinderU_def, ← hE, mul_comm (x : ℂ) (cexp (π * I / 4))]
  simp only [ofReal_mul, ofReal_ofNat, hre]
  rw [hv, hv', hO, weberCoeff, weberCoeff']
  generalize parabolicCylinderOdd (I * a) (x * cexp (-(π * I / 4))) = u₂
  generalize parabolicCylinderEven (-(I * a)) (cexp (π * I / 4) * x) = u₁
  generalize cexp (π * I / 4) = e at h4 ⊢
  generalize cexp (-(π * I / 4)) = e' at h4 h4' ⊢
  set K : ℂ := √(k / 2) * Real.exp (π * a / 4)
  set c : ℂ := √π * (2 : ℂ) ^ (-(I * a / 2 - 1 / 4)) * (Complex.Gamma (1 / 4 + I * a / 2))⁻¹
  set d : ℂ :=
    √π * (2 : ℂ) ^ (-(-(I * a) / 2 - 1 / 4)) * (Complex.Gamma (1 / 4 + -(I * a) / 2))⁻¹
  linear_combination (-K * cexp (I * ρ) * c * I * u₂) * h4' + K * cexp (I * ρ) * c * u₂ * I_sq -
    K * cexp (-(I * ρ)) * d * I * u₂ * h4

end Real

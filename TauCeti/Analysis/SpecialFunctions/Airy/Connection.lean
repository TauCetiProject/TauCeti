/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Airy.Basic
import TauCeti.Analysis.Calculus.Deriv.Mul
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.SpecialFunctions.Airy.Real
import TauCeti.Analysis.SpecialFunctions.Complex.Exp.Basic
import TauCeti.Analysis.SpecialFunctions.Complex.Exp.Values

/-!
# Airy functions: connection formulas

The connection formulas of DLMF 9.2.10–9.2.15 express `Bi`, and `Ai` and `Bi` at `−z`, through
`Ai` at the rotated arguments `z ω^{±1}` and `z e^{±πi/3}`, where `ω = e^{2πi/3}`.

## Main results

* `TauCeti.airyAi_mul_of_pow_three_eq_one`, `TauCeti.airyBi_mul_of_pow_three_eq_one`: for a cube
  root of unity `ν`, `Ai(νz)` and `Bi(νz)` as combinations of `Ai(z)` and `Bi(z)`;
* `TauCeti.airyBi_eq_airyAi_rotations`: `Bi(z) = e^{−πi/6} Ai(z ω^{−1}) + e^{πi/6} Ai(z ω)`
  (DLMF 9.2.10);
* `TauCeti.airyAi_mul_exp_neg_two_pi_mul_I_div_three`,
  `TauCeti.airyAi_mul_exp_two_pi_mul_I_div_three`:
  `Ai(z ω^{∓1}) = ½ e^{∓πi/3} (Ai(z) ± i Bi(z))` (DLMF 9.2.11);
* `TauCeti.mul_deriv_airyAi_mul_of_pow_three_eq_one`,
  `TauCeti.mul_deriv_airyBi_mul_of_pow_three_eq_one`,
  `Complex.deriv_airyAi_mul_exp_neg_two_pi_mul_I_div_three`,
  `Complex.deriv_airyAi_mul_exp_two_pi_mul_I_div_three`,
  `Complex.deriv_airyBi_eq_deriv_airyAi_rotations`: the derivatives of the formulas above, with
  `Ai′(z ω^{∓1}) = ½ e^{±πi/3} (Ai′(z) ± i Bi′(z))` and
  `Bi′(z) = e^{−5πi/6} Ai′(z ω^{−1}) + e^{5πi/6} Ai′(z ω)`;
* `TauCeti.airyAi_add_rotations_eq_zero`, `TauCeti.airyBi_add_rotations_eq_zero`:
  `Ai(z) + ω^{−1} Ai(z ω^{−1}) + ω Ai(z ω) = 0` and the same for `Bi` (DLMF 9.2.12–9.2.13);
* `TauCeti.airyAi_neg_eq_airyAi_rotations`, `TauCeti.airyBi_neg_eq_airyAi_rotations`: `Ai(−z)`
  and `Bi(−z)` through `Ai(z e^{±πi/3})` (DLMF 9.2.14–9.2.15), with the derivatives
  `Complex.deriv_airyAi_neg_eq_deriv_airyAi_rotations` and
  `Complex.deriv_airyBi_neg_eq_deriv_airyAi_rotations`;
* `Complex.airyBi_mul_exp_pi_mul_I_div_three`, `Complex.airyBi_mul_exp_neg_pi_mul_I_div_three`:
  `Bi(z e^{±πi/3})` through `Ai(z e^{±πi/3})` (DLMF 9.2.11 solved for `Bi`), with the derivatives
  `Complex.deriv_airyBi_mul_exp_pi_mul_I_div_three` and
  `Complex.deriv_airyBi_mul_exp_neg_pi_mul_I_div_three`.

## Implementation notes

The cube-root identities follow directly from the series definitions. Both `Ai` and `Bi`
are combinations of an even part `P(z) = 3^{−2/3} 𝐅(⅔, z³/9)`, which
is invariant under `z ↦ νz` for `ν³ = 1`, and an odd part `Q(z) = 3^{−4/3} z 𝐅(4/3, z³/9)`, which
picks up the factor `ν`; since `Ai = P − Q` and `Bi = √3 (P + Q)`, this gives
`TauCeti.airyAi_mul_of_pow_three_eq_one` and `TauCeti.airyBi_mul_of_pow_three_eq_one`. The
formulas 9.2.10–9.2.13 follow from these and the explicit values of the exponentials.
Evaluating 9.2.12 and 9.2.10 at `−z` gives 9.2.14–9.2.15 since `−ω^{∓1} = e^{±πi/3}`.
Evaluating 9.2.11 at `z e^{±πi/3}` and solving for `Bi` gives the rotated `Bi` formulas.
Differentiating the connection identities gives the corresponding derivative formulas.

## References

* NIST Digital Library of Mathematical Functions, §9.2(iv), <https://dlmf.nist.gov/9.2.iv>.

The proofs of the cube-root identities and DLMF 9.2.10–9.2.15 are adapted from the lean-DLMF
project (<https://github.com/bjbraams/lean-DLMF>), files
`DLMF/Airy/Basic/Properties.lean` and `DLMF/Airy/Basic/Connections.lean`.
-/

public section

noncomputable section

open Complex
open scoped ComplexConjugate Real

namespace TauCeti

/-- `3^{−1/6} = √3 · 3^{−2/3}`, the ratio of the even parts of `Bi` and `Ai`. -/
private theorem three_cpow_neg_one_div_six :
    (3 : ℂ) ^ (-1 / 6 : ℂ) = (√3 : ℂ) * (3 : ℂ) ^ (-2 / 3 : ℂ) := by
  rw [Real.sqrt_eq_rpow, ofReal_cpow (by norm_num)]
  push_cast
  rw [← cpow_add _ _ (by norm_num)]
  norm_num

/-- `3^{−5/6} = √3 · 3^{−4/3}`, the ratio of the odd parts of `Bi` and `Ai`. -/
private theorem three_cpow_neg_five_div_six :
    (3 : ℂ) ^ (-5 / 6 : ℂ) = (√3 : ℂ) * (3 : ℂ) ^ (-4 / 3 : ℂ) := by
  rw [Real.sqrt_eq_rpow, ofReal_cpow (by norm_num)]
  push_cast
  rw [← cpow_add _ _ (by norm_num)]
  norm_num

/-- For a cube root of unity `ν`, `Ai(νz) = ((1 + ν) Ai(z) + (1 − ν) Bi(z)/√3)/2`. -/
theorem airyAi_mul_of_pow_three_eq_one {ν : ℂ} (hν : ν ^ 3 = 1) (z : ℂ) :
    airyAi (ν * z) = ((1 + ν) * airyAi z + (1 - ν) * airyBi z / √3) / 2 := by
  rw [airyAi_def, airyAi_def, airyBi_def, mul_pow, hν, one_mul, three_cpow_neg_one_div_six,
    three_cpow_neg_five_div_six]
  field_simp
  ring

/-- For a cube root of unity `ν`, `Bi(νz) = ((1 + ν) Bi(z) + √3 (1 − ν) Ai(z))/2`. -/
theorem airyBi_mul_of_pow_three_eq_one {ν : ℂ} (hν : ν ^ 3 = 1) (z : ℂ) :
    airyBi (ν * z) = ((1 + ν) * airyBi z + √3 * (1 - ν) * airyAi z) / 2 := by
  rw [airyBi_def, airyAi_def, airyBi_def, mul_pow, hν, one_mul, three_cpow_neg_one_div_six,
    three_cpow_neg_five_div_six]
  ring

/-- `Ai(z e^{−2πi/3}) = ½ e^{−πi/3} (Ai(z) + i Bi(z))` (DLMF 9.2.11, upper signs). -/
theorem airyAi_mul_exp_neg_two_pi_mul_I_div_three (z : ℂ) :
    airyAi (z * cexp (-(2 * π * I / 3))) =
      1 / 2 * cexp (-(π * I / 3)) * (airyAi z + I * airyBi z) := by
  rw [mul_comm, airyAi_mul_of_pow_three_eq_one exp_neg_two_pi_mul_I_div_three_pow_three,
    exp_neg_two_pi_mul_I_div_three, exp_neg_pi_mul_I_div_three]
  field_simp
  have h3 := sq_ofReal_sqrt_three
  linear_combination (I ^ 2 * airyBi z) * h3 + 3 * airyBi z * I_sq

/-- `Ai(z e^{2πi/3}) = ½ e^{πi/3} (Ai(z) − i Bi(z))` (DLMF 9.2.11, lower signs). -/
theorem airyAi_mul_exp_two_pi_mul_I_div_three (z : ℂ) :
    airyAi (z * cexp (2 * π * I / 3)) =
      1 / 2 * cexp (π * I / 3) * (airyAi z - I * airyBi z) := by
  rw [mul_comm, airyAi_mul_of_pow_three_eq_one exp_two_pi_mul_I_div_three_pow_three,
    exp_two_pi_mul_I_div_three, exp_pi_mul_I_div_three]
  field_simp
  have h3 := sq_ofReal_sqrt_three
  linear_combination (I ^ 2 * airyBi z) * h3 + 3 * airyBi z * I_sq

/-- **Connection formula** `Bi(z) = e^{−πi/6} Ai(z e^{−2πi/3}) + e^{πi/6} Ai(z e^{2πi/3})`
(DLMF 9.2.10). -/
theorem airyBi_eq_airyAi_rotations (z : ℂ) :
    airyBi z = cexp (-(π * I / 6)) * airyAi (z * cexp (-(2 * π * I / 3))) +
      cexp (π * I / 6) * airyAi (z * cexp (2 * π * I / 3)) := by
  rw [airyAi_mul_exp_neg_two_pi_mul_I_div_three, airyAi_mul_exp_two_pi_mul_I_div_three,
    exp_neg_pi_mul_I_div_six, exp_pi_mul_I_div_six, exp_neg_pi_mul_I_div_three,
    exp_pi_mul_I_div_three]
  have h3 := sq_ofReal_sqrt_three
  linear_combination (I ^ 2 * airyBi z / 4) * h3 +
    (airyBi z - √3 * airyAi z / 4) * I_sq

/-- For a cube root of unity `ν`, `ν Ai′(νz) = ((1 + ν) Ai′(z) + (1 − ν) Bi′(z)/√3)/2`, the
derivative of `TauCeti.airyAi_mul_of_pow_three_eq_one`. -/
theorem mul_deriv_airyAi_mul_of_pow_three_eq_one {ν : ℂ} (hν : ν ^ 3 = 1) (z : ℂ) :
    ν * deriv airyAi (ν * z) =
      ((1 + ν) * deriv airyAi z + (1 - ν) * deriv airyBi z / √3) / 2 := by
  have h := deriv_comp_mul_left ν airyAi z
  rw [smul_eq_mul] at h
  rw [← h, funext (airyAi_mul_of_pow_three_eq_one hν)]
  exact ((((differentiable_airyAi z).hasDerivAt.const_mul (1 + ν)).add
    (((differentiable_airyBi z).hasDerivAt.const_mul (1 - ν)).div_const _)).div_const 2).deriv

/-- For a cube root of unity `ν`, `ν Bi′(νz) = ((1 + ν) Bi′(z) + √3 (1 − ν) Ai′(z))/2`, the
derivative of `TauCeti.airyBi_mul_of_pow_three_eq_one`. -/
theorem mul_deriv_airyBi_mul_of_pow_three_eq_one {ν : ℂ} (hν : ν ^ 3 = 1) (z : ℂ) :
    ν * deriv airyBi (ν * z) =
      ((1 + ν) * deriv airyBi z + √3 * (1 - ν) * deriv airyAi z) / 2 := by
  have h := deriv_comp_mul_left ν airyBi z
  rw [smul_eq_mul] at h
  rw [← h, funext (airyBi_mul_of_pow_three_eq_one hν)]
  exact ((((differentiable_airyBi z).hasDerivAt.const_mul (1 + ν)).add
    ((differentiable_airyAi z).hasDerivAt.const_mul (√3 * (1 - ν)))).div_const 2).deriv

/-- `Ai′(z e^{−2πi/3}) = ½ e^{πi/3} (Ai′(z) + i Bi′(z))`, the derivative of DLMF 9.2.11 with the
upper signs. -/
theorem _root_.Complex.deriv_airyAi_mul_exp_neg_two_pi_mul_I_div_three (z : ℂ) :
    deriv airyAi (z * cexp (-(2 * π * I / 3))) =
      1 / 2 * cexp (π * I / 3) * (deriv airyAi z + I * deriv airyBi z) := by
  refine mul_left_cancel₀ (exp_ne_zero (-(2 * π * I / 3))) ?_
  rw [mul_comm z, mul_deriv_airyAi_mul_of_pow_three_eq_one
    exp_neg_two_pi_mul_I_div_three_pow_three, exp_neg_two_pi_mul_I_div_three,
    exp_pi_mul_I_div_three]
  have h3 := sq_ofReal_sqrt_three
  have hs : deriv airyBi z / √3 = √3 * deriv airyBi z / 3 := by
    field_simp
    rw [h3]
  rw [mul_div_assoc, hs]
  linear_combination (I ^ 2 / 8 * deriv airyAi z + (I / 12 + I ^ 3 / 8) * deriv airyBi z) * h3 +
    (3 / 8 * deriv airyAi z + (√3 / 4 + 3 * I / 8) * deriv airyBi z) * I_sq

/-- `Ai′(z e^{2πi/3}) = ½ e^{−πi/3} (Ai′(z) − i Bi′(z))`, the derivative of DLMF 9.2.11 with the
lower signs. -/
theorem _root_.Complex.deriv_airyAi_mul_exp_two_pi_mul_I_div_three (z : ℂ) :
    deriv airyAi (z * cexp (2 * π * I / 3)) =
      1 / 2 * cexp (-(π * I / 3)) * (deriv airyAi z - I * deriv airyBi z) := by
  -- This is the complex conjugate of the formula with the upper signs at `conj z`.
  have h := congrArg conj (deriv_airyAi_mul_exp_neg_two_pi_mul_I_div_three (conj z))
  rw [← deriv_airyAi_conj] at h
  simpa [← exp_conj, deriv_airyAi_conj, deriv_airyBi_conj, map_ofNat, sub_eq_add_neg,
    neg_div] using h

/-- `Bi′(z) = e^{−5πi/6} Ai′(z e^{−2πi/3}) + e^{5πi/6} Ai′(z e^{2πi/3})`, the derivative of
DLMF 9.2.10. -/
theorem _root_.Complex.deriv_airyBi_eq_deriv_airyAi_rotations (z : ℂ) :
    deriv airyBi z = cexp (-(5 * π * I / 6)) * deriv airyAi (z * cexp (-(2 * π * I / 3))) +
      cexp (5 * π * I / 6) * deriv airyAi (z * cexp (2 * π * I / 3)) := by
  have h₁ : cexp (-(5 * π * I / 6)) * cexp (π * I / 3) = -I := by
    rw [← Complex.exp_add]
    exact (congrArg cexp (by ring)).trans exp_neg_pi_div_two_mul_I
  have h₂ : cexp (5 * π * I / 6) * cexp (-(π * I / 3)) = I := by
    rw [← Complex.exp_add]
    exact (congrArg cexp (by ring)).trans exp_pi_div_two_mul_I
  rw [deriv_airyAi_mul_exp_neg_two_pi_mul_I_div_three,
    deriv_airyAi_mul_exp_two_pi_mul_I_div_three]
  linear_combination -(1 / 2 * (deriv airyAi z + I * deriv airyBi z)) * h₁ -
    1 / 2 * (deriv airyAi z - I * deriv airyBi z) * h₂ + deriv airyBi z * I_sq

/-- `Ai(z) + e^{−2πi/3} Ai(z e^{−2πi/3}) + e^{2πi/3} Ai(z e^{2πi/3}) = 0` (DLMF 9.2.12). -/
theorem airyAi_add_rotations_eq_zero (z : ℂ) :
    airyAi z + cexp (-(2 * π * I / 3)) * airyAi (z * cexp (-(2 * π * I / 3))) +
      cexp (2 * π * I / 3) * airyAi (z * cexp (2 * π * I / 3)) = 0 := by
  rw [airyAi_mul_exp_neg_two_pi_mul_I_div_three, airyAi_mul_exp_two_pi_mul_I_div_three,
    exp_neg_two_pi_mul_I_div_three, exp_two_pi_mul_I_div_three, exp_neg_pi_mul_I_div_three,
    exp_pi_mul_I_div_three]
  have h3 := sq_ofReal_sqrt_three
  linear_combination (I ^ 2 * airyAi z / 4) * h3 + 3 * airyAi z / 4 * I_sq

/-- `Bi(z) + e^{−2πi/3} Bi(z e^{−2πi/3}) + e^{2πi/3} Bi(z e^{2πi/3}) = 0` (DLMF 9.2.13). -/
theorem airyBi_add_rotations_eq_zero (z : ℂ) :
    airyBi z + cexp (-(2 * π * I / 3)) * airyBi (z * cexp (-(2 * π * I / 3))) +
      cexp (2 * π * I / 3) * airyBi (z * cexp (2 * π * I / 3)) = 0 := by
  rw [mul_comm z, mul_comm z,
    airyBi_mul_of_pow_three_eq_one exp_neg_two_pi_mul_I_div_three_pow_three,
    airyBi_mul_of_pow_three_eq_one exp_two_pi_mul_I_div_three_pow_three,
    exp_neg_two_pi_mul_I_div_three, exp_two_pi_mul_I_div_three]
  have h3 := sq_ofReal_sqrt_three
  linear_combination (I ^ 2 * (airyBi z - √3 * airyAi z) / 4) * h3 +
    3 * (airyBi z - √3 * airyAi z) / 4 * I_sq

/-- `−z e^{−2πi/3} = z e^{πi/3}`: the rotations of `−z` by `ω^{∓1}` are the rotations of `z`
by `e^{±πi/3}`. -/
private theorem neg_mul_exp_neg_two_pi_mul_I_div_three (z : ℂ) :
    -z * cexp (-(2 * π * I / 3)) = z * cexp (π * I / 3) := by
  rw [neg_mul_comm, neg_exp_neg_two_pi_mul_I_div_three]

/-- `−z e^{2πi/3} = z e^{−πi/3}`. -/
private theorem neg_mul_exp_two_pi_mul_I_div_three (z : ℂ) :
    -z * cexp (2 * π * I / 3) = z * cexp (-(π * I / 3)) := by
  rw [neg_mul_comm, neg_exp_two_pi_mul_I_div_three]

/-- **Connection formula** `Ai(−z) = e^{πi/3} Ai(z e^{πi/3}) + e^{−πi/3} Ai(z e^{−πi/3})`
(DLMF 9.2.14). -/
theorem airyAi_neg_eq_airyAi_rotations (z : ℂ) :
    airyAi (-z) = cexp (π * I / 3) * airyAi (z * cexp (π * I / 3)) +
      cexp (-(π * I / 3)) * airyAi (z * cexp (-(π * I / 3))) := by
  have h := airyAi_add_rotations_eq_zero (-z)
  rw [neg_mul_exp_neg_two_pi_mul_I_div_three, neg_mul_exp_two_pi_mul_I_div_three,
    exp_neg_two_pi_mul_I_div_three, exp_two_pi_mul_I_div_three] at h
  linear_combination h - airyAi (z * cexp (π * I / 3)) * exp_pi_mul_I_div_three -
    airyAi (z * cexp (-(π * I / 3))) * exp_neg_pi_mul_I_div_three

/-- **Connection formula** `Bi(−z) = e^{−πi/6} Ai(z e^{πi/3}) + e^{πi/6} Ai(z e^{−πi/3})`
(DLMF 9.2.15). -/
theorem airyBi_neg_eq_airyAi_rotations (z : ℂ) :
    airyBi (-z) = cexp (-(π * I / 6)) * airyAi (z * cexp (π * I / 3)) +
      cexp (π * I / 6) * airyAi (z * cexp (-(π * I / 3))) := by
  rw [airyBi_eq_airyAi_rotations, neg_mul_exp_neg_two_pi_mul_I_div_three,
    neg_mul_exp_two_pi_mul_I_div_three]

end TauCeti

open TauCeti

namespace Complex

/-- `Bi(z e^{πi/3}) = i Ai(z e^{πi/3}) − 2i e^{πi/3} Ai(z e^{−πi/3})`, which is DLMF 9.2.11 at
`z e^{πi/3}` solved for `Bi`. -/
theorem airyBi_mul_exp_pi_mul_I_div_three (z : ℂ) :
    airyBi (z * cexp (π * I / 3)) = I * airyAi (z * cexp (π * I / 3)) -
      2 * I * cexp (π * I / 3) * airyAi (z * cexp (-(π * I / 3))) := by
  have h := airyAi_mul_exp_neg_two_pi_mul_I_div_three (z * cexp (π * I / 3))
  rw [mul_assoc, ← Complex.exp_add, show π * I / 3 + -(2 * π * I / 3) = -(π * I / 3) by ring] at h
  rw [h]
  linear_combination (I * (airyAi (z * cexp (π * I / 3)) + I * airyBi (z * cexp (π * I / 3)))) *
    exp_neg_mul_exp (π * I / 3) + airyBi (z * cexp (π * I / 3)) * I_sq

/-- `Bi(z e^{−πi/3}) = −i Ai(z e^{−πi/3}) + 2i e^{−πi/3} Ai(z e^{πi/3})`, which is DLMF 9.2.11 at
`z e^{−πi/3}` solved for `Bi`. -/
theorem airyBi_mul_exp_neg_pi_mul_I_div_three (z : ℂ) :
    airyBi (z * cexp (-(π * I / 3))) = -I * airyAi (z * cexp (-(π * I / 3))) +
      2 * I * cexp (-(π * I / 3)) * airyAi (z * cexp (π * I / 3)) := by
  have h := airyAi_mul_exp_two_pi_mul_I_div_three (z * cexp (-(π * I / 3)))
  rw [mul_assoc, ← Complex.exp_add, show -(π * I / 3) + 2 * π * I / 3 = π * I / 3 by ring] at h
  rw [h]
  linear_combination (-I * (airyAi (z * cexp (-(π * I / 3))) -
    I * airyBi (z * cexp (-(π * I / 3))))) * exp_neg_mul_exp (π * I / 3) +
      airyBi (z * cexp (-(π * I / 3))) * I_sq

/-! ### Connection formulas for the derivatives -/

/-- The derivative of DLMF 9.2.14:
`Ai′(−z) = −(e^{2πi/3} Ai′(z e^{πi/3}) + e^{−2πi/3} Ai′(z e^{−πi/3}))`. -/
theorem deriv_airyAi_neg_eq_deriv_airyAi_rotations (z : ℂ) :
    deriv airyAi (-z) = -(cexp (2 * π * I / 3) * deriv airyAi (z * cexp (π * I / 3)) +
      cexp (-(2 * π * I / 3)) * deriv airyAi (z * cexp (-(π * I / 3)))) := by
  have h := differentiable_airyAi.mul_deriv_mul_eq_of_forall (a := -1)
    (fun w ↦ (congrArg airyAi (mul_neg_one w)).trans (airyAi_neg_eq_airyAi_rotations w)) z
  rw [mul_neg_one, ← Complex.exp_add, ← Complex.exp_add,
    show π * I / 3 + π * I / 3 = 2 * π * I / 3 by ring,
    show -(π * I / 3) + -(π * I / 3) = -(2 * π * I / 3) by ring] at h
  linear_combination -h

/-- The derivative of DLMF 9.2.15:
`Bi′(−z) = −(e^{πi/6} Ai′(z e^{πi/3}) + e^{−πi/6} Ai′(z e^{−πi/3}))`. -/
theorem deriv_airyBi_neg_eq_deriv_airyAi_rotations (z : ℂ) :
    deriv airyBi (-z) = -(cexp (π * I / 6) * deriv airyAi (z * cexp (π * I / 3)) +
      cexp (-(π * I / 6)) * deriv airyAi (z * cexp (-(π * I / 3)))) := by
  have h := differentiable_airyAi.mul_deriv_mul_eq_of_forall (a := -1)
    (fun w ↦ (congrArg airyBi (mul_neg_one w)).trans (airyBi_neg_eq_airyAi_rotations w)) z
  rw [mul_neg_one, ← Complex.exp_add, ← Complex.exp_add,
    show -(π * I / 6) + π * I / 3 = π * I / 6 by ring,
    show π * I / 6 + -(π * I / 3) = -(π * I / 6) by ring] at h
  linear_combination -h

/-- `Bi′(z e^{πi/3}) = i Ai′(z e^{πi/3}) − 2i e^{−πi/3} Ai′(z e^{−πi/3})`. -/
theorem deriv_airyBi_mul_exp_pi_mul_I_div_three (z : ℂ) :
    deriv airyBi (z * cexp (π * I / 3)) = I * deriv airyAi (z * cexp (π * I / 3)) -
      2 * I * cexp (-(π * I / 3)) * deriv airyAi (z * cexp (-(π * I / 3))) := by
  have hβ (w : ℂ) := (airyBi_mul_exp_pi_mul_I_div_three w).trans (sub_eq_add_neg _ _)
  simp only [← neg_mul] at hβ
  have h := differentiable_airyAi.mul_deriv_mul_eq_of_forall hβ z
  linear_combination cexp (-(π * I / 3)) * h - (deriv airyBi (z * cexp (π * I / 3)) -
    I * deriv airyAi (z * cexp (π * I / 3)) + 2 * I * cexp (-(π * I / 3)) *
      deriv airyAi (z * cexp (-(π * I / 3)))) * exp_neg_mul_exp (π * I / 3)

/-- `Bi′(z e^{−πi/3}) = −i Ai′(z e^{−πi/3}) + 2i e^{πi/3} Ai′(z e^{πi/3})`. -/
theorem deriv_airyBi_mul_exp_neg_pi_mul_I_div_three (z : ℂ) :
    deriv airyBi (z * cexp (-(π * I / 3))) = -I * deriv airyAi (z * cexp (-(π * I / 3))) +
      2 * I * cexp (π * I / 3) * deriv airyAi (z * cexp (π * I / 3)) := by
  have h := differentiable_airyAi.mul_deriv_mul_eq_of_forall
    airyBi_mul_exp_neg_pi_mul_I_div_three z
  linear_combination cexp (π * I / 3) * h - (deriv airyBi (z * cexp (-(π * I / 3))) +
    I * deriv airyAi (z * cexp (-(π * I / 3))) - 2 * I * cexp (π * I / 3) *
      deriv airyAi (z * cexp (π * I / 3))) * exp_neg_mul_exp (π * I / 3)

end Complex

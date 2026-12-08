/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Airy.Generalized.Basic

/-!
# Generalized Airy functions: reflections and rotations

The argument `p² z^{n+2}` of the defining series is invariant under `z ↦ εz` whenever
`ε^{n+2} = 1`, with `p = 1/(n + 2)`. This gives the reflection formulas for even `n`
(`ε = −1`) and the rotation formulas (`ε = ω^{±1}`, `ω = e^{2πip}`).

## Main results

* `TauCeti.generalizedAiryA_mul_of_pow_eq_one`, `TauCeti.generalizedAiryB_mul_of_pow_eq_one`:
  `A_n(εz)` and `B_n(εz)` through `A_n(z)` and `B_n(z)` when `ε^{n+2} = 1`.
* `TauCeti.generalizedAiryA_neg_of_even`, `TauCeti.generalizedAiryB_neg_of_even`: for even `n`,
  `A_n(−z) = p^{1/2} B_n(z)` and `B_n(−z) = p^{−1/2} A_n(z)` (DLMF 9.13.6–9.13.7).
* `TauCeti.generalizedAiryA_ode_comp_mul_left`, `TauCeti.generalizedAiryB_ode_comp_mul_left`:
  `z ↦ A_n(εz)` and `z ↦ B_n(εz)` solve `w′′ = zⁿ w` when `ε^{n+2} = 1`.
* `TauCeti.generalizedAiryA_eq_add_of_pow_eq_one`: `A_n(z) = c₁ A_n(ε₁z) + c₂ A_n(ε₂z)` when
  `ε₁^{n+2} = ε₂^{n+2} = 1`, `c₁ + c₂ = 1` and `c₁ ε₁ + c₂ ε₂ = 1`.
* `TauCeti.generalizedAiryA_add_rotations_eq_cos_mul`,
  `TauCeti.generalizedAiryA_sub_rotations_eq_sin_mul_generalizedAiryB`,
  `TauCeti.generalizedAiryA_eq_rotations`, `TauCeti.generalizedAiryB_eq_generalizedAiryA_rotations`:
  `A_n(z) = (e^{−πip} A_n(ωz) + e^{πip} A_n(ω⁻¹z))/(2 cos pπ)` for `n ≠ 0` and
  `B_n(z) = i (e^{−πip} A_n(ωz) − e^{πip} A_n(ω⁻¹z))/(2 p^{1/2} sin pπ)`.

## References

* C. A. Swanson and V. B. Headley, *An extension of Airy's equation*, SIAM J. Appl. Math. 15
  (1967), 1400–1412.
* NIST Digital Library of Mathematical Functions, §9.13(i), <https://dlmf.nist.gov/9.13>.
* B. Braams, `lean-DLMF`, file `DLMF/Airy/Generalized/Properties.lean`,
  <https://github.com/bjbraams/lean-DLMF>: `generalizedAiryA_neg_of_even` and
  `generalizedAiryB_neg_of_even` there give the reflections; the rotation formulas are written here.
-/

public section

noncomputable section

open Complex
open scoped Real

namespace TauCeti

/-- The powers of the order: `p^{1/2} p^{1/2} = p`, `p^{1−p} = p p^{−p}` and
`p^{1+p} = p p^{p}`, for every real `p`. -/
theorem ofReal_cpow_order (p : ℝ) :
    (p : ℂ) ^ (1 / 2 : ℂ) * (p : ℂ) ^ (1 / 2 : ℂ) = p ∧
      (p : ℂ) ^ (1 - (p : ℂ)) = p * (p : ℂ) ^ (-(p : ℂ)) ∧
      (p : ℂ) ^ (1 + (p : ℂ)) = p * (p : ℂ) ^ (p : ℂ) := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  have hp0 : (p : ℂ) ≠ 0 := ofReal_ne_zero.2 hp
  refine ⟨?_, ?_, ?_⟩
  · rw [← cpow_add _ _ hp0]
    norm_num
  · rw [sub_eq_add_neg, cpow_add _ _ hp0, cpow_one]
  · rw [cpow_add _ _ hp0, cpow_one]

/-- For `ε^{n+2} = 1`: `A_n(εz) = ((1 + ε) A_n(z) + (1 − ε) p^{1/2} B_n(z))/2`. -/
theorem generalizedAiryA_mul_of_pow_eq_one {n : ℕ} {ε : ℂ} (hε : ε ^ (n + 2) = 1) (z : ℂ) :
    generalizedAiryA n (ε * z) = ((1 + ε) * generalizedAiryA n z +
      (1 - ε) * ((generalizedAiryOrder n : ℂ) ^ (1 / 2 : ℂ) * generalizedAiryB n z)) / 2 := by
  obtain ⟨h0, h1, h2⟩ := ofReal_cpow_order (generalizedAiryOrder n)
  simp only [generalizedAiryA_def, generalizedAiryB_def, mul_pow, hε, one_mul, h1, h2]
  linear_combination (ε - 1) / 2 *
    ((generalizedAiryOrder n : ℂ) ^ (-(generalizedAiryOrder n : ℂ)) *
        regularizedHGFun 0 {1 - (generalizedAiryOrder n : ℂ)}
          ((generalizedAiryOrder n : ℂ) ^ 2 * z ^ (n + 2)) +
      (generalizedAiryOrder n : ℂ) ^ (generalizedAiryOrder n : ℂ) * z *
        regularizedHGFun 0 {1 + (generalizedAiryOrder n : ℂ)}
          ((generalizedAiryOrder n : ℂ) ^ 2 * z ^ (n + 2))) * h0

/-- For `ε^{n+2} = 1`: `B_n(εz) = ((1 + ε) B_n(z) + (1 − ε) p^{−1/2} A_n(z))/2`. -/
theorem generalizedAiryB_mul_of_pow_eq_one {n : ℕ} {ε : ℂ} (hε : ε ^ (n + 2) = 1) (z : ℂ) :
    generalizedAiryB n (ε * z) = ((1 + ε) * generalizedAiryB n z +
      (1 - ε) * ((generalizedAiryOrder n : ℂ) ^ (-(1 / 2) : ℂ) * generalizedAiryA n z)) / 2 := by
  obtain ⟨h0, h1, h2⟩ := ofReal_cpow_order (generalizedAiryOrder n)
  have hq : (generalizedAiryOrder n : ℂ) ^ (1 / 2 : ℂ) ≠ 0 :=
    (cpow_ne_zero_iff_of_exponent_ne_zero (by norm_num)).2
      (ofReal_ne_zero.2 (generalizedAiryOrder_pos n).ne')
  have hinv : ((generalizedAiryOrder n : ℂ) ^ (1 / 2 : ℂ))⁻¹ * generalizedAiryOrder n =
      (generalizedAiryOrder n : ℂ) ^ (1 / 2 : ℂ) := by
    rw [inv_mul_eq_iff_eq_mul₀ hq]
    exact h0.symm
  simp only [generalizedAiryA_def, generalizedAiryB_def, mul_pow, hε, one_mul, h1, h2,
    cpow_neg (generalizedAiryOrder n : ℂ) (1 / 2)]
  linear_combination -(1 - ε) / 2 *
    ((generalizedAiryOrder n : ℂ) ^ (-(generalizedAiryOrder n : ℂ)) *
        regularizedHGFun 0 {1 - (generalizedAiryOrder n : ℂ)}
          ((generalizedAiryOrder n : ℂ) ^ 2 * z ^ (n + 2)) -
      (generalizedAiryOrder n : ℂ) ^ (generalizedAiryOrder n : ℂ) * z *
        regularizedHGFun 0 {1 + (generalizedAiryOrder n : ℂ)}
          ((generalizedAiryOrder n : ℂ) ^ 2 * z ^ (n + 2))) * hinv

/-- **DLMF 9.13.6**: for even `n`, `A_n(−z) = p^{1/2} B_n(z)`. -/
theorem generalizedAiryA_neg_of_even {n : ℕ} (hn : Even n) (z : ℂ) :
    generalizedAiryA n (-z) =
      (generalizedAiryOrder n : ℂ) ^ (1 / 2 : ℂ) * generalizedAiryB n z := by
  rw [← neg_one_mul, generalizedAiryA_mul_of_pow_eq_one (hn.add even_two).neg_one_pow]
  ring

/-- **DLMF 9.13.7**: for even `n`, `B_n(−z) = p^{−1/2} A_n(z)`. -/
theorem generalizedAiryB_neg_of_even {n : ℕ} (hn : Even n) (z : ℂ) :
    generalizedAiryB n (-z) =
      (generalizedAiryOrder n : ℂ) ^ (-(1 / 2) : ℂ) * generalizedAiryA n z := by
  rw [← neg_one_mul, generalizedAiryB_mul_of_pow_eq_one (hn.add even_two).neg_one_pow]
  ring

/-- For `ε^{n+2} = 1`, the rotated function `z ↦ A_n(εz)` solves `w′′ = zⁿ w` (DLMF 9.13.1). -/
theorem generalizedAiryA_ode_comp_mul_left {n : ℕ} {ε : ℂ} (hε : ε ^ (n + 2) = 1) (z : ℂ) :
    deriv^[2] (fun z => generalizedAiryA n (ε * z)) z = z ^ n * generalizedAiryA n (ε * z) :=
  generalizedAiry_ode_comp_mul_left (generalizedAiryA_ode n) hε z

/-- For `ε^{n+2} = 1`, the rotated function `z ↦ B_n(εz)` solves `w′′ = zⁿ w` (DLMF 9.13.1). -/
theorem generalizedAiryB_ode_comp_mul_left {n : ℕ} {ε : ℂ} (hε : ε ^ (n + 2) = 1) (z : ℂ) :
    deriv^[2] (fun z => generalizedAiryB n (ε * z)) z = z ^ n * generalizedAiryB n (ε * z) :=
  generalizedAiry_ode_comp_mul_left (generalizedAiryB_ode n) hε z

/-- The rotation `ω = e^{2πip}` and its integer powers are `(n + 2)`-th roots of unity. -/
theorem exp_two_mul_generalizedAiryOrder_mul_pi_mul_I_zpow_pow (n : ℕ) (j : ℤ) :
    (exp (2 * (generalizedAiryOrder n * π * I)) ^ j) ^ (n + 2) = 1 := by
  have hp := generalizedAiryOrder_mul n
  rw [← exp_intCast_mul, ← exp_natCast_mul]
  refine exp_eq_one_iff.2 ⟨j, ?_⟩
  push_cast
  linear_combination (j * (2 * π * I)) * hp

/-- **Connection between rotated solutions**: `A_n(z) = c₁ A_n(ε₁z) + c₂ A_n(ε₂z)` whenever
`ε₁^{n+2} = ε₂^{n+2} = 1`, `c₁ + c₂ = 1` and `c₁ ε₁ + c₂ ε₂ = 1`. -/
theorem generalizedAiryA_eq_add_of_pow_eq_one {n : ℕ} {ε₁ ε₂ c₁ c₂ : ℂ} (h₁ : ε₁ ^ (n + 2) = 1)
    (h₂ : ε₂ ^ (n + 2) = 1) (hc : c₁ + c₂ = 1) (hcε : c₁ * ε₁ + c₂ * ε₂ = 1) (z : ℂ) :
    generalizedAiryA n z =
      c₁ * generalizedAiryA n (ε₁ * z) + c₂ * generalizedAiryA n (ε₂ * z) := by
  rw [generalizedAiryA_mul_of_pow_eq_one h₁, generalizedAiryA_mul_of_pow_eq_one h₂]
  linear_combination (-(generalizedAiryA n z +
      (generalizedAiryOrder n : ℂ) ^ (1 / 2 : ℂ) * generalizedAiryB n z) / 2) * hc -
    (generalizedAiryA n z -
      (generalizedAiryOrder n : ℂ) ^ (1 / 2 : ℂ) * generalizedAiryB n z) / 2 * hcε

/-- The two rotated values `A_n(ωz)` and `A_n(ω⁻¹z)`, `ω = e^{2πip}`, with their weights
`e^{∓πip}`, in terms of `u = e^{πip}`, `u⁻¹ = e^{−πip}`, `A_n(z)` and `B_n(z)`. -/
private theorem generalizedAiryA_rotation_pair (n : ℕ) (z : ℂ) :
    exp (-(generalizedAiryOrder n * π * I)) *
        generalizedAiryA n (exp (2 * (generalizedAiryOrder n * π * I)) * z) =
      ((exp (-(generalizedAiryOrder n * π * I)) + exp (generalizedAiryOrder n * π * I)) *
          generalizedAiryA n z +
        (exp (-(generalizedAiryOrder n * π * I)) - exp (generalizedAiryOrder n * π * I)) *
          ((generalizedAiryOrder n : ℂ) ^ (1 / 2 : ℂ) * generalizedAiryB n z)) / 2 ∧
    exp (generalizedAiryOrder n * π * I) *
        generalizedAiryA n ((exp (2 * (generalizedAiryOrder n * π * I)))⁻¹ * z) =
      ((exp (generalizedAiryOrder n * π * I) + exp (-(generalizedAiryOrder n * π * I))) *
          generalizedAiryA n z +
        (exp (generalizedAiryOrder n * π * I) - exp (-(generalizedAiryOrder n * π * I))) *
          ((generalizedAiryOrder n : ℂ) ^ (1 / 2 : ℂ) * generalizedAiryB n z)) / 2 := by
  have h₁ := exp_two_mul_generalizedAiryOrder_mul_pi_mul_I_zpow_pow n 1
  have h₂ := exp_two_mul_generalizedAiryOrder_mul_pi_mul_I_zpow_pow n (-1)
  rw [zpow_one] at h₁
  rw [zpow_neg_one] at h₂
  have hu : exp (-(generalizedAiryOrder n * π * I)) *
      exp (2 * (generalizedAiryOrder n * π * I)) = exp (generalizedAiryOrder n * π * I) := by
    rw [← exp_add]
    ring_nf
  have hv : exp (generalizedAiryOrder n * π * I) *
      (exp (2 * (generalizedAiryOrder n * π * I)))⁻¹ =
        exp (-(generalizedAiryOrder n * π * I)) := by
    rw [← exp_neg, ← exp_add]
    ring_nf
  rw [generalizedAiryA_mul_of_pow_eq_one h₁, generalizedAiryA_mul_of_pow_eq_one h₂]
  constructor
  · linear_combination (generalizedAiryA n z -
      (generalizedAiryOrder n : ℂ) ^ (1 / 2 : ℂ) * generalizedAiryB n z) / 2 * hu
  · linear_combination (generalizedAiryA n z -
      (generalizedAiryOrder n : ℂ) ^ (1 / 2 : ℂ) * generalizedAiryB n z) / 2 * hv

/-- With `ω = e^{2πip}`: `e^{−πip} A_n(ωz) + e^{πip} A_n(ω⁻¹z) = 2 cos(pπ) A_n(z)`. -/
theorem generalizedAiryA_add_rotations_eq_cos_mul (n : ℕ) (z : ℂ) :
    exp (-(generalizedAiryOrder n * π * I)) *
        generalizedAiryA n (exp (2 * (generalizedAiryOrder n * π * I)) * z) +
      exp (generalizedAiryOrder n * π * I) *
        generalizedAiryA n ((exp (2 * (generalizedAiryOrder n * π * I)))⁻¹ * z) =
      2 * cos (generalizedAiryOrder n * π) * generalizedAiryA n z := by
  obtain ⟨h₁, h₂⟩ := generalizedAiryA_rotation_pair n z
  rw [h₁, h₂, two_cos, neg_mul]
  ring

/-- With `ω = e^{2πip}`:
`e^{−πip} A_n(ωz) − e^{πip} A_n(ω⁻¹z) = −2i sin(pπ) p^{1/2} B_n(z)`. -/
theorem generalizedAiryA_sub_rotations_eq_sin_mul_generalizedAiryB (n : ℕ) (z : ℂ) :
    exp (-(generalizedAiryOrder n * π * I)) *
        generalizedAiryA n (exp (2 * (generalizedAiryOrder n * π * I)) * z) -
      exp (generalizedAiryOrder n * π * I) *
        generalizedAiryA n ((exp (2 * (generalizedAiryOrder n * π * I)))⁻¹ * z) =
      -(2 * I * sin (generalizedAiryOrder n * π) *
        ((generalizedAiryOrder n : ℂ) ^ (1 / 2 : ℂ) * generalizedAiryB n z)) := by
  obtain ⟨h₁, h₂⟩ := generalizedAiryA_rotation_pair n z
  rw [h₁, h₂, mul_comm 2 I, mul_assoc I 2, two_sin, neg_mul]
  linear_combination (exp (-(generalizedAiryOrder n * π * I)) -
    exp (generalizedAiryOrder n * π * I)) *
      ((generalizedAiryOrder n : ℂ) ^ (1 / 2 : ℂ) * generalizedAiryB n z) * I_sq

/-- **Rotation formula for `A_n`**: for `n ≠ 0` and `ω = e^{2πip}`,
`A_n(z) = (e^{−πip} A_n(ωz) + e^{πip} A_n(ω⁻¹z))/(2 cos pπ)`. -/
theorem generalizedAiryA_eq_rotations {n : ℕ} (hn : n ≠ 0) (z : ℂ) :
    generalizedAiryA n z =
      (exp (-(generalizedAiryOrder n * π * I)) *
          generalizedAiryA n (exp (2 * (generalizedAiryOrder n * π * I)) * z) +
        exp (generalizedAiryOrder n * π * I) *
          generalizedAiryA n ((exp (2 * (generalizedAiryOrder n * π * I)))⁻¹ * z)) /
        (2 * cos (generalizedAiryOrder n * π)) := by
  have hp : generalizedAiryOrder n * π < π / 2 := by
    have h2 : generalizedAiryOrder n < 1 / 2 := by
      rw [generalizedAiryOrder_def]
      have : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn
      gcongr
      linarith
    nlinarith [Real.pi_pos]
  have hcos : cos (generalizedAiryOrder n * π) ≠ 0 := by
    rw [← ofReal_mul, ← ofReal_cos]
    exact ofReal_ne_zero.2 (Real.cos_pos_of_mem_Ioo
      ⟨by nlinarith [generalizedAiryOrder_pos n, Real.pi_pos], hp⟩).ne'
  rw [generalizedAiryA_add_rotations_eq_cos_mul,
    mul_div_cancel_left₀ _ (mul_ne_zero two_ne_zero hcos)]

/-- **Rotation formula for `B_n`**: with `ω = e^{2πip}`,
`B_n(z) = i (e^{−πip} A_n(ωz) − e^{πip} A_n(ω⁻¹z))/(2 p^{1/2} sin pπ)`. -/
theorem generalizedAiryB_eq_generalizedAiryA_rotations (n : ℕ) (z : ℂ) :
    generalizedAiryB n z =
      I * (exp (-(generalizedAiryOrder n * π * I)) *
          generalizedAiryA n (exp (2 * (generalizedAiryOrder n * π * I)) * z) -
        exp (generalizedAiryOrder n * π * I) *
          generalizedAiryA n ((exp (2 * (generalizedAiryOrder n * π * I)))⁻¹ * z)) /
        (2 * (generalizedAiryOrder n : ℂ) ^ (1 / 2 : ℂ) * sin (generalizedAiryOrder n * π)) := by
  have hp0 := generalizedAiryOrder_pos n
  have hsin : sin (generalizedAiryOrder n * π) ≠ 0 := by
    rw [← ofReal_mul, ← ofReal_sin]
    exact ofReal_ne_zero.2 (Real.sin_pos_of_pos_of_lt_pi (by positivity)
      (by nlinarith [generalizedAiryOrder_lt_one n, Real.pi_pos])).ne'
  have hq : (generalizedAiryOrder n : ℂ) ^ (1 / 2 : ℂ) ≠ 0 :=
    (cpow_ne_zero_iff_of_exponent_ne_zero (by norm_num)).2 (ofReal_ne_zero.2 hp0.ne')
  rw [generalizedAiryA_sub_rotations_eq_sin_mul_generalizedAiryB,
    eq_div_iff (mul_ne_zero (mul_ne_zero two_ne_zero hq) hsin)]
  linear_combination (2 * sin (generalizedAiryOrder n * π) *
    ((generalizedAiryOrder n : ℂ) ^ (1 / 2 : ℂ) * generalizedAiryB n z)) * I_sq

end TauCeti

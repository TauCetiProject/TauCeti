/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Bessel.Spherical.Basic
public import TauCeti.Analysis.SpecialFunctions.Coulomb.Wave
import TauCeti.Analysis.Complex.IteratedDeriv
import TauCeti.Analysis.SpecialFunctions.Coulomb.PowerSeries
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.LargeParameter
import TauCeti.Data.Nat.Factorial.DoubleFactorial

/-!
# The expansion of the regular Coulomb wave in spherical Bessel functions

The regular Coulomb wave has the expansion (DLMF 33.9.1)

`F_ℓ(η, z) = z ∑_{k ≥ 0} a_k j_{ℓ+k}(z)`,

which converges for every real `η` and every complex `z`. The coefficients are given by
`a_0 = (2ℓ + 1)‼ C_ℓ(η)`, `a_{-1} = 0` and the three-term recurrence (DLMF 33.9.2)

`p_{k+1} a_{k+1} - 2η a_k + p_{k-1} a_{k-1} = 0`, `p_k = k(k + 2ℓ + 1)/(2k + 2ℓ + 1)`.

The proof works with the entire functions `R_n(z) = z^{-n} j_n(z)` and `V_k(z) = z^k R_{ℓ+k}(z)`, so
that `j_{ℓ+k}(z) = z^ℓ V_k(z)`. The operator of the reduced Coulomb wave equation,
`L u = z u'' + (2ℓ + 2) u' + (z - 2η) u`, satisfies

`L V_k = p_k (V_{k-1} + V_{k+1}) - 2η V_k`.

By the recurrence the partial sums of `∑ a_k L V_k` telescope to
`p_N a_N V_{N+1} - p_{N+1} a_{N+1} V_N`, which tends to `0`: the `a_k` grow at most geometrically,
and `V_k(z)` decays like `z^k / k!`. So `∑ a_k V_k` is an entire solution of the reduced equation.
Its value at `0` is `C_ℓ(η)`, and the entire solutions are determined by their value at `0`
(`TauCeti.hasSum_coulombSeriesCoeff_of_ode`).

## Main definitions

* `TauCeti.coulombSphericalCoeff`: the coefficients `a_k`.

## Main results

* `TauCeti.coulombSphericalCoeff_one_mul`, `TauCeti.coulombSphericalCoeff_recurrence`: the
  recurrence of the coefficients (DLMF 33.9.2).
* `TauCeti.hasSum_coulombFComplex_sphericalBesselJ`, `TauCeti.hasSum_coulombF_sphericalBesselJ`: the
  expansion (DLMF 33.9.1), at complex and at real radius.

## References

* NIST Digital Library of Mathematical Functions, [§33.9(i)](https://dlmf.nist.gov/33.9.i),
  equations 33.9.1 and 33.9.2.

The definition of the coefficients and the geometric bound for them follow B. Braams, `lean-DLMF`
(<https://github.com/bjbraams/lean-DLMF>), file `DLMF/Coulomb/RhoEtaSeries/BesselExpansions.lean`,
where the expansion is proved by comparing the coefficients of the power series; the proof here is
different.
-/

public section

noncomputable section

open Complex Filter
open scoped Nat Real Topology

namespace TauCeti

/-! ### The coefficients -/

/-- The coefficients `a_k` of the expansion of `F_ℓ(η, ·)` in spherical Bessel functions
(DLMF 33.9.1–33.9.2): `a_0 = (2ℓ + 1)‼ C_ℓ(η)`, `a_1 = 2η a_0 (2ℓ + 3)/(2ℓ + 2)` and
`((k + 2)(k + 2ℓ + 3)/(2k + 2ℓ + 5)) a_{k+2} = 2η a_{k+1} - (k(k + 2ℓ + 1)/(2k + 2ℓ + 1)) a_k`. -/
def coulombSphericalCoeff (ℓ : ℕ) (η : ℝ) : ℕ → ℝ
  | 0 => (2 * ℓ + 1)‼ * coulombC ℓ η
  | 1 => 2 * η * ((2 * ℓ + 1)‼ * coulombC ℓ η) * (2 * ℓ + 3) / (2 * ℓ + 2)
  | k + 2 =>
      (2 * η * coulombSphericalCoeff ℓ η (k + 1) -
          k * (k + 2 * ℓ + 1) / (2 * k + 2 * ℓ + 1) * coulombSphericalCoeff ℓ η k) *
        (2 * k + 2 * ℓ + 5) / ((k + 2) * (k + 2 * ℓ + 3))

/-- `a_0 = (2ℓ + 1)‼ C_ℓ(η)`. -/
@[simp]
theorem coulombSphericalCoeff_zero (ℓ : ℕ) (η : ℝ) :
    coulombSphericalCoeff ℓ η 0 = (2 * ℓ + 1)‼ * coulombC ℓ η := by
  rw [coulombSphericalCoeff]

/-- `a_1 = 2η a_0 (2ℓ + 3)/(2ℓ + 2)`. -/
theorem coulombSphericalCoeff_one (ℓ : ℕ) (η : ℝ) :
    coulombSphericalCoeff ℓ η 1 =
      2 * η * coulombSphericalCoeff ℓ η 0 * (2 * ℓ + 3) / (2 * ℓ + 2) := by
  rw [coulombSphericalCoeff_zero, coulombSphericalCoeff]

/-- The three-term recurrence of the coefficients, solved for `a_{k+2}`. -/
theorem coulombSphericalCoeff_add_two (ℓ : ℕ) (η : ℝ) (k : ℕ) :
    coulombSphericalCoeff ℓ η (k + 2) =
      (2 * η * coulombSphericalCoeff ℓ η (k + 1) -
          k * (k + 2 * ℓ + 1) / (2 * k + 2 * ℓ + 1) * coulombSphericalCoeff ℓ η k) *
        (2 * k + 2 * ℓ + 5) / ((k + 2) * (k + 2 * ℓ + 3)) := by
  rw [coulombSphericalCoeff]

/-- DLMF 33.9.2 at `k = 1`, where `a_{-1} = 0`: `((2ℓ + 2)/(2ℓ + 3)) a_1 = 2η a_0`. -/
theorem coulombSphericalCoeff_one_mul (ℓ : ℕ) (η : ℝ) :
    (2 * ℓ + 2) / (2 * ℓ + 3) * coulombSphericalCoeff ℓ η 1 =
      2 * η * coulombSphericalCoeff ℓ η 0 := by
  rw [coulombSphericalCoeff_one]
  field_simp

/-- **The recurrence of the coefficients** (DLMF 33.9.2):
`p_{k+2} a_{k+2} - 2η a_{k+1} + p_k a_k = 0` with `p_k = k(k + 2ℓ + 1)/(2k + 2ℓ + 1)`. -/
theorem coulombSphericalCoeff_recurrence (ℓ : ℕ) (η : ℝ) (k : ℕ) :
    (k + 2) * (k + 2 * ℓ + 3) / (2 * k + 2 * ℓ + 5) * coulombSphericalCoeff ℓ η (k + 2) -
        2 * η * coulombSphericalCoeff ℓ η (k + 1) +
      k * (k + 2 * ℓ + 1) / (2 * k + 2 * ℓ + 1) * coulombSphericalCoeff ℓ η k = 0 := by
  rw [coulombSphericalCoeff_add_two]
  field_simp
  ring

/-- The weights `p_k = k(k + 2ℓ + 1)/(2k + 2ℓ + 1)` of the recurrence. -/
private def coulombSphericalWeight (ℓ k : ℕ) : ℝ := k * (k + 2 * ℓ + 1) / (2 * k + 2 * ℓ + 1)

private theorem coulombSphericalWeight_nonneg (ℓ k : ℕ) : 0 ≤ coulombSphericalWeight ℓ k := by
  rw [coulombSphericalWeight]
  positivity

private theorem coulombSphericalWeight_le (ℓ k : ℕ) : coulombSphericalWeight ℓ k ≤ 2 ^ k := by
  have hk : (k : ℝ) ≤ 2 ^ k := by exact_mod_cast k.lt_two_pow_self.le
  refine le_trans ?_ hk
  rw [coulombSphericalWeight, div_le_iff₀ (by positivity)]
  gcongr
  linarith [k.cast_nonneg (α := ℝ)]

/-- `p_1 a_1 = 2η a_0`. -/
private theorem coulombSphericalWeight_one_mul (ℓ : ℕ) (η : ℝ) :
    coulombSphericalWeight ℓ 1 * coulombSphericalCoeff ℓ η 1 =
      2 * η * coulombSphericalCoeff ℓ η 0 := by
  rw [← coulombSphericalCoeff_one_mul, coulombSphericalWeight]
  push_cast
  ring

/-- `p_{k+2} a_{k+2} + p_k a_k = 2η a_{k+1}`. -/
private theorem coulombSphericalWeight_add_two_mul (ℓ : ℕ) (η : ℝ) (k : ℕ) :
    coulombSphericalWeight ℓ (k + 2) * coulombSphericalCoeff ℓ η (k + 2) +
        coulombSphericalWeight ℓ k * coulombSphericalCoeff ℓ η k =
      2 * η * coulombSphericalCoeff ℓ η (k + 1) := by
  have h := coulombSphericalCoeff_recurrence ℓ η k
  simp only [coulombSphericalWeight]
  push_cast
  rw [show ((k : ℝ) + 2) * (k + 2 + 2 * ℓ + 1) / (2 * (k + 2) + 2 * ℓ + 1) =
    (k + 2) * (k + 2 * ℓ + 3) / (2 * k + 2 * ℓ + 5) by ring]
  linear_combination h

/-- The weights with index at least `1` are at least `2/3`. -/
private theorem two_thirds_le_coulombSphericalWeight (ℓ k : ℕ) :
    2 / 3 ≤ coulombSphericalWeight ℓ (k + 1) := by
  rw [coulombSphericalWeight, le_div_iff₀ (by positivity)]
  push_cast
  nlinarith [k.cast_nonneg (α := ℝ), ℓ.cast_nonneg (α := ℝ),
    mul_nonneg (k.cast_nonneg (α := ℝ)) (ℓ.cast_nonneg (α := ℝ)), sq_nonneg (k : ℝ)]

/-- The weights increase with step `2`. -/
private theorem coulombSphericalWeight_le_add_two (ℓ k : ℕ) :
    coulombSphericalWeight ℓ k ≤ coulombSphericalWeight ℓ (k + 2) := by
  rw [coulombSphericalWeight, coulombSphericalWeight, div_le_div_iff₀ (by positivity)
    (by positivity)]
  push_cast
  -- With `m = k + 2ℓ + 1` the difference of the two sides is `2k² + 2m² + 4(k + m)`.
  have h : (0 : ℝ) ≤ 2 * k ^ 2 + 2 * (k + 2 * ℓ + 1) ^ 2 + 4 * (2 * k + 2 * ℓ + 1) := by positivity
  linear_combination h

/-- The coefficients grow at most geometrically. -/
private theorem abs_coulombSphericalCoeff_le (ℓ : ℕ) (η : ℝ) (k : ℕ) :
    |coulombSphericalCoeff ℓ η k| ≤ |coulombSphericalCoeff ℓ η 0| * (3 * |η| + 1) ^ k := by
  -- `|a| ≤ (3/2) |p a|` and `|p_{k+2} a_{k+2}| ≤ 2|η| |a_{k+1}| + p_{k+2} |a_k|`
  have hη := abs_nonneg η
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one =>
    have h := congrArg abs (coulombSphericalWeight_one_mul ℓ η)
    rw [abs_mul, abs_mul, abs_mul, abs_two, abs_of_nonneg (coulombSphericalWeight_nonneg ℓ 1)] at h
    have := mul_le_mul_of_nonneg_right (two_thirds_le_coulombSphericalWeight ℓ 0)
      (abs_nonneg (coulombSphericalCoeff ℓ η 1))
    rw [zero_add] at this
    nlinarith [abs_nonneg (coulombSphericalCoeff ℓ η 0)]
  | more k ih₀ ih₁ =>
    set A := |coulombSphericalCoeff ℓ η 0|
    set B := 3 * |η| + 1
    have hB : 3 * |η| * B + 1 ≤ B ^ 2 := by simp only [B]; nlinarith
    have hp := two_thirds_le_coulombSphericalWeight ℓ (k + 1)
    have h : coulombSphericalWeight ℓ (k + 2) * |coulombSphericalCoeff ℓ η (k + 2)| ≤
        coulombSphericalWeight ℓ (k + 2) *
          (3 * |η| * |coulombSphericalCoeff ℓ η (k + 1)| + |coulombSphericalCoeff ℓ η k|) := by
      rw [← abs_of_nonneg (coulombSphericalWeight_nonneg ℓ (k + 2)), ← abs_mul,
        eq_sub_of_add_eq (coulombSphericalWeight_add_two_mul ℓ η k),
        abs_of_nonneg (coulombSphericalWeight_nonneg ℓ (k + 2))]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_mul, abs_two, abs_of_nonneg (coulombSphericalWeight_nonneg ℓ k)]
      have h₁ : 2 * |η| * |coulombSphericalCoeff ℓ η (k + 1)| ≤
          coulombSphericalWeight ℓ (k + 2) * (3 * |η| * |coulombSphericalCoeff ℓ η (k + 1)|) := by
        nlinarith [mul_nonneg hη (abs_nonneg (coulombSphericalCoeff ℓ η (k + 1)))]
      have h₂ := mul_le_mul_of_nonneg_right (coulombSphericalWeight_le_add_two ℓ k)
        (abs_nonneg (coulombSphericalCoeff ℓ η k))
      linarith
    calc |coulombSphericalCoeff ℓ η (k + 2)|
        ≤ 3 * |η| * |coulombSphericalCoeff ℓ η (k + 1)| + |coulombSphericalCoeff ℓ η k| :=
          le_of_mul_le_mul_left h (by linarith)
      _ ≤ 3 * |η| * (A * B ^ (k + 1)) + A * B ^ k := by gcongr
      _ = A * B ^ k * (3 * |η| * B + 1) := by ring
      _ ≤ A * B ^ k * B ^ 2 := by gcongr
      _ = A * B ^ (k + 2) := by ring

/-! ### The spherical Bessel functions divided by their leading power -/

/-- The entire function `R_n(z) = z^{-n} j_n(z)`. -/
private def sphericalReduced (n : ℕ) (z : ℂ) : ℂ :=
  √π / 2 ^ (n + 1) * regularizedHGFun 0 {(n : ℂ) + 3 / 2} (-4⁻¹ * z ^ 2)

private theorem sphericalBesselJ_eq_pow_mul (n : ℕ) (z : ℂ) :
    sphericalBesselJ n z = z ^ n * sphericalReduced n z := by
  rw [sphericalBesselJ_def, sphericalReduced, show -4⁻¹ * z ^ 2 = -(z / 2) ^ 2 by ring,
    div_pow z 2 n, pow_succ (2 : ℂ) n]
  ring

/-- `R_n' = -z R_{n+1}`. -/
private theorem hasDerivAt_sphericalReduced (n : ℕ) (z : ℂ) :
    HasDerivAt (sphericalReduced n) (-z * sphericalReduced (n + 1) z) z := by
  refine ((hasDerivAt_regularizedHGFun_zero_singleton_mul_sq ((n : ℂ) + 3 / 2) (-4⁻¹) z).const_mul
    (√π / 2 ^ (n + 1) : ℂ)).congr_deriv ?_
  rw [sphericalReduced, show ((n + 1 : ℕ) : ℂ) + 3 / 2 = (n : ℂ) + 3 / 2 + 1 by push_cast; ring]
  ring

/-- `R_n + z² R_{n+2} = (2n + 3) R_{n+1}`. -/
private theorem sphericalReduced_add_sq_mul (n : ℕ) (z : ℂ) :
    sphericalReduced n z + z ^ 2 * sphericalReduced (n + 2) z =
      (2 * n + 3) * sphericalReduced (n + 1) z := by
  simp only [sphericalReduced]
  rw [regularizedHGFun_zero_singleton_eq_mul_add_mul ((n : ℂ) + 3 / 2),
    show ((n + 1 : ℕ) : ℂ) + 3 / 2 = (n : ℂ) + 3 / 2 + 1 by push_cast; ring,
    show ((n + 2 : ℕ) : ℂ) + 3 / 2 = (n : ℂ) + 3 / 2 + 2 by push_cast; ring]
  ring

/-- `(2n + 1)‼ R_n` is the function `Γ(s) ₀F₁(; s; -z²/4)` with `s = n + 3/2`. -/
private theorem doubleFactorial_mul_sphericalReduced (n : ℕ) (z : ℂ) :
    ((2 * n + 1 : ℕ)‼ : ℂ) * sphericalReduced n z =
      Gamma ((n : ℂ) + 3 / 2) * regularizedHGFun 0 {(n : ℂ) + 3 / 2} (-4⁻¹ * z ^ 2) := by
  have h := Gamma_natCast_add_one_add_half n
  rw [show (n : ℂ) + 1 + 1 / 2 = n + 3 / 2 by ring] at h
  rw [h, sphericalReduced]
  ring

/-- `|R_n(z)| ≤ e^{|z|²/4} / n!`. -/
private theorem norm_sphericalReduced_le (n : ℕ) (z : ℂ) :
    ‖sphericalReduced n z‖ ≤ Real.exp (‖z‖ ^ 2 / 4) / n ! := by
  have h := norm_Gamma_mul_regularizedHGFun_zero_singleton_le (s := (n : ℂ) + 3 / 2)
    (by simp; linarith [n.cast_nonneg (α := ℝ)]) (-4⁻¹ * z ^ 2)
  rw [← doubleFactorial_mul_sphericalReduced, norm_mul, norm_natCast, norm_mul, norm_neg, norm_inv,
    norm_pow, Complex.norm_ofNat, inv_mul_eq_div] at h
  have hn : (n ! : ℝ) ≤ (2 * n + 1 : ℕ)‼ := by
    have h₁ := Nat.factorial_le_doubleFactorial_two_mul_sub_one (n + 1)
    exact_mod_cast (Nat.factorial_le n.le_succ).trans h₁
  rw [le_div_iff₀' (by positivity)]
  exact (mul_le_mul_of_nonneg_right hn (norm_nonneg _)).trans h

/-! ### The reduced Coulomb operator on the terms of the expansion -/

/-- The entire function `V_k(z) = z^k R_{ℓ+k}(z)`, so that `j_{ℓ+k}(z) = z^ℓ V_k(z)`. -/
private def coulombSphericalTerm (ℓ k : ℕ) (z : ℂ) : ℂ := z ^ k * sphericalReduced (ℓ + k) z

/-- `V_k' = k z^{k-1} R_{ℓ+k} - z^{k+1} R_{ℓ+k+1}`. -/
private theorem hasDerivAt_coulombSphericalTerm (ℓ k : ℕ) (z : ℂ) :
    HasDerivAt (coulombSphericalTerm ℓ k)
      (k * z ^ (k - 1) * sphericalReduced (ℓ + k) z -
        z ^ (k + 1) * sphericalReduced (ℓ + k + 1) z) z :=
  ((hasDerivAt_pow k z).mul (hasDerivAt_sphericalReduced (ℓ + k) z)).congr_deriv (by ring)

private theorem deriv_deriv_coulombSphericalTerm (ℓ k : ℕ) (z : ℂ) :
    deriv (deriv (coulombSphericalTerm ℓ k)) z =
      k * ((k - 1 : ℕ) * z ^ (k - 1 - 1) * sphericalReduced (ℓ + k) z -
          z ^ (k - 1) * z * sphericalReduced (ℓ + k + 1) z) -
        ((k + 1) * z ^ k * sphericalReduced (ℓ + k + 1) z -
          z ^ (k + 1) * z * sphericalReduced (ℓ + k + 2) z) := by
  rw [funext fun w ↦ (hasDerivAt_coulombSphericalTerm ℓ k w).deriv]
  have h₁ := ((hasDerivAt_pow (k - 1) z).const_mul (k : ℂ)).mul
    (hasDerivAt_sphericalReduced (ℓ + k) z)
  have h₂ := (hasDerivAt_pow (k + 1) z).mul (hasDerivAt_sphericalReduced (ℓ + k + 1) z)
  refine ((h₁.sub h₂).congr_deriv ?_).deriv
  rw [Nat.add_sub_cancel]
  push_cast
  ring

/-- The operator `u ↦ z u'' + (2ℓ + 2) u' + (z - 2η) u` of the reduced Coulomb wave equation. -/
private def coulombOperator (ℓ : ℕ) (η : ℝ) (u : ℂ → ℂ) (z : ℂ) : ℂ :=
  z * deriv (deriv u) z + (2 * ℓ + 2) * deriv u z + (z - 2 * η) * u z

/-- `L V_0 = -2η V_0`. -/
private theorem coulombOperator_term_zero (ℓ : ℕ) (η : ℝ) (z : ℂ) :
    coulombOperator ℓ η (coulombSphericalTerm ℓ 0) z = -2 * η * coulombSphericalTerm ℓ 0 z := by
  rw [coulombOperator, deriv_deriv_coulombSphericalTerm,
    (hasDerivAt_coulombSphericalTerm ℓ 0 z).deriv, coulombSphericalTerm]
  have h := sphericalReduced_add_sq_mul ℓ z
  simp only [add_zero, Nat.cast_zero, pow_zero, zero_add, pow_one, zero_mul, one_mul]
  linear_combination z * h

/-- `L V_{k+1} = p_{k+1} (V_k + V_{k+2}) - 2η V_{k+1}`. -/
private theorem coulombOperator_term_succ (ℓ : ℕ) (η : ℝ) (k : ℕ) (z : ℂ) :
    coulombOperator ℓ η (coulombSphericalTerm ℓ (k + 1)) z =
      coulombSphericalWeight ℓ (k + 1) *
          (coulombSphericalTerm ℓ k z + coulombSphericalTerm ℓ (k + 2) z) -
        2 * η * coulombSphericalTerm ℓ (k + 1) z := by
  have h₁ := sphericalReduced_add_sq_mul (ℓ + k) z
  have h₂ := sphericalReduced_add_sq_mul (ℓ + k + 1) z
  have hk : z * ((k : ℂ) * z ^ (k - 1)) = k * z ^ k := by
    rcases k with _ | k
    · simp
    · rw [Nat.add_sub_cancel, pow_succ]; ring
  have hw : (coulombSphericalWeight ℓ (k + 1) : ℂ) * (2 * (ℓ + k) + 3) =
      (k + 1) * (k + 2 * ℓ + 2) := by
    have h : coulombSphericalWeight ℓ (k + 1) * (2 * (ℓ + k) + 3) = (k + 1) * (k + 2 * ℓ + 2) := by
      rw [coulombSphericalWeight]
      push_cast
      field_simp
      ring
    exact_mod_cast h
  rw [coulombOperator, deriv_deriv_coulombSphericalTerm,
    (hasDerivAt_coulombSphericalTerm ℓ (k + 1) z).deriv]
  simp only [coulombSphericalTerm, Nat.add_sub_cancel, ← add_assoc] at h₁ h₂ ⊢
  push_cast at h₁ h₂ ⊢
  linear_combination (k + 1) * sphericalReduced (ℓ + k + 1) z * hk + z ^ (k + 2) * h₂ -
    coulombSphericalWeight ℓ (k + 1) * z ^ k * h₁ - z ^ k * sphericalReduced (ℓ + k + 1) z * hw

/-- The partial sums of `∑ a_k L V_k` telescope. -/
private theorem sum_range_mul_coulombOperator (ℓ : ℕ) (η : ℝ) (z : ℂ) (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1),
        (coulombSphericalCoeff ℓ η k : ℂ) * coulombOperator ℓ η (coulombSphericalTerm ℓ k) z =
      coulombSphericalWeight ℓ N * coulombSphericalCoeff ℓ η N * coulombSphericalTerm ℓ (N + 1) z -
        coulombSphericalWeight ℓ (N + 1) * coulombSphericalCoeff ℓ η (N + 1) *
          coulombSphericalTerm ℓ N z := by
  induction N with
  | zero =>
    have h := congrArg ((↑) : ℝ → ℂ) (coulombSphericalWeight_one_mul ℓ η)
    push_cast at h
    rw [zero_add, Finset.sum_range_one, coulombOperator_term_zero,
      show coulombSphericalWeight ℓ 0 = 0 by simp [coulombSphericalWeight], ofReal_zero]
    linear_combination coulombSphericalTerm ℓ 0 z * h
  | succ N ih =>
    have h := congrArg ((↑) : ℝ → ℂ) (coulombSphericalWeight_add_two_mul ℓ η N)
    push_cast at h
    rw [Finset.sum_range_succ, ih, coulombOperator_term_succ]
    linear_combination coulombSphericalTerm ℓ (N + 1) z * h

/-! ### Convergence -/

private theorem norm_coulombSphericalTerm_le (ℓ k : ℕ) {r : ℝ} {z : ℂ} (hz : ‖z‖ ≤ r) :
    ‖coulombSphericalTerm ℓ k z‖ ≤ Real.exp (r ^ 2 / 4) * (r ^ k / k !) := by
  have hr : 0 ≤ r := (norm_nonneg z).trans hz
  rw [coulombSphericalTerm, norm_mul, norm_pow]
  calc ‖z‖ ^ k * ‖sphericalReduced (ℓ + k) z‖
      ≤ r ^ k * (Real.exp (r ^ 2 / 4) / k !) := by
        gcongr
        refine (norm_sphericalReduced_le _ _).trans ?_
        gcongr
        exact Nat.le_add_left k ℓ
    _ = _ := by ring

/-- The bound `|a_0| e^{r²/4} ((3|η| + 1) r)^k / k!` for `a_k V_k` on the disc of radius `r`. -/
private theorem norm_coeff_mul_coulombSphericalTerm_le (ℓ : ℕ) (η : ℝ) (k : ℕ) {r : ℝ} {z : ℂ}
    (hz : ‖z‖ ≤ r) :
    ‖(coulombSphericalCoeff ℓ η k : ℂ) * coulombSphericalTerm ℓ k z‖ ≤
      |coulombSphericalCoeff ℓ η 0| * Real.exp (r ^ 2 / 4) * (((3 * |η| + 1) * r) ^ k / k !) := by
  rw [norm_mul, norm_real, Real.norm_eq_abs]
  refine (mul_le_mul (abs_coulombSphericalCoeff_le ℓ η k) (norm_coulombSphericalTerm_le ℓ k hz)
    (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [mul_pow (3 * |η| + 1)]
  ring

/-- The entire function `∑ a_k V_k`. -/
private def coulombSphericalSum (ℓ : ℕ) (η : ℝ) (z : ℂ) : ℂ :=
  ∑' k, (coulombSphericalCoeff ℓ η k : ℂ) * coulombSphericalTerm ℓ k z

private theorem differentiable_coulombSphericalTerm (ℓ k : ℕ) :
    Differentiable ℂ (coulombSphericalTerm ℓ k) :=
  fun z ↦ (hasDerivAt_coulombSphericalTerm ℓ k z).differentiableAt

private theorem differentiable_coulombSphericalSum (ℓ : ℕ) (η : ℝ) :
    Differentiable ℂ (coulombSphericalSum ℓ η) := fun z ↦
  (differentiableOn_tsum_of_summable_norm (U := Metric.ball 0 (‖z‖ + 1))
    ((Real.summable_pow_div_factorial _).mul_left _)
    (fun k ↦ ((differentiable_coulombSphericalTerm ℓ k).const_mul _).differentiableOn)
    Metric.isOpen_ball fun k _ hw ↦ norm_coeff_mul_coulombSphericalTerm_le ℓ η k
      (mem_ball_zero_iff.1 hw).le).differentiableAt
    (Metric.isOpen_ball.mem_nhds (by simp))

/-- The series `∑ a_k V_k` can be differentiated termwise. -/
private theorem hasSum_iteratedDeriv_coulombSphericalTerm (ℓ : ℕ) (η : ℝ) (n : ℕ) (z : ℂ) :
    HasSum
      (fun k ↦ (coulombSphericalCoeff ℓ η k : ℂ) * iteratedDeriv n (coulombSphericalTerm ℓ k) z)
      (iteratedDeriv n (coulombSphericalSum ℓ η) z) := by
  have h := hasSum_iteratedDeriv_of_summable_norm (U := Metric.ball 0 (‖z‖ + 1))
    ((Real.summable_pow_div_factorial _).mul_left _)
    (fun k ↦ ((differentiable_coulombSphericalTerm ℓ k).const_mul
      (coulombSphericalCoeff ℓ η k : ℂ)).differentiableOn)
    Metric.isOpen_ball (fun k _ hw ↦ norm_coeff_mul_coulombSphericalTerm_le ℓ η k
      (mem_ball_zero_iff.1 hw).le) n (z := z) (by simp)
  have hS : coulombSphericalSum ℓ η =
      fun w ↦ ∑' k, (coulombSphericalCoeff ℓ η k : ℂ) * coulombSphericalTerm ℓ k w :=
    funext fun w ↦ by rw [coulombSphericalSum]
  simpa only [iteratedDeriv_const_mul_field, hS] using h

/-- `∑ a_k V_k` solves the reduced Coulomb wave equation. -/
private theorem coulombOperator_coulombSphericalSum (ℓ : ℕ) (η : ℝ) (z : ℂ) :
    coulombOperator ℓ η (coulombSphericalSum ℓ η) z = 0 := by
  have h₀ := hasSum_iteratedDeriv_coulombSphericalTerm ℓ η 0 z
  have h₁ := hasSum_iteratedDeriv_coulombSphericalTerm ℓ η 1 z
  have h₂ := hasSum_iteratedDeriv_coulombSphericalTerm ℓ η 2 z
  simp only [iteratedDeriv_zero, iteratedDeriv_succ] at h₀ h₁ h₂
  have hsum : HasSum (fun k ↦ (coulombSphericalCoeff ℓ η k : ℂ) *
      coulombOperator ℓ η (coulombSphericalTerm ℓ k) z)
      (coulombOperator ℓ η (coulombSphericalSum ℓ η) z) :=
    (((h₂.mul_left z).add (h₁.mul_left (2 * ℓ + 2 : ℂ))).add (h₀.mul_left (z - 2 * η))).congr_fun
      fun k ↦ by rw [coulombOperator]; ring
  have hlim := (hsum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).congr
    (sum_range_mul_coulombOperator ℓ η z)
  refine tendsto_nhds_unique hlim ?_
  -- both terms of the telescoped sum are at most a constant times `(2(3|η| + 1)|z|)^N / N!`
  set A := |coulombSphericalCoeff ℓ η 0|
  set B := 3 * |η| + 1
  set r := ‖z‖
  have : 0 ≤ B := by positivity
  have : 0 ≤ r := norm_nonneg z
  have hq (N : ℕ) : ‖(coulombSphericalWeight ℓ N * coulombSphericalCoeff ℓ η N : ℂ)‖ ≤
      2 ^ N * (A * B ^ N) := by
    rw [norm_mul, norm_real, norm_real, Real.norm_of_nonneg (coulombSphericalWeight_nonneg ℓ N),
      Real.norm_eq_abs]
    exact mul_le_mul (coulombSphericalWeight_le ℓ N) (abs_coulombSphericalCoeff_le ℓ η N)
      (abs_nonneg _) (by positivity)
  have hbound := (Real.summable_pow_div_factorial (2 * B * r)).tendsto_atTop_zero.const_mul
    (A * Real.exp (r ^ 2 / 4) * (r + 2 * B))
  rw [mul_zero] at hbound
  refine squeeze_zero_norm (fun N ↦ (norm_sub_le _ _).trans ?_) hbound
  rw [norm_mul, norm_mul (_ * _)]
  have hN : r ^ (N + 1) / (N + 1)! ≤ r * (r ^ N / N !) := by
    rw [pow_succ', mul_div_assoc]
    gcongr
    exact N.le_succ
  calc _ ≤ 2 ^ N * (A * B ^ N) * (Real.exp (r ^ 2 / 4) * (r * (r ^ N / N !))) +
        2 ^ (N + 1) * (A * B ^ (N + 1)) * (Real.exp (r ^ 2 / 4) * (r ^ N / N !)) := by
        gcongr
        · exact hq N
        · exact (norm_coulombSphericalTerm_le ℓ (N + 1) le_rfl).trans (by gcongr)
        · exact hq (N + 1)
        · exact norm_coulombSphericalTerm_le ℓ N le_rfl
    _ = _ := by
        rw [mul_pow, mul_pow]
        ring

private theorem coulombSphericalSum_zero (ℓ : ℕ) (η : ℝ) :
    coulombSphericalSum ℓ η 0 = coulombC ℓ η := by
  have hΓ : Gamma ((ℓ : ℂ) + 3 / 2) ≠ 0 :=
    Gamma_ne_zero_of_re_pos (by simp only [add_re, natCast_re, div_ofNat_re, re_ofNat]; positivity)
  have hR : ((2 * ℓ + 1 : ℕ)‼ : ℂ) * sphericalReduced ℓ 0 = 1 := by
    rw [doubleFactorial_mul_sphericalReduced]
    simp [regularizedHGFun_zero, hΓ]
  rw [coulombSphericalSum, tsum_eq_single 0 fun k hk ↦ by simp [coulombSphericalTerm, hk],
    coulombSphericalTerm, pow_zero, one_mul, add_zero, coulombSphericalCoeff_zero, ofReal_mul,
    ofReal_natCast]
  linear_combination coulombC ℓ η * hR

/-- `∑ a_k V_k` is `C_ℓ(η)` times the reduced regular Coulomb wave. -/
private theorem coulombSphericalSum_eq (ℓ : ℕ) (η : ℝ) (z : ℂ) :
    coulombSphericalSum ℓ η z = coulombC ℓ η * coulombFReduced ℓ η z := by
  have hC : (coulombC ℓ η : ℂ) ≠ 0 := ofReal_ne_zero.2 (coulombC_ne_zero ℓ η)
  have h := hasSum_coulombSeriesCoeff_of_ode (ℓ := ℓ) (η := η)
    (u := fun w ↦ (coulombC ℓ η : ℂ)⁻¹ * coulombSphericalSum ℓ η w)
    ((differentiable_coulombSphericalSum ℓ η).const_mul _)
    (by rw [coulombSphericalSum_zero, inv_mul_cancel₀ hC]) (fun w ↦ by
      have hw := coulombOperator_coulombSphericalSum ℓ η w
      rw [coulombOperator] at hw
      simp only [deriv_const_mul_field']
      linear_combination (coulombC ℓ η : ℂ)⁻¹ * hw) z
  rw [← h.unique (hasSum_coulombFReduced ℓ η z), mul_inv_cancel_left₀ hC]

/-! ### The expansion -/

/-- **The expansion of the regular Coulomb wave in spherical Bessel functions** (DLMF 33.9.1), at
complex radius: `F_ℓ(η, z) = z ∑_{k ≥ 0} a_k j_{ℓ+k}(z)` for every real `η` and every complex `z`.
-/
theorem hasSum_coulombFComplex_sphericalBesselJ (ℓ : ℕ) (η : ℝ) (z : ℂ) :
    HasSum (fun k : ℕ ↦ z * (coulombSphericalCoeff ℓ η k : ℂ) * sphericalBesselJ (ℓ + k) z)
      (coulombFComplex ℓ η z) := by
  have h := (hasSum_iteratedDeriv_coulombSphericalTerm ℓ η 0 z).mul_left (z ^ (ℓ + 1))
  simp only [iteratedDeriv_zero] at h
  rw [coulombFComplex_eq_mul_coulombFReduced, mul_right_comm, ← coulombSphericalSum_eq, mul_comm]
  refine h.congr_fun fun k ↦ ?_
  rw [sphericalBesselJ_eq_pow_mul, coulombSphericalTerm]
  ring

/-- **The expansion of the regular Coulomb wave in spherical Bessel functions** (DLMF 33.9.1):
`F_ℓ(η, ρ) = ρ ∑_{k ≥ 0} a_k j_{ℓ+k}(ρ)` for all real `η` and `ρ`. -/
theorem hasSum_coulombF_sphericalBesselJ (ℓ : ℕ) (η ρ : ℝ) :
    HasSum (fun k : ℕ ↦
        (ρ : ℂ) * (coulombSphericalCoeff ℓ η k : ℂ) * sphericalBesselJ (ℓ + k) ρ)
      (coulombF ℓ η ρ) := by
  rw [← coulombFComplex_ofReal]
  exact hasSum_coulombFComplex_sphericalBesselJ ℓ η ρ

end TauCeti

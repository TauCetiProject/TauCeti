/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Algebra.Polynomial.Eval.AlgebraMap
import TauCeti.Analysis.Asymptotics.TruncatedPowerSeries
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Topology.Algebra.Field

/-!
# The symmetric Baker--Campbell--Hausdorff formula to third order

In a complete normed algebra `𝔸` over `ℝ` or `ℂ` (more generally, over a nontrivially normed
field with continuous `ℚ`-scalar multiplication), the symmetric product of exponentials satisfies

`exp (t/2 • A) * exp (t • B) * exp (t/2 • A) = exp (t • (A + B) + t ^ 3 • D) + O(t ^ 5)`

as `t → 0`, with `D = -[A, [A, B]] / 24 + [B, [B, A]] / 12` and `[X, Y] = X * Y - Y * X`. This is
the third-order symmetric Baker--Campbell--Hausdorff formula behind the Strang splitting: the
terms of even degree cancel, so the local error of the symmetric splitting is of order three.

The proof truncates each exponential after its terms of degree four. The truncations are
polynomials in `t` with coefficients in `𝔸`, evaluated at the central element `algebraMap t`;
their product differs from the truncation of the right-hand side by a polynomial divisible by
`X ^ 5`, which is a finite coefficient computation. The truncation errors are `O(t ^ 5)` by the
Taylor estimate for the exponential.

## Main results

* `TauCeti.exp_strang_sub_exp_isBigO`: the symmetric Baker--Campbell--Hausdorff formula to third
  order.

## References

* E. Hairer, C. Lubich and G. Wanner, *Geometric Numerical Integration*, 2nd ed., Springer, 2006,
  Section III.4.2, equations (4.14)–(4.15), pp. 86–87.
* Adapted from the user project `lean-NASC` (https://github.com/bjbraams/lean-NASC), file
  `NASC/StiffAndGeometric/GeometricIntegration.lean`, theorem
  `NASC.strang_exp_sub_corrected_exp_isBigO`.
-/

public section

noncomputable section

open Asymptotics Filter Polynomial Topology NormedSpace
open scoped Nat

namespace TauCeti

section Algebraic

variable {𝕂 𝔸 : Type*} [Field 𝕂] [Ring 𝔸] [Algebra 𝕂 𝔸]

variable (𝕂) in
/-- The truncation `1 + P + P ^ 2 / 2 + P ^ 3 / 6 + P ^ 4 / 24` of the exponential series. -/
private def expTrunc {R : Type*} [Ring R] [Module 𝕂 R] (P : R) : R :=
  1 + P + (2⁻¹ : 𝕂) • P ^ 2 + (6⁻¹ : 𝕂) • P ^ 3 + (24⁻¹ : 𝕂) • P ^ 4

variable (𝕂) in
/-- The cubic correction `-[A, [A, B]] / 24 + [B, [B, A]] / 12` of the symmetric
Baker--Campbell--Hausdorff formula. -/
private def strangCorrection (A B : 𝔸) : 𝔸 :=
  -(1 / 24 : 𝕂) • (A * (A * B - B * A) - (A * B - B * A) * A) +
    (1 / 12 : 𝕂) • (B * (B * A - A * B) - (B * A - A * B) * B)

variable (𝕂) in
/-- The difference between the product of the truncated exponential polynomials of the three
factors and the truncated exponential polynomial of the corrected exponent. -/
private def strangDefect (A B : 𝔸) : 𝔸[X] :=
  expTrunc 𝕂 (monomial 1 ((1 / 2 : 𝕂) • A)) * expTrunc 𝕂 (monomial 1 B) *
      expTrunc 𝕂 (monomial 1 ((1 / 2 : 𝕂) • A)) -
    expTrunc 𝕂 (monomial 1 (A + B) + monomial 3 (strangCorrection 𝕂 A B))

/-- The coefficients of degree below four of `strangDefect` vanish. -/
private theorem coeff_strangDefect_of_lt_four [CharZero 𝕂] (A B : 𝔸) {d : ℕ} (hd : d < 4) :
    (strangDefect 𝕂 A B).coeff d = 0 := by
  interval_cases d <;>
    simp only [strangDefect, expTrunc, strangCorrection, coeff_sub, coeff_add,
      AddMonoidAlgebra.coeff_smul_apply, pow_succ, pow_zero, one_mul, coeff_one, coeff_monomial,
      coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
      Finset.sum_range_zero] <;>
    norm_num <;>
    simp only [sub_eq_add_neg, add_mul, mul_add, neg_mul, mul_neg, smul_add, smul_neg,
      smul_mul_assoc, smul_smul, mul_assoc] <;>
    module

/-- The coefficient of degree four of `strangDefect` vanishes. -/
private theorem coeff_strangDefect_four [CharZero 𝕂] (A B : 𝔸) :
    (strangDefect 𝕂 A B).coeff 4 = 0 := by
  simp only [strangDefect, expTrunc, strangCorrection, coeff_sub, coeff_add,
    AddMonoidAlgebra.coeff_smul_apply, pow_succ, pow_zero, one_mul, coeff_one, coeff_monomial,
    coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
    Finset.sum_range_zero]
  norm_num
  simp only [sub_eq_add_neg, add_mul, mul_add, neg_mul, mul_neg, smul_add, smul_neg,
    smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
  module

/-- `X ^ 5` divides `strangDefect`: the two truncations agree in every degree below five. -/
private theorem X_pow_five_dvd_strangDefect [CharZero 𝕂] (A B : 𝔸) : X ^ 5 ∣ strangDefect 𝕂 A B :=
  X_pow_dvd_iff.mpr fun _ hd ↦ (Nat.lt_succ_iff_lt_or_eq.mp hd).elim
    (coeff_strangDefect_of_lt_four A B) fun h ↦ h ▸ coeff_strangDefect_four A B

/-- Evaluation at `algebraMap 𝕂 𝔸 t` sends the monomial `a X ^ n` to `t ^ n • a`. -/
private theorem evalAlgebraMapRingHom_monomial (t : 𝕂) (n : ℕ) (a : 𝔸) :
    evalAlgebraMapRingHom 𝔸 t (monomial n a) = t ^ n • a := by
  rw [evalAlgebraMapRingHom_apply, eval_monomial, ← map_pow, ← Algebra.commutes, ← Algebra.smul_def]

/-- Evaluation at `algebraMap 𝕂 𝔸 t` commutes with the truncated exponential. -/
private theorem evalAlgebraMapRingHom_expTrunc (t : 𝕂) (P : 𝔸[X]) :
    evalAlgebraMapRingHom 𝔸 t (expTrunc 𝕂 P) = expTrunc 𝕂 (evalAlgebraMapRingHom 𝔸 t P) := by
  have h (c : 𝕂) (Q : 𝔸[X]) :
      evalAlgebraMapRingHom 𝔸 t (c • Q) = c • evalAlgebraMapRingHom 𝔸 t Q := by
    simp only [evalAlgebraMapRingHom_apply, eval_smul]
  simp only [expTrunc, map_add, map_one, map_pow, h]

end Algebraic

/-- The evaluation of a fixed polynomial at `algebraMap 𝕂 𝔸 t` is continuous in `t`. -/
private theorem continuous_evalAlgebraMapRingHom {𝕂 𝔸 : Type*} [NormedField 𝕂]
    [SeminormedRing 𝔸] [NormedAlgebra 𝕂 𝔸] (P : 𝔸[X]) :
    Continuous fun t : 𝕂 ↦ evalAlgebraMapRingHom 𝔸 t P := by
  simp only [evalAlgebraMapRingHom_apply]
  exact P.continuous.comp (continuous_algebraMap 𝕂 𝔸)

variable {𝕂 𝔸 : Type*} [NontriviallyNormedField 𝕂] [NormedRing 𝔸] [NormedAlgebra 𝕂 𝔸]

/-- The exponential of a polynomial without constant term, evaluated at `algebraMap 𝕂 𝔸 t`,
agrees with the evaluation of its truncated exponential polynomial up to `O(t ^ 5)`. -/
private theorem isBigO_exp_evalAlgebraMapRingHom_sub [ContinuousSMul ℚ 𝕂] [CompleteSpace 𝔸]
    (P : 𝔸[X]) (hP : P.coeff 0 = 0) :
    (fun t : 𝕂 ↦ exp (evalAlgebraMapRingHom 𝔸 t P) - evalAlgebraMapRingHom 𝔸 t (expTrunc 𝕂 P))
      =O[𝓝 0] fun t ↦ t ^ 5 := by
  let _ : CharZero 𝕂 := DivisionRing.charZero_of_continuousSMul_rat
  have h1 : (fun t : 𝕂 ↦ evalAlgebraMapRingHom 𝔸 t P) =O[𝓝 0] fun t ↦ t ^ 1 := by
    simpa only [evalAlgebraMapRingHom_apply] using
      isBigO_eval_algebraMap_of_X_pow_dvd (𝕂 := 𝕂) (by rwa [pow_one, X_dvd_iff])
  refine ((isBigO_exp_comp_sub_sum_range 𝕂 ?_ 5).trans (h1.norm_left.pow 5)).congr
    (fun t ↦ ?_) fun t ↦ by rw [← pow_mul]
  · exact h1.trans_tendsto ((continuous_pow 1).tendsto' 0 0 (by simp))
  · rw [evalAlgebraMapRingHom_expTrunc]
    simp [expTrunc, Finset.sum_range_succ, Nat.factorial]

/-- **The symmetric Baker--Campbell--Hausdorff formula to third order.** In a complete normed
algebra over `ℝ` or `ℂ` (or any nontrivially normed field with continuous `ℚ`-scalar
multiplication), `exp (t/2 • A) * exp (t • B) * exp (t/2 • A) = exp (t • (A + B) + t ^ 3 • D) +
O(t ^ 5)` as `t → 0`, with `D = -[A, [A, B]] / 24 + [B, [B, A]] / 12`. -/
theorem exp_strang_sub_exp_isBigO [ContinuousSMul ℚ 𝕂] [CompleteSpace 𝔸] (A B : 𝔸) :
    (fun t : 𝕂 ↦ exp ((t / 2) • A) * exp (t • B) * exp ((t / 2) • A) -
        exp (t • (A + B) + t ^ 3 • (-(1 / 24 : 𝕂) • (A * (A * B - B * A) - (A * B - B * A) * A) +
          (1 / 12 : 𝕂) • (B * (B * A - A * B) - (B * A - A * B) * B)))) =O[𝓝 0]
      fun t ↦ t ^ 5 := by
  let _ : CharZero 𝕂 := DivisionRing.charZero_of_continuousSMul_rat
  have hO1 (P : 𝔸[X]) : (fun t : 𝕂 ↦ evalAlgebraMapRingHom 𝔸 t P) =O[𝓝 0] fun _ ↦ (1 : 𝕂) :=
    (continuous_evalAlgebraMapRingHom P).continuousAt.tendsto.isBigO_one 𝕂
  have hexpO1 (P : 𝔸[X]) :
      (fun t : 𝕂 ↦ exp (evalAlgebraMapRingHom 𝔸 t P)) =O[𝓝 0] fun _ ↦ (1 : 𝕂) :=
    ((exp_analytic (𝕂 := 𝕂) (evalAlgebraMapRingHom 𝔸 (0 : 𝕂) P)).continuousAt.comp
      (f := fun t : 𝕂 ↦ evalAlgebraMapRingHom 𝔸 t P)
      (continuous_evalAlgebraMapRingHom P).continuousAt).tendsto.isBigO_one 𝕂
  set P : 𝔸[X] := monomial 1 ((1 / 2 : 𝕂) • A)
  set Q : 𝔸[X] := monomial 1 B
  set S : 𝔸[X] := monomial 1 (A + B) + monomial 3 (strangCorrection 𝕂 A B)
  have hP := isBigO_exp_evalAlgebraMapRingHom_sub (𝕂 := 𝕂) P (by simp [P, coeff_monomial])
  have hQ := isBigO_exp_evalAlgebraMapRingHom_sub (𝕂 := 𝕂) Q (by simp [Q, coeff_monomial])
  have hS := isBigO_exp_evalAlgebraMapRingHom_sub (𝕂 := 𝕂) S (by simp [S, coeff_monomial])
  -- the product of the three exponentials agrees with the product of the truncations
  have h₁ := hP.mul ((hexpO1 Q).mul (hexpO1 P))
  have h₂ := ((hO1 (expTrunc 𝕂 P)).mul hQ).mul (hexpO1 P)
  have h₃ := ((hO1 (expTrunc 𝕂 P)).mul (hO1 (expTrunc 𝕂 Q))).mul hP
  simp only [mul_one, one_mul] at h₁ h₂ h₃
  have h₄ := isBigO_eval_algebraMap_of_X_pow_dvd (𝕂 := 𝕂) (X_pow_five_dvd_strangDefect (𝕂 := 𝕂) A B)
  refine ((((h₁.add h₂).add h₃).add h₄).sub hS).congr (fun t ↦ ?_) fun t ↦ by ring
  have eP : evalAlgebraMapRingHom 𝔸 t P = (t / 2) • A := by
    rw [evalAlgebraMapRingHom_monomial, pow_one, smul_smul, mul_one_div]
  have eQ : evalAlgebraMapRingHom 𝔸 t Q = t • B := by rw [evalAlgebraMapRingHom_monomial, pow_one]
  have eS : evalAlgebraMapRingHom 𝔸 t S = t • (A + B) + t ^ 3 • strangCorrection 𝕂 A B := by
    rw [map_add, evalAlgebraMapRingHom_monomial, evalAlgebraMapRingHom_monomial, pow_one]
  rw [← evalAlgebraMapRingHom_apply 𝔸, strangDefect, map_sub, map_mul, map_mul, ← eP, ← eQ]
  simp only [strangCorrection] at eS
  rw [← eS]
  noncomm_ring

end TauCeti

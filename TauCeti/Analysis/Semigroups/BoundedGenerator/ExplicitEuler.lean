/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Semigroups.BoundedGenerator.Basic
public import TauCeti.Analysis.Semigroups.LaxEquivalence.Basic
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Semigroups.SchemeBounds

/-!
# The explicit Euler scheme for a bounded generator

For a bounded operator `A` on a real Banach space `X`, the semigroup
`StronglyContinuousSemigroup.ofBounded A`, `t ↦ exp (t • A)`, solves the linear evolution
equation `u' = A u`. The explicit Euler scheme replaces one step `exp (τ • A)` of the exact
evolution by its linearisation `1 + τ • A`. This file shows that this scheme fits the abstract
Lax–Richtmyer theory of `TauCeti.IsStableScheme`, `TauCeti.IsConsistentScheme` and
`TauCeti.IsConvergentScheme`, with explicit constants:

* the powers satisfy `‖(1 + τ • A) ^ n‖ ≤ exp (‖A‖ T)` whenever `n τ ≤ T`, as a perturbation of
  size `O(τ)` of the identity (`TauCeti.Semigroups.norm_add_pow_le`);
* the one-step error along an exact orbit is of second order in the step,
  `‖(1 + τ • A - exp (τ • A)) (exp (t • A) x)‖ ≤ ‖A‖² / 2 · exp (‖A‖ (τ + t)) ‖x‖ τ²`;
* hence the global error after `n` steps with `n τ ≤ T` is of first order,
  `‖(1 + τ • A) ^ n x - exp (n τ • A) x‖ ≤ ‖A‖² / 2 · T τ · exp (‖A‖ (τ + 2 T)) ‖x‖`
  (by `TauCeti.Semigroups.norm_pow_apply_sub_le`), and the scheme converges.

## Main results

* `ContinuousLinearMap.norm_one_add_smul_pow_le`: the power bound `exp (‖A‖ T)`.
* `ContinuousLinearMap.isStableScheme_one_add_smul`: explicit Euler is stable at every horizon.
* `ContinuousLinearMap.norm_one_add_smul_sub_ofBounded_le`: the operator norm of the one-step
  error `1 + τ • A - exp (τ • A)` is at most `‖A‖² τ² / 2 · exp (‖A‖ τ)`.
* `ContinuousLinearMap.norm_one_add_smul_apply_sub_ofBounded_apply_le`: the one-step error along
  the orbit of `x`.
* `ContinuousLinearMap.norm_one_add_smul_pow_apply_sub_ofBounded_apply_le`: the first-order global
  error bound.
* `ContinuousLinearMap.isConsistentScheme_ofBounded_one_add_smul` and
  `ContinuousLinearMap.isConvergentScheme_ofBounded_one_add_smul`: explicit Euler is consistent
  with `ofBounded A`, with every initial value in the dense set, and converges to it.

## References

* L. N. Trefethen, *Finite Difference and Spectral Methods for Ordinary and Partial Differential
  Equations*, 1996, §4.2, Theorems 4.1–4.3.
* P. D. Lax and R. D. Richtmyer, *Survey of the stability of linear finite difference equations*,
  Comm. Pure Appl. Math. 9 (1956), 267–293.
-/

public section

open NormedSpace
open scoped NNReal

namespace ContinuousLinearMap

open TauCeti TauCeti.Semigroups TauCeti.Semigroups.StronglyContinuousSemigroup

section Seminormed

variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

/-- **Power bound for explicit Euler.** If `n * τ ≤ T`, then `‖(1 + τ • A) ^ n‖ ≤ exp (‖A‖ T)`.
The step `1 + τ • A` is a perturbation of size `‖A‖ τ` of the identity, whose powers have norm at
most one. -/
theorem norm_one_add_smul_pow_le (A : X →L[ℝ] X) {τ T : ℝ≥0} {n : ℕ}
    (hn : (n : ℝ≥0) * τ ≤ T) : ‖(1 + (τ : ℝ) • A) ^ n‖ ≤ Real.exp (‖A‖ * T) := by
  have hone : ‖(1 : X →L[ℝ] X)‖ ≤ 1 := norm_id_le
  rcases eq_zero_or_pos τ with rfl | hτ
  · simpa only [NNReal.coe_zero, zero_smul, add_zero, one_pow] using
      hone.trans (Real.one_le_exp (by positivity))
  simpa only [one_mul] using norm_add_pow_le (fun _ ↦ (1 : X →L[ℝ] X))
    (fun τ' : ℝ≥0 ↦ (τ' : ℝ) • A) (K := 1) (L := ‖A‖)
    (fun _ _ _ m _ ↦ by simpa only [one_pow] using hone)
    (fun τ' _ _ ↦ by rw [norm_smul, NNReal.norm_eq, mul_comm]) hτ le_rfl hn

/-- **Explicit Euler is stable.** For every bounded operator `A`, the scheme `τ ↦ 1 + τ • A` is
stable at every horizon `T`, with the power bound `exp (‖A‖ T)`. -/
@[simp]
theorem isStableScheme_one_add_smul (A : X →L[ℝ] X) (T : ℝ≥0) :
    IsStableScheme (fun τ : ℝ≥0 ↦ 1 + (τ : ℝ) • A) T :=
  isStableScheme_iff.mpr ⟨1, one_pos, Real.exp (‖A‖ * T), fun _ _ _ _ hn ↦
    A.norm_one_add_smul_pow_le hn⟩

end Seminormed

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- **The one-step error of explicit Euler.** The operator `1 + τ • A` differs from the exact step
`exp (τ • A)` by at most `‖A‖ ^ 2 / 2 * τ ^ 2 * exp (‖A‖ τ)` in operator norm. -/
theorem norm_one_add_smul_sub_ofBounded_le (A : X →L[ℝ] X) (τ : ℝ≥0) :
    ‖1 + (τ : ℝ) • A - ofBounded A τ‖ ≤ ‖A‖ ^ 2 / 2 * (τ : ℝ) ^ 2 * Real.exp (‖A‖ * τ) := by
  let +nondep : NormedAlgebra ℚ (X →L[ℝ] X) := .restrictScalars ℚ ℝ _
  have hneg : 1 + (τ : ℝ) • A - exp ((τ : ℝ) • A) = -(exp ((τ : ℝ) • A) - 1 - (τ : ℝ) • A) := by
    abel
  rw [ofBounded_apply, hneg, norm_neg]
  refine (TauCeti.norm_exp_sub_one_sub_id_le _).trans_eq ?_
  rw [norm_smul, NNReal.norm_eq]
  ring_nf

/-- **The local error of explicit Euler along an exact orbit.** One explicit Euler step from the
exact solution `exp (t • A) x` misses the exact step by at most
`‖A‖ ^ 2 / 2 * exp (‖A‖ (τ + t)) * ‖x‖ * τ ^ 2`: the scheme is consistent of order one. -/
theorem norm_one_add_smul_apply_sub_ofBounded_apply_le (A : X →L[ℝ] X) (τ t : ℝ≥0) (x : X) :
    ‖(1 + (τ : ℝ) • A) (ofBounded A t x) - ofBounded A τ (ofBounded A t x)‖ ≤
      ‖A‖ ^ 2 / 2 * Real.exp (‖A‖ * (τ + t)) * ‖x‖ * (τ : ℝ) ^ 2 := by
  have horbit : ‖ofBounded A t x‖ ≤ Real.exp (‖A‖ * t) * ‖x‖ := by
    refine ((ofBounded A t).le_opNorm x).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg x))
    simpa only [ofBounded_apply, NNReal.norm_eq] using
      TauCeti.norm_exp_smul_le norm_id_le A (t : ℝ)
  rw [← sub_apply]
  calc ‖(1 + (τ : ℝ) • A - ofBounded A τ) (ofBounded A t x)‖
      ≤ ‖1 + (τ : ℝ) • A - ofBounded A τ‖ * ‖ofBounded A t x‖ := le_opNorm _ _
    _ ≤ (‖A‖ ^ 2 / 2 * (τ : ℝ) ^ 2 * Real.exp (‖A‖ * τ)) * (Real.exp (‖A‖ * t) * ‖x‖) := by
        gcongr
        exact A.norm_one_add_smul_sub_ofBounded_le τ
    _ = ‖A‖ ^ 2 / 2 * Real.exp (‖A‖ * (τ + t)) * ‖x‖ * (τ : ℝ) ^ 2 := by
        rw [mul_add, Real.exp_add]
        ring

/-- **The global error of explicit Euler is of first order.** After `n` steps of size `τ` with
`n * τ ≤ T`, explicit Euler differs from the exact solution `exp (n τ • A) x` by at most
`‖A‖ ^ 2 / 2 * T * τ * exp (‖A‖ (τ + 2 T)) * ‖x‖`. -/
theorem norm_one_add_smul_pow_apply_sub_ofBounded_apply_le (A : X →L[ℝ] X) {τ T : ℝ≥0} {n : ℕ}
    (hn : (n : ℝ≥0) * τ ≤ T) (x : X) :
    ‖((1 + (τ : ℝ) • A) ^ n) x - ofBounded A ((n : ℝ≥0) * τ) x‖ ≤
      ‖A‖ ^ 2 / 2 * T * τ * Real.exp (‖A‖ * (τ + 2 * T)) * ‖x‖ := by
  rcases eq_zero_or_pos τ with rfl | hτ
  · simp
  -- The global error bound with power bound `exp (‖A‖ T)`, order `p = 1`, and steps `τ' ≤ τ`.
  have h := norm_pow_apply_sub_le (ofBounded A) (fun τ' : ℝ≥0 ↦ 1 + (τ' : ℝ) • A) (τ₀ := τ)
    (K := Real.exp (‖A‖ * T)) (c := ‖A‖ ^ 2 / 2 * Real.exp (‖A‖ * (τ + T)) * ‖x‖) (p := 1)
    (fun _ _ _ _ hm ↦ A.norm_one_add_smul_pow_le hm)
    (fun τ' _ hτ' t ht ↦ by
      refine (A.norm_one_add_smul_apply_sub_ofBounded_apply_le τ' t x).trans ?_
      rw [show (1 : ℝ) + 1 = (2 : ℕ) by norm_num, Real.rpow_natCast]
      gcongr)
    hτ le_rfl hn
  rw [Real.rpow_one] at h
  refine h.trans_eq ?_
  rw [show ‖A‖ * (τ + 2 * T) = ‖A‖ * T + ‖A‖ * (τ + T) by ring, Real.exp_add]
  ring

/-- **Explicit Euler is consistent.** For every bounded operator `A`, the scheme `τ ↦ 1 + τ • A`
is consistent with `ofBounded A` at every horizon `T`, with every initial value in the dense set:
its one-step error along exact orbits is `O(τ ^ 2)`. -/
@[simp]
theorem isConsistentScheme_ofBounded_one_add_smul (A : X →L[ℝ] X) (T : ℝ≥0) :
    IsConsistentScheme (ofBounded A) (fun τ : ℝ≥0 ↦ 1 + (τ : ℝ) • A) T := by
  refine isConsistentScheme_iff.mpr ⟨Set.univ, dense_univ, fun x _ ε hε ↦ ?_⟩
  -- For `τ ≤ 1` and `t ≤ T` the one-step error is at most `M * τ ^ 2`.
  set M := ‖A‖ ^ 2 / 2 * Real.exp (‖A‖ * (1 + T)) * ‖x‖ with hM
  have hM₀ : 0 ≤ M := by positivity
  refine ⟨min 1 (ε / (M + 1)).toNNReal, lt_min one_pos (Real.toNNReal_pos.mpr (by positivity)),
    fun τ _ hτδ t ht ↦ ?_⟩
  have hτ₁ : (τ : ℝ) ≤ 1 := by exact_mod_cast (hτδ.trans_le (min_le_left _ _)).le
  have hτε : (τ : ℝ) < ε / (M + 1) :=
    Real.lt_toNNReal_iff_coe_lt.mp (hτδ.trans_le (min_le_right _ _))
  have hMτ : M * τ ≤ ε := by
    calc M * τ ≤ (M + 1) * (ε / (M + 1)) := by gcongr; linarith
      _ = ε := by field_simp
  calc ‖(1 + (τ : ℝ) • A) (ofBounded A t x) - ofBounded A τ (ofBounded A t x)‖
      ≤ ‖A‖ ^ 2 / 2 * Real.exp (‖A‖ * (τ + t)) * ‖x‖ * (τ : ℝ) ^ 2 :=
        A.norm_one_add_smul_apply_sub_ofBounded_apply_le τ t x
    _ ≤ M * (τ : ℝ) ^ 2 := by
        rw [hM]
        gcongr
    _ = (M * τ) * τ := by ring
    _ ≤ ε * τ := by gcongr

/-- **Explicit Euler converges.** On a Banach space, for every bounded operator `A`, the iterates
`(1 + τ • A) ^ n x` converge to `exp (t • A) x` as `τ → 0` and `n τ → t`, at every horizon `T`.
This is the Lax equivalence theorem applied to the stable and consistent explicit Euler scheme. -/
@[simp]
theorem isConvergentScheme_ofBounded_one_add_smul (A : X →L[ℝ] X) (T : ℝ≥0) :
    IsConvergentScheme (ofBounded A) (fun τ : ℝ≥0 ↦ 1 + (τ : ℝ) • A) T :=
  (A.isStableScheme_one_add_smul T).isConvergentScheme
    (A.isConsistentScheme_ofBounded_one_add_smul T)

end ContinuousLinearMap

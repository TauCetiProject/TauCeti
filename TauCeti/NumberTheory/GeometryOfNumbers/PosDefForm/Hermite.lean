/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.NumberTheory.GeometryOfNumbers.PosDefForm.Minimum
import Mathlib.Algebra.Order.Round
import TauCeti.LinearAlgebra.Matrix.Condensation

/-!
# Hermite's inequality for positive definite real forms

A positive definite real form `A` of rank `n` satisfies Hermite's inequality

```text
min A ≤ (4 / 3) ^ ((n - 1) / 2) · (det A) ^ (1 / n),
```

so the Hermite invariant `min A / (det A) ^ (1 / n)` is bounded on the forms of a fixed rank, and
the bound is attained in rank two by `A₂ = [[2, 1], [1, 2]]`, of minimum `2` and determinant `3`.
This file proves it first with the powers cleared, as
`3 ^ (n choose 2) · (min A) ^ n ≤ 4 ^ (n choose 2) · det A`.

The proof is Hermite's induction on the rank, as for the integral forms of
`LinearMap.BilinForm.exists_ne_zero_three_pow_mul_pow_le_four_pow_mul_det`, with the integrality
dropped. A minimal vector is primitive, so it is the first column of a matrix of `GL_n(ℤ)`, and
acting by that matrix gives a form `B` whose corner entry `μ = B₀₀` is the minimum
(`TauCeti.PosDefForm.exists_actGL_apply_eq_minimum`). Chiò's
condensation `C(y, z) = μ B(y, z) - B(y, e₀) B(e₀, z)` on the remaining coordinates is `μ` times
the form induced on the projection orthogonal to `e₀`; it is positive definite and
`μ · det C = μⁿ · det B` (`Matrix.mul_det_condensation_eq_pow_mul_det`). Completing the square,
`μ B(t e₀ + y) = (μ t + B(e₀, y))² + C(y)`, and choosing for `t` a nearest integer to
`-B(e₀, y) / μ` shows `3 μ² ≤ 4 C(y)` at every nonzero integer vector `y`. The inductive
hypothesis applied to `C` then bounds `μ`.

## Main results

* `TauCeti.PosDefForm.three_pow_mul_minimum_pow_le`: Hermite's inequality with the powers cleared.
* `TauCeti.PosDefForm.minimum_le_rpow_mul_det_rpow`: Hermite's inequality.
* `TauCeti.PosDefForm.exists_minimum_eq_rpow_mul_det_rpow_fin_two`: the inequality is sharp in
  rank two.

## References

* C. Hermite, *Extraits de lettres de M. Ch. Hermite à M. Jacobi sur différents objets de la
  théorie des nombres*, J. Reine Angew. Math. 40 (1850), 261–315.
* J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, Chapter 1, §1.5.
* J. Martinet, *Perfect Lattices in Euclidean Spaces*, Grundlehren 327, Springer, 2003, §2.2.
-/

public section

open Matrix

namespace TauCeti

namespace PosDefForm

variable {n : ℕ}

/-! ### Chiò's condensation of a form -/

/-- Chiò's condensation `μ B(y, z) - B(y, e₀) B(e₀, z)`, `μ = B₀₀`, of a form at its first basis
vector, on the remaining coordinates. -/
private noncomputable def condensation (B : PosDefForm (n + 1)) : Matrix (Fin n) (Fin n) ℝ :=
  of fun i j ↦ B.val 0 0 * B.val i.succ j.succ - B.val i.succ 0 * B.val 0 j.succ

/-- Completing the square along the first basis vector:
`μ B(t e₀ + y) = (μ t + B(e₀, y))² + C(y)`. -/
private theorem mul_eval_cons (B : PosDefForm (n + 1)) (t : ℝ) (y : Fin n → ℝ) :
    B.val 0 0 * B.eval (Fin.cons t y) =
      (B.val 0 0 * t + ∑ j, B.val 0 j.succ * y j) ^ 2 + y ⬝ᵥ (condensation B *ᵥ y) := by
  have hs (i : Fin n) : B.val i.succ 0 = B.val 0 i.succ := B.prop.isHermitian.isSymm.apply _ _
  simp only [eval_apply, dotProduct, mulVec, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
    condensation, of_apply, hs, sq, Finset.mul_sum, Finset.sum_mul, Finset.sum_add_distrib,
    sub_mul, mul_sub, Finset.sum_sub_distrib, add_mul, mul_add]
  simp only [mul_comm, mul_assoc, mul_left_comm]
  ring

/-- The condensation of a positive definite form is positive definite: at `y ≠ 0` it is `μ` times
the value of the form at `t e₀ + y` for `t = -B(e₀, y) / μ`. -/
private theorem posDef_condensation (B : PosDefForm (n + 1)) : (condensation B).PosDef := by
  refine .of_dotProduct_mulVec_pos (IsHermitian.ext fun i j ↦ ?_) fun y hy ↦ ?_
  · have hB := B.prop.isHermitian.isSymm
    simp only [condensation, of_apply, star_trivial, hB.apply i.succ j.succ, hB.apply 0 j.succ,
      hB.apply i.succ 0]
    ring
  · have hμ := B.prop.diag_pos (i := 0)
    set s := ∑ j, B.val 0 j.succ * y j
    have hne : (Fin.cons (-s / B.val 0 0) y : Fin (n + 1) → ℝ) ≠ 0 := fun h ↦
      hy (funext fun i ↦ by simpa using congrFun h i.succ)
    have h := B.mul_eval_cons (-s / B.val 0 0) y
    rw [mul_div_cancel₀ _ hμ.ne', neg_add_cancel, sq, zero_mul, zero_add] at h
    rw [star_trivial, ← h]
    exact mul_pos hμ (B.eval_pos hne)

/-- **The minimality step.** If the corner entry `μ = B₀₀` is the minimum of `B`, then the
condensation satisfies `3 μ² ≤ 4 C(y)` at every nonzero integer vector `y`: for `t` a nearest
integer to `-B(e₀, y) / μ`, the nonzero integer vector `t e₀ + y` has value at least `μ`, while
`(μ t + B(e₀, y))² ≤ μ² / 4`. -/
private theorem three_mul_sq_le_four_mul_condensation (B : PosDefForm (n + 1))
    (hB : B.val 0 0 = B.minimum) {y : Fin n → ℤ} (hy : y ≠ 0) :
    3 * B.val 0 0 ^ 2 ≤ 4 * (intCast y ⬝ᵥ (condensation B *ᵥ intCast y)) := by
  have hμ := B.prop.diag_pos (i := 0)
  set μ := B.val 0 0
  set s := ∑ j, B.val 0 j.succ * intCast y j
  set t := round (-s / μ)
  have hx : (Fin.cons t y : Fin (n + 1) → ℤ) ≠ 0 := fun h ↦
    hy (funext fun i ↦ by simpa using congrFun h i.succ)
  have hcast : intCast (Fin.cons t y : Fin (n + 1) → ℤ) = Fin.cons (t : ℝ) (intCast y) := by
    ext i
    cases i using Fin.cases <;> simp
  have hmin := B.minimum_le_eval hx
  rw [hcast, ← hB] at hmin
  have h := B.mul_eval_cons t (intCast y)
  -- The square is at most `μ² / 4` because `t` is within `1 / 2` of `-s / μ`.
  have hd : |-s / μ - t| ≤ 1 / 2 := abs_sub_round _
  have hsq : (μ * t + s) ^ 2 = μ ^ 2 * (-s / μ - t) ^ 2 := by
    field_simp
    ring
  have hd2 : (-s / μ - t) ^ 2 ≤ 1 / 4 := by
    nlinarith [abs_nonneg (-s / μ - t), sq_abs (-s / μ - t)]
  nlinarith [mul_le_mul_of_nonneg_left hmin hμ.le, mul_le_mul_of_nonneg_left hd2 (sq_nonneg μ)]

/-! ### Hermite's inequality -/

/-- The arithmetic closing the inductive step of Hermite's inequality: if
`(3 μ²)ⁿ ≤ (4 m)ⁿ`, the bound `3 ^ c · mⁿ ≤ 4 ^ c · D'` holds in rank `n`, and
`μ · D' = μⁿ · D`, then `3 ^ (c + n) · μ ^ (n + 1) ≤ 4 ^ (c + n) · D`. -/
private theorem three_pow_mul_pow_succ_le {μ m D D' : ℝ} {n c : ℕ} (hμ : 0 < μ)
    (hm : (3 * μ ^ 2) ^ n ≤ (4 * m) ^ n) (hD' : 3 ^ c * m ^ n ≤ 4 ^ c * D')
    (hD : μ * D' = μ ^ n * D) :
    3 ^ (c + n) * μ ^ (n + 1) ≤ 4 ^ (c + n) * D := by
  refine le_of_mul_le_mul_left ?_ (pow_pos hμ n)
  calc μ ^ n * (3 ^ (c + n) * μ ^ (n + 1)) = 3 ^ c * (3 * μ ^ 2) ^ n * μ := by ring
    _ ≤ 3 ^ c * (4 * m) ^ n * μ := by gcongr
    _ = 4 ^ n * (3 ^ c * m ^ n) * μ := by ring
    _ ≤ 4 ^ n * (4 ^ c * D') * μ := by gcongr
    _ = 4 ^ n * 4 ^ c * (μ * D') := by ring
    _ = μ ^ n * (4 ^ (c + n) * D) := by rw [hD]; ring

/-- **Hermite's inequality, without roots.** A positive definite real form of rank `n` satisfies
`3 ^ (n choose 2) · (min A)ⁿ ≤ 4 ^ (n choose 2) · det A`. -/
theorem three_pow_mul_minimum_pow_le (A : PosDefForm n) :
    3 ^ n.choose 2 * A.minimum ^ n ≤ 4 ^ n.choose 2 * A.val.det := by
  induction n with
  | zero => simp
  | succ n ih =>
    -- Replace `A` by a congruent form `B` whose corner entry `μ` is the minimum.
    obtain ⟨U, hU⟩ := A.exists_actGL_apply_eq_minimum 0
    rw [← minimum_actGL A U, ← det_actGL U A]
    rw [← minimum_actGL A U] at hU
    set B := actGL U A
    have hμ := B.prop.diag_pos (i := 0)
    -- Apply the inductive hypothesis to the condensation `C`.
    let C : PosDefForm n := ⟨condensation B, B.posDef_condensation⟩
    have hdet : B.val 0 0 * C.val.det = B.val 0 0 ^ n * B.val.det :=
      mul_det_condensation_eq_pow_mul_det B.val
    have hm : (3 * B.val 0 0 ^ 2) ^ n ≤ (4 * C.minimum) ^ n := by
      rcases n.eq_zero_or_pos with rfl | hn
      · simp
      have : NeZero n := ⟨hn.ne'⟩
      refine pow_le_pow_left₀ (by positivity) ?_ n
      have hle : 3 * B.val 0 0 ^ 2 / 4 ≤ C.minimum := C.le_minimum_iff.2 fun y hy ↦ by
        have := B.three_mul_sq_le_four_mul_condensation hU hy
        rw [eval_apply]
        linarith
      linarith
    rw [← hU, Nat.choose_succ_succ', Nat.choose_one_right, add_comm n]
    exact three_pow_mul_pow_succ_le hμ hm (ih C) hdet

/-- **Hermite's inequality.** A positive definite real form of rank `n` satisfies
`min A ≤ (4 / 3) ^ ((n - 1) / 2) · (det A) ^ (1 / n)`. In rank zero both sides are degenerate:
the minimum is `0` and the right side is positive. -/
theorem minimum_le_rpow_mul_det_rpow (A : PosDefForm n) :
    A.minimum ≤ (4 / 3 : ℝ) ^ (((n : ℝ) - 1) / 2) * A.val.det ^ (1 / (n : ℝ)) := by
  have hdet := A.prop.det_pos
  rcases n.eq_zero_or_pos with rfl | hn
  · rw [minimum_fin_zero]
    positivity
  refine le_of_pow_le_pow_left₀ hn.ne' (by positivity) ?_
  have hexp : ((n : ℝ) - 1) / 2 * n = (n.choose 2 : ℕ) := by
    rw [Nat.cast_choose_two]
    ring
  rw [mul_pow, ← Real.rpow_mul_natCast (by norm_num), ← Real.rpow_mul_natCast hdet.le, hexp,
    one_div_mul_cancel (Nat.cast_ne_zero.mpr hn.ne'), Real.rpow_one, Real.rpow_natCast, div_pow,
    div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm]
  exact A.three_pow_mul_minimum_pow_le

/-- **Hermite's inequality is sharp in rank two:** some form of rank two satisfies
`min A = (4 / 3) ^ (1 / 2) · (det A) ^ (1 / 2)`, the case `n = 2` of
`TauCeti.PosDefForm.minimum_le_rpow_mul_det_rpow` with equality. The form is
`A₂ = [[2, 1], [1, 2]]`, of minimum `2` and determinant `3`. -/
theorem exists_minimum_eq_rpow_mul_det_rpow_fin_two :
    ∃ A : PosDefForm 2, A.minimum = (4 / 3 : ℝ) ^ ((1 : ℝ) / 2) * A.val.det ^ ((1 : ℝ) / 2) := by
  have hpos : (!![2, 1; 1, 2] : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
    refine .of_dotProduct_mulVec_pos (IsHermitian.ext fun i j ↦ ?_) fun x hx ↦ ?_
    · fin_cases i <;> fin_cases j <;> simp
    · have h : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
        simpa [funext_iff, Fin.forall_fin_two, imp_iff_not_or] using hx
      simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, cons_val', cons_val_zero,
        cons_val_one, empty_val', cons_val_fin_one, of_apply]
      rcases h with h | h
      · nlinarith [sq_pos_of_ne_zero h, sq_nonneg (x 0 + x 1), sq_nonneg (x 1)]
      · nlinarith [sq_pos_of_ne_zero h, sq_nonneg (x 0 + x 1), sq_nonneg (x 0)]
  let A : PosDefForm 2 := ⟨_, hpos⟩
  have hdet : A.val.det = 3 := by
    simp only [A, det_fin_two_of]
    norm_num
  have hmin : A.minimum = 2 := by
    refine le_antisymm ?_ (A.le_minimum_iff.2 fun x hx ↦ ?_)
    · have := A.minimum_le_eval (x := Pi.single 0 1) (by simp)
      simpa [A, eval_apply, dotProduct, mulVec, Fin.sum_univ_two, intCast_apply] using this
    · have h : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
        simpa [funext_iff, Fin.forall_fin_two, imp_iff_not_or] using hx
      have hk : 1 ≤ x 0 ^ 2 + x 0 * x 1 + x 1 ^ 2 := by
        rcases h with h | h
        · nlinarith [sq_pos_of_ne_zero h, sq_nonneg (x 0 + x 1), sq_nonneg (x 1)]
        · nlinarith [sq_pos_of_ne_zero h, sq_nonneg (x 0 + x 1), sq_nonneg (x 0)]
      have hk' : (1 : ℝ) ≤ (x 0 : ℝ) ^ 2 + x 0 * x 1 + (x 1 : ℝ) ^ 2 := by exact_mod_cast hk
      simp only [A, eval_apply, dotProduct, mulVec, Fin.sum_univ_two, intCast_apply]
      simp
      nlinarith
  refine ⟨A, ?_⟩
  rw [hmin, hdet]
  norm_num
  rw [← Real.mul_rpow (by norm_num) (by norm_num)]
  norm_num

end PosDefForm

end TauCeti

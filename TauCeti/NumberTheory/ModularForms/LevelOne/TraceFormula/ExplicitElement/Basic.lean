/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Conj.Act
public import TauCeti.NumberTheory.ModularForms.LevelOne.TraceFormula.MatrixModule
import Mathlib.Tactic.LinearCombination

/-!
# Popa–Zagier's explicit Hecke element

Popa and Zagier prove the Eichler–Selberg trace formula with an explicit element of
`ℛₙ = ℚ[ℳₙ]` (written `Tₙ` with a tilde in their paper), given by their eq. (15) as
`T₁ - T₂ - T₃ - T₄` with
* `T₁ = ⟨a - d ≤ -b ≤ c; 0 ≤ c < a⟩`,
* `T₂ = ⟨-b ≤ a - d ≤ c; b < d ≤ 0⟩`,
* `T₃ = ⟨0 ≤ a - d ≤ c ≤ -b; a ≤ 0 < c⟩`,
* `T₄ = ⟨0 ≤ a - d ≤ -b ≤ c; d ≤ 0 < -b⟩`.

Here `⟨#⟩` is the sum of the classes of the integral matrices `M = (a b; c d)` of determinant `n`
satisfying the inequalities `#`, written in two lines (separated here by `;`), each counted with a
coefficient `c(M)` fixed by the inequalities of the first line that are equalities for `M`: it is
`1` if there are none, `1/2` if there is one, and `1/4`, `1/3` or `1/6` if there are two and they
are independent (`A ≤ B`, `C ≤ D`), overlapping (`A ≤ B`, `A ≤ C`) or nested (`A ≤ B ≤ C`).
Popa and Zagier represent classes by matrices with `c ≥ 0`. Every matrix occurring in (15) has
`c > 0`, or `c = 0 < a`, so at most one of the representatives `±M` of a class occurs, and the
coefficient of the class of `M` is the sum of the weights of `M` and `-M`.

## Main definitions

* `TauCeti.PopaZagier.weight M`: twelve times the coefficient of `M` in (15);
  `TauCeti.PopaZagier.weight₁`, ..., `TauCeti.PopaZagier.weight₄`: the same for `T₁`, ..., `T₄`.
* `TauCeti.TraceFormulaMatrixModule.popaZagierElement k n`: Popa–Zagier's element of `k[ℳₙ]`,
  for a division ring `k`.

## Main results

* `TauCeti.PopaZagier.det_pos_of_weight_ne_zero`, `TauCeti.PopaZagier.abs_le_of_weight_ne_zero`:
  every matrix occurring in (15) has positive determinant `n` and entries at most `2n` in absolute
  value, so only finitely many occur for each `n` (Popa–Zagier, Lemma 4(a)).
* `TauCeti.PopaZagier.finite_support_weight_traceDetFiber`: in particular only finitely many
  matrices of a given trace and determinant have nonzero weight.
* `TauCeti.PopaZagier.finsum_weight_traceDetFiber_eq_zero_of_det_nonpos`: the weights of the
  matrices of a given trace and nonpositive determinant sum to zero.
* `TauCeti.PopaZagier.abs_le_of_weightᵢ_ne_zero`: the same bound for a matrix of nonzero weight
  in any one of the four sums `T₁`, ..., `T₄`.
* `TauCeti.PopaZagier.weight_neg_eq_zero`: with Popa–Zagier's representatives, `c > 0` or
  `c = 0 < a`, the matrix `-M` has weight zero, so `simp` computes coefficients as `weight M / 12`.
* `TauCeti.PopaZagier.weight_upperTriangular`, `TauCeti.PopaZagier.sum_Ico_weight_upperTriangular`:
  the weight of an upper-triangular matrix `(a b; 0 d)` with `0 < a` and its sum over `0 ≤ b < d`.
* `TauCeti.PopaZagier.weight₂_eq_weight₁`: `T₂ = T₁·U`, where `U = T S = (1 -1; 1 0)`.
* `TauCeti.PopaZagier.weight_smul`: the weight of eq. (15) is invariant under positive scaling.
* `TauCeti.TraceFormulaMatrixModule.abs_le_of_intCast_ne_zero`: the same bound for any integer
  weight dominated by Popa–Zagier's, cast to an additive group with one, in the shape `ofWeight`
  takes.
* `TauCeti.TraceFormulaMatrixModule.popaZagierElement_eq_inv_smul_ofWeight`: the element is `12⁻¹`
  times the element with the integer weights.
* `TauCeti.TraceFormulaMatrixModule.coeff_popaZagierElement_mk`: the coefficient of the class of
  `A` is `(weight A + weight (-A)) / 12`; it is `weight A / 12` if `c > 0` or `c = 0 < a`
  (`TauCeti.TraceFormulaMatrixModule.coeff_popaZagierElement_mk_of_pos`).

## Implementation notes

Popa and Zagier define their element by eq. (14) and prove that it equals (15) (Lemma 4(b)); we
define it by (15).

The weights are integers, twelve times Popa–Zagier's coefficients, so that identities between
them are statements of integer linear arithmetic. Their definitions are exposed (`@[expose]`) so
that other modules can unfold them in such identities and evaluate them by `decide +kernel`.

The element `popaZagierElement k n` is `12⁻¹` times the element
`TauCeti.TraceFormulaMatrixModule.ofWeight` built from the integer weight cast to `k`; when `12` is
invertible in `k`, for instance for `k = ℚ`, its coefficients are Popa–Zagier's.

## References

* A. Popa and D. Zagier, *An elementary proof of the Eichler–Selberg trace formula*,
  J. Reine Angew. Math. **762** (2020), 105–122, arXiv:1711.00327, §4.
-/

public section

open MonoidAlgebra
open scoped MatrixGroups

namespace TauCeti

namespace PopaZagier

/-! ### The weights -/

/-- Twelve times Popa–Zagier's coefficient `c(M)` for a first line `x ≤ y ≤ z`: `12`, `6` or `2`
according as none, one or both of the two (nested) inequalities are equalities, and `0` if
the line fails. -/
@[expose] def chainWeight₃ (x y z : ℤ) : ℤ :=
  if x < y ∧ y < z then 12 else if x = y ∧ y = z then 2 else if x ≤ y ∧ y ≤ z then 6 else 0

/-- Twelve times Popa–Zagier's coefficient `c(M)` for a first line `w ≤ x ≤ y ≤ z`: `12` or `6`
according as none or one of the three inequalities is an equality, `3` if the outer two are
(independent), `2` if two adjacent ones are (nested), and `0` if the line fails. The value when
all three are equalities is not covered by the rule; it does not occur in (15). -/
@[expose] def chainWeight₄ (w x y z : ℤ) : ℤ :=
  if w < x ∧ x < y ∧ y < z then 12
  else if w ≤ x ∧ x ≤ y ∧ y ≤ z then
    if w = x ∧ y = z then 3 else if w = x ∧ x = y ∨ x = y ∧ y = z then 2 else 6
  else 0

/-- A first line `x ≤ y ≤ z` of nonzero weight holds. -/
@[grind →]
theorem le_of_chainWeight₃_ne_zero {x y z : ℤ} (h : chainWeight₃ x y z ≠ 0) : x ≤ y ∧ y ≤ z := by
  unfold chainWeight₃ at h
  split_ifs at h <;> omega

/-- A first line `w ≤ x ≤ y ≤ z` of nonzero weight holds. -/
@[grind →]
theorem le_of_chainWeight₄_ne_zero {w x y z : ℤ} (h : chainWeight₄ w x y z ≠ 0) :
    w ≤ x ∧ x ≤ y ∧ y ≤ z := by
  unfold chainWeight₄ at h
  split_ifs at h <;> omega

/-- Twelve times the coefficient of `(a b; c d)` in `T₁ = ⟨a - d ≤ -b ≤ c; 0 ≤ c < a⟩`. -/
@[expose] def weight₁ (a b c d : ℤ) : ℤ :=
  if 0 ≤ c ∧ c < a then chainWeight₃ (a - d) (-b) c else 0

/-- Twelve times the coefficient of `(a b; c d)` in `T₂ = ⟨-b ≤ a - d ≤ c; b < d ≤ 0⟩`. -/
@[expose] def weight₂ (a b c d : ℤ) : ℤ :=
  if b < d ∧ d ≤ 0 then chainWeight₃ (-b) (a - d) c else 0

/-- Twelve times the coefficient of `(a b; c d)` in `T₃ = ⟨0 ≤ a - d ≤ c ≤ -b; a ≤ 0 < c⟩`. -/
@[expose] def weight₃ (a b c d : ℤ) : ℤ :=
  if a ≤ 0 ∧ 0 < c then chainWeight₄ 0 (a - d) c (-b) else 0

/-- Twelve times the coefficient of `(a b; c d)` in `T₄ = ⟨0 ≤ a - d ≤ -b ≤ c; d ≤ 0 < -b⟩`. -/
@[expose] def weight₄ (a b c d : ℤ) : ℤ :=
  if d ≤ 0 ∧ 0 < -b then chainWeight₄ 0 (a - d) (-b) c else 0

/-- Twelve times the coefficient of the matrix `M` in Popa–Zagier's eq. (15),
`T₁ - T₂ - T₃ - T₄`. -/
@[expose] def weight (M : Matrix (Fin 2) (Fin 2) ℤ) : ℤ :=
  weight₁ (M 0 0) (M 0 1) (M 1 0) (M 1 1) - weight₂ (M 0 0) (M 0 1) (M 1 0) (M 1 1) -
    weight₃ (M 0 0) (M 0 1) (M 1 0) (M 1 1) - weight₄ (M 0 0) (M 0 1) (M 1 0) (M 1 1)

/-- **`T₂ = T₁·U`**: the weight of `M = (a b; c d)` in `T₂` is the weight of
`M U⁻¹ = (-b, a + b; -d, c + d)` in `T₁`, where `U = T S = (1 -1; 1 0)`. -/
theorem weight₂_eq_weight₁ (a b c d : ℤ) : weight₂ a b c d = weight₁ (-b) (a + b) (-d) (c + d) := by
  grind [weight₁, weight₂, chainWeight₃]

/-! ### Invariance under scaling -/

section Scaling

variable {r : ℤ}

private theorem chainWeight₃_mul (hr : 0 < r) (x y z : ℤ) :
    chainWeight₃ (r * x) (r * y) (r * z) = chainWeight₃ x y z := by
  simp only [chainWeight₃, mul_lt_mul_iff_right₀ hr, mul_le_mul_iff_right₀ hr,
    mul_right_inj' hr.ne']

private theorem chainWeight₄_mul (hr : 0 < r) (w x y z : ℤ) :
    chainWeight₄ (r * w) (r * x) (r * y) (r * z) = chainWeight₄ w x y z := by
  simp only [chainWeight₄, mul_lt_mul_iff_right₀ hr, mul_le_mul_iff_right₀ hr,
    mul_right_inj' hr.ne']

private theorem chainWeight₄_zero_mul (hr : 0 < r) (x y z : ℤ) :
    chainWeight₄ 0 (r * x) (r * y) (r * z) = chainWeight₄ 0 x y z := by
  simpa using chainWeight₄_mul hr 0 x y z

private theorem weight₁_mul (hr : 0 < r) (a b c d : ℤ) :
    weight₁ (r * a) (r * b) (r * c) (r * d) = weight₁ a b c d := by
  rw [weight₁, weight₁, ← mul_sub, ← mul_neg, chainWeight₃_mul hr]
  simp only [mul_nonneg_iff_of_pos_left hr, mul_lt_mul_iff_right₀ hr]

private theorem weight₂_mul (hr : 0 < r) (a b c d : ℤ) :
    weight₂ (r * a) (r * b) (r * c) (r * d) = weight₂ a b c d := by
  rw [weight₂, weight₂, ← mul_sub, ← mul_neg, chainWeight₃_mul hr]
  simp only [mul_nonpos_iff_pos_imp_nonpos, hr, hr.le, true_implies, implies_true,
    and_true, mul_lt_mul_iff_right₀ hr]

/-- The weight of a matrix in `T₃` is invariant under scaling it by a positive integer. -/
theorem weight₃_mul (hr : 0 < r) (a b c d : ℤ) :
    weight₃ (r * a) (r * b) (r * c) (r * d) = weight₃ a b c d := by
  rw [weight₃, weight₃, ← mul_sub, ← mul_neg, chainWeight₄_zero_mul hr]
  simp only [mul_nonpos_iff_pos_imp_nonpos, hr, hr.le, true_implies, implies_true,
    and_true, mul_pos_iff_of_pos_left hr]

/-- The weight of a matrix in `T₄` is invariant under scaling it by a positive integer. -/
theorem weight₄_mul (hr : 0 < r) (a b c d : ℤ) :
    weight₄ (r * a) (r * b) (r * c) (r * d) = weight₄ a b c d := by
  rw [weight₄, weight₄, ← mul_sub, ← mul_neg, chainWeight₄_zero_mul hr]
  simp only [mul_nonpos_iff_pos_imp_nonpos, hr, hr.le, true_implies, implies_true,
    and_true, mul_pos_iff_of_pos_left hr]

/-- The coefficient `c(M)` of eq. (15) only depends on which of its linear inequalities hold and
which of them are equalities, so it is invariant under scaling `M` by a positive integer. -/
theorem weight_smul (hr : 0 < r) (M : Matrix (Fin 2) (Fin 2) ℤ) : weight (r • M) = weight M := by
  simp only [weight, Matrix.smul_apply, smul_eq_mul, weight₁_mul hr, weight₂_mul hr,
    weight₃_mul hr, weight₄_mul hr]

end Scaling

/-! ### Finiteness -/

/-- A matrix `(a b; c d)` of nonzero weight in one of the four sums of (15) satisfies the
inequalities of that sum. -/
private theorem cases_of_weightᵢ_ne_zero {a b c d : ℤ}
    (h : weight₁ a b c d ≠ 0 ∨ weight₂ a b c d ≠ 0 ∨ weight₃ a b c d ≠ 0 ∨ weight₄ a b c d ≠ 0) :
    0 ≤ c ∧ c < a ∧ a - d ≤ -b ∧ -b ≤ c ∨ b < d ∧ d ≤ 0 ∧ -b ≤ a - d ∧ a - d ≤ c ∨
      a ≤ 0 ∧ 0 < c ∧ 0 ≤ a - d ∧ a - d ≤ c ∧ c ≤ -b ∨
      d ≤ 0 ∧ 0 < -b ∧ 0 ≤ a - d ∧ a - d ≤ -b ∧ -b ≤ c := by
  simp only [weight₁, weight₂, weight₃, weight₄] at h
  split_ifs at h <;> grind [chainWeight₃, chainWeight₄]

/-- A matrix `(a b; c d)` of nonzero weight satisfies the inequalities of one of the four sums of
(15). -/
private theorem cases_of_weight_ne_zero {a b c d : ℤ}
    (h : weight₁ a b c d - weight₂ a b c d - weight₃ a b c d - weight₄ a b c d ≠ 0) :
    0 ≤ c ∧ c < a ∧ a - d ≤ -b ∧ -b ≤ c ∨ b < d ∧ d ≤ 0 ∧ -b ≤ a - d ∧ a - d ≤ c ∨
      a ≤ 0 ∧ 0 < c ∧ 0 ≤ a - d ∧ a - d ≤ c ∧ c ≤ -b ∨
      d ≤ 0 ∧ 0 < -b ∧ 0 ≤ a - d ∧ a - d ≤ -b ∧ -b ≤ c :=
  cases_of_weightᵢ_ne_zero (by omega)

/-- Every matrix `(a b; c d)` satisfying the inequalities of `T₁` has positive determinant
`n = ad - bc` and entries at most `2n` in absolute value. -/
private theorem bounds_of_T₁ {a b c d : ℤ} (hc : 0 ≤ c) (hca : c < a) (hd : a - d ≤ -b)
    (hb : -b ≤ c) :
    0 < a * d - b * c ∧ |a| ≤ 2 * (a * d - b * c) ∧ |b| ≤ 2 * (a * d - b * c) ∧
      |c| ≤ 2 * (a * d - b * c) ∧ |d| ≤ 2 * (a * d - b * c) := by
  simp only [abs_le]
  have h₁ := mul_nonneg (by omega : 0 ≤ d - a - b) hc
  have : d ≤ a * d - b * c := by
    linear_combination h₁ + mul_nonneg (by omega : 0 ≤ d) (by omega : 0 ≤ a - 1 - c) +
      mul_nonneg (by omega : 0 ≤ a) hc
  have : a ≤ a * d - b * c := by
    linear_combination h₁ + mul_nonneg (by omega : 0 ≤ d - 1) (by omega : 0 ≤ a - c) +
      mul_nonneg hc (by omega : 0 ≤ a - 1)
  omega

/-- Every matrix `(a b; c d)` satisfying the inequalities of `T₂` has positive determinant
`n = ad - bc` and entries at most `2n` in absolute value. -/
private theorem bounds_of_T₂ {a b c d : ℤ} (hbd : b < d) (hd : d ≤ 0) (hb : -b ≤ a - d)
    (hc : a - d ≤ c) :
    0 < a * d - b * c ∧ |a| ≤ 2 * (a * d - b * c) ∧ |b| ≤ 2 * (a * d - b * c) ∧
      |c| ≤ 2 * (a * d - b * c) ∧ |d| ≤ 2 * (a * d - b * c) := by
  simp only [abs_le]
  have h₁ := mul_nonneg (by omega : 0 ≤ -b) (by omega : 0 ≤ c - a + d)
  have : a ≤ a * d - b * c := by
    linear_combination h₁ + mul_nonneg (by omega : 0 ≤ a) (by omega : 0 ≤ d - b - 1) +
      mul_nonneg (by omega : 0 ≤ -d) (by omega : 0 ≤ -b)
  have : -b ≤ a * d - b * c := by
    linear_combination h₁ + mul_nonneg (by omega : 0 ≤ a + b - d) (by omega : 0 ≤ d - b) +
      mul_nonneg (by omega : 0 ≤ -b) (by omega : 0 ≤ d - b - 1) + mul_self_nonneg d
  have : c ≤ 2 * (a * d - b * c) := by
    linear_combination mul_nonneg (by omega : 0 ≤ c - a + d) (by omega : 0 ≤ -2 * b - 1) +
      2 * mul_nonneg (by omega : 0 ≤ a - d) (by omega : 0 ≤ -b - 1 + d) +
      (by omega : 0 ≤ a - d) + 2 * mul_self_nonneg d
  omega

/-- Every matrix `(a b; c d)` satisfying the inequalities of `T₃` has positive determinant
`n = ad - bc` and entries at most `2n` in absolute value. -/
private theorem bounds_of_T₃ {a b c d : ℤ} (ha : a ≤ 0) (hc : 0 < c) (hd : 0 ≤ a - d)
    (hdc : a - d ≤ c) (hcb : c ≤ -b) :
    0 < a * d - b * c ∧ |a| ≤ 2 * (a * d - b * c) ∧ |b| ≤ 2 * (a * d - b * c) ∧
      |c| ≤ 2 * (a * d - b * c) ∧ |d| ≤ 2 * (a * d - b * c) := by
  simp only [abs_le]
  have : -b ≤ a * d - b * c := by
    linear_combination mul_nonneg (by omega : 0 ≤ -a) (by omega : 0 ≤ -d) +
      mul_nonneg (by omega : 0 ≤ -b) (by omega : 0 ≤ c - 1)
  have : -a ≤ a * d - b * c := by
    linear_combination mul_nonneg (by omega : 0 ≤ -a) (by omega : 0 ≤ a - d) +
      Int.le_self_sq (-a) + mul_nonneg (by omega : 0 ≤ -b) hc.le
  omega

/-- Every matrix `(a b; c d)` satisfying the inequalities of `T₄` has positive determinant
`n = ad - bc` and entries at most `2n` in absolute value. -/
private theorem bounds_of_T₄ {a b c d : ℤ} (hd : d ≤ 0) (hb : 0 < -b) (had : 0 ≤ a - d)
    (hab : a - d ≤ -b) (hbc : -b ≤ c) :
    0 < a * d - b * c ∧ |a| ≤ 2 * (a * d - b * c) ∧ |b| ≤ 2 * (a * d - b * c) ∧
      |c| ≤ 2 * (a * d - b * c) ∧ |d| ≤ 2 * (a * d - b * c) := by
  simp only [abs_le]
  have h₁ := mul_nonneg_of_nonpos_of_nonpos hd (by omega : a + b - d ≤ 0)
  have h₂ := mul_nonneg (by omega : 0 ≤ -b) (by omega : 0 ≤ c + b)
  have h₃ := mul_nonneg (by omega : 0 ≤ -b) (by omega : 0 ≤ -b - 1)
  have : -b ≤ 2 * (a * d - b * c) := by
    linear_combination 2 * h₁ + 2 * h₂ + sq_nonneg (d - b) + mul_self_nonneg d + h₃
  have : -d ≤ 2 * (a * d - b * c) := by
    linear_combination 2 * h₁ + 2 * h₂ + 2 * sq_nonneg (d - b) +
      mul_nonneg (by omega : 0 ≤ -d) (by omega : 0 ≤ -2 * b - 1)
  have : c ≤ 2 * (a * d - b * c) := by
    linear_combination 2 * h₁ + mul_nonneg (by omega : 0 ≤ c + b) (by omega : 0 ≤ -2 * b - 1) +
      sq_nonneg (d - b) + mul_self_nonneg d + h₃
  omega

/-- Every matrix `(a b; c d)` of nonzero weight in one of the four sums of (15) has positive
determinant `ad - bc` and entries at most twice its determinant in absolute value. -/
private theorem bounds_of_weightᵢ_ne_zero {a b c d : ℤ}
    (h : weight₁ a b c d ≠ 0 ∨ weight₂ a b c d ≠ 0 ∨ weight₃ a b c d ≠ 0 ∨ weight₄ a b c d ≠ 0) :
    0 < a * d - b * c ∧ |a| ≤ 2 * (a * d - b * c) ∧ |b| ≤ 2 * (a * d - b * c) ∧
      |c| ≤ 2 * (a * d - b * c) ∧ |d| ≤ 2 * (a * d - b * c) := by
  rcases cases_of_weightᵢ_ne_zero h with ⟨h₁, h₂, h₃, h₄⟩ | ⟨h₁, h₂, h₃, h₄⟩ |
    ⟨h₁, h₂, h₃, h₄, h₅⟩ | ⟨h₁, h₂, h₃, h₄, h₅⟩
  exacts [bounds_of_T₁ h₁ h₂ h₃ h₄, bounds_of_T₂ h₁ h₂ h₃ h₄, bounds_of_T₃ h₁ h₂ h₃ h₄ h₅,
    bounds_of_T₄ h₁ h₂ h₃ h₄ h₅]

/-- A matrix of nonzero weight has nonzero weight in one of the four sums of (15). -/
private theorem weightᵢ_ne_zero_of_weight_ne_zero {M : Matrix (Fin 2) (Fin 2) ℤ}
    (h : weight M ≠ 0) :
    weight₁ (M 0 0) (M 0 1) (M 1 0) (M 1 1) ≠ 0 ∨ weight₂ (M 0 0) (M 0 1) (M 1 0) (M 1 1) ≠ 0 ∨
      weight₃ (M 0 0) (M 0 1) (M 1 0) (M 1 1) ≠ 0 ∨
      weight₄ (M 0 0) (M 0 1) (M 1 0) (M 1 1) ≠ 0 := by
  simp only [weight] at h
  omega

/-- Every matrix of nonzero weight in one of the four sums `T₁`, ..., `T₄` of (15) has entries at
most twice its determinant in absolute value. -/
theorem abs_le_of_weightᵢ_ne_zero {M : Matrix (Fin 2) (Fin 2) ℤ}
    (h : weight₁ (M 0 0) (M 0 1) (M 1 0) (M 1 1) ≠ 0 ∨ weight₂ (M 0 0) (M 0 1) (M 1 0) (M 1 1) ≠ 0 ∨
      weight₃ (M 0 0) (M 0 1) (M 1 0) (M 1 1) ≠ 0 ∨ weight₄ (M 0 0) (M 0 1) (M 1 0) (M 1 1) ≠ 0)
    (i j : Fin 2) : |M i j| ≤ 2 * M.det := by
  obtain ⟨-, h⟩ := bounds_of_weightᵢ_ne_zero h
  fin_cases i <;> fin_cases j <;> simp [Matrix.det_fin_two, h]

/-- **Popa–Zagier, Lemma 4(a)**, positivity: every matrix of nonzero weight has positive
determinant. -/
theorem det_pos_of_weight_ne_zero {M : Matrix (Fin 2) (Fin 2) ℤ} (h : weight M ≠ 0) : 0 < M.det :=
  M.det_fin_two ▸ (bounds_of_weightᵢ_ne_zero (weightᵢ_ne_zero_of_weight_ne_zero h)).1

/-- **Popa–Zagier, Lemma 4(a)**, finiteness: every matrix of nonzero weight has entries at most
twice its determinant in absolute value. -/
theorem abs_le_of_weight_ne_zero {M : Matrix (Fin 2) (Fin 2) ℤ} (h : weight M ≠ 0) (i j : Fin 2) :
    |M i j| ≤ 2 * M.det :=
  abs_le_of_weightᵢ_ne_zero (weightᵢ_ne_zero_of_weight_ne_zero h) i j

/-- Only finitely many matrices of trace `t` and determinant `n` have nonzero weight: their
entries are at most `2 n` in absolute value (`abs_le_of_weight_ne_zero`). -/
theorem finite_support_weight_traceDetFiber (t n : ℤ) :
    (Function.support fun M : traceDetFiber (Fin 2) t n ↦ weight M.val).Finite := by
  refine ((FixedDetMatrices.finite_setOf_abs_le (m := Fin 2) n (2 * n)).preimage
    (f := fun M : traceDetFiber (Fin 2) t n ↦
      (⟨M.val, (mem_traceDetFiber.mp M.property).2⟩ : FixedDetMatrix (Fin 2) ℤ n))
    fun M _ N _ h ↦ Subtype.ext (by simpa using congrArg Subtype.val h)).subset fun M hM i j ↦ ?_
  have := abs_le_of_weight_ne_zero hM i j
  rwa [(mem_traceDetFiber.mp M.property).2] at this

/-- The weights of the matrices of trace `t` and determinant `n ≤ 0` sum to zero: every matrix of
nonzero weight has positive determinant (`det_pos_of_weight_ne_zero`). -/
theorem finsum_weight_traceDetFiber_eq_zero_of_det_nonpos {t n : ℤ} (hn : n ≤ 0) :
    ∑ᶠ M : traceDetFiber (Fin 2) t n, weight M.val = 0 :=
  finsum_eq_zero_of_forall_eq_zero fun M ↦ by
    by_contra h
    have := det_pos_of_weight_ne_zero h
    rw [(mem_traceDetFiber.mp M.property).2] at this
    omega

/-- Every matrix `M = (a b; c d)` of nonzero weight has `c > 0`, or `c = 0 < a`. -/
theorem pos_or_eq_zero_and_pos_of_weight_ne_zero {M : Matrix (Fin 2) (Fin 2) ℤ} (h : weight M ≠ 0) :
    0 < M 1 0 ∨ M 1 0 = 0 ∧ 0 < M 0 0 := by
  have := cases_of_weight_ne_zero h
  lia

/-- With Popa–Zagier's representatives, `c > 0` or `c = 0 < a`, the matrix `-M = (-a -b; -c -d)`
has weight zero: at most one of the representatives `±M` of a class occurs in (15). -/
@[simp]
theorem weight_neg_eq_zero {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : 0 < M 1 0 ∨ M 1 0 = 0 ∧ 0 < M 0 0) :
    weight (-M) = 0 := by
  by_contra h
  have := pos_or_eq_zero_and_pos_of_weight_ne_zero h
  simp only [Matrix.neg_apply] at this
  lia

/-- The unnormalised Popa–Zagier weight of an upper-triangular matrix `(a b; 0 d)` with `0 < a`.
The four cases give weights `12`, `2`, `6`, and `0`; division by `12` produces the coefficient of
the explicit Hecke element. -/
theorem weight_upperTriangular (a b d : ℤ) (ha : 0 < a) :
    weight !![a, b; 0, d] =
      if 0 < b ∧ b < d - a then 12
      else if a = d ∧ b = 0 then 2
      else if 0 ≤ b ∧ b ≤ d - a then 6 else 0 := by
  rw [weight]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Fin.isValue]
  grind [weight₁, weight₂, weight₃, weight₄, chainWeight₃]

/-- For `a > 0`, summing the Popa–Zagier weights of the upper-triangular matrices `(a b; 0 d)` over
`0 ≤ b < d` gives `12 (d - a)` when `a < d`, `2` when `a = d`, and `0` when `d < a`. -/
theorem sum_Ico_weight_upperTriangular (a d : ℤ) (ha : 0 < a) :
    ∑ b ∈ Finset.Ico 0 d, weight !![a, b; 0, d] =
      if a < d then 12 * (d - a) else if a = d then 2 else 0 := by
  rcases lt_trichotomy a d with had | rfl | hda
  · simp only [had, ↓reduceIte]
    have hsub : Finset.Icc 0 (d - a) ⊆ Finset.Ico 0 d := fun b hb ↦ by
      rw [Finset.mem_Icc] at hb
      exact Finset.mem_Ico.mpr ⟨hb.1, by omega⟩
    rw [← Finset.sum_subset hsub]
    · have key : ∀ b ∈ Finset.Icc 0 (d - a), weight !![a, b; 0, d] =
          12 - (if b = 0 then 6 else 0) - (if b = d - a then 6 else 0) := fun b hb ↦ by
        rw [Finset.mem_Icc] at hb
        rw [weight_upperTriangular _ _ _ ha]
        split_ifs <;> omega
      rw [Finset.sum_congr rfl key, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
        Finset.sum_ite_eq', Finset.sum_ite_eq', Finset.sum_const, Int.card_Icc]
      simp only [Finset.mem_Icc, le_refl, sub_nonneg.mpr had.le, and_self, ite_true, nsmul_eq_mul]
      rw [Int.toNat_of_nonneg (by omega)]
      ring
    · intro b _ hb
      rw [Finset.mem_Icc] at hb
      rw [weight_upperTriangular _ _ _ ha]
      split_ifs <;> omega
  · simp only [lt_irrefl, ↓reduceIte]
    rw [Finset.sum_eq_single 0]
    · rw [weight_upperTriangular _ _ _ ha]
      simp
    · intro b _ hb0
      rw [weight_upperTriangular _ _ _ ha]
      split_ifs <;> omega
    · simp [ha]
  · simp only [hda.not_gt, hda.ne', ↓reduceIte]
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    rw [weight_upperTriangular _ _ _ ha]
    split_ifs <;> omega

end PopaZagier

/-! ### The element -/

namespace TraceFormulaMatrixModule

variable {k : Type*} {n : ℤ}

/-- An integer weight `w` that vanishes wherever Popa–Zagier's weight does, cast to an additive
group with one `k`, satisfies the bound hypothesis of `ofWeight` with `B = 2 n`: a
determinant-`n` matrix whose weight is nonzero in `k` has entries at most `2 n` in absolute value
(Popa–Zagier, Lemma 4(a)). -/
theorem abs_le_of_intCast_ne_zero [AddGroupWithOne k] {w : Matrix (Fin 2) (Fin 2) ℤ → ℤ}
    (hw : ∀ M, w M ≠ 0 → PopaZagier.weight M ≠ 0) (A : TraceFormulaMatrix n)
    (h : (w A.val : k) ≠ 0) (i j : Fin 2) : |A.val i j| ≤ 2 * n := by
  simpa [A.property] using PopaZagier.abs_le_of_weight_ne_zero
    (hw _ (ne_zero_of_map (f := Int.castAddHom k) h)) i j

section DivisionRing

variable [DivisionRing k]

variable (k) in
/-- **Popa–Zagier's explicit Hecke element** of `k[ℳₙ]` (written `Tₙ` with a tilde in their
paper), their eq. (15): `T₁ - T₂ - T₃ - T₄` (see `TauCeti.PopaZagier.weight`), that is, `12⁻¹`
times the element with the integer weights. Its coefficients are given by
`coeff_popaZagierElement_mk`. It is Popa–Zagier's element when `12 ≠ 0` in `k`, that is, when `k`
has characteristic other than `2` and `3`; otherwise it is `0`. -/
noncomputable def popaZagierElement (n : ℤ) : k[TraceFormulaMatrixModule n] :=
  (12 : k)⁻¹ • ofWeight n (fun M ↦ (PopaZagier.weight M : k)) (2 * n)
    (abs_le_of_intCast_ne_zero fun _ ↦ id)

/-- Popa–Zagier's element is `12⁻¹` times the element with the integer weights. -/
theorem popaZagierElement_eq_inv_smul_ofWeight :
    popaZagierElement k n = (12 : k)⁻¹ • ofWeight n (fun M ↦ (PopaZagier.weight M : k)) (2 * n)
      (abs_le_of_intCast_ne_zero fun _ ↦ id) :=
  (rfl)

/-- The coefficient of the class of `A` in Popa–Zagier's element is
`(weight A + weight (-A)) / 12`. -/
@[simp]
theorem coeff_popaZagierElement_mk (A : TraceFormulaMatrix n) :
    (popaZagierElement k n).coeff (mk A) =
      ((PopaZagier.weight A.val : k) + PopaZagier.weight (-A.val)) / 12 := by
  simpa [popaZagierElement, div_eq_mul_inv] using Eq.symm <|
    Int.cast_comm (PopaZagier.weight A.val + PopaZagier.weight (-A.val)) (12⁻¹ : k)

/-- With Popa–Zagier's representatives, `c > 0` or `c = 0 < a`, the coefficient of the class of
`A = (a b; c d)` is `weight A / 12`. -/
theorem coeff_popaZagierElement_mk_of_pos (A : TraceFormulaMatrix n)
    (hA : 0 < A.val 1 0 ∨ A.val 1 0 = 0 ∧ 0 < A.val 0 0) :
    (popaZagierElement k n).coeff (mk A) = PopaZagier.weight A.val / 12 := by
  simp [hA]

end DivisionRing

end TraceFormulaMatrixModule

end TauCeti

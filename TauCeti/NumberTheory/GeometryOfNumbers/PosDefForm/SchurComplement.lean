/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.GeometryOfNumbers.PosDefForm.Minimum
import Mathlib.Algebra.Order.Round
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.LinearAlgebra.Matrix.Condensation

/-!
# The Schur complement of a form and Hermite's inequality

Write a positive definite real form `A` of rank `n + 1` in blocks along the first basis vector,
with corner entry `a = A₀₀ > 0`, first row `bᵀ` and lower right block `D`. Its *Schur complement*
is the form `S = D - b bᵀ / a` of rank `n`: it is the form induced by `A` on the projection of
`ℝⁿ⁺¹` that is orthogonal with respect to `A` (not the standard inner product) to the first basis
vector, that is, `S[y]` is the minimum of `A[(t, y)]` over real `t`. Completing the square gives

```text
A[(t, y)] = a · (t + bᵀy / a)² + S[y],
```

so `S` is again positive definite, and `det A = a · det S` (Chiò's condensation).

*Hermite's inequality* bounds the minimum of `A` by its determinant:

```text
min A ≤ (4 / 3) ^ ((n - 1) / 2) · (det A) ^ (1 / n),
```

proved here with the powers cleared, as
`3 ^ (n choose 2) · (min A) ^ n ≤ 4 ^ (n choose 2) · det A`, for forms of every rank.
Hermite's induction on the rank reads as follows. A minimal vector is primitive, so after a change
of basis by `GL_n(ℤ)` it is the first basis vector and `a = min A`. For a nonzero integer vector
`y`, choosing the integer `t` nearest to `-bᵀy / a` gives `min A ≤ A[(t, y)] ≤ a / 4 + S[y]`, so
the minimum of the Schur complement is at least `(3/4) min A`. The inductive hypothesis applied
to `S` and `det A = min A · det S` give the bound for `A`.

This is the real-form version of Hermite's inequality for integral forms,
`LinearMap.BilinForm.exists_ne_zero_three_pow_mul_pow_le_four_pow_mul_det`, which it follows with
the integrality dropped; the minimum of a real form exists because integer vectors of bounded
value are finite (`TauCeti.PosDefForm.finite_setOf_eval_le`). It bounds the Hermite invariant
`min A / (det A)^{1/n}` of every form, so the supremum of that invariant over the forms of a fixed
rank, the Hermite constant, is finite.

## Main definitions

* `TauCeti.PosDefForm.schurComplement`: the Schur complement `D - b bᵀ / a` of a form of rank
  `n + 1` along the first basis vector.

## Main results

* `TauCeti.PosDefForm.eval_cons`: `A[(t, y)] = a (t + bᵀy / a)² + S[y]`.
* `TauCeti.PosDefForm.schurComplement_val_apply`: `S i j = D i j - b i b j / a`.
* `TauCeti.PosDefForm.det_eq_mul_det_schurComplement`: `det A = a · det S`.
* `TauCeti.PosDefForm.minimum_sub_div_four_le_minimum_schurComplement`:
  `min A - a / 4 ≤ min S`.
* `TauCeti.PosDefForm.three_pow_mul_minimum_pow_le_four_pow_mul_det`: **Hermite's inequality**
  `3 ^ (n choose 2) · (min A) ^ n ≤ 4 ^ (n choose 2) · det A`.
* `TauCeti.PosDefForm.minimum_le_rpow_mul_det_rpow`: its root form
  `min A ≤ (4 / 3) ^ ((n - 1) / 2) · (det A) ^ (1 / n)`.

## References

* C. Hermite, *Extraits de lettres de M. Ch. Hermite à M. Jacobi sur différents objets de la
  théorie des nombres*, J. Reine Angew. Math. 40 (1850), 261–315.
* J. Martinet, *Perfect Lattices in Euclidean Spaces*, Grundlehren 327, Springer, 2003, §2.2.
* J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, 3rd ed., Springer,
  1999, Ch. 1 §1.5.
-/

public section

open Matrix

namespace TauCeti

namespace PosDefForm

variable {n : ℕ}

/-! ### The Schur complement along the first basis vector -/

/-- Completing the square along the first basis vector, before the Schur complement is known to
be positive definite. -/
private theorem eval_cons_eq_add_dotProduct (A : PosDefForm (n + 1)) (t : ℝ) (y : Fin n → ℝ) :
    A.eval (Fin.cons t y) = A.val 0 0 * (t + (∑ j, A.val 0 j.succ * y j) / A.val 0 0) ^ 2 +
      y ⬝ᵥ (of (fun i j ↦ A.val i.succ j.succ - A.val i.succ 0 * A.val 0 j.succ / A.val 0 0) *ᵥ
        y) := by
  have ha : A.val 0 0 ≠ 0 := A.prop.diag_pos.ne'
  have h₁ : ∑ i, y i * (A.val 0 i.succ * t) = t * ∑ j, A.val 0 j.succ * y j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have h₂ : ∑ i, y i * ∑ j, A.val 0 i.succ * A.val 0 j.succ / A.val 0 0 * y j =
      (∑ j, A.val 0 j.succ * y j) ^ 2 / A.val 0 0 := by
    rw [sq, Finset.sum_mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  simp only [eval_apply, dotProduct, mulVec, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
    of_apply, A.prop.isHermitian.isSymm.apply 0, mul_add, Finset.sum_add_distrib, sub_mul,
    mul_sub, Finset.sum_sub_distrib, h₁, h₂]
  field_simp
  ring

/-- The Schur complement `S = D - b bᵀ / a` of a form `A` of rank `n + 1` along the first basis
vector, where `a = A₀₀`, `b` is the rest of the first column and `D` the lower right block. It is
the form induced by `A` on the projection that is orthogonal with respect to `A` to the first basis
vector, so `S[y]` is the minimum of `A[(t, y)]` over real `t`. It is positive definite because
`A[(t, y)] = a (t + bᵀy / a)² + S[y]` (`TauCeti.PosDefForm.eval_cons`). -/
noncomputable def schurComplement (A : PosDefForm (n + 1)) : PosDefForm n :=
  ⟨of fun i j ↦ A.val i.succ j.succ - A.val i.succ 0 * A.val 0 j.succ / A.val 0 0, by
    refine posDef_iff_dotProduct_mulVec.2 ⟨IsHermitian.ext fun i j ↦ ?_, fun y hy ↦ ?_⟩
    · have hA := A.prop.isHermitian.isSymm
      rw [of_apply, of_apply, star_trivial, hA.apply i.succ j.succ, hA.apply 0 i.succ,
        hA.apply 0 j.succ, mul_comm]
    · have h := A.eval_cons_eq_add_dotProduct (-(∑ j, A.val 0 j.succ * y j) / A.val 0 0) y
      rw [neg_div, neg_add_cancel, zero_pow two_ne_zero, mul_zero, zero_add] at h
      rw [star_trivial, ← h]
      exact A.eval_pos fun h0 ↦ hy (funext fun i ↦ by simpa using congrFun h0 i.succ)⟩

theorem coe_schurComplement (A : PosDefForm (n + 1)) :
    (A.schurComplement : Matrix (Fin n) (Fin n) ℝ) =
      of fun i j ↦ A.val i.succ j.succ - A.val i.succ 0 * A.val 0 j.succ / A.val 0 0 :=
  (rfl)

/-- The entries of the Schur complement: `S i j = D i j - b i b j / a`. -/
@[simp]
theorem schurComplement_val_apply (A : PosDefForm (n + 1)) (i j : Fin n) :
    A.schurComplement.val i j =
      A.val i.succ j.succ - A.val i.succ 0 * A.val 0 j.succ / A.val 0 0 :=
  (rfl)

/-- **Completing the square.** `A[(t, y)] = a (t + bᵀy / a)² + S[y]`, where `a = A₀₀`, `bᵀ` is the
rest of the first row and `S` is the Schur complement. -/
theorem eval_cons (A : PosDefForm (n + 1)) (t : ℝ) (y : Fin n → ℝ) :
    A.eval (Fin.cons t y) = A.val 0 0 * (t + (∑ j, A.val 0 j.succ * y j) / A.val 0 0) ^ 2 +
      A.schurComplement.eval y := by
  rw [A.eval_cons_eq_add_dotProduct, eval_apply, coe_schurComplement]

/-- The determinant of a form is its first diagonal entry times the determinant of its Schur
complement. This is Chiò's condensation `Matrix.mul_det_condensation_eq_pow_mul_det` divided by
the corner entry. -/
theorem det_eq_mul_det_schurComplement (A : PosDefForm (n + 1)) :
    A.val.det = A.val 0 0 * A.schurComplement.val.det := by
  have ha : A.val 0 0 ≠ 0 := A.prop.diag_pos.ne'
  have hS : A.schurComplement.val = (A.val 0 0)⁻¹ •
      of fun i j : Fin n ↦ A.val 0 0 * A.val i.succ j.succ - A.val i.succ 0 * A.val 0 j.succ := by
    ext i j
    simp
    field_simp
  apply mul_left_cancel₀ (pow_ne_zero n ha)
  rw [← mul_det_condensation_eq_pow_mul_det, hS, det_smul, Fintype.card_fin, inv_pow]
  field_simp

/-- At every nonzero integer vector the Schur complement takes a value at least `min A - a / 4`,
where `a = A₀₀`. -/
theorem minimum_sub_div_four_le_eval_schurComplement (A : PosDefForm (n + 1)) {y : Fin n → ℤ}
    (hy : y ≠ 0) : A.minimum - A.val 0 0 / 4 ≤ A.schurComplement.eval (intCast y) := by
  have ha := A.prop.diag_pos (i := 0)
  -- Complete `y` by the integer nearest to `-bᵀy / a`.
  set s := (∑ j, A.val 0 j.succ * intCast y j) / A.val 0 0
  have hround : |(round (-s) + s : ℝ)| ≤ 1 / 2 := by
    rw [show (round (-s) + s : ℝ) = -(-s - round (-s)) by ring, abs_neg]
    exact abs_sub_round (-s)
  have hsq : (round (-s) + s : ℝ) ^ 2 ≤ 1 / 4 := by
    nlinarith [abs_nonneg (round (-s) + s : ℝ), sq_abs (round (-s) + s : ℝ)]
  have hle := A.minimum_le_eval (x := Fin.cons (round (-s)) y)
    fun h ↦ hy (funext fun i ↦ by simpa using congrFun h i.succ)
  rw [intCast_cons, eval_cons] at hle
  nlinarith

/-- If the Schur complement has positive rank, its minimum is at least `min A - a / 4`. When
`a = min A`, as after moving a minimal vector to the first basis vector, this is `(3 / 4) min A`.
In rank zero the minimum of the Schur complement is `0` and the bound can fail. -/
theorem minimum_sub_div_four_le_minimum_schurComplement [NeZero n] (A : PosDefForm (n + 1)) :
    A.minimum - A.val 0 0 / 4 ≤ A.schurComplement.minimum :=
  A.schurComplement.le_minimum_iff.2 fun _ ↦ A.minimum_sub_div_four_le_eval_schurComplement

/-! ### Hermite's inequality -/

/-- **Hermite's inequality** for positive definite real forms, with the powers cleared:
`3 ^ (n choose 2) · (min A) ^ n ≤ 4 ^ (n choose 2) · det A`. Equivalently
`min A ≤ (4 / 3) ^ ((n - 1) / 2) · (det A) ^ (1 / n)`
(`TauCeti.PosDefForm.minimum_le_rpow_mul_det_rpow`). -/
theorem three_pow_mul_minimum_pow_le_four_pow_mul_det (A : PosDefForm n) :
    3 ^ n.choose 2 * A.minimum ^ n ≤ 4 ^ n.choose 2 * A.val.det := by
  induction n with
  | zero => simp
  | succ n ih =>
    -- Move a minimal vector to the first basis vector; minimum and determinant do not change.
    obtain ⟨U, hU⟩ := A.exists_actGL_val_zero_zero_eq_minimum
    rw [← minimum_actGL A U] at hU
    rw [← minimum_actGL A U, ← det_actGL U A, (actGL U A).det_eq_mul_det_schurComplement, hU]
    set B := actGL U A
    set S := B.schurComplement
    have hμ : 0 < B.minimum := B.minimum_pos
    -- The Schur complement has minimum at least `(3 / 4) min A`.
    have hS : 3 ^ n * B.minimum ^ n ≤ 4 ^ n * S.minimum ^ n := by
      rcases n.eq_zero_or_pos with rfl | hn
      · simp
      have : NeZero n := ⟨hn.ne'⟩
      have h := B.minimum_sub_div_four_le_minimum_schurComplement
      rw [hU] at h
      rw [← mul_pow, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by linarith) n
    have hc : (n + 1).choose 2 = n + n.choose 2 := by
      rw [Nat.choose_succ_succ', Nat.choose_one_right]
    rw [hc]
    calc 3 ^ (n + n.choose 2) * B.minimum ^ (n + 1)
        = 3 ^ n.choose 2 * (3 ^ n * B.minimum ^ n) * B.minimum := by ring
      _ ≤ 3 ^ n.choose 2 * (4 ^ n * S.minimum ^ n) * B.minimum := by gcongr
      _ = 4 ^ n * (3 ^ n.choose 2 * S.minimum ^ n) * B.minimum := by ring
      _ ≤ 4 ^ n * (4 ^ n.choose 2 * S.val.det) * B.minimum := by have := ih S; gcongr
      _ = 4 ^ (n + n.choose 2) * (B.minimum * S.val.det) := by ring

/-- **Hermite's inequality** for positive definite real forms:
`min A ≤ (4 / 3) ^ ((n - 1) / 2) · (det A) ^ (1 / n)`. In rank zero the minimum is `0`, so the
bound holds trivially. The roots are taken by
`Real.le_div_rpow_mul_rpow_of_pow_choose_two_mul_pow_le`, as in the integral version
`TauCeti.IntegralLattice.IsPosDef.minimum_le_rpow_mul_determinant_rpow`. -/
theorem minimum_le_rpow_mul_det_rpow (A : PosDefForm n) :
    A.minimum ≤ (4 / 3 : ℝ) ^ (((n : ℝ) - 1) / 2) * A.val.det ^ (1 / (n : ℝ)) := by
  have hdet : 0 ≤ A.val.det := A.prop.det_pos.le
  rcases n.eq_zero_or_pos with rfl | hn
  · rw [minimum_fin_zero]
    positivity
  exact Real.le_div_rpow_mul_rpow_of_pow_choose_two_mul_pow_le three_pos (by norm_num) hdet
    hn.ne' A.three_pow_mul_minimum_pow_le_four_pow_mul_det

end PosDefForm

end TauCeti

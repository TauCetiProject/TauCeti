/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.GeometryOfNumbers.PosDefForm.Dual
public import TauCeti.NumberTheory.GeometryOfNumbers.PosDefForm.Hermite.Basic
import TauCeti.NumberTheory.GeometryOfNumbers.PosDefForm.Hyperplane

/-!
# Hermite's constant and Mordell's inequality

In positive rank `n`, Hermite's constant `γₙ` is the supremum of the Hermite invariants
`γ(A) = min A / (det A)^{1/n}` of positive definite real forms. A *critical form* is one
attaining the constant. We set `γ₀ = 1` separately, since the rank-zero invariant is zero.

## Main definitions

* `TauCeti.PosDefForm.hermiteConstant` is the constant `γₙ`.
* `TauCeti.PosDefForm.IsCritical` means `γ(A) = γₙ`.

## Main results

* `TauCeti.PosDefForm.isLUB_range_hermite` characterizes the constant in positive rank.
  The identity form gives the lower bound one. Hermite's and Minkowski's inequalities
  give the upper bounds `(4/3)^{(n-1)/2}` and `(4/π) Γ(n/2+1)^{2/n}`.
* `TauCeti.PosDefForm.isCritical_iff_forall_hermite_le` characterizes critical forms as global
  maximizers in positive rank. Criticality is invariant under integral changes of basis
  and positive scaling.
* `TauCeti.PosDefForm.hermite_mul_hermite_dual_le` bounds `γ(A) γ(A⁻¹)` by `γₙ²`.
* `TauCeti.PosDefForm.hermiteConstant_pow_le` is **Mordell's inequality**
  `γₙ^{n-2} ≤ γ_{n-1}^{n-1}` for `n ≥ 2`.

## The argument

In rank `n + 1 ≥ 2`, `TauCeti.PosDefForm.exists_minimum_le_and_det_eq_mul_minimum_dual` gives
a form of rank `n` with determinant `det A · min A⁻¹` and minimum at least `min A`.
The proof constructs this form by taking a hyperplane section of the original lattice,
dual to the projection in Martinet's argument. Its determinant is a cofactor. Thus

```text
(min A)ⁿ ≤ γₙⁿ det A · min A⁻¹,     γ(A)ⁿ ≤ γₙⁿ γ(A⁻¹).
```

Bounding `γ(A⁻¹)` by `γ_{n+1}` gives a closed inequality in `γ(A)`. It therefore holds at
the supremum too, without any assumption that a critical form exists.

## References

* J. Martinet, *Perfect Lattices in Euclidean Spaces*, Grundlehren 327, Springer, 2003,
  Ch. 2, §2.3, Mordell's inequality.
-/

public section

open Matrix

namespace TauCeti.PosDefForm

variable {n : ℕ}

/-! ### The range of the Hermite invariant -/

/-- In rank zero the Hermite invariant takes only the value `0`. -/
@[simp]
theorem range_hermite_fin_zero : Set.range (hermite : PosDefForm 0 → ℝ) = {0} :=
  Set.range_eq_singleton_iff.2 hermite_fin_zero

/-- In rank one the Hermite invariant takes only the value `1`. -/
@[simp]
theorem range_hermite_fin_one : Set.range (hermite : PosDefForm 1 → ℝ) = {1} :=
  Set.range_eq_singleton_iff.2 hermite_fin_one

/-- The standard lattice gives the value one in every positive rank. -/
@[simp↓]
theorem one_mem_range_hermite (n : ℕ) [NeZero n] :
    1 ∈ Set.range (hermite : PosDefForm n → ℝ) :=
  Set.mem_range.2 ⟨⟨1, .one⟩, hermite_one⟩

/-- In positive rank all Hermite invariants are positive. -/
theorem range_hermite_subset_Ioi (n : ℕ) [NeZero n] :
    Set.range (hermite : PosDefForm n → ℝ) ⊆ Set.Ioi 0 :=
  Set.range_subset_iff.2 fun A ↦ Set.mem_Ioi.2 A.hermite_pos

/-- In each rank the Hermite invariants are bounded above. -/
theorem bddAbove_range_hermite (n : ℕ) : BddAbove (Set.range (hermite : PosDefForm n → ℝ)) :=
  ⟨_, Set.forall_mem_range.2 fun A ↦ A.hermite_le_pow⟩

/-! ### The constant and its bounds -/

/-- Hermite's constant `γₙ`: for `n ≥ 1`, the supremum of the Hermite invariants
`γ(A) = min A / (det A)^{1/n}` over the positive definite real forms `A` of rank `n`
(`TauCeti.PosDefForm.isLUB_range_hermite`); by convention `γ₀ = 1`. -/
noncomputable def hermiteConstant (n : ℕ) : ℝ :=
  if n = 0 then 1 else sSup (Set.range (hermite : PosDefForm n → ℝ))

theorem hermiteConstant_def (n : ℕ) :
    hermiteConstant n = if n = 0 then 1 else sSup (Set.range (hermite : PosDefForm n → ℝ)) :=
  (rfl)

@[simp]
theorem hermiteConstant_zero : hermiteConstant 0 = 1 := by
  simp [hermiteConstant_def]

/-- In positive rank the constant is the supremum of the Hermite invariants. -/
theorem hermiteConstant_eq_csSup (n : ℕ) [NeZero n] :
    hermiteConstant n = sSup (Set.range (hermite : PosDefForm n → ℝ)) := by
  rw [hermiteConstant_def, ite_eq_right (NeZero.ne n)]

/-- In positive rank the constant is the least upper bound of the Hermite invariants. -/
theorem isLUB_range_hermite (n : ℕ) [NeZero n] :
    IsLUB (Set.range (hermite : PosDefForm n → ℝ)) (hermiteConstant n) := by
  rw [hermiteConstant_eq_csSup]
  exact isLUB_csSup (Set.range_nonempty _) (bddAbove_range_hermite n)

/-- The Hermite invariant of a form of rank `n` is at most the constant of that rank,
`γ(A) ≤ γₙ`, including rank zero. -/
theorem hermite_le_hermiteConstant (A : PosDefForm n) : A.hermite ≤ hermiteConstant n := by
  cases n with
  | zero => simp
  | succ n => exact (isLUB_range_hermite _).1 (Set.mem_range_self A)

/-- For a form `A` of rank `n`, `(min A)ⁿ ≤ γₙⁿ det A`. -/
theorem minimum_pow_le_hermiteConstant_pow_mul_det (A : PosDefForm n) :
    A.minimum ^ n ≤ hermiteConstant n ^ n * A.val.det := by
  rw [← A.hermite_pow_mul_det]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ A.hermite_nonneg A.hermite_le_hermiteConstant _) A.prop.det_pos.le

/-- In positive rank, `γₙ ≤ c` exactly when `γ(A) ≤ c` for every form `A` of rank `n`. -/
theorem hermiteConstant_le_iff [NeZero n] {c : ℝ} :
    hermiteConstant n ≤ c ↔ ∀ A : PosDefForm n, A.hermite ≤ c := by
  rw [isLUB_le_iff (isLUB_range_hermite n), mem_upperBounds, Set.forall_mem_range]

/-- Hermite's constant is at least one in every rank: in positive rank the form `xᵀx` has
invariant `1`, and `γ₀ = 1` by convention. -/
theorem one_le_hermiteConstant (n : ℕ) : 1 ≤ hermiteConstant n := by
  cases n with
  | zero => simp
  | succ n => exact (isLUB_range_hermite _).1 (one_mem_range_hermite _)

theorem hermiteConstant_pos (n : ℕ) : 0 < hermiteConstant n :=
  zero_lt_one.trans_le (one_le_hermiteConstant n)

/-- Hermite's upper bound for the constant in positive rank: `γₙ ≤ (4/3)^{(n-1)/2}`. -/
theorem hermiteConstant_le_pow (n : ℕ) [NeZero n] :
    hermiteConstant n ≤ (4 / 3 : ℝ) ^ (((n : ℝ) - 1) / 2) :=
  hermiteConstant_le_iff.2 fun A ↦ A.hermite_le_pow

/-- Minkowski's upper bound for the constant in every rank: `γₙ ≤ (4/π) Γ(n/2+1)^{2/n}`. -/
theorem hermiteConstant_le_minkowski (n : ℕ) :
    hermiteConstant n ≤ 4 / Real.pi * Real.Gamma (n / 2 + 1) ^ ((2 : ℝ) / n) := by
  cases n with
  | zero => simpa [one_le_div Real.pi_pos] using Real.pi_le_four
  | succ n => exact hermiteConstant_le_iff.2 fun A ↦ A.hermite_le_minkowski

/-- In rank one Hermite's constant is `γ₁ = 1`. -/
@[simp]
theorem hermiteConstant_one : hermiteConstant 1 = 1 := by
  rw [hermiteConstant_eq_csSup, range_hermite_fin_one, csSup_singleton]

/-! ### Critical forms -/

/-- A form is critical if its Hermite invariant attains Hermite's constant. -/
def IsCritical (A : PosDefForm n) : Prop :=
  A.hermite = hermiteConstant n

theorem isCritical_iff (A : PosDefForm n) :
    A.IsCritical ↔ A.hermite = hermiteConstant n :=
  (Iff.rfl)

/-- In positive rank, critical forms are precisely the global maximizers of the Hermite
invariant. -/
theorem isCritical_iff_forall_hermite_le [NeZero n] (A : PosDefForm n) :
    A.IsCritical ↔ ∀ B : PosDefForm n, B.hermite ≤ A.hermite := by
  rw [isCritical_iff, ← hermiteConstant_le_iff]
  exact A.hermite_le_hermiteConstant.ge_iff_eq.symm

/-- Of two similar forms, one is critical exactly when the other is. -/
theorem Similar.isCritical_iff {A B : PosDefForm n} (h : A.Similar B) :
    A.IsCritical ↔ B.IsCritical := by
  rw [A.isCritical_iff, B.isCritical_iff, h.hermite_eq]

/-- Criticality is invariant under the action of `GL_n(ℤ)`. -/
@[simp]
theorem isCritical_actGL_iff (A : PosDefForm n) (U : GL (Fin n) ℤ) :
    (actGL U A).IsCritical ↔ A.IsCritical :=
  (similar_actGL U A).isCritical_iff.symm

/-- Criticality is invariant under positive scaling. -/
@[simp]
theorem isCritical_smulPos_iff (A : PosDefForm n) (c : ℝ) (hc : 0 < c) :
    (smulPos c hc A).IsCritical ↔ A.IsCritical :=
  (similar_smulPos c hc A).isCritical_iff.symm

/-- No form of rank zero is critical, since its invariant is `0` and `γ₀ = 1`. -/
@[simp]
theorem not_isCritical_fin_zero (A : PosDefForm 0) : ¬A.IsCritical := by
  simp [isCritical_iff]

/-- Every form of rank one is critical. -/
@[simp]
theorem isCritical_fin_one (A : PosDefForm 1) : A.IsCritical := by
  simp [isCritical_iff]

/-! ### Duality and Mordell's inequality -/

/-- The product of the Hermite invariants of a form and its dual is the product of their minima:
`γ(A) γ(A⁻¹) = min A · min A⁻¹`. -/
theorem hermite_mul_hermite_dual (A : PosDefForm n) :
    A.hermite * A.dual.hermite = A.minimum * A.dual.minimum := by
  simp only [hermite_def, det_dual, Real.inv_rpow A.prop.det_pos.le, div_mul_div_comm,
    mul_inv_cancel₀ (Real.rpow_pos_of_pos A.prop.det_pos _).ne', div_one]

/-- The product of the Hermite invariants of a form and its dual is at most `γₙ²`. -/
theorem hermite_mul_hermite_dual_le (A : PosDefForm n) :
    A.hermite * A.dual.hermite ≤ hermiteConstant n ^ 2 := by
  rw [sq]
  exact mul_le_mul A.hermite_le_hermiteConstant A.dual.hermite_le_hermiteConstant
    A.dual.hermite_nonneg (hermiteConstant_pos n).le

/-- For a form `A` of rank `n + 1`, `γ(A)ⁿ ≤ γₙⁿ γ(A⁻¹)`. This is the pointwise form of
Mordell's inequality. -/
theorem hermite_pow_le_mul_hermite_dual (A : PosDefForm (n + 1)) :
    A.hermite ^ n ≤ hermiteConstant n ^ n * A.dual.hermite := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  have : NeZero n := NeZero.of_pos hn
  obtain ⟨B, hmin, hdet⟩ := A.exists_minimum_le_and_det_eq_mul_minimum_dual
  apply le_of_mul_le_mul_right _ (mul_pos A.hermite_pos A.prop.det_pos)
  calc
    A.hermite ^ n * (A.hermite * A.val.det) = A.minimum ^ (n + 1) := by
      rw [← mul_assoc, ← pow_succ, hermite_pow_mul_det]
    _ ≤ B.minimum ^ n * A.minimum := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ A.minimum_nonneg hmin _) A.minimum_nonneg
    _ ≤ hermiteConstant n ^ n * B.val.det * A.minimum :=
      mul_le_mul_of_nonneg_right B.minimum_pow_le_hermiteConstant_pow_mul_det A.minimum_nonneg
    _ = hermiteConstant n ^ n * A.dual.hermite * (A.hermite * A.val.det) := by
      rw [hdet]
      linear_combination -hermiteConstant n ^ n * A.val.det * A.hermite_mul_hermite_dual

/-- **Mordell's inequality** `γₙ^{n-2} ≤ γ_{n-1}^{n-1}` between consecutive Hermite constants.
For `n = 0, 1` the natural exponents both vanish, so these ranks are included as well. -/
theorem hermiteConstant_pow_le (n : ℕ) :
    hermiteConstant n ^ (n - 2) ≤ hermiteConstant (n - 1) ^ (n - 1) := by
  match n with
  | 0 | 1 => simp
  | k + 2 =>
    simp only [Nat.add_sub_cancel]
    apply le_of_mul_le_mul_right _ (hermiteConstant_pos (k + 2))
    rw [← pow_succ]
    refine le_on_closure (s := Set.range hermite) (f := fun x ↦ x ^ (k + 1))
      (g := fun _ ↦ hermiteConstant (k + 1) ^ (k + 1) * hermiteConstant (k + 2))
      ?_ (continuous_id.pow _).continuousOn continuous_const.continuousOn
      ((isLUB_range_hermite _).mem_closure (Set.range_nonempty _))
    rintro _ ⟨A, rfl⟩
    exact A.hermite_pow_le_mul_hermite_dual.trans
      (mul_le_mul_of_nonneg_left A.dual.hermite_le_hermiteConstant
        (pow_nonneg (hermiteConstant_pos _).le _))

end TauCeti.PosDefForm

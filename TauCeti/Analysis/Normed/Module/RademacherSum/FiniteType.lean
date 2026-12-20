/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.RademacherSum.TypeCotype
import TauCeti.Analysis.Normed.Module.Basic

/-!
# Finite Rademacher type constants

The constant `rademacherTypeConstant E n` is the supremum of the second moments of
families of `n` vectors whose sum of squared norms is at most one. For seminormed
additive groups, these constants are monotone in the length and bounded above by its
square root.

For real seminormed spaces, the constant is also the least nonnegative constant in
the homogeneous type-two inequality restricted to families of length `n`. These
constants are submultiplicative: `a (m * n) ≤ a m * a n`. The block argument uses
independent signs within every block and then independent signs on the blocks.
Multiplying all signs in one block by its outer sign preserves the uniform law of
the full sign cube. Submultiplicativity propagates any strict bound `a m < √m` to
positive powers of `m`.
This is the finite-dimensional input for deriving nontrivial type from the exclusion
of almost isometric finite ℓ¹ blocks. No completeness is required.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Theorem 7.3.8.
-/

public noncomputable section

open Finset
open scoped ENNReal NNReal BigOperators

namespace TauCeti

variable {E : Type*} [SeminormedAddCommGroup E]
  {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

private theorem rademacherSecondMoment_sq_le_of_le {A : ℝ} (hA : 0 ≤ A) (x : ι → E)
    (h : rademacherSecondMoment x ≤ A * ‖WithLp.toLp 2 x‖) :
    rademacherSecondMoment x ^ 2 ≤ A ^ 2 * ∑ i, ‖x i‖ ^ 2 := by
  simpa only [mul_pow, PiLp.norm_sq_eq_of_L2, WithLp.ofLp_toLp] using
    (sq_le_sq₀ (rademacherSecondMoment_nonneg x) (mul_nonneg hA (norm_nonneg _))).2 h

/-- Type-two bounds at two finite lengths multiply to give the bound at their
product length. The two index types may be empty. -/
theorem rademacherSecondMoment_prod_le {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hι : ∀ x : ι → E, rademacherSecondMoment x ≤ A * ‖WithLp.toLp 2 x‖)
    (hκ : ∀ x : κ → E, rademacherSecondMoment x ≤ B * ‖WithLp.toLp 2 x‖)
    (y : ι × κ → E) :
    rademacherSecondMoment y ≤ A * B * ‖WithLp.toLp 2 y‖ := by
  apply rademacherSecondMoment_le_of_sq_le (by positivity)
  rw [← rademacherSecondMoment_sq, rademacherSecondMoment_prod_sq]
  calc
    _ ≤ 𝔼 δ : (ι × κ) → ℤˣ,
        A ^ 2 * ∑ i, ‖∑ j, δ (i, j) • y (i, j)‖ ^ 2 := by
      apply expect_le_expect
      intro δ _
      exact rademacherSecondMoment_sq_le_of_le hA _ (hι _)
    _ = A ^ 2 * ∑ i, rademacherSecondMoment (fun j ↦ y (i, j)) ^ 2 := by
      rw [← mul_expect, expect_sum_comm]
      simp_rw [expect_norm_sum_units_smul_row_sq]
    _ ≤ A ^ 2 * ∑ i, B ^ 2 * ∑ j, ‖y (i, j)‖ ^ 2 := by
      gcongr with i
      exact rademacherSecondMoment_sq_le_of_le hB _ (hκ _)
    _ = _ := by
      rw [mul_pow, mul_pow, PiLp.norm_sq_eq_of_L2, WithLp.ofLp_toLp]
      simp only [Fintype.sum_prod_type, ← mul_sum, mul_assoc]

variable (E) in
/-- The finite type-two constant: the supremum of second moments of `n` vectors
with ℓ² norm at most one. It is zero at length zero and on spaces with zero seminorm. -/
def rademacherTypeConstant (n : ℕ) : ℝ :=
  ⨆ x : {x : PiLp 2 (fun _ : Fin n ↦ E) // ‖x‖ ≤ 1}, rademacherSecondMoment (WithLp.ofLp x.val)

/-- The supremum over normalized families defining the finite type constant. -/
theorem rademacherTypeConstant_def (n : ℕ) : rademacherTypeConstant E n =
    ⨆ x : {x : PiLp 2 (fun _ : Fin n ↦ E) // ‖x‖ ≤ 1},
      rademacherSecondMoment (WithLp.ofLp x.val) := (rfl)

private theorem typeConstant_test_le_sqrt {n : ℕ}
    (x : {x : PiLp 2 (fun _ : Fin n ↦ E) // ‖x‖ ≤ 1}) :
    rademacherSecondMoment (WithLp.ofLp x.val) ≤ √n := by
  exact (rademacherSecondMoment_le_sum_norm _).trans
    ((PiLp.sum_norm_le_sqrt_card_mul_norm x.val).trans (by
      simpa using mul_le_mul_of_nonneg_left x.property (Real.sqrt_nonneg (n : ℝ))))

private theorem bounded_typeConstant_tests (n : ℕ) :
    BddAbove (Set.range fun x : {x : PiLp 2 (fun _ : Fin n ↦ E) // ‖x‖ ≤ 1} ↦
      rademacherSecondMoment (WithLp.ofLp x.val)) :=
  ⟨√n, Set.forall_mem_range.mpr typeConstant_test_le_sqrt⟩

/-- The finite type constant is nonnegative, including at length zero. -/
theorem rademacherTypeConstant_nonneg (n : ℕ) : 0 ≤ rademacherTypeConstant E n := by
  rw [rademacherTypeConstant_def]
  exact Real.iSup_nonneg fun x ↦ rademacherSecondMoment_nonneg (WithLp.ofLp x.val)

/-- A normalized family is bounded by the finite type constant. -/
theorem rademacherSecondMoment_le_typeConstant {n : ℕ} (x : Fin n → E)
    (hx : ‖WithLp.toLp 2 x‖ ≤ 1) : rademacherSecondMoment x ≤ rademacherTypeConstant E n :=
  le_ciSup (bounded_typeConstant_tests n) ⟨WithLp.toLp 2 x, hx⟩

/-- A number bounds the finite type constant exactly when it bounds the second
moment of every normalized family of that length. No scalar structure is required. -/
theorem rademacherTypeConstant_le_iff_of_norm_le_one {n : ℕ} {C : ℝ} :
    rademacherTypeConstant E n ≤ C ↔
      ∀ x : Fin n → E, ‖WithLp.toLp 2 x‖ ≤ 1 → rademacherSecondMoment x ≤ C := by
  constructor
  · intro h x hx
    exact (rademacherSecondMoment_le_typeConstant x hx).trans h
  · intro h
    have hC : 0 ≤ C := by simpa using h 0 (by simp)
    exact Real.iSup_le (fun x ↦ h (WithLp.ofLp x.val) x.property) hC

/-- The finite type constant is at most the square root of the number of vectors. -/
theorem rademacherTypeConstant_le_sqrt (n : ℕ) : rademacherTypeConstant E n ≤ √n :=
  Real.iSup_le typeConstant_test_le_sqrt (Real.sqrt_nonneg _)

/-- There is no contribution at length zero. -/
@[simp]
theorem rademacherTypeConstant_zero : rademacherTypeConstant E 0 = 0 :=
  le_antisymm (by simpa using rademacherTypeConstant_le_sqrt (E := E) 0)
    (rademacherTypeConstant_nonneg 0)

/-- A space with identically zero seminorm has finite type constant zero at every length. -/
@[simp]
theorem rademacherTypeConstant_of_indiscreteTopology [IndiscreteTopology E] (n : ℕ) :
    rademacherTypeConstant E n = 0 := by
  apply le_antisymm _ (rademacherTypeConstant_nonneg n)
  apply rademacherTypeConstant_le_iff_of_norm_le_one.mpr
  intro x _
  simpa only [IndiscreteTopology.norm_eq_zero, sum_const_zero] using
    rademacherSecondMoment_le_sum_norm x

/-- Padding with zero vectors shows that finite type constants are monotone in the length. -/
theorem rademacherTypeConstant_monotone : Monotone (rademacherTypeConstant E) := by
  intro m n hmn
  apply Real.iSup_le _ (rademacherTypeConstant_nonneg n)
  intro x
  let e : Fin m ↪ Fin n := Fin.castLEEmb hmn
  have hnorm : ‖WithLp.toLp 2 (Function.extend e (WithLp.ofLp x.val) 0)‖ = ‖x.val‖ := by
    rw [← funext (LinearIsometry.piLpExtendByZero_apply_ofLp 2 ℤ E e x.val),
      WithLp.toLp_ofLp]
    exact (LinearIsometry.piLpExtendByZero 2 ℤ E e).norm_map x.val
  have h := rademacherSecondMoment_le_typeConstant
    (Function.extend e (WithLp.ofLp x.val) 0) (hnorm.trans_le x.property)
  rwa [rademacherSecondMoment_extend_zero e.injective] at h

variable [NormedSpace ℝ E]

/-- A nonnegative number bounds the finite type constant exactly when it bounds
every family of that length in the homogeneous type-two inequality. -/
theorem rademacherTypeConstant_le_iff {n : ℕ} {C : ℝ} (hC : 0 ≤ C) :
    rademacherTypeConstant E n ≤ C ↔
      ∀ x : Fin n → E, rademacherSecondMoment x ≤ C * ‖WithLp.toLp 2 x‖ := by
  constructor
  · intro h x
    by_cases hN : ‖WithLp.toLp 2 x‖ = 0
    · exact (rademacherSecondMoment_le_sum_norm x).trans (by
        simpa only [WithLp.ofLp_toLp, hN, mul_zero] using
          PiLp.sum_norm_le_sqrt_card_mul_norm (WithLp.toLp 2 x))
    have hNpos : 0 < ‖WithLp.toLp 2 x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hN)
    have hunit : ‖WithLp.toLp 2 (fun i ↦ ‖WithLp.toLp 2 x‖⁻¹ • x i)‖ ≤ 1 := by
      rw [← Pi.smul_def, WithLp.toLp_smul]
      exact norm_inv_norm_smul_le_one (WithLp.toLp 2 x)
    have ht := (rademacherSecondMoment_le_typeConstant _ hunit).trans h
    rw [rademacherSecondMoment_smul, Real.norm_of_nonneg (inv_nonneg.mpr hNpos.le)] at ht
    simpa only [mul_comm] using (inv_mul_le_iff₀ hNpos).mp ht
  · intro h
    apply Real.iSup_le _ hC
    intro x
    exact (h (WithLp.ofLp x.val)).trans
      ((mul_le_mul_of_nonneg_left x.property hC).trans_eq (mul_one C))

/-- The homogeneous type-two bound with the optimal finite constant. -/
theorem rademacherSecondMoment_le_typeConstant_mul {n : ℕ} (x : Fin n → E) :
    rademacherSecondMoment x ≤ rademacherTypeConstant E n * ‖WithLp.toLp 2 x‖ :=
  (rademacherTypeConstant_le_iff (rademacherTypeConstant_nonneg n)).mp le_rfl x

/-- Type two with constant `C` is equivalent to a common bound `C` on all the finite
type-two constants. -/
theorem hasType_two_iff_forall_typeConstant_le {C : ℝ≥0} :
    HasType E 2 C ↔ ∀ n, rademacherTypeConstant E n ≤ C := by
  simp only [hasType_iff, rademacherTypeConstant_le_iff C.coe_nonneg]

/-- A type bound controls the finite type-two constants by the finite sequence
inclusion factor. This is the length estimate for real-sign second moments. -/
theorem HasType.typeConstant_le {p : ℝ≥0∞} {T : ℝ≥0} (h : HasType E p T)
    (hp : 0 < p) (hp2 : p ≤ 2) (n : ℕ) :
    rademacherTypeConstant E n ≤ T * (n : ℝ) ^ (1 / p.toReal - 1 / 2) := by
  apply (rademacherTypeConstant_le_iff (by positivity)).mpr
  intro x
  have hnorm := PiLp.norm_toLp_ofLp_le_card_rpow_mul_norm (p := p)
    (WithLp.toLp 2 x) hp.ne' hp2 (fun i ↦ norm_nonneg (x i))
  calc
    rademacherSecondMoment x ≤ T * ‖WithLp.toLp p x‖ := h.rademacherSecondMoment_le x
    _ ≤ T * ((n : ℝ) ^ (1 / p.toReal - 1 / 2) * ‖WithLp.toLp 2 x‖) := by
      gcongr
      simpa using hnorm
    _ = _ := by ring

/-- Finite Rademacher type constants are submultiplicative in the length. -/
theorem rademacherTypeConstant_mul_le (m n : ℕ) :
    rademacherTypeConstant E (m * n) ≤
      rademacherTypeConstant E m * rademacherTypeConstant E n := by
  apply (rademacherTypeConstant_le_iff
    (mul_nonneg (rademacherTypeConstant_nonneg m) (rademacherTypeConstant_nonneg n))).mpr
  intro x
  let e : Fin m × Fin n ≃ Fin (m * n) := finProdFinEquiv
  have h := rademacherSecondMoment_prod_le (rademacherTypeConstant_nonneg m)
    (rademacherTypeConstant_nonneg n)
    rademacherSecondMoment_le_typeConstant_mul rademacherSecondMoment_le_typeConstant_mul
    (x ∘ e)
  rwa [rademacherSecondMoment_comp_equiv, PiLp.norm_toLp_comp_equiv] at h

/-- A finite type estimate propagates to all powers of its length with the
corresponding power of the constant. This includes the zeroth power and zero spaces. -/
theorem rademacherTypeConstant_pow_le (m k : ℕ) :
    rademacherTypeConstant E (m ^ k) ≤ rademacherTypeConstant E m ^ k := by
  simpa using Finset.le_prod_of_submultiplicative_of_nonneg (rademacherTypeConstant E)
    rademacherTypeConstant_nonneg (by simpa using rademacherTypeConstant_le_sqrt (E := E) 1)
    rademacherTypeConstant_mul_le (Finset.range k) (fun _ ↦ m)

/-- On a space with nonzero seminorm, every positive-length type constant is at least one. -/
theorem one_le_rademacherTypeConstant [NontrivialTopology E] {n : ℕ} (hn : 0 < n) :
    1 ≤ rademacherTypeConstant E n := by
  obtain ⟨x, hx⟩ := exists_norm_eq E (zero_le_one : (0 : ℝ) ≤ 1)
  have hnorm : ‖WithLp.toLp 2 (Pi.single (⟨0, hn⟩ : Fin n) x : Fin n → E)‖ = 1 := by
    rw [PiLp.toLp_single, PiLp.norm_single, hx]
  have h := rademacherSecondMoment_le_typeConstant
    (Pi.single (⟨0, hn⟩ : Fin n) x) hnorm.le
  simpa only [rademacherSecondMoment_single, hx] using h

/-- The length-one type constant is one when the seminorm is nonzero. -/
@[simp]
theorem rademacherTypeConstant_one [NontrivialTopology E] : rademacherTypeConstant E 1 = 1 :=
  le_antisymm (by simpa using rademacherTypeConstant_le_sqrt (E := E) 1)
    (one_le_rademacherTypeConstant Nat.one_pos)

end TauCeti

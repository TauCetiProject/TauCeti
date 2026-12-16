/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.RademacherSum.TypeCotype
import TauCeti.Analysis.Normed.Module.Basic
import TauCeti.Analysis.Real.Sqrt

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

The homogeneous constant `finiteTypeTwoConstant E n` is the supremum of second-moment
ratios over all families, without requiring scalar structure. It agrees with
`rademacherTypeConstant E n` on real seminormed spaces, and supports homogeneous type-two
bounds, submultiplicativity and normalized decay on arbitrary seminormed additive groups.
The two constructions can differ without real scalars, since rescaling a family into the
unit ball need not be possible.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Theorem 7.3.8.
-/

public noncomputable section

open Finset
open scoped ENNReal NNReal BigOperators Topology

namespace TauCeti

section UnitBall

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

end UnitBall

section Homogeneous

variable {E : Type*} [SeminormedAddCommGroup E]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

variable (E) in
/-- The least type-two bound for families of length `n`. The zero denominator contributes
zero, so the constant is also defined for zero-seminorm groups and for `n = 0`. -/
def finiteTypeTwoConstant (n : ℕ) : ℝ :=
  sSup (Set.range fun y : Fin n → E ↦ rademacherSecondMoment y / ‖WithLp.toLp 2 y‖)

/-- The supremum formula defining the finite type-two constant. -/
theorem finiteTypeTwoConstant_def (n : ℕ) :
    finiteTypeTwoConstant E n =
      sSup (Set.range fun y : Fin n → E ↦ rademacherSecondMoment y / ‖WithLp.toLp 2 y‖) :=
  (rfl)

private theorem ratio_le_sqrt (y : ι → E) :
    rademacherSecondMoment y / ‖WithLp.toLp 2 y‖ ≤ √(Fintype.card ι : ℝ) :=
  div_le_of_le_mul₀ (norm_nonneg _) (Real.sqrt_nonneg _)
    (rademacherSecondMoment_le_sqrt_card_mul y)

private theorem ratios_bddAbove (n : ℕ) :
    BddAbove (Set.range fun y : Fin n → E ↦
      rademacherSecondMoment y / ‖WithLp.toLp 2 y‖) :=
  ⟨√(n : ℝ), by rintro _ ⟨y, rfl⟩; simpa using ratio_le_sqrt y⟩

/-- Finite type-two constants are nonnegative. -/
theorem finiteTypeTwoConstant_nonneg (n : ℕ) : 0 ≤ finiteTypeTwoConstant E n := by
  have h := le_csSup (ratios_bddAbove (E := E) n)
    (Set.mem_range_self (0 : Fin n → E))
  simpa [finiteTypeTwoConstant] using h

/-- Every finite type-two constant is at most the square root of its length. -/
theorem finiteTypeTwoConstant_le_sqrt (n : ℕ) : finiteTypeTwoConstant E n ≤ √(n : ℝ) := by
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨y, rfl⟩
  simpa using ratio_le_sqrt y

/-- The optimal finite constant bounds every family of the prescribed length. -/
theorem rademacherSecondMoment_le_finiteTypeTwoConstant_mul (y : Fin n → E) :
    rademacherSecondMoment y ≤ finiteTypeTwoConstant E n * ‖WithLp.toLp 2 y‖ := by
  by_cases hy : ‖WithLp.toLp 2 y‖ = 0
  · have h := rademacherSecondMoment_le_sqrt_card_mul y
    simpa [hy] using h
  · exact (div_le_iff₀ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hy))).1
      (le_csSup (ratios_bddAbove (E := E) n) (Set.mem_range_self y))

/-- A nonnegative number bounds the optimal finite constant exactly when it bounds all
Rademacher sums of that length relative to their quadratic coefficient norm. -/
theorem finiteTypeTwoConstant_le_iff {n : ℕ} {C : ℝ} (hC : 0 ≤ C) :
    finiteTypeTwoConstant E n ≤ C ↔ ∀ y : Fin n → E,
      rademacherSecondMoment y ≤ C * ‖WithLp.toLp 2 y‖ := by
  refine ⟨fun h y ↦ (rademacherSecondMoment_le_finiteTypeTwoConstant_mul y).trans
    (mul_le_mul_of_nonneg_right h (norm_nonneg _)), fun h ↦ ?_⟩
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨y, rfl⟩
  exact div_le_of_le_mul₀ (norm_nonneg _) hC (h y)

/-- There are no nonzero sums at length zero. -/
@[simp]
theorem finiteTypeTwoConstant_zero : finiteTypeTwoConstant E 0 = 0 := by
  exact le_antisymm (by simpa using finiteTypeTwoConstant_le_sqrt (E := E) 0)
    (finiteTypeTwoConstant_nonneg 0)

/-- All finite type-two constants vanish on a group whose seminorm is identically zero. -/
@[simp]
theorem finiteTypeTwoConstant_of_indiscreteTopology [IndiscreteTopology E] (n : ℕ) :
    finiteTypeTwoConstant E n = 0 := by
  apply le_antisymm ((finiteTypeTwoConstant_le_iff le_rfl).2 fun y ↦ ?_)
    (finiteTypeTwoConstant_nonneg n)
  simpa only [IndiscreteTopology.norm_eq_zero, sum_const_zero, zero_mul] using
    rademacherSecondMoment_le_sum_norm y

/-- Padding a family with zeros shows that finite type-two constants increase with length. -/
theorem finiteTypeTwoConstant_monotone : Monotone (finiteTypeTwoConstant E) := by
  intro m n hmn
  apply (finiteTypeTwoConstant_le_iff (finiteTypeTwoConstant_nonneg n)).2
  intro y
  let e : Fin m ↪ Fin n := Fin.castLEEmb hmn
  have he : ‖WithLp.toLp 2 (Function.extend e y 0)‖ = ‖WithLp.toLp 2 y‖ := by
    rw [← funext (LinearIsometry.piLpExtendByZero_apply_ofLp 2 ℤ E e (WithLp.toLp 2 y)),
      WithLp.toLp_ofLp]
    exact (LinearIsometry.piLpExtendByZero 2 ℤ E e).norm_map (WithLp.toLp 2 y)
  have h := rademacherSecondMoment_le_finiteTypeTwoConstant_mul (Function.extend e y 0)
  rwa [rademacherSecondMoment_extend_zero e.injective y, he] at h

/-- The constant at length one is exactly one when the seminorm is nonzero. -/
@[simp]
theorem finiteTypeTwoConstant_one [NontrivialTopology E] : finiteTypeTwoConstant E 1 = 1 := by
  apply le_antisymm (by simpa using finiteTypeTwoConstant_le_sqrt (E := E) 1)
  obtain ⟨x, hx⟩ := exists_norm_ne_zero E
  have h := rademacherSecondMoment_le_finiteTypeTwoConstant_mul
    (Pi.single (0 : Fin 1) x)
  simp only [rademacherSecondMoment_single, PiLp.toLp_single, PiLp.norm_single] at h
  exact one_le_of_le_mul_right₀ (lt_of_le_of_ne (norm_nonneg x) hx.symm) h

/-- Type two with a fixed constant is equivalent to a uniform bound on the finite
optimal constants. -/
theorem hasType_two_iff {C : ℝ≥0} :
    HasType E 2 C ↔ ∀ n, finiteTypeTwoConstant E n ≤ C := by
  simp only [hasType_iff, finiteTypeTwoConstant_le_iff C.coe_nonneg]

/-- On real seminormed spaces the homogeneous constant equals the unit-ball constant.
Without scalar structure the two constructions can differ: the unit ball may contain only
zero even though some vectors have positive norm. -/
theorem finiteTypeTwoConstant_eq_rademacherTypeConstant [NormedSpace ℝ E] (n : ℕ) :
    finiteTypeTwoConstant E n = rademacherTypeConstant E n := by
  apply le_antisymm
  · exact (finiteTypeTwoConstant_le_iff (rademacherTypeConstant_nonneg n)).2
      rademacherSecondMoment_le_typeConstant_mul
  · exact (rademacherTypeConstant_le_iff (finiteTypeTwoConstant_nonneg n)).2
      rademacherSecondMoment_le_finiteTypeTwoConstant_mul

/-- Optimal finite type-two constants are submultiplicative under multiplication of
family lengths. -/
theorem finiteTypeTwoConstant_mul_le (m n : ℕ) :
    finiteTypeTwoConstant E (m * n) ≤ finiteTypeTwoConstant E m * finiteTypeTwoConstant E n := by
  apply (finiteTypeTwoConstant_le_iff (mul_nonneg (finiteTypeTwoConstant_nonneg m)
    (finiteTypeTwoConstant_nonneg n))).2
  intro y
  let e : Fin m × Fin n ≃ Fin (m * n) := finProdFinEquiv
  have h := rademacherSecondMoment_prod_le (finiteTypeTwoConstant_nonneg (E := E) m)
    (finiteTypeTwoConstant_nonneg (E := E) n)
    rademacherSecondMoment_le_finiteTypeTwoConstant_mul
    rademacherSecondMoment_le_finiteTypeTwoConstant_mul (y ∘ e)
  rwa [rademacherSecondMoment_comp_equiv e y, PiLp.norm_toLp_comp_equiv e y] at h

/-- Submultiplicativity iterates along powers of a fixed block length. -/
theorem finiteTypeTwoConstant_pow_le (m k : ℕ) :
    finiteTypeTwoConstant E (m ^ k) ≤ finiteTypeTwoConstant E m ^ k := by
  have hone : finiteTypeTwoConstant E 1 ≤ 1 := by
    simpa using finiteTypeTwoConstant_le_sqrt (E := E) 1
  simpa only [Finset.prod_const, Finset.card_range] using
    Finset.le_prod_of_submultiplicative_of_nonneg (finiteTypeTwoConstant E)
      finiteTypeTwoConstant_nonneg hone finiteTypeTwoConstant_mul_le (Finset.range k) (fun _ ↦ m)

/-- A strict improvement on the square-root bound at one length gives asymptotically
vanishing normalized constants along its powers. -/
theorem tendsto_finiteTypeTwoConstant_pow_div_sqrt {m : ℕ}
    (hm : finiteTypeTwoConstant E m < √(m : ℝ)) :
    Filter.Tendsto (fun k : ℕ ↦ finiteTypeTwoConstant E (m ^ k) / √((m ^ k : ℕ) : ℝ))
      Filter.atTop (𝓝 0) := by
  have hpos : 0 < √(m : ℝ) := (finiteTypeTwoConstant_nonneg m).trans_lt hm
  have hratio : finiteTypeTwoConstant E m / √(m : ℝ) < 1 :=
    (div_lt_one hpos).2 hm
  apply squeeze_zero (fun k ↦ div_nonneg (finiteTypeTwoConstant_nonneg _) (Real.sqrt_nonneg _))
    (fun k ↦ ?_) (tendsto_pow_atTop_nhds_zero_of_lt_one
      (div_nonneg (finiteTypeTwoConstant_nonneg m) hpos.le) hratio)
  rw [Nat.cast_pow, Real.sqrt_pow (Nat.cast_nonneg m), div_pow]
  exact div_le_div_of_nonneg_right (finiteTypeTwoConstant_pow_le m k) (pow_nonneg hpos.le k)

end Homogeneous

end TauCeti

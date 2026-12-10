/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import TauCeti.Algebra.LinearRecurrence.Nondegenerate
public import TauCeti.NumberTheory.UnitEquation.RecurrenceZeros
public import TauCeti.NumberTheory.UnitEquation.SolutionCount

import TauCeti.Algebra.LinearRecurrence.ClosedForm
import TauCeti.GroupTheory.Subgroup.AdditiveRank

/-!
# Uniform bounds for zeros of simple exponential sums

The unit-equation reduction partitions the terms of a vanishing exponential sum into minimal
vanishing subsums. Each block contributes a unit equation in a cyclic group, with one fewer
unknown than terms. Applying the rank-one case of the Evertse–Schlickewei–Schmidt bound to each
block gives at most `exp ((6n)^(3n))` residue classes for a nonempty sum of `n` nonzero terms.
For nonzero nondegenerate sums the same expression bounds the number of zeros, even if some
coefficients vanish. For solutions of simple nondegenerate recurrences, the recurrence order
bounds the number of terms in `LinearRecurrence.IsSolution.exists_eq_sum_mul_zpow`.

The results assume the explicit unit-equation subspace cover over the algebraic closure of
`ℚ`. The arithmetic input is `IsUnitEquationCoverBound` with the constants of the unperturbed
case of the Evertse–Schlickewei–Schmidt theorem. The bounds use
`encard_isNondegenerateSolution_le_floor_exp_of_subspaceCover_of_isAlgClosed` to transfer that
input to the coefficient field.

## References

* J.-H. Evertse, H. P. Schlickewei, and W. M. Schmidt, *Linear equations in variables which lie
  in a multiplicative group*, Ann. of Math. 155 (2002), 807–836, Theorem 1.2 and §5.
* J.-H. Evertse, *Diophantine Approximation* (2019), §8.4, for the recurrence reduction.
-/

public section

open Finset Real

namespace TauCeti

/-- Increasing the number of terms increases the numerical zero bound. -/
private theorem monotone_floor_exp_zero_bound :
    Monotone (fun n : ℕ ↦ ⌊exp ((6 * n : ℝ) ^ (3 * n))⌋₊) := by
  intro m n hmn
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain rfl := Nat.eq_zero_of_le_zero hmn
    rfl
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  exact Nat.floor_mono (exp_le_exp.mpr <|
    (pow_le_pow_left₀ (by positivity) (by gcongr) _).trans
      (pow_le_pow_right₀ (by linarith) (by gcongr)))

/-- The cost of at most `n ^ n` block patterns, each with at most `n` blocks of at most
`n - 1` unknowns, fits inside the uniform zero bound. -/
private theorem block_count_le (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) ^ n * exp ((6 * n : ℝ) ^ (3 * (n - 1)) * 2) ^ n ≤
      exp ((6 * n : ℝ) ^ (3 * n)) := by
  let C : ℝ := (6 * (n : ℝ)) ^ (3 * (n - 1))
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hbase : 1 ≤ (6 * n : ℝ) := by linarith
  have hC : 1 ≤ C := one_le_pow₀ hbase
  have hnC : (n : ℝ) ≤ C := by
    obtain rfl | hn := hn.eq_or_lt
    · simp [C]
    exact (by linarith : (n : ℝ) ≤ 6 * n).trans (le_self_pow₀ hbase (by omega))
  have hfactor : (3 * n : ℝ) ≤ (6 * n : ℝ) ^ 3 :=
    (by linarith : (3 * n : ℝ) ≤ 6 * n).trans (le_self_pow₀ hbase (by decide))
  calc
    _ ≤ exp C ^ n * exp (C * 2) ^ n := by
      gcongr
      exact hnC.trans ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _))
    _ = exp ((3 * n : ℝ) * C) := by
      rw [← exp_natCast_mul, ← exp_natCast_mul, ← exp_add]
      congr 1
      ring
    _ ≤ exp ((6 * n : ℝ) ^ (3 * n)) := by
      have hsplit : 3 * n = 3 * (n - 1) + 3 := by omega
      rw [exp_le_exp, hsplit, pow_add]
      exact (mul_le_mul_of_nonneg_right hfactor (zero_le_one.trans hC)).trans_eq (mul_comm _ _)

variable {K ι : Type*} [Field K] [CharZero K] [Fintype ι]

section

variable [Nonempty ι]

/-- Bound the sum over block patterns in the algebraic zero-set reduction. -/
private theorem sum_block_encard_le_floor_exp [DecidableEq ι]
    (hcover : IsUnitEquationCoverBound (AlgebraicClosure ℚ)
      fun m s ↦ ⌊exp ((5 * m : ℝ) ^ (3 * m) * (s + 1))⌋₊)
    (a : ι → K) (α : ι → Kˣ) :
    (∑ r : ι → ι, ∏ b ∈ univ.filter (fun b ↦ r b = b),
      {x | x ∈ Subgroup.zpowers (fun i : (univ.filter fun j ↦ r j = b ∧ j ≠ b) ↦ α i / α b) ∧
        IsNondegenerateSolution (fun i : (univ.filter fun j ↦ r j = b ∧ j ≠ b) ↦ -a i / a b)
          (fun i ↦ (x i : K))}.encard) ≤
      ⌊exp ((6 * Fintype.card ι : ℝ) ^ (3 * Fintype.card ι))⌋₊ := by
  let n := Fintype.card ι
  let B : ℝ := exp ((6 * n : ℝ) ^ (3 * (n - 1)) * 2)
  let M : ℕ := ⌊B⌋₊
  have hn : 1 ≤ n := Fintype.card_pos
  have hbase : 1 ≤ (6 * n : ℝ) := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hM : 1 ≤ M := by
    apply Nat.le_floor
    simpa only [Nat.cast_one, B] using (one_le_exp (by positivity :
      0 ≤ (6 * n : ℝ) ^ (3 * (n - 1)) * 2))
  have hblock (r : ι → ι) (b : ι) :
      {x | x ∈ Subgroup.zpowers (fun i : (univ.filter fun j ↦ r j = b ∧ j ≠ b) ↦ α i / α b) ∧
        IsNondegenerateSolution (fun i : (univ.filter fun j ↦ r j = b ∧ j ≠ b) ↦ -a i / a b)
          (fun i ↦ (x i : K))}.encard ≤ M := by
    let J := univ.filter fun j ↦ r j = b ∧ j ≠ b
    have hJ : J.card < n := by
      have hproper : J ⊂ univ := filter_ssubset.mpr ⟨b, mem_univ _, by simp⟩
      simpa only [n, card_univ] using card_lt_card hproper
    have hdim : Fintype.card J ≤ n - 1 := by
      rw [Fintype.card_coe]
      omega
    let g (i : J) := α i / α b
    refine (encard_isNondegenerateSolution_le_floor_exp_of_subspaceCover_of_isAlgClosed
      ℚ hcover (Subgroup.zpowers g) (r := 1) (Subgroup.rank_additive_zpowers_le_one g)
      (fun i ↦ -a i / a b)).trans ?_
    have hmono : (6 * Fintype.card J : ℝ) ^ (3 * Fintype.card J) ≤
        (6 * n : ℝ) ^ (3 * (n - 1)) :=
      (pow_le_pow_left₀ (by positivity) (by gcongr; omega) _).trans
        (pow_le_pow_right₀ hbase (by omega))
    refine Nat.cast_le.mpr (Nat.floor_mono (exp_le_exp.mpr ?_))
    simpa only [Nat.cast_one, one_add_one_eq_two] using
      mul_le_mul_of_nonneg_right hmono (by norm_num : (0 : ℝ) ≤ 2)
  calc
    _ ≤ ∑ _r : ι → ι, ((M ^ n : ℕ) : ℕ∞) := by
      refine sum_le_sum fun r _ ↦ (prod_le_pow_card _ _ (M : ℕ∞) (fun b _ ↦ hblock r b)).trans ?_
      rw [← Nat.cast_pow]
      exact Nat.cast_le.mpr (pow_le_pow_right₀ hM (card_filter_le _ _))
    _ = ((n ^ n * M ^ n : ℕ) : ℕ∞) := by
      simp [n, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow]
    _ ≤ _ := by
      apply Nat.cast_le.mpr (Nat.le_floor _)
      push_cast
      refine le_trans ?_ (block_count_le n hn)
      gcongr
      exact Nat.floor_le (exp_pos _).le

/-- Given the explicit unit-equation subspace cover over the algebraic closure of `ℚ`, the
integer zero set of a simple exponential sum with `n` nonzero terms is a union of at most
`⌊exp ((6n)^(3n))⌋₊` residue classes. A residue class of modulus zero denotes a singleton. -/
theorem exists_setOf_sum_mul_zpow_eq_zero_eq_biUnion_modEq_of_subspaceCover
    (hcover : IsUnitEquationCoverBound (AlgebraicClosure ℚ)
      fun m s ↦ ⌊exp ((5 * m : ℝ) ^ (3 * m) * (s + 1))⌋₊)
    {a : ι → K} (ha : ∀ i, a i ≠ 0) (α : ι → Kˣ) :
    ∃ T : Set (ℤ × ℕ), T.encard ≤ ⌊exp ((6 * Fintype.card ι : ℝ) ^ (3 * Fintype.card ι))⌋₊ ∧
      {m : ℤ | ∑ i, a i * (α i : K) ^ m = 0} = ⋃ p ∈ T, {m : ℤ | m ≡ p.1 [ZMOD p.2]} := by
  classical
  obtain ⟨T, hT, heq⟩ := exists_setOf_sum_mul_zpow_eq_zero_eq_biUnion_modEq ha α
  exact ⟨T, hT.trans (sum_block_encard_le_floor_exp hcover a α), heq⟩

end

/-- Given the explicit unit-equation subspace cover over the algebraic closure of `ℚ`, a
simple exponential sum with `n` terms and at least one nonzero coefficient has at most
`⌊exp ((6n)^(3n))⌋₊` integer zeros if every quotient of bases at distinct indices with
nonzero coefficients has infinite order. -/
theorem encard_setOf_sum_mul_zpow_eq_zero_le_floor_exp_of_subspaceCover
    (hcover : IsUnitEquationCoverBound (AlgebraicClosure ℚ)
      fun m s ↦ ⌊exp ((5 * m : ℝ) ^ (3 * m) * (s + 1))⌋₊)
    {a : ι → K} (ha : a ≠ 0) {α : ι → Kˣ}
    (hα : ∀ i j, a i ≠ 0 → a j ≠ 0 → i ≠ j → ¬IsOfFinOrder (α i / α j)) :
    {m : ℤ | ∑ i, a i * (α i : K) ^ m = 0}.encard ≤
      ⌊exp ((6 * Fintype.card ι : ℝ) ^ (3 * Fintype.card ι))⌋₊ := by
  classical
  let I := {i : ι // a i ≠ 0}
  obtain ⟨i, hi⟩ := Function.ne_iff.mp ha
  have : Nonempty I := ⟨⟨i, hi⟩⟩
  -- Discard the zero coefficients before forming the unit equations.
  have hsum (m : ℤ) : ∑ i, a i * (α i : K) ^ m = ∑ i : I, a i * (α i : K) ^ m := by
    rw [← Finset.sum_subtype (univ.filter fun i ↦ a i ≠ 0) (by simp) (fun i ↦ a i * (α i : K) ^ m)]
    exact (Finset.sum_filter_of_ne fun _ _ ↦ left_ne_zero_of_mul).symm
  simp only [hsum]
  exact (encard_setOf_sum_mul_zpow_eq_zero_le (fun i : I ↦ i.property)
      (fun i j hij ↦ hα i j i.property j.property (Subtype.val_injective.ne hij))).trans
    ((sum_block_encard_le_floor_exp hcover (fun i : I ↦ a i) (fun i ↦ α i)).trans
      (Nat.cast_le.mpr (monotone_floor_exp_zero_bound (Fintype.card_subtype_le _))))

end TauCeti

namespace LinearRecurrence

/-- Given the explicit unit-equation subspace cover over the algebraic closure of `ℚ`, a nonzero
solution of a nondegenerate recurrence of order `n` with separable characteristic polynomial
has at most `⌊exp ((6n)^(3n))⌋₊` natural-number zeros. The characteristic roots may lie in
an extension of the coefficient field. -/
theorem IsNondegenerate.encard_setOf_eq_zero_le_floor_exp_of_subspaceCover
    {K : Type*} [Field K] [CharZero K] {E : LinearRecurrence K} (hnd : E.IsNondegenerate)
    (hcover : TauCeti.IsUnitEquationCoverBound (AlgebraicClosure ℚ)
      fun m s ↦ ⌊exp ((5 * m : ℝ) ^ (3 * m) * (s + 1))⌋₊)
    (hsep : E.charPoly.Separable)
    {u : ℕ → K} (hu : E.IsSolution u) (hu0 : u ≠ 0) :
    {m : ℕ | u m = 0}.encard ≤ ⌊exp ((6 * E.order : ℝ) ^ (3 * E.order))⌋₊ := by
  classical
  let L := AlgebraicClosure K
  let s := E.charPoly.rootSet L
  obtain ⟨a, α, hval, hsum⟩ := hu.exists_eq_sum_mul_zpow (L := L) (IsAlgClosed.splits _) hsep
    hnd.coeff_zero_ne_zero
  have ha : a ≠ 0 := by
    rintro rfl
    apply hu0
    funext n
    apply (algebraMap K L).injective
    simpa using hsum n
  have hα (i j : s) (hij : i ≠ j) : ¬IsOfFinOrder (α i / α j) := by
    intro h
    apply hnd.not_isOfFinOrder_div i.property j.property (Subtype.val_injective.ne hij)
    simpa only [Units.coeHom_apply, Units.val_div_eq_div_val, hval] using
      (Units.coeHom L).isOfFinOrder h
  have hs : Fintype.card s ≤ E.order := by
    rw [Set.fintypeCard_eq_ncard]
    exact (E.charPoly.ncard_rootSet_le L).trans_eq (Polynomial.natDegree_eq_of_degree_eq_some <|
      E.charPoly_degree_eq_order)
  have hcast : Set.MapsTo (fun m : ℕ ↦ (m : ℤ)) {m | u m = 0}
      {m | ∑ i, a i * (α i : L) ^ m = 0} := by
    intro m hm
    simpa only [Set.mem_ofPred_eq, ← hsum, map_eq_zero] using hm
  have hz := TauCeti.encard_setOf_sum_mul_zpow_eq_zero_le_floor_exp_of_subspaceCover hcover ha
    (fun i j _ _ ↦ hα i j)
  exact (Set.encard_le_encard_of_injOn hcast (Nat.cast_injective (R := ℤ)).injOn).trans
    (hz.trans (Nat.cast_le.mpr (TauCeti.monotone_floor_exp_zero_bound hs)))

end LinearRecurrence

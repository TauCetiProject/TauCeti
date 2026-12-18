/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.FieldTheory.AbelRuffini.PrimeDegree

import Mathlib.Analysis.Calculus.LocalExtr.Polynomial
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Quintics `X⁵ - aX + b` with Galois group `S₅`

Let `a, b` be natural numbers with `b < a`, and `p` a prime with `p ∣ a`, `p ∣ b` and
`p² ∤ b`. Then `X⁵ - aX + b` is irreducible over `ℚ` by Eisenstein's criterion, has at most three
real roots by Rolle's theorem and at least two by the intermediate value theorem, hence exactly
two nonreal roots. An irreducible rational polynomial of prime degree with exactly two nonreal
roots has the full symmetric group on its roots as Galois group
(`Irreducible.hasFullSymmetricGaloisGroup_of_prime_degree`), and its roots are not solvable by
radicals (`Irreducible.notMem_solvableByRad_of_prime_degree`).

The irreducibility criterion is stated for integer coefficients, and the bound on the number of
real roots for all rational coefficients.

## Main results

* `Polynomial.irreducible_X_pow_five_sub_C_mul_X_add_C`: Eisenstein's criterion for
  `X⁵ - aX + b` with integer coefficients.
* `Polynomial.card_rootSet_real_X_pow_five_sub_C_mul_X_add_C_le`: at most three real roots.
* `Polynomial.two_le_card_rootSet_real_X_pow_five_sub_C_mul_X_add_C`: at least two real roots
  when `b < a` in `ℕ`.
* `Polynomial.hasFullSymmetricGaloisGroup_X_pow_five_sub_C_mul_X_add_C`: Galois group `S₅`.
* `Polynomial.notMem_solvableByRad_X_pow_five_sub_C_mul_X_add_C`: the roots are not solvable by
  radicals.

## References

* S. Lang, *Algebra*, revised 3rd ed., Springer GTM 211 (2002), Chapter VI, §2, Example 6,
  p. 273.
* I. Stewart, *Galois Theory*, 4th ed., CRC Press (2015), Lemma 15.9 and Theorem 15.10,
  pp. 176-177.
* The argument is adapted from T. Browning's proof for `X⁵ - 4X + 2` in Mathlib's
  `Archive/Wiedijk100Theorems/AbelRuffini.lean` (`AbelRuffini.irreducible_Phi`,
  `AbelRuffini.gal_Phi`), by way of B. Braams, `lean-POLY`, file
  `POLY/Galois/QuinticExamples.lean` (<https://github.com/bjbraams/lean-POLY>).
-/

public section

open Polynomial

namespace Polynomial

/-- The polynomial `X⁵ - aX + b` has degree `5`. -/
theorem natDegree_X_pow_five_sub_C_mul_X_add_C {R : Type*} [Ring R] [Nontrivial R]
    (a b : R) : (X ^ 5 - C a * X + C b).natDegree = 5 := by
  compute_degree!

/-- The polynomial `X⁵ - aX + b` is monic. -/
theorem monic_X_pow_five_sub_C_mul_X_add_C {R : Type*} [Ring R]
    (a b : R) : (X ^ 5 - C a * X + C b).Monic := by
  monicity!

/-- **Eisenstein's criterion for `X⁵ - aX + b`.** If a prime `p` divides the integers `a` and
`b` and `p²` does not divide `b`, then `X⁵ - aX + b` is irreducible over `ℚ`. -/
theorem irreducible_X_pow_five_sub_C_mul_X_add_C {a b : ℤ} {p : ℕ} (hp : p.Prime)
    (hpa : (p : ℤ) ∣ a) (hpb : (p : ℤ) ∣ b) (hp2b : ¬(p : ℤ) ^ 2 ∣ b) :
    Irreducible (X ^ 5 - C (a : ℚ) * X + C (b : ℚ)) := by
  have hmon := monic_X_pow_five_sub_C_mul_X_add_C a b
  have hdeg : (X ^ 5 - C a * X + C b).degree = 5 := by
    rw [degree_eq_natDegree hmon.ne_zero, natDegree_X_pow_five_sub_C_mul_X_add_C]
    rfl
  have hmap : (X ^ 5 - C a * X + C b).map (Int.castRingHom ℚ) =
      X ^ 5 - C (a : ℚ) * X + C (b : ℚ) := by simp
  rw [← hmap, ← IsPrimitive.Int.irreducible_iff_irreducible_map_cast hmon.isPrimitive]
  apply irreducible_of_eisenstein_criterion
  · rw [Ideal.span_singleton_prime (Int.natCast_ne_zero.mpr hp.ne_zero)]
    exact Nat.prime_iff_prime_int.mp hp
  · rw [hmon.leadingCoeff, Ideal.mem_span_singleton]
    exact mod_cast mt Nat.dvd_one.mp hp.ne_one
  · intro n hn
    rw [Ideal.mem_span_singleton]
    rw [hdeg] at hn
    norm_cast at hn
    interval_cases n <;>
      simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C] <;>
      simp [hpa, hpb]
  · rw [hdeg]
    decide
  · simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_X_zero, coeff_C_zero]
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    simpa using hp2b
  · exact hmon.isPrimitive

attribute [local simp] map_ofNat in
/-- `X⁵ - aX + b` has at most three real roots: its second derivative `20X³` has one. -/
theorem card_rootSet_real_X_pow_five_sub_C_mul_X_add_C_le (a b : ℚ) :
    Fintype.card ((X ^ 5 - C a * X + C b).rootSet ℝ) ≤ 3 := by
  rw [← one_mul (X ^ 5), ← C_1]
  apply (card_rootSet_le_derivative _).trans
    (Nat.succ_le_succ ((card_rootSet_le_derivative _).trans (Nat.succ_le_succ _)))
  suffices ((C (20 : ℚ) * X ^ 3).rootSet ℝ).Subsingleton by
    norm_num [Fintype.card_le_one_iff_subsingleton, ← mul_assoc] at *
    exact this
  rw [rootSet_C_mul_X_pow] <;>
  norm_num

/-- For natural numbers `b < a`, `X⁵ - aX + b` has two distinct real roots, by the intermediate
value theorem: it is nonnegative at `0` and nonpositive at `1`. -/
private theorem exists_two_real_roots_X_pow_five_sub_C_mul_X_add_C {a b : ℕ} (hab : b < a) :
    ∃ x y : ℝ, x ≠ y ∧ aeval x (X ^ 5 - C (a : ℚ) * X + C (b : ℚ)) = 0 ∧
      aeval y (X ^ 5 - C (a : ℚ) * X + C (b : ℚ)) = 0 := by
  let f : ℝ → ℝ := fun x : ℝ => aeval x (X ^ 5 - C (a : ℚ) * X + C (b : ℚ))
  have hf : f = fun x : ℝ => x ^ 5 - a * x + b := by simp [f]
  have hc : ∀ s : Set ℝ, ContinuousOn f s := fun s =>
    (X ^ 5 - C (a : ℚ) * X + C (b : ℚ)).continuousOn_aeval
  have ha : (1 : ℝ) ≤ a := Nat.one_le_cast.mpr (Nat.one_le_of_lt hab)
  have hle : (0 : ℝ) ≤ 1 := zero_le_one
  have hf0 : 0 ≤ f 0 := by simp [hf]
  by_cases hb : (1 : ℝ) - a + b < 0
  · have hf1 : f 1 < 0 := by simp [hf, hb]
    have hfa : 0 ≤ f a := by
      simp_rw [hf, ← sq]
      refine add_nonneg (sub_nonneg.mpr (pow_right_mono₀ ha ?_)) ?_ <;> norm_num
    obtain ⟨x, ⟨-, hx1⟩, hx2⟩ := intermediate_value_Ico' hle (hc _) (Set.mem_Ioc.mpr ⟨hf1, hf0⟩)
    obtain ⟨y, ⟨hy1, -⟩, hy2⟩ := intermediate_value_Ioc ha (hc _) (Set.mem_Ioc.mpr ⟨hf1, hfa⟩)
    exact ⟨x, y, (hx1.trans hy1).ne, hx2, hy2⟩
  · replace hb : (b : ℝ) = a - 1 := by linarith [show (b : ℝ) + 1 ≤ a from mod_cast hab]
    have hf1 : f 1 = 0 := by simp [hf, hb]
    have hfa :=
      calc
        f (-a) = (a : ℝ) ^ 2 - (a : ℝ) ^ 5 + b := by
          norm_num [hf, ← sq, sub_eq_add_neg, add_comm, Odd.neg_pow (by decide : Odd 5)]
        _ ≤ (a : ℝ) ^ 2 - (a : ℝ) ^ 3 + (a - 1) := by gcongr <;> linarith
        _ = -((a : ℝ) - 1) ^ 2 * (a + 1) := by ring
        _ ≤ 0 := by nlinarith
    have ha' := neg_nonpos.mpr (hle.trans ha)
    obtain ⟨x, ⟨-, hx1⟩, hx2⟩ := intermediate_value_Icc ha' (hc _) (Set.mem_Icc.mpr ⟨hfa, hf0⟩)
    exact ⟨x, 1, (hx1.trans_lt zero_lt_one).ne, hx2, hf1⟩

/-- For natural numbers `b < a`, `X⁵ - aX + b` has at least two real roots. -/
theorem two_le_card_rootSet_real_X_pow_five_sub_C_mul_X_add_C {a b : ℕ} (hab : b < a) :
    2 ≤ Fintype.card ((X ^ 5 - C (a : ℚ) * X + C (b : ℚ)).rootSet ℝ) := by
  have hne := (monic_X_pow_five_sub_C_mul_X_add_C (a : ℚ) b).ne_zero
  obtain ⟨x, y, hxy, hx, hy⟩ := exists_two_real_roots_X_pow_five_sub_C_mul_X_add_C hab
  have key : (({x, y} : Finset ℝ) : Set ℝ) ⊆ (X ^ 5 - C (a : ℚ) * X + C (b : ℚ)).rootSet ℝ := by
    intro z hz
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact (mem_rootSet_of_ne hne).2 hx
    · exact (mem_rootSet_of_ne hne).2 hy
  convert! Fintype.card_le_of_embedding (Set.embeddingOfSubset _ _ key)
  simp only [Finset.coe_sort_coe, Fintype.card_coe, Finset.card_singleton,
    Finset.card_insert_of_notMem (mt Finset.mem_singleton.mp hxy)]

/-- Under the hypotheses of `hasFullSymmetricGaloisGroup_X_pow_five_sub_C_mul_X_add_C`,
`X⁵ - aX + b` is irreducible over `ℚ`, of degree `5`, with between one and three nonreal complex
roots. -/
private theorem prime_degree_data_X_pow_five_sub_C_mul_X_add_C {a b p : ℕ} (hp : p.Prime)
    (hpa : p ∣ a) (hpb : p ∣ b) (hp2b : ¬p ^ 2 ∣ b) (hab : b < a) :
    Irreducible (X ^ 5 - C (a : ℚ) * X + C (b : ℚ)) ∧
      (X ^ 5 - C (a : ℚ) * X + C (b : ℚ)).natDegree = 5 ∧
      Fintype.card ((X ^ 5 - C (a : ℚ) * X + C (b : ℚ)).rootSet ℝ) + 1 ≤
        Fintype.card ((X ^ 5 - C (a : ℚ) * X + C (b : ℚ)).rootSet ℂ) ∧
      Fintype.card ((X ^ 5 - C (a : ℚ) * X + C (b : ℚ)).rootSet ℂ) ≤
        Fintype.card ((X ^ 5 - C (a : ℚ) * X + C (b : ℚ)).rootSet ℝ) + 3 := by
  have hirr : Irreducible (X ^ 5 - C (a : ℚ) * X + C (b : ℚ)) := by
    exact_mod_cast irreducible_X_pow_five_sub_C_mul_X_add_C (a := a) (b := b) hp
      (Int.natCast_dvd_natCast.mpr hpa) (Int.natCast_dvd_natCast.mpr hpb) (mod_cast hp2b)
  have hC : Fintype.card ((X ^ 5 - C (a : ℚ) * X + C (b : ℚ)).rootSet ℂ) = 5 :=
    (card_rootSet_eq_natDegree hirr.separable (IsAlgClosed.splits _)).trans
      (natDegree_X_pow_five_sub_C_mul_X_add_C _ _)
  have h3 := card_rootSet_real_X_pow_five_sub_C_mul_X_add_C_le a b
  have h2 := two_le_card_rootSet_real_X_pow_five_sub_C_mul_X_add_C hab
  exact ⟨hirr, natDegree_X_pow_five_sub_C_mul_X_add_C _ _, by omega, by omega⟩

/-- **`X⁵ - aX + b` has Galois group `S₅`** over `ℚ` when `b < a` in `ℕ` and a prime `p`
satisfies `p ∣ a`, `p ∣ b` and `p² ∤ b`: it is irreducible of prime degree with exactly two
nonreal roots. For example `X⁵ - 4X + 2` and `X⁵ - 6X + 3`. -/
theorem hasFullSymmetricGaloisGroup_X_pow_five_sub_C_mul_X_add_C {a b p : ℕ} (hp : p.Prime)
    (hpa : p ∣ a) (hpb : p ∣ b) (hp2b : ¬p ^ 2 ∣ b) (hab : b < a) :
    (X ^ 5 - C (a : ℚ) * X + C (b : ℚ)).HasFullSymmetricGaloisGroup := by
  obtain ⟨hirr, hdeg, h₁, h₂⟩ := prime_degree_data_X_pow_five_sub_C_mul_X_add_C hp hpa hpb hp2b hab
  exact hirr.hasFullSymmetricGaloisGroup_of_prime_degree (by rw [hdeg]; exact Nat.prime_five) h₁ h₂

/-- Under the hypotheses of `hasFullSymmetricGaloisGroup_X_pow_five_sub_C_mul_X_add_C`, no root
of `X⁵ - aX + b` in any extension field of `ℚ` is solvable by radicals over `ℚ`. -/
theorem notMem_solvableByRad_X_pow_five_sub_C_mul_X_add_C {a b p : ℕ} (hp : p.Prime)
    (hpa : p ∣ a) (hpb : p ∣ b) (hp2b : ¬p ^ 2 ∣ b) (hab : b < a)
    {E : Type*} [Field E] [Algebra ℚ E] {x : E}
    (hx : aeval x (X ^ 5 - C (a : ℚ) * X + C (b : ℚ)) = 0) :
    x ∉ solvableByRad ℚ E := by
  obtain ⟨hirr, hdeg, h₁, h₂⟩ := prime_degree_data_X_pow_five_sub_C_mul_X_add_C hp hpa hpb hp2b hab
  exact hirr.notMem_solvableByRad_of_prime_degree (by rw [hdeg]; exact Nat.prime_five) hdeg.ge
    h₁ h₂ hx

end Polynomial

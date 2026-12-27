/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LSeries.PrimesInAP
public import Mathlib.RingTheory.Localization.Defs
public import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.RingTheory.Ideal.Int
import TauCeti.Analysis.PSeries.Sparse
import TauCeti.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic

/-!
# Primes in arithmetic progressions with side conditions

The divergent logarithmically weighted sum over the primes in a reduced residue class
remains divergent after discarding a set with a power saving in its counting function.

A reduced residue class also contains, up to sign, an odd prime `q` such that `(q - 1) / 2` is not
divisible by a given natural number `ℓ ≠ 1`: for `ℓ > 1`, of two primes that are opposite modulo
`2 ℓ`, at most one is congruent to `1` modulo `2 ℓ`. The same holds for the invertible residue
classes modulo a nonzero ideal of a localization of `ℤ`, since they are represented by integers.

## Main results

* `Nat.infinite_setOf_prime_and_eq_mod_and_notMem_of_ncard_isBigO`: a reduced residue class
  contains infinitely many primes outside a set with a power saving in its counting function.
* `Nat.exists_prime_units_mul_modEq_and_not_dvd_half`: a reduced residue class contains `q` or `-q`
  for an odd prime `q` with `ℓ ∤ (q - 1) / 2`.
* `Ideal.exists_prime_units_mul_sub_mem_and_not_dvd_half`: the same for an invertible residue class
  modulo a nonzero ideal of a localization of `ℤ`.

## References

* J.-P. Serre, *Le problème des groupes de congruence pour SL2*, Ann. of Math. (2) 92 (1970),
  489–527, for the choice of a sign in the last two results.
-/

public section

open Filter Asymptotics Set
open ArithmeticFunction.vonMangoldt

namespace Nat

/-- An invertible residue class contains infinitely many primes outside any set whose
counting function is `O(x ^ B)` for `B < 1`. -/
theorem infinite_setOf_prime_and_eq_mod_and_notMem_of_ncard_isBigO
    {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a) {S : Set ℕ} {B : ℝ} (hB : B < 1)
    (hcount : (fun x : ℝ ↦ ({n ∈ S | (n : ℝ) ≤ x}.ncard : ℝ)) =O[atTop] (· ^ B)) :
    {p : ℕ | p.Prime ∧ (p : ZMod q) = a ∧ p ∉ S}.Infinite := by
  classical
  let f (n : ℕ) : ℝ := (if n.Prime then residueClass a n else 0) / n
  have hf : ¬ Summable f := not_summable_residueClass_prime_div ha
  have hsupp : Function.support f = {n : ℕ | n.Prime ∧ (n : ZMod q) = a} :=
    support_residueClass_prime_div a
  have hS : Summable (S.indicator f) := by
    rw [← summable_subtype_iff_indicator]
    refine (S.summable_log_div_of_ncard_isBigO hB hcount).of_nonneg_of_le ?_ ?_
    · intro n
      exact div_nonneg (by split_ifs <;> simp [residueClass_nonneg]) (Nat.cast_nonneg _)
    · intro n
      by_cases hp : n.val.Prime
      · simpa only [f, Function.comp_apply, ite_eq_left hp,
          ArithmeticFunction.vonMangoldt_apply_prime hp] using
          div_le_div_of_nonneg_right (residueClass_le a n.val) (Nat.cast_nonneg n.val)
      · simpa only [f, Function.comp_apply, ite_eq_right hp, zero_div] using
          div_nonneg (Real.log_natCast_nonneg n.val) (Nat.cast_nonneg n.val)
  intro hfinite
  have hSc : Summable (Sᶜ.indicator f) := by
    apply summable_of_hasFiniteSupport
    rw [Function.HasFiniteSupport, support_indicator, hsupp]
    exact hfinite.subset fun _ hn ↦ ⟨hn.2.1, hn.2.2, hn.1⟩
  exact hf (by simpa [indicator_add_compl_eq_piecewise] using hS.add hSc)

/-- **Primes up to sign with a prescribed non-divisibility.** Let `a` be prime to `m ≠ 0` and let
`ℓ ≠ 1`. There are an odd prime `q` and a sign `ε` such that `ε q ≡ a` modulo `m` and `ℓ` does not
divide `(q - 1) / 2`. -/
theorem exists_prime_units_mul_modEq_and_not_dvd_half {m ℓ : ℕ} (hm : m ≠ 0) (hℓ : ℓ ≠ 1) {a : ℤ}
    (ha : IsCoprime a m) :
    ∃ q : ℕ, q.Prime ∧ Odd q ∧ ¬ ℓ ∣ (q - 1) / 2 ∧ ∃ ε : ℤˣ, (ε : ℤ) * q ≡ a [ZMOD m] := by
  -- for `ℓ = 0` the condition is `q ≥ 3`, which follows from the case `ℓ = 2`
  wlog hℓ₀ : ℓ ≠ 0 generalizing ℓ
  · obtain rfl := not_not.1 hℓ₀
    obtain ⟨q, hq, hodd, h, hε⟩ := this (ℓ := 2) (by simp) (by simp)
    exact ⟨q, hq, hodd, fun h₀ ↦ h (zero_dvd_iff.1 h₀ ▸ dvd_zero 2), hε⟩
  have : NeZero m := ⟨hm⟩
  have : NeZero (m * (2 * ℓ)) := ⟨by positivity⟩
  -- lift `a` to a unit `v` modulo `2 ℓ m`, and take primes in the classes of `v` and `-v`
  obtain ⟨v, hv⟩ := ZMod.unitsMap_surjective (dvd_mul_right m (2 * ℓ))
    ((ZMod.isUnit_intCast_iff_isCoprime a m).2 ha.symm).unit
  have hva : ZMod.castHom (dvd_mul_right m (2 * ℓ)) (ZMod m) v = a := by
    simpa [ZMod.unitsMap_def] using congrArg Units.val hv
  obtain ⟨q₁, hq₁, hp₁, h₁⟩ := Nat.forall_exists_prime_gt_and_eq_mod v.isUnit 2
  obtain ⟨q₂, hq₂, hp₂, h₂⟩ := Nat.forall_exists_prime_gt_and_eq_mod (-v).isUnit 2
  have hodd₁ := hp₁.odd_of_ne_two hq₁.ne'
  have hodd₂ := hp₂.odd_of_ne_two hq₂.ne'
  by_cases h : ℓ ∣ (q₁ - 1) / 2
  · refine ⟨q₂, hp₂, hodd₂, fun h' ↦ ?_, -1, ?_⟩
    · -- `q₁ + q₂ ≡ 0` and `q₁ ≡ q₂ ≡ 1` modulo `2 ℓ` would give `2 ℓ ∣ 2`
      have h₀ : ((q₁ + q₂ : ℕ) : ZMod (m * (2 * ℓ))) = 0 := by
        rw [Nat.cast_add, h₁, h₂, Units.val_neg, add_neg_cancel]
      have h₃ := (dvd_mul_left (2 * ℓ) m).trans ((ZMod.natCast_eq_zero_iff _ _).1 h₀)
      have h₄ := Nat.dvd_sub h₃ (mul_dvd_mul_left 2 (dvd_add h h'))
      rw [show q₁ + q₂ - 2 * ((q₁ - 1) / 2 + (q₂ - 1) / 2) = 2 by grind] at h₄
      have := Nat.le_of_dvd two_pos h₄
      omega
    · rw [← ZMod.intCast_eq_intCast_iff, ← hva]
      have := congrArg (ZMod.castHom (dvd_mul_right m (2 * ℓ)) (ZMod m)) h₂
      rw [map_natCast, Units.val_neg, map_neg] at this
      simp [this]
  · refine ⟨q₁, hp₁, hodd₁, h, 1, ?_⟩
    rw [← ZMod.intCast_eq_intCast_iff, ← hva, ← h₁]
    simp

end Nat

namespace Ideal

/-- **Primes up to sign in a residue class of a localization of `ℤ`.** Let `A` be a localization of
`ℤ`, let `B` be a nonzero ideal of `A`, let `a` be invertible modulo `B` and let `ℓ ≠ 1`. There are
an odd prime `q` and a sign `ε` such that `ε q ≡ a` modulo `B` and `ℓ` does not divide
`(q - 1) / 2`. -/
theorem exists_prime_units_mul_sub_mem_and_not_dvd_half {A : Type*} [CommRing A] (M : Submonoid ℤ)
    [IsLocalization M A] {B : Ideal A} (hB : B ≠ ⊥) {a : A} (ha : IsUnit (Ideal.Quotient.mk B a))
    {ℓ : ℕ} (hℓ : ℓ ≠ 1) :
    ∃ q : ℕ, q.Prime ∧ Odd q ∧ ¬ ℓ ∣ (q - 1) / 2 ∧ ∃ ε : ℤˣ, ((ε * q : ℤ) : A) - a ∈ B := by
  have hsurj := Ring.HasFiniteQuotients.surjective_algebraMap_quotient_of_isLocalization A M hB
  obtain ⟨b, hb⟩ := ha.exists_right_inv
  obtain ⟨z, hz⟩ := hsurj (Ideal.Quotient.mk B a)
  obtain ⟨z', rfl⟩ := hsurj b
  -- `B ∩ ℤ` is generated by the positive integer `m`
  set m := Ideal.absNorm (B.under ℤ) with hm
  have hmem {n : ℤ} : (m : ℤ) ∣ n ↔ algebraMap ℤ (A ⧸ B) n = 0 := by
    rw [hm, ← Int.cast_mem_ideal_iff, ← Ideal.Quotient.eq_zero_iff_mem, map_intCast, eq_intCast]
  have hm₀ : m ≠ 0 := fun h ↦ hB (by
    rw [← IsLocalization.map_under M A B, ← Int.ideal_span_absNorm_eq_self (B.under ℤ), ← hm, h]
    simp)
  have hcop : IsCoprime z m := by
    obtain ⟨c, hc⟩ : (m : ℤ) ∣ z * z' - 1 := by
      rw [hmem, map_sub, map_mul, map_one, hz, hb, sub_self]
    exact ⟨z', -c, by linear_combination hc⟩
  obtain ⟨q, hq, hodd, hℓq, ε, hε⟩ := Nat.exists_prime_units_mul_modEq_and_not_dvd_half hm₀ hℓ hcop
  refine ⟨q, hq, hodd, hℓq, ε, ?_⟩
  have h := hmem.1 hε.symm.dvd
  rw [map_sub, hz, sub_eq_zero] at h
  rw [← Ideal.Quotient.eq, ← h, ← eq_intCast (algebraMap ℤ A), Ideal.Quotient.mk_algebraMap]

end Ideal

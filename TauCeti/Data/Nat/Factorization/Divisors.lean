/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.NumberTheory.Divisors
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Order.RelIso.Basic

/-!
# Divisors as a product of finite chains

For a nonzero natural number `m`, taking prime exponents identifies the divisors of `m`,
ordered by divisibility, with the product of chains `Fin (m.factorization p + 1)` over
`p : m.primeFactors`. The inverse multiplies the corresponding prime powers.

`Nat.divisorsFactorizationRelIso` bundles this identification as a relation isomorphism:
the relation on divisors is divisibility, rather than the numerical order inherited from `ℕ`.
Thus no alternative order instance on a subtype of `ℕ` is needed. The isomorphism preserves
rank: the number of prime factors with multiplicity is the sum of the coordinates. In particular
the divisors with `k` prime factors are as many as the points of coordinate sum `k`. This
allows chain and antichain statements for products of chains to be transferred to divisors.

The construction uses Mathlib's `Nat.factorization_le_iff_dvd` to compare exponents and
`Nat.prod_primeFactors_coe_pow_factorization` to reconstruct a number.
-/

public section

open Finset
open scoped ArithmeticFunction.Omega

namespace Nat

private def divisorExponents (m : ℕ) (d : m.divisors) :
    (p : m.primeFactors) → Fin (m.factorization p + 1) :=
  fun p ↦ ⟨d.val.factorization p,
    Nat.lt_succ_of_le ((factorization_le_iff_dvd
      (pos_of_mem_divisors d.property).ne'
      (ne_zero_of_mem_divisors d.property)).mpr (dvd_of_mem_divisors d.property) p)⟩

private def divisorOfExponents (m : ℕ) (hm : m ≠ 0)
    (f : (p : m.primeFactors) → Fin (m.factorization p + 1)) : m.divisors := by
  refine ⟨∏ p : m.primeFactors, p.val ^ (f p).val, mem_divisors.mpr ⟨?_, hm⟩⟩
  exact (prod_dvd_prod_of_dvd _ _ fun p _ ↦
    pow_dvd_pow p.val (Nat.le_of_lt_succ (f p).isLt)).trans
      (dvd_of_eq (prod_primeFactors_coe_pow_factorization hm).symm)

private theorem factorization_divisorOfExponents (m : ℕ) (hm : m ≠ 0)
    (f : (p : m.primeFactors) → Fin (m.factorization p + 1)) (p : m.primeFactors) :
    (divisorOfExponents m hm f).val.factorization p = (f p).val := by
  have hne (q : m.primeFactors) : q.val ^ (f q).val ≠ 0 :=
    pow_ne_zero _ (prime_of_mem_primeFactors q.property).ne_zero
  calc
    (divisorOfExponents m hm f).val.factorization p =
        ∑ q : m.primeFactors, if q = p then (f q).val else 0 := by
      rw [divisorOfExponents, factorization_prod (fun q _ ↦ hne q)]
      simp only [sum_apply]
      apply sum_congr rfl
      intro q _
      rw [(prime_of_mem_primeFactors q.property).factorization_pow, Finsupp.single_apply]
      simp only [Subtype.ext_iff, @eq_comm _ (p : ℕ)]
    _ = (f p).val := by simp

private theorem divisorOfExponents_divisorExponents (m : ℕ) (hm : m ≠ 0)
    (d : m.divisors) : divisorOfExponents m hm (divisorExponents m d) = d := by
  apply Subtype.ext
  apply eq_of_factorization_eq
    (pos_of_mem_divisors (divisorOfExponents m hm _).property).ne'
    (pos_of_mem_divisors d.property).ne'
  intro p
  by_cases hp : p ∈ m.primeFactors
  · exact factorization_divisorOfExponents m hm _ ⟨p, hp⟩
  · have hzero (e : m.divisors) : e.val.factorization p = 0 :=
      Finsupp.support_subset_iff.mp
        (primeFactors_mono (dvd_of_mem_divisors e.property) hm) p hp
    rw [hzero, hzero]

/-- Prime exponents identify the divisors of a nonzero natural number, ordered by divisibility,
with the product of the finite chains of possible exponents. -/
def divisorsFactorizationRelIso (m : ℕ) (hm : m ≠ 0) :
    (fun d e : m.divisors ↦ d.val ∣ e.val) ≃r
      ((· ≤ ·) : ((p : m.primeFactors) → Fin (m.factorization p + 1)) → _ → Prop) where
  toFun := divisorExponents m
  invFun := divisorOfExponents m hm
  left_inv := divisorOfExponents_divisorExponents m hm
  right_inv f := by
    funext p
    exact Fin.ext (factorization_divisorOfExponents m hm f p)
  map_rel_iff' := by
    intro d e
    constructor
    · intro h
      apply (factorization_le_iff_dvd
        (pos_of_mem_divisors d.property).ne'
        (pos_of_mem_divisors e.property).ne').mp
      exact (Finsupp.le_iff' _ _
        (primeFactors_mono (dvd_of_mem_divisors d.property) hm)).mpr fun p hp ↦ h ⟨p, hp⟩
    · intro h p
      exact (factorization_le_iff_dvd
        (pos_of_mem_divisors d.property).ne'
        (pos_of_mem_divisors e.property).ne').mpr h p

/-- The coordinate at `p` is the exponent of `p` in the divisor. -/
@[simp] theorem divisorsFactorizationRelIso_apply (m : ℕ) (hm : m ≠ 0)
    (d : m.divisors) (p : m.primeFactors) :
    ((divisorsFactorizationRelIso m hm d p : Fin (m.factorization p + 1)) : ℕ) =
      d.val.factorization p := (rfl)

/-- The inverse reconstructs a divisor by multiplying its prime powers. -/
@[simp] theorem divisorsFactorizationRelIso_symm_apply (m : ℕ) (hm : m ≠ 0)
    (f : (p : m.primeFactors) → Fin (m.factorization p + 1)) :
    ((divisorsFactorizationRelIso m hm).symm f).val =
      ∏ p : m.primeFactors, p.val ^ (f p).val := (rfl)

/-- The number of prime factors of a divisor, with multiplicity, is the sum of its coordinates. -/
theorem cardFactors_eq_sum_divisorsFactorizationRelIso (m : ℕ) (hm : m ≠ 0)
    (d : m.divisors) :
    Ω d.val = ∑ p : m.primeFactors, (divisorsFactorizationRelIso m hm d p).val := by
  rw [ArithmeticFunction.cardFactors_eq_sum_factorization]
  simp only [divisorsFactorizationRelIso_apply, sum_coe_sort]
  apply Finsupp.sum_of_support_subset
  · exact primeFactors_mono (dvd_of_mem_divisors d.property) hm
  · simp

/-- A divisor of `m` has at most as many prime factors, counted with multiplicity, as `m`. -/
theorem cardFactors_le_of_mem_divisors {d m : ℕ} (hd : d ∈ m.divisors) : Ω d ≤ Ω m := by
  simpa only [ArithmeticFunction.cardFactors_apply] using
    (primeFactorsList_sublist_of_dvd (dvd_of_mem_divisors hd)
      (ne_zero_of_mem_divisors hd)).length_le

/-- The divisors of `m` with `k` prime factors, counted with multiplicity, are as many as the points
of coordinate sum `k` in the product of the chains of possible exponents. -/
theorem card_filter_cardFactors_eq_card_piFin (m : ℕ) (hm : m ≠ 0) (k : ℕ) :
    #{d ∈ m.divisors | Ω d = k} =
      #{f : (p : m.primeFactors) → Fin (m.factorization p + 1) | ∑ p, (f p : ℕ) = k} := by
  let e := divisorsFactorizationRelIso m hm
  refine (card_bij (fun f _ ↦ (e.symm f).val) (fun f hf ↦ ?_)
    (fun f _ g _ h ↦ e.symm.injective (Subtype.ext h)) (fun d hd ↦ ?_)).symm
  · refine mem_filter.mpr ⟨(e.symm f).property, ?_⟩
    rw [cardFactors_eq_sum_divisorsFactorizationRelIso m hm]
    simpa only [e, RelIso.apply_symm_apply] using (mem_filter.mp hf).2
  · obtain ⟨hd, hgrade⟩ := mem_filter.mp hd
    refine ⟨e ⟨d, hd⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
    · exact (cardFactors_eq_sum_divisorsFactorizationRelIso m hm ⟨d, hd⟩).symm.trans hgrade
    · exact congrArg Subtype.val (e.symm_apply_apply ⟨d, hd⟩)

/-- The exponents of `m` add up to its number of prime factors, counted with multiplicity. -/
theorem sum_primeFactors_factorization (m : ℕ) :
    ∑ p : m.primeFactors, m.factorization p = Ω m := by
  rw [ArithmeticFunction.cardFactors_eq_sum_factorization, Finsupp.sum, support_factorization,
    sum_coe_sort m.primeFactors m.factorization]

end Nat

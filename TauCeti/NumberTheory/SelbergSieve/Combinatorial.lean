/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ZMod.Defs
public import Mathlib.NumberTheory.SelbergSieve
import Mathlib.Data.Finset.NatDivisors
import Mathlib.Data.ZMod.Basic
import TauCeti.NumberTheory.SelbergSieve.Legendre

/-!
# Brun's combinatorial sieve coefficients

Brun's sieve replaces the Möbius function in Legendre's identity `S = ∑_{d ∣ P} μ(d) A_d` by
truncations `λ⁺` and `λ⁻` with `∑_{d ∣ P} λ⁻(d) A_d ≤ S ≤ ∑_{d ∣ P} λ⁺(d) A_d`, which are
supported on the divisors `d < y` when `1 < y`, `1 ≤ β` and every prime factor of `P` is below
`y`. The truncation is read off the prime factors `p₁ > p₂ > ⋯ > p_r` of `d`, listed in
decreasing order: for parameters `y` and `β`, the `m`-th condition is
`p_m < (y / (p₁ ⋯ p_m)) ^ (1 / β)`, that is (for `0 ≤ y` and `0 < β`) `p_m ^ β * (p₁ ⋯ p_m) < y`.
For a parity `ε`, the divisor `d` is kept when the conditions with index `m ≡ ε (mod 2)` hold, and
`λ_ε(d) = μ(d)` on kept divisors of `P`, `0` elsewhere; `λ⁺ = λ₁` and `λ⁻ = λ₀`.

The prime `p_m` is the prime `p` of `d` with exactly `m` primes of `d` at least `p`, and
`p₁ ⋯ p_m` is the product of those primes. So the conditions only involve the finite set of
prime factors, which is how `TauCeti.IsBrunAdmissible` states them.

## Main definitions

* `TauCeti.IsBrunAdmissible y β ε S`: the prefix conditions of parity `ε` on a finite set `S`.
* `TauCeti.brunCoeff P y β ε d`: Brun's coefficient `λ_ε(d)` for the sifting product `P`.

## Main results

* `TauCeti.isBrunAdmissible_insert`: adding a new smallest prime adds exactly one condition, so
  `isBrunAdmissible_empty` and this lemma characterize the predicate.
* `TauCeti.isBrunAdmissible_iff_lt_rpow`: the conditions in the form
  `p_m < (y / (p₁ ⋯ p_m)) ^ (1 / β)`, for `0 ≤ y`, `0 < β` and positive elements.
* `TauCeti.brunCoeff_one`, `TauCeti.abs_brunCoeff_le_one`, `TauCeti.brunCoeff_eq_moebius_iff`:
  the coefficients are `1` at `1`, bounded by one, and equal to `μ` exactly on kept divisors.
* `TauCeti.lt_of_brunCoeff_ne_zero`: for `1 < y`, `1 ≤ β` and every prime of `P` below `y`, the
  coefficients are supported on `d < y`.
* `TauCeti.sum_divisors_brunCoeff_zero_le` and `TauCeti.le_sum_divisors_brunCoeff_one`: Brun's
  pointwise brackets `∑_{d ∣ r} λ⁻(d) ≤ 1_{r = 1} ≤ ∑_{d ∣ r} λ⁺(d)` for every `r ∣ P`.
* `BoundingSieve.sum_brunCoeff_zero_mul_multSum_le_siftedSum` and
  `BoundingSieve.siftedSum_le_sum_brunCoeff_one_mul_multSum`: the sieve bounds
  `∑_{d ∣ P} λ⁻(d) A_d ≤ S ≤ ∑_{d ∣ P} λ⁺(d) A_d`; the upper one goes through
  `BoundingSieve.isUpperMoebius_brunCoeff_one` and Mathlib's upper Möbius sieve.
* `BoundingSieve.totalMass_mul_mainSum_brunCoeff_zero_sub_sum_abs_rem_le_siftedSum` and
  `BoundingSieve.siftedSum_le_totalMass_mul_mainSum_brunCoeff_one_add_sum_abs_rem`: the bounds
  with the remainders `R_d` of the divisors `d < y` as the only error,
  `X · mainSum(λ⁻) - ∑_{d ∣ P, d < y} |R_d| ≤ S ≤ X · mainSum(λ⁺) + ∑_{d ∣ P, d < y} |R_d|`.

## Implementation notes

The brackets are exact: for `r ∣ P` with `r ≠ 1` and smallest prime `q`, pairing each divisor
`d` of `r / q` with `q d` leaves `∑_{d ∣ r} λ_ε(d)` as a sum of `μ(d)` over the `d` that are kept
while `q d` is not, and every such `d` has `ω(d) + 1 ≡ ε (mod 2)`.

## References

* K. S. Kedlaya, *Notes on analytic number theory*, Chapter 12, §12.2–§12.3 and Lemma 12.1.
-/

public section

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace TauCeti

/-- **Brun's prefix conditions.** For a finite set `S` of primes, listed decreasingly as
`p₁ > ⋯ > p_r`, the prime `p_m` satisfies `p_m ^ β * (p₁ ⋯ p_m) < y` whenever `m ≡ ε (mod 2)`.
The prime `p_m` is the `p ∈ S` with exactly `m` elements of `S` at least `p`, and `p₁ ⋯ p_m` is
the product of those elements. -/
def IsBrunAdmissible (y β : ℝ) (ε : ZMod 2) (S : Finset ℕ) : Prop :=
  ∀ p ∈ S, ((#{q ∈ S | p ≤ q} : ℕ) : ZMod 2) = ε →
    (p : ℝ) ^ β * ∏ q ∈ S with p ≤ q, (q : ℝ) < y

/-- Unfolding Brun's prefix conditions. -/
theorem isBrunAdmissible_iff {y β : ℝ} {ε : ZMod 2} {S : Finset ℕ} :
    IsBrunAdmissible y β ε S ↔ ∀ p ∈ S, ((#{q ∈ S | p ≤ q} : ℕ) : ZMod 2) = ε →
      (p : ℝ) ^ β * ∏ q ∈ S with p ≤ q, (q : ℝ) < y :=
  Iff.rfl

/-- The empty set of primes imposes no condition. -/
@[simp]
theorem isBrunAdmissible_empty (y β : ℝ) (ε : ZMod 2) : IsBrunAdmissible y β ε ∅ := by
  simp [isBrunAdmissible_iff]

/-- Adding a new smallest element `q` to `S` keeps the conditions of `S` and adds one condition,
at position `#S + 1`: it reads `q ^ β * (q * ∏ S) < y`. -/
theorem isBrunAdmissible_insert {y β : ℝ} {ε : ZMod 2} {S : Finset ℕ} {q : ℕ}
    (hq : ∀ p ∈ S, q < p) :
    IsBrunAdmissible y β ε (insert q S) ↔ IsBrunAdmissible y β ε S ∧
      (((#S + 1 : ℕ) : ZMod 2) = ε → (q : ℝ) ^ β * (q * ∏ p ∈ S, (p : ℝ)) < y) := by
  have hqS : q ∉ S := fun h ↦ (hq q h).false
  have hfilter (p : ℕ) (hp : p ∈ S) : {r ∈ insert q S | p ≤ r} = {r ∈ S | p ≤ r} := by
    rw [filter_insert, ite_eq_right (not_le.2 (hq p hp))]
  have hfilter_q : {r ∈ insert q S | q ≤ r} = insert q S :=
    filter_true_of_mem fun r hr ↦ (mem_insert.1 hr).elim (·.ge) fun hr ↦ (hq r hr).le
  have hlast : (((#{r ∈ insert q S | q ≤ r} : ℕ) : ZMod 2) = ε →
      (q : ℝ) ^ β * ∏ r ∈ insert q S with q ≤ r, (r : ℝ) < y) ↔
      (((#S + 1 : ℕ) : ZMod 2) = ε → (q : ℝ) ^ β * (q * ∏ p ∈ S, (p : ℝ)) < y) := by
    rw [hfilter_q, card_insert_of_notMem hqS, prod_insert hqS]
  refine ⟨fun h ↦ ⟨fun p hp ↦ ?_, hlast.1 (h q (mem_insert_self q S))⟩, fun ⟨h, hq'⟩ p hp ↦ ?_⟩
  · simpa only [hfilter p hp] using h p (mem_insert_of_mem hp)
  · rcases mem_insert.1 hp with rfl | hp
    · exact hlast.2 hq'
    · simpa only [hfilter p hp] using h p hp

/-- Brun's prefix conditions in the form `p_m < (y / (p₁ ⋯ p_m)) ^ (1 / β)`, for `0 ≤ y`,
`0 < β` and a set of positive integers. -/
theorem isBrunAdmissible_iff_lt_rpow {y β : ℝ} {ε : ZMod 2} {S : Finset ℕ} (hy : 0 ≤ y)
    (hβ : 0 < β) (hS : ∀ p ∈ S, 0 < p) :
    IsBrunAdmissible y β ε S ↔ ∀ p ∈ S, ((#{q ∈ S | p ≤ q} : ℕ) : ZMod 2) = ε →
      (p : ℝ) < (y / ∏ q ∈ S with p ≤ q, (q : ℝ)) ^ (1 / β) := by
  refine forall₂_congr fun p _ ↦ imp_congr_right fun _ ↦ ?_
  have hprod : 0 < ∏ q ∈ S with p ≤ q, (q : ℝ) :=
    prod_pos fun q hq ↦ Nat.cast_pos.2 (hS q (mem_filter.1 hq).1)
  rw [one_div, Real.lt_rpow_inv_iff_of_pos (Nat.cast_nonneg p) (div_nonneg hy hprod.le) hβ,
    lt_div_iff₀ hprod]

/-- A nonempty finite set is its smallest element inserted into the set of larger elements. -/
private theorem exists_insert_eq_of_nonempty {α : Type*} [LinearOrder α] {S : Finset α}
    (hne : S.Nonempty) : ∃ q S', q ∉ S' ∧ (∀ p ∈ S', q < p) ∧ insert q S' = S :=
  ⟨_, _, fun h ↦ (min'_lt_of_mem_erase_min' S hne h).false,
    fun _ hp ↦ min'_lt_of_mem_erase_min' S hne hp, insert_erase (min'_mem S hne)⟩

/-- If the prefix conditions hold, `1 < y`, `1 ≤ β` and every element of `S` is below `y`, then
the product of `S` is below `y`. -/
theorem IsBrunAdmissible.prod_lt {y β : ℝ} {ε : ZMod 2} {S : Finset ℕ}
    (h : IsBrunAdmissible y β ε S) (hy : 1 < y) (hβ : 1 ≤ β) (hS : ∀ p ∈ S, (p : ℝ) < y) :
    ∏ p ∈ S, (p : ℝ) < y := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simpa using hy
  -- Split off the smallest element `q` of `S`, with `S = insert q S'`.
  obtain ⟨q, S', hqnot, hqS', rfl⟩ := exists_insert_eq_of_nonempty hne
  rw [prod_insert hqnot]
  rcases Nat.eq_zero_or_pos q with rfl | hq0
  · simpa using zero_lt_one.trans hy
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq0
  obtain ⟨hS', hlast⟩ := (isBrunAdmissible_insert hqS').1 h
  by_cases hpar : ((#S' + 1 : ℕ) : ZMod 2) = ε
  · -- The condition at `q` is active: `q * ∏ S' ≤ q ^ β * (q * ∏ S') < y`.
    refine lt_of_le_of_lt ?_ (hlast hpar)
    exact le_mul_of_one_le_left (by positivity) (Real.one_le_rpow hq1 (by linarith))
  -- Otherwise `S'` is nonempty, and the condition at its smallest element `q'` is active.
  rcases S'.eq_empty_or_nonempty with rfl | hne'
  · simpa using hS q (mem_insert_self q ∅)
  obtain ⟨q', S'', hq'not, hqS'', rfl⟩ := exists_insert_eq_of_nonempty hne'
  have hflip : ∀ a e : ZMod 2, ¬a + 1 + 1 = e → a + 1 = e := by decide
  have hpar' : ((#S'' + 1 : ℕ) : ZMod 2) = ε := by
    rw [card_insert_of_notMem hq'not] at hpar
    push_cast at hpar ⊢
    exact hflip _ _ hpar
  have hlast' := ((isBrunAdmissible_insert hqS'').1 hS').2 hpar'
  rw [← prod_insert hq'not (f := fun p : ℕ ↦ (p : ℝ))] at hlast'
  have hqq' : (q : ℝ) < q' := by exact_mod_cast hqS' q' (mem_insert_self q' S'')
  calc (q : ℝ) * ∏ p ∈ insert q' S'', (p : ℝ) < (q' : ℝ) ^ β * ∏ p ∈ insert q' S'', (p : ℝ) := by
        have : 0 < ∏ p ∈ insert q' S'', (p : ℝ) :=
          prod_pos fun p hp ↦ by exact_mod_cast hq0.trans (hqS' p hp)
        gcongr
        exact hqq'.trans_le (Real.self_le_rpow_of_one_le (by linarith) hβ)
    _ < y := hlast'

/-- **Brun's combinatorial sieve coefficient** `λ_ε(d)` for the sifting product `P`: the Möbius
value `μ(d)` if `d` is a positive divisor of `P` whose prime factors satisfy the prefix conditions
`TauCeti.IsBrunAdmissible y β ε`, and `0` otherwise. Brun's upper and lower coefficients are
`λ⁺ = brunCoeff P y β 1` and `λ⁻ = brunCoeff P y β 0`. -/
noncomputable def brunCoeff (P : ℕ) (y β : ℝ) (ε : ZMod 2) (d : ℕ) : ℝ :=
  open scoped Classical in
  if d ∈ P.divisors ∧ IsBrunAdmissible y β ε d.primeFactors then (μ d : ℝ) else 0

open scoped Classical in
theorem brunCoeff_def (P : ℕ) (y β : ℝ) (ε : ZMod 2) (d : ℕ) :
    brunCoeff P y β ε d =
      if d ∈ P.divisors ∧ IsBrunAdmissible y β ε d.primeFactors then (μ d : ℝ) else 0 :=
  (rfl)

variable {P d : ℕ} {y β : ℝ} {ε : ZMod 2}

/-- On a divisor of `P` satisfying the prefix conditions, Brun's coefficient is `μ(d)`. -/
theorem brunCoeff_eq_moebius (hd : d ∈ P.divisors)
    (h : IsBrunAdmissible y β ε d.primeFactors) : brunCoeff P y β ε d = μ d := by
  classical
  rw [brunCoeff_def, ite_eq_left ⟨hd, h⟩]

/-- Brun's coefficient vanishes off the positive divisors of `P`; in particular at `d = 0`. -/
theorem brunCoeff_eq_zero_of_notMem_divisors (hd : d ∉ P.divisors) :
    brunCoeff P y β ε d = 0 := by
  classical
  rw [brunCoeff_def, ite_eq_right fun h ↦ hd h.1]

/-- Brun's coefficient vanishes when the prefix conditions fail. -/
theorem brunCoeff_eq_zero_of_not_isBrunAdmissible
    (h : ¬IsBrunAdmissible y β ε d.primeFactors) : brunCoeff P y β ε d = 0 := by
  classical
  rw [brunCoeff_def, ite_eq_right fun h' ↦ h h'.2]

/-- Brun's coefficients are `1` at `1`. -/
theorem brunCoeff_one (hP : P ≠ 0) : brunCoeff P y β ε 1 = 1 := by
  rw [brunCoeff_eq_moebius (Nat.one_mem_divisors.2 hP) (by simp), moebius_apply_one, Int.cast_one]

/-- Brun's coefficients have modulus at most one. -/
theorem abs_brunCoeff_le_one : |brunCoeff P y β ε d| ≤ 1 := by
  classical
  rw [brunCoeff_def]
  split_ifs
  · exact_mod_cast abs_moebius_le_one
  · simp

/-- For squarefree `P`, Brun's coefficient is nonzero exactly on the divisors of `P` satisfying
the prefix conditions. -/
theorem brunCoeff_ne_zero_iff (hP : Squarefree P) :
    brunCoeff P y β ε d ≠ 0 ↔ d ∣ P ∧ IsBrunAdmissible y β ε d.primeFactors := by
  by_cases h : d ∈ P.divisors ∧ IsBrunAdmissible y β ε d.primeFactors
  · have hdP := Nat.dvd_of_mem_divisors h.1
    rw [brunCoeff_eq_moebius h.1 h.2, Int.cast_ne_zero, moebius_ne_zero_iff_squarefree]
    exact iff_of_true (hP.squarefree_of_dvd hdP) ⟨hdP, h.2⟩
  · classical
    rw [brunCoeff_def, ite_eq_right h]
    simpa [hP.ne_zero] using h

/-- For squarefree `P` and `d ∣ P`, Brun's coefficient equals `μ(d)` exactly when the prefix
conditions hold. -/
theorem brunCoeff_eq_moebius_iff (hP : Squarefree P) (hd : d ∣ P) :
    brunCoeff P y β ε d = μ d ↔ IsBrunAdmissible y β ε d.primeFactors := by
  refine ⟨fun h ↦ ((brunCoeff_ne_zero_iff hP).1 ?_).2,
    brunCoeff_eq_moebius (Nat.mem_divisors.2 ⟨hd, hP.ne_zero⟩)⟩
  rw [h, Int.cast_ne_zero, moebius_ne_zero_iff_squarefree]
  exact hP.squarefree_of_dvd hd

/-- **Support of Brun's coefficients.** If `1 < y`, `1 ≤ β` and every prime factor of `P` is
below `y`, then Brun's coefficients vanish on the divisors `d ≥ y`. -/
theorem lt_of_brunCoeff_ne_zero (hy : 1 < y) (hβ : 1 ≤ β)
    (hP : ∀ p ∈ P.primeFactors, (p : ℝ) < y) (h : brunCoeff P y β ε d ≠ 0) : (d : ℝ) < y := by
  classical
  rw [brunCoeff_def] at h
  split_ifs at h with hd
  swap
  · exact absurd rfl h
  have hsq : Squarefree d := moebius_ne_zero_iff_squarefree.1 (by exact_mod_cast h)
  have hsub := Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hd.1) (Nat.mem_divisors.1 hd.1).2
  rw [← Nat.prod_primeFactors_of_squarefree hsq, Nat.cast_prod]
  exact hd.2.prod_lt hy hβ fun p hp ↦ hP p (hsub hp)

/-- For a prime `q` not dividing `m`, the divisors of `q m` are the divisors `d` of `m` together
with the `q d`. -/
private theorem sum_divisors_prime_mul {M : Type*} [AddCommMonoid M] {q m : ℕ} (hq : q.Prime)
    (hqm : ¬q ∣ m) (f : ℕ → M) :
    ∑ d ∈ (q * m).divisors, f d = ∑ d ∈ m.divisors, (f d + f (q * d)) := by
  rw [((Nat.Prime.coprime_iff_not_dvd hq).2 hqm).divisors_mul, sum_map]
  simp [sum_attach (f := fun p : ℕ × ℕ ↦ f (p.1 * p.2)), sum_product, hq.divisors,
    sum_pair hq.one_lt.ne, sum_add_distrib]

open scoped Classical in
/-- Pairing `d` with `q d`, for a prime `q` below every prime factor of `d`: the two coefficients
cancel unless `d` satisfies the prefix conditions and `q d` does not, and then their sum is
`μ(d)`. -/
private theorem brunCoeff_add_brunCoeff_prime_mul {q : ℕ} (hq : q.Prime)
    (hlt : ∀ p ∈ d.primeFactors, q < p) (hdP : d ∈ P.divisors) (hqdP : q * d ∈ P.divisors) :
    brunCoeff P y β ε d + brunCoeff P y β ε (q * d) =
      if IsBrunAdmissible y β ε d.primeFactors ∧
        ¬IsBrunAdmissible y β ε (insert q d.primeFactors) then (μ d : ℝ) else 0 := by
  have hd0 : d ≠ 0 := Nat.pos_iff_ne_zero.1 (Nat.pos_of_mem_divisors hdP)
  have hqd : ¬q ∣ d := fun h ↦
    (hlt q (Nat.mem_primeFactors.2 ⟨hq, h, hd0⟩)).false
  have hpf : (q * d).primeFactors = insert q d.primeFactors := by
    rw [Nat.primeFactors_mul hq.ne_zero hd0, hq.primeFactors, singleton_union]
  have hμ : (μ (q * d) : ℝ) = -μ d := by
    rw [isMultiplicative_moebius.map_mul_of_coprime ((Nat.Prime.coprime_iff_not_dvd hq).2 hqd),
      moebius_apply_prime hq]
    push_cast
    ring
  have himp : IsBrunAdmissible y β ε (insert q d.primeFactors) →
      IsBrunAdmissible y β ε d.primeFactors := fun h ↦ ((isBrunAdmissible_insert hlt).1 h).1
  rw [brunCoeff_def, brunCoeff_def, hpf]
  simp only [hdP, hqdP, true_and, hμ]
  by_cases h₂ : IsBrunAdmissible y β ε (insert q d.primeFactors)
  · simp [himp h₂, h₂]
  · by_cases h₁ : IsBrunAdmissible y β ε d.primeFactors <;> simp [h₁, h₂]

/-- For `r ∣ P` with `r ≠ 1`, the divisor sum of Brun's coefficients is a sum of
`μ(d) = (-1) ^ ω(d)` over `d` with `ω(d) + 1 ≡ ε (mod 2)`: pairing the divisors `d` of `r / q`,
for the smallest prime `q` of `r`, with `q d` cancels everything except the `d` that satisfy the
prefix conditions while `q d` does not. -/
private theorem exists_sum_divisors_brunCoeff_eq {r : ℕ} (hP : Squarefree P) (hr : r ∣ P)
    (hr1 : r ≠ 1) (y β : ℝ) (ε : ZMod 2) :
    ∃ T : Finset ℕ, (∀ d ∈ T, (μ d : ℝ) = (-1) ^ #d.primeFactors ∧
      ((#d.primeFactors + 1 : ℕ) : ZMod 2) = ε) ∧
      ∑ d ∈ r.divisors, brunCoeff P y β ε d = ∑ d ∈ T, (μ d : ℝ) := by
  classical
  have hrsq : Squarefree r := hP.squarefree_of_dvd hr
  set q := r.minFac
  have hq : q.Prime := Nat.minFac_prime hr1
  obtain ⟨m, hm⟩ : q ∣ r := Nat.minFac_dvd r
  have hqm : ¬q ∣ m := fun h ↦ hq.one_lt.ne'
    (Nat.isUnit_iff.1 (hrsq q (hm ▸ Nat.mul_dvd_mul_left q h)))
  have hmr : m ∣ r := Dvd.intro_left q hm.symm
  -- The prime factors of a divisor `d` of `m` exceed `q`, the smallest prime factor of `r`.
  have hlt (d : ℕ) (hd : d ∣ m) : ∀ p ∈ d.primeFactors, q < p := by
    intro p hp
    have hpm : p ∣ m := (Nat.dvd_of_mem_primeFactors hp).trans hd
    refine lt_of_le_of_ne (Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactors hp).two_le
      (hpm.trans hmr)) ?_
    rintro rfl
    exact hqm hpm
  refine ⟨{d ∈ m.divisors | IsBrunAdmissible y β ε d.primeFactors ∧
      ¬IsBrunAdmissible y β ε (insert q d.primeFactors)}, fun d hd ↦ ?_, ?_⟩
  · obtain ⟨hdm, hadm, hnadm⟩ := mem_filter.1 hd
    have hdm := Nat.dvd_of_mem_divisors hdm
    have hsq : Squarefree d := hrsq.squarefree_of_dvd (hdm.trans hmr)
    refine ⟨?_, ?_⟩
    · rw [moebius_apply_of_squarefree hsq,
        ← (cardDistinctFactors_eq_cardFactors_iff_squarefree hsq.ne_zero).2 hsq,
        cardDistinctFactors_eq_card_primeFactors, Int.cast_pow, Int.cast_neg, Int.cast_one]
    rw [isBrunAdmissible_insert (hlt d hdm)] at hnadm
    by_contra hpar
    exact hnadm ⟨hadm, fun h ↦ absurd h hpar⟩
  rw [hm, sum_divisors_prime_mul hq hqm, sum_filter]
  refine sum_congr rfl fun d hd ↦ ?_
  have hd := Nat.dvd_of_mem_divisors hd
  exact brunCoeff_add_brunCoeff_prime_mul hq (hlt d hd)
    (Nat.mem_divisors.2 ⟨(hd.trans hmr).trans hr, hP.ne_zero⟩)
    (Nat.mem_divisors.2 ⟨(hm ▸ Nat.mul_dvd_mul_left q hd).trans hr, hP.ne_zero⟩)

/-- **Brun's lower bracket.** For squarefree `P` and every `r ∣ P`, the divisor sum of Brun's
lower coefficients `λ⁻ = brunCoeff P y β 0` is at most the indicator of `r = 1`. -/
theorem sum_divisors_brunCoeff_zero_le {r : ℕ} (hP : Squarefree P) (hr : r ∣ P) (y β : ℝ) :
    ∑ d ∈ r.divisors, brunCoeff P y β 0 d ≤ if r = 1 then 1 else 0 := by
  rcases eq_or_ne r 1 with rfl | hr1
  · simp [brunCoeff_one hP.ne_zero]
  obtain ⟨T, hT, hsum⟩ := exists_sum_divisors_brunCoeff_eq hP hr hr1 y β 0
  rw [hsum, ite_eq_right hr1]
  refine sum_nonpos fun d hd ↦ ?_
  obtain ⟨hμ, hpar⟩ := hT d hd
  have hodd : Odd #d.primeFactors := by
    rw [ZMod.natCast_eq_zero_iff_even, Nat.even_add_one, Nat.not_even_iff_odd] at hpar
    exact hpar
  rw [hμ, hodd.neg_one_pow]
  norm_num

/-- **Brun's upper bracket.** For squarefree `P` and every `r ∣ P`, the divisor sum of Brun's
upper coefficients `λ⁺ = brunCoeff P y β 1` is at least the indicator of `r = 1`. -/
theorem le_sum_divisors_brunCoeff_one {r : ℕ} (hP : Squarefree P) (hr : r ∣ P) (y β : ℝ) :
    (if r = 1 then 1 else 0) ≤ ∑ d ∈ r.divisors, brunCoeff P y β 1 d := by
  rcases eq_or_ne r 1 with rfl | hr1
  · simp [brunCoeff_one hP.ne_zero]
  obtain ⟨T, hT, hsum⟩ := exists_sum_divisors_brunCoeff_eq hP hr hr1 y β 1
  rw [hsum, ite_eq_right hr1]
  refine sum_nonneg fun d hd ↦ ?_
  obtain ⟨hμ, hpar⟩ := hT d hd
  have heven : Even #d.primeFactors := by
    rw [ZMod.natCast_eq_one_iff_odd, Nat.odd_add_one, Nat.not_odd_iff_even] at hpar
    exact hpar
  rw [hμ, heven.neg_one_pow]
  norm_num

end TauCeti

namespace BoundingSieve

open TauCeti

/-- Brun's upper coefficients `λ⁺` are upper Möbius coefficients for every sieve, so Mathlib's
`BoundingSieve.siftedSum_le_sum_of_upperMoebius` gives `S ≤ ∑_{d ∣ P} λ⁺(d) A_d`. -/
theorem isUpperMoebius_brunCoeff_one (s : BoundingSieve) (y β : ℝ) :
    IsUpperMoebius (brunCoeff s.prodPrimes y β 1) := by
  intro n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hsum : ∑ d ∈ n.divisors, brunCoeff s.prodPrimes y β 1 d =
      ∑ d ∈ (n.gcd s.prodPrimes).divisors, brunCoeff s.prodPrimes y β 1 d := by
    refine (sum_subset (Nat.divisors_subset_of_dvd hn (Nat.gcd_dvd_left _ _))
      fun d hd hd' ↦ brunCoeff_eq_zero_of_notMem_divisors fun hdP ↦ hd' ?_).symm
    exact Nat.mem_divisors.2 ⟨Nat.dvd_gcd (Nat.dvd_of_mem_divisors hd)
      (Nat.dvd_of_mem_divisors hdP), Nat.gcd_ne_zero_left hn⟩
  rw [hsum]
  refine le_trans ?_ (le_sum_divisors_brunCoeff_one s.prodPrimes_squarefree
    (Nat.gcd_dvd_right _ _) y β)
  split_ifs with h₁ h₂ <;> simp_all

/-- **Brun's upper sieve bound.** `S ≤ ∑_{d ∣ P} λ⁺(d) A_d`. -/
theorem siftedSum_le_sum_brunCoeff_one_mul_multSum (s : BoundingSieve) (y β : ℝ) :
    s.siftedSum ≤ ∑ d ∈ s.prodPrimes.divisors, brunCoeff s.prodPrimes y β 1 d * s.multSum d :=
  s.siftedSum_le_sum_of_upperMoebius _ (s.isUpperMoebius_brunCoeff_one y β)

/-- **Brun's lower sieve bound.** `∑_{d ∣ P} λ⁻(d) A_d ≤ S`. -/
theorem sum_brunCoeff_zero_mul_multSum_le_siftedSum (s : BoundingSieve) (y β : ℝ) :
    ∑ d ∈ s.prodPrimes.divisors, brunCoeff s.prodPrimes y β 0 d * s.multSum d ≤
      s.siftedSum :=
  s.sum_mul_multSum_le_siftedSum fun _ hr ↦
    sum_divisors_brunCoeff_zero_le s.prodPrimes_squarefree hr y β

/-- The error term of Brun's coefficients is at most the sum of `|R_d|` over the divisors
`d < y` of `P`, when `1 < y`, `1 ≤ β` and every prime factor of `P` is below `y`. -/
theorem errSum_brunCoeff_le_sum_abs_rem (s : BoundingSieve) {y β : ℝ} (ε : ZMod 2) (hy : 1 < y)
    (hβ : 1 ≤ β) (hP : ∀ p ∈ s.prodPrimes.primeFactors, (p : ℝ) < y) :
    s.errSum (brunCoeff s.prodPrimes y β ε) ≤
      ∑ d ∈ s.prodPrimes.divisors.filter (fun d : ℕ ↦ (d : ℝ) < y), |s.rem d| := by
  simpa only [one_mul] using s.errSum_le_mul_sum_abs_rem (C := 1)
    (fun _ _ hd ↦ not_imp_comm.1 (lt_of_brunCoeff_ne_zero hy hβ hP) hd)
    fun _ _ _ ↦ abs_brunCoeff_le_one

/-- **Brun's lower bound with remainders below `y`.** If `1 < y`, `1 ≤ β` and every prime factor
of `P` is below `y`, then `X · mainSum(λ⁻) - ∑_{d ∣ P, d < y} |R_d| ≤ S`. -/
theorem totalMass_mul_mainSum_brunCoeff_zero_sub_sum_abs_rem_le_siftedSum (s : BoundingSieve)
    {y β : ℝ} (hy : 1 < y) (hβ : 1 ≤ β) (hP : ∀ p ∈ s.prodPrimes.primeFactors, (p : ℝ) < y) :
    s.totalMass * s.mainSum (brunCoeff s.prodPrimes y β 0) -
        ∑ d ∈ s.prodPrimes.divisors.filter (fun d : ℕ ↦ (d : ℝ) < y), |s.rem d| ≤ s.siftedSum := by
  refine le_trans ?_ (s.totalMass_mul_mainSum_sub_errSum_le_siftedSum fun _ hr ↦
    sum_divisors_brunCoeff_zero_le s.prodPrimes_squarefree hr y β)
  linarith [s.errSum_brunCoeff_le_sum_abs_rem 0 hy hβ hP]

/-- **Brun's upper bound with remainders below `y`.** If `1 < y`, `1 ≤ β` and every prime factor
of `P` is below `y`, then `S ≤ X · mainSum(λ⁺) + ∑_{d ∣ P, d < y} |R_d|`. -/
theorem siftedSum_le_totalMass_mul_mainSum_brunCoeff_one_add_sum_abs_rem (s : BoundingSieve)
    {y β : ℝ} (hy : 1 < y) (hβ : 1 ≤ β) (hP : ∀ p ∈ s.prodPrimes.primeFactors, (p : ℝ) < y) :
    s.siftedSum ≤ s.totalMass * s.mainSum (brunCoeff s.prodPrimes y β 1) +
      ∑ d ∈ s.prodPrimes.divisors.filter (fun d : ℕ ↦ (d : ℝ) < y), |s.rem d| := by
  refine (s.siftedSum_le_mainSum_errSum_of_upperMoebius _
    (s.isUpperMoebius_brunCoeff_one y β)).trans ?_
  linarith [s.errSum_brunCoeff_le_sum_abs_rem 1 hy hβ hP]

end BoundingSieve

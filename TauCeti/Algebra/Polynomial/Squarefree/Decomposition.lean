/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.RingTheory.Radical.Basic

import TauCeti.RingTheory.Polynomial.Radical

/-!
# The squarefree decomposition of a polynomial over a field

Let `F` be a field and `f ∈ F[X]`. Its `i`-th squarefree factor `gᵢ` is the product of the
distinct monic irreducible factors of `f` whose multiplicity in `f` is exactly `i`, read off
Mathlib's normalized factorization. For `f ≠ 0` these give the squarefree decomposition
`f = lc(f) ∏_{1 ≤ i ≤ deg f} gᵢⁱ`, with `g₁, g₂, …` monic, squarefree and pairwise coprime, and
the decomposition is unique among such families. The product `∏ gᵢ` is the radical of `f`. This
is the decomposition that the gcd of `f` with its derivative and Yun's algorithm compute in
characteristic `0` (von zur Gathen–Gerhard, Theorem 14.20 and Algorithm 14.21).

## Main definitions

* `Polynomial.squarefreeFactor f i`: the product of the monic irreducible factors of `f` of
  multiplicity exactly `i`.

## Main results

* `Polynomial.dvd_squarefreeFactor_iff`: an irreducible `p` divides `gᵢ` exactly when `i ≠ 0`
  and `i` is the multiplicity of `normalize p` in `f`.
* `Polynomial.monic_squarefreeFactor`, `Polynomial.squarefree_squarefreeFactor`,
  `Polynomial.isCoprime_squarefreeFactor`: each `gᵢ` is monic and squarefree, and `gᵢ`, `gⱼ` are
  coprime for `i ≠ j`.
* `Polynomial.squarefreeFactor_zero_right`, `Polynomial.squarefreeFactor_eq_one_of_natDegree_lt`:
  `gᵢ = 1` for `i = 0` and for `i > deg f`.
* `Polynomial.prod_squarefreeFactor_pow_eq_prod_primeFactors`:
  `∏_{1 ≤ i ≤ deg f} gᵢ^(e i) = ∏_p p^(e (mult p))` over the monic irreducible factors `p` of `f`,
  for every exponent function `e`.
* `Polynomial.prod_squarefreeFactor_eq_radical`: `∏_{1 ≤ i ≤ deg f} gᵢ = radical f`.
* `Polynomial.C_leadingCoeff_mul_prod_squarefreeFactor_pow`: `f = lc(f) ∏_{1 ≤ i ≤ deg f} gᵢⁱ`.
* `Polynomial.squarefreeFactor_eq_of_C_mul_prod_pow_eq`: if `f = c ∏_{1 ≤ i ≤ m} hᵢⁱ` with
  `c ≠ 0` and `h₁, …, hₘ` monic, squarefree and pairwise coprime, then `gᵢ = hᵢ` for
  `1 ≤ i ≤ m` and `gᵢ = 1` for `i > m`.

## References

* J. von zur Gathen, J. Gerhard, *Modern Computer Algebra*, 3rd ed., Cambridge University Press,
  2013, §14.6, pp. 394–395.

A prior formalization of the decomposition, for monic `f`, is in B. Braams, `lean-POLY`,
`POLY/Squarefree/Decomposition.lean` (<https://github.com/bjbraams/lean-POLY>).
-/

public section

open UniqueFactorizationMonoid

namespace Polynomial

variable {F : Type*} [Field F] [DecidableEq F]

/-- The `i`-th squarefree factor of `f`: the product of the distinct monic irreducible factors
of `f` whose multiplicity in the normalized factorization of `f` is exactly `i`. -/
noncomputable def squarefreeFactor (f : F[X]) (i : ℕ) : F[X] :=
  ∏ p ∈ primeFactors f with (normalizedFactors f).count p = i, p

theorem squarefreeFactor_def (f : F[X]) (i : ℕ) :
    squarefreeFactor f i = ∏ p ∈ primeFactors f with (normalizedFactors f).count p = i, p :=
  (rfl)

/-- Each squarefree factor is monic. -/
theorem monic_squarefreeFactor (f : F[X]) (i : ℕ) : (squarefreeFactor f i).Monic := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp [squarefreeFactor]
  refine monic_prod_of_monic _ _ fun p hp ↦ ?_
  exact ((Polynomial.mem_normalizedFactors_iff hf).mp
    (mem_primeFactors.mp (Finset.mem_filter.mp hp).1)).2.1

/-- Each squarefree factor divides the radical. -/
theorem squarefreeFactor_dvd_radical (f : F[X]) (i : ℕ) : squarefreeFactor f i ∣ radical f :=
  Finset.prod_dvd_prod_of_subset _ _ id (Finset.filter_subset _ _)

/-- Each squarefree factor is squarefree. -/
theorem squarefree_squarefreeFactor (f : F[X]) (i : ℕ) : Squarefree (squarefreeFactor f i) :=
  squarefree_radical.squarefree_of_dvd (squarefreeFactor_dvd_radical f i)

/-- An irreducible polynomial `p` divides the `i`-th squarefree factor of `f` if and only if
`i ≠ 0` and `i` is the multiplicity of the monic polynomial `normalize p` in the normalized
factorization of `f`. -/
theorem dvd_squarefreeFactor_iff {f p : F[X]} (hp : Irreducible p) {i : ℕ} :
    p ∣ squarefreeFactor f i ↔ i ≠ 0 ∧ (normalizedFactors f).count (normalize p) = i := by
  rw [squarefreeFactor, hp.prime.dvd_finsetProd_iff]
  constructor
  · rintro ⟨q, hqi, hpq⟩
    obtain ⟨hq, rfl⟩ := Finset.mem_filter.mp hqi
    have hq' := mem_primeFactors.mp hq
    have hnorm : normalize p = q := by
      rw [← normalize_normalized_factor q hq']
      exact normalize_eq_normalize hpq
        (hp.associated_of_dvd (irreducible_of_normalized_factor q hq') hpq).symm.dvd
    subst hnorm
    exact ⟨Multiset.count_ne_zero.mpr hq', rfl⟩
  · rintro ⟨hi, rfl⟩
    refine ⟨normalize p, Finset.mem_filter.mpr ⟨?_, rfl⟩, dvd_normalize_iff.mpr dvd_rfl⟩
    exact mem_primeFactors.mpr (Multiset.count_ne_zero.mp hi)

/-- Squarefree factors of distinct indices are coprime. -/
theorem isCoprime_squarefreeFactor (f : F[X]) {i j : ℕ} (hij : i ≠ j) :
    IsCoprime (squarefreeFactor f i) (squarefreeFactor f j) := by
  refine isCoprime_of_irreducible_dvd (fun h ↦ (monic_squarefreeFactor f i).ne_zero h.1) ?_
  intro p hp hpi hpj
  rw [dvd_squarefreeFactor_iff hp] at hpi hpj
  exact hij (hpi.2.symm.trans hpj.2)

/-- The squarefree factor of index `0` is `1`: every factor has positive multiplicity. -/
@[simp]
theorem squarefreeFactor_zero_right (f : F[X]) : squarefreeFactor f 0 = 1 :=
  Finset.prod_eq_one fun _ hp ↦ absurd (Finset.mem_filter.mp hp).2 <|
    Multiset.count_ne_zero.mpr (mem_primeFactors.mp (Finset.mem_filter.mp hp).1)

/-- Every squarefree factor of `0` is `1`, since the normalized factorization of `0` is empty. -/
@[simp]
theorem squarefreeFactor_zero_left (i : ℕ) : squarefreeFactor (0 : F[X]) i = 1 := by
  simp [squarefreeFactor]

/-- A polynomial over a field has at most as many irreducible factors, counted with multiplicity,
as its degree. -/
theorem card_normalizedFactors_le_natDegree (f : F[X]) :
    Multiset.card (normalizedFactors f) ≤ f.natDegree := by
  rw [← sum_natDegree_normalizedFactors f]
  simpa using Multiset.card_nsmul_le_sum (s := (normalizedFactors f).map natDegree) (a := 1)
    fun n hn ↦ by
      obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.mp hn
      exact (irreducible_of_normalized_factor q hq).natDegree_pos

/-- The squarefree factors of index larger than the degree are `1`. -/
theorem squarefreeFactor_eq_one_of_natDegree_lt {f : F[X]} {i : ℕ} (hi : f.natDegree < i) :
    squarefreeFactor f i = 1 :=
  Finset.prod_eq_one fun p hp ↦ absurd (Finset.mem_filter.mp hp).2
    ((Multiset.count_le_card p _).trans (card_normalizedFactors_le_natDegree f) |>.trans_lt hi).ne

/-- Regrouping the prime factors of `f` by multiplicity: for every exponent function `e`,
`∏_{1 ≤ i ≤ deg f} gᵢ^(e i)` is the product of `p^(e (mult p))` over the monic irreducible
factors `p` of `f`. -/
theorem prod_squarefreeFactor_pow_eq_prod_primeFactors (f : F[X]) (e : ℕ → ℕ) :
    ∏ i ∈ Finset.Icc 1 f.natDegree, squarefreeFactor f i ^ e i =
      ∏ p ∈ primeFactors f, p ^ e ((normalizedFactors f).count p) := by
  have hmaps : ∀ p ∈ primeFactors f,
      (normalizedFactors f).count p ∈ Finset.Icc 1 f.natDegree := fun p hp ↦
    Finset.mem_Icc.mpr ⟨Multiset.one_le_count_iff_mem.mpr (mem_primeFactors.mp hp),
      (Multiset.count_le_card p _).trans (card_normalizedFactors_le_natDegree f)⟩
  rw [← Finset.prod_fiberwise_of_maps_to hmaps]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [squarefreeFactor, ← Finset.prod_pow]
  exact Finset.prod_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]

/-- The product of the squarefree factors is the radical. -/
theorem prod_squarefreeFactor_eq_radical (f : F[X]) :
    ∏ i ∈ Finset.Icc 1 f.natDegree, squarefreeFactor f i = radical f := by
  simpa [radical] using prod_squarefreeFactor_pow_eq_prod_primeFactors f fun _ ↦ 1

/-- The squarefree decomposition: `f = lc(f) ∏_{1 ≤ i ≤ deg f} gᵢⁱ`. -/
theorem C_leadingCoeff_mul_prod_squarefreeFactor_pow (f : F[X]) :
    C f.leadingCoeff * ∏ i ∈ Finset.Icc 1 f.natDegree, squarefreeFactor f i ^ i = f := by
  have h := prod_squarefreeFactor_pow_eq_prod_primeFactors f id
  simp only [id] at h
  rw [h, ← toFinset_normalizedFactors, ← Finset.prod_multiset_count,
    leadingCoeff_mul_prod_normalizedFactors]

/-- Uniqueness of the squarefree decomposition: if `f = c ∏_{1 ≤ i ≤ m} gᵢⁱ` with `c ≠ 0` and
`g₁, …, gₘ` monic, squarefree and pairwise coprime, then `gᵢ` is the `i`-th squarefree factor of
`f` for `1 ≤ i ≤ m`, and the squarefree factors of index `i > m` are `1`. -/
theorem squarefreeFactor_eq_of_C_mul_prod_pow_eq {f : F[X]} {c : F} {m : ℕ} {g : ℕ → F[X]}
    (hc : c ≠ 0) (hmonic : ∀ i ∈ Finset.Icc 1 m, (g i).Monic)
    (hsq : ∀ i ∈ Finset.Icc 1 m, Squarefree (g i))
    (hcop : ∀ i ∈ Finset.Icc 1 m, ∀ j ∈ Finset.Icc 1 m, i ≠ j → IsCoprime (g i) (g j))
    (hf : C c * ∏ i ∈ Finset.Icc 1 m, g i ^ i = f) {i : ℕ} (hi : 1 ≤ i) :
    squarefreeFactor f i = if i ≤ m then g i else 1 := by
  set s := Finset.Icc 1 m
  have hne : ∀ j ∈ s, g j ≠ 0 := fun j hj ↦ (hmonic j hj).ne_zero
  -- The normalized factorization of `f` is `∑ⱼ j • normalizedFactors (g j)`.
  have hnf : normalizedFactors f = ∑ j ∈ s, j • normalizedFactors (g j) := by
    have h0 : (0 : F[X]) ∉ s.val.map fun j ↦ g j ^ j := by
      simpa [eq_comm] using fun j hj ↦ pow_ne_zero j (hne j hj)
    rw [← hf, normalizedFactors_mul (C_ne_zero.mpr hc) (Finset.prod_ne_zero_iff.mpr
        fun j hj ↦ pow_ne_zero j (hne j hj)), normalizedFactors_of_isUnit (isUnit_C.mpr
        hc.isUnit), zero_add, Finset.prod_eq_multiset_prod, normalizedFactors_multiset_prod _ h0,
      Multiset.map_map]
    simp only [Function.comp_def, normalizedFactors_pow]
    rw [Finset.sum_eq_multiset_sum]
  -- A monic irreducible factor of `g k` has multiplicity `k` in `f`.
  have hcount : ∀ k ∈ s, ∀ p ∈ normalizedFactors (g k), (normalizedFactors f).count p = k := by
    intro k hk p hp
    rw [hnf, Multiset.count_sum', Finset.sum_eq_single k]
    · rw [Multiset.count_nsmul, Multiset.count_eq_one_of_mem
        ((squarefree_iff_nodup_normalizedFactors (hne k hk)).mp (hsq k hk)) hp, mul_one]
    · intro j hj hjk
      rw [Multiset.count_nsmul, Multiset.count_eq_zero.mpr fun hpj ↦ Multiset.disjoint_left.mp
        (disjoint_normalizedFactors (hcop j hj k hk hjk).isRelPrime) hpj hp, mul_zero]
    · exact fun hk' ↦ absurd hk hk'
  have hmem : ∀ p ∈ normalizedFactors f, ∃ k ∈ s, p ∈ normalizedFactors (g k) := by
    rw [hnf]
    intro p hp
    obtain ⟨k, hk, hpk⟩ := Multiset.mem_sum.mp hp
    exact ⟨k, hk, Multiset.mem_of_mem_nsmul hpk⟩
  -- Both sides are monic and squarefree with the same monic irreducible factors.
  have hb : (if i ≤ m then g i else 1).Monic ∧ Squarefree (if i ≤ m then g i else 1) := by
    split_ifs with him
    · exact ⟨hmonic i (Finset.mem_Icc.mpr ⟨hi, him⟩), hsq i (Finset.mem_Icc.mpr ⟨hi, him⟩)⟩
    · exact ⟨monic_one, squarefree_one⟩
  rw [← radical_eq_self_iff.mpr hb, radical, squarefreeFactor]
  refine Finset.prod_congr (Finset.ext fun p ↦ ?_) fun _ _ ↦ rfl
  simp only [Finset.mem_filter, mem_primeFactors]
  constructor
  · rintro ⟨hp, rfl⟩
    obtain ⟨k, hk, hpk⟩ := hmem p hp
    rw [hcount k hk p hpk]
    simpa [(Finset.mem_Icc.mp hk).2] using hpk
  · intro hp
    split_ifs at hp with him
    · have hpi := hcount i (Finset.mem_Icc.mpr ⟨hi, him⟩) p hp
      exact ⟨Multiset.count_ne_zero.mp (hpi ▸ (Nat.one_le_iff_ne_zero.mp hi)), hpi⟩
    · simp at hp

end Polynomial

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.RingTheory.Radical.Basic

import Mathlib.RingTheory.Coprime.Lemmas
import TauCeti.RingTheory.Polynomial.Factors

/-!
# The squarefree decomposition of a polynomial over a field

Let `F` be a field and `f ∈ F[X]`. The `i`-th squarefree factor `gᵢ` of `f` is the product of
the distinct monic irreducible factors of `f` of multiplicity exactly `i` in Mathlib's normalized
factorization. Grouping the normalized factorization by multiplicity gives the squarefree
decomposition `f = lc(f) ∏_{1 ≤ i ≤ deg f} gᵢⁱ`, with `g₁, g₂, …` monic, squarefree and pairwise
coprime, and `gᵢ = 1` for `i = 0` and for `i > deg f`. For `f ≠ 0` these properties determine the
family: if `f = c ∏_{1 ≤ i ≤ m} hᵢⁱ` with `c ≠ 0` and `h₁, …, hₘ` monic, squarefree and pairwise
coprime, then `gᵢ = hᵢ` for `1 ≤ i ≤ m` and `gᵢ = 1` for `i > m`. For `f = 0` every `gᵢ` is `1`
by convention. The product `∏ gᵢ` is the radical of `f`. When `f ≠ 0` and either `F` has
characteristic zero or `deg f` is less than the characteristic of `F`, the squarefree factors are
the output of Yun's algorithm, which computes them from `f` by gcds with the derivative alone.

## Main definitions

* `Polynomial.squarefreeFactor f i`: the `i`-th squarefree factor of `f`.

## Main results

* `Polynomial.normalizedFactors_squarefreeFactor`: the normalized factors of `gᵢ` are the
  normalized factors of `f` of multiplicity exactly `i`, each taken once.
* `Polynomial.monic_squarefreeFactor`, `Polynomial.squarefree_squarefreeFactor`,
  `Polynomial.isCoprime_squarefreeFactor`: each `gᵢ` is monic and squarefree, and `gᵢ`, `gⱼ` are
  coprime for `i ≠ j`.
* `Polynomial.squarefreeFactor_eq_one`: `gᵢ = 1` for `i = 0` and for `i > deg f`.
* `Polynomial.prod_squarefreeFactor_eq_radical`: `∏_{1 ≤ i ≤ deg f} gᵢ` is the radical of `f`.
* `Polynomial.C_leadingCoeff_mul_prod_squarefreeFactor_pow`: `f = lc(f) ∏_{1 ≤ i ≤ deg f} gᵢⁱ`.
* `Polynomial.C_leadingCoeff_mul_prod_squarefreeFactor_pow_sub_one`:
  `lc(f) ∏_{1 ≤ i ≤ deg f} gᵢ^(i-1) = f / rad(f)`.
* `Polynomial.mem_Icc_of_dvd_squarefreeFactor`: if a non-unit divides `gⱼ`, then
  `1 ≤ j ≤ deg f`.
* `Polynomial.exists_eq_pow_mul_of_dvd_squarefreeFactor`: for any divisor `p` of `gⱼ`,
  `f = pʲ h` with `p` and `h` coprime.
* `Polynomial.squarefreeFactor_eq_of_C_mul_prod_pow_eq`: if `f = c ∏_{1 ≤ i ≤ m} hᵢⁱ` with
  `c ≠ 0` and `h₁, …, hₘ` monic, squarefree and pairwise coprime, then `gᵢ = hᵢ` for
  `1 ≤ i ≤ m` and `gᵢ = 1` for `i > m`.

## References

* J. von zur Gathen, J. Gerhard, *Modern Computer Algebra*, 3rd ed., Cambridge University Press,
  2013, §14.6, p. 395.

The proof of `Polynomial.exists_eq_pow_mul_of_dvd_squarefreeFactor` is adapted from B. Braams,
`lean-POLY` (<https://github.com/bjbraams/lean-POLY>), `POLY/Squarefree/Decomposition.lean`
(`POLY.Polynomial.exists_eq_pow_mul_of_dvd_squarefreeFactor`), stated there for monic `f`.
-/

public section

open UniqueFactorizationMonoid

namespace Polynomial

variable {F : Type*} [Field F] [DecidableEq F]

/-- The `i`-th squarefree factor of `f`: the product of the distinct monic irreducible factors of
`f` whose multiplicity in the normalized factorization of `f` is exactly `i`. It is `1` for
`i = 0`, for `i > deg f`, and for `f = 0`. -/
noncomputable def squarefreeFactor (f : F[X]) (i : ℕ) : F[X] :=
  ∏ p ∈ primeFactors f with (normalizedFactors f).count p = i, p

/-- The `i`-th squarefree factor of `f` as a product over the prime factors of `f`
(`UniqueFactorizationMonoid.primeFactors`, the distinct normalized factors). -/
theorem squarefreeFactor_def (f : F[X]) (i : ℕ) :
    squarefreeFactor f i = ∏ p ∈ primeFactors f with (normalizedFactors f).count p = i, p :=
  (rfl)

/-- The product of the distinct normalized factors of `f` of multiplicity `i` is monic and
squarefree, and its normalized factors are exactly these factors. -/
private theorem monic_squarefree_normalizedFactors_squarefreeFactor (f : F[X]) (i : ℕ) :
    (squarefreeFactor f i).Monic ∧ Squarefree (squarefreeFactor f i) ∧
      normalizedFactors (squarefreeFactor f i) =
        ((primeFactors f).filter fun p ↦ (normalizedFactors f).count p = i).val := by
  have hmem : ∀ p ∈ ((primeFactors f).filter fun p ↦ (normalizedFactors f).count p = i).val,
      p ∈ normalizedFactors f := fun p hp ↦ mem_primeFactors.mp (Finset.mem_filter.mp hp).1
  rw [squarefreeFactor_def, Finset.prod_eq_multiset_prod, Multiset.map_id']
  refine monic_squarefree_normalizedFactors_prod (fun p hp ↦ ?_)
    (fun p hp ↦ irreducible_of_normalized_factor p (hmem p hp)) (Finset.nodup _)
  rw [← normalize_normalized_factor p (hmem p hp)]
  exact monic_normalize (irreducible_of_normalized_factor p (hmem p hp)).ne_zero

/-- The normalized factors of the `i`-th squarefree factor of `f` are the normalized factors of
`f` of multiplicity exactly `i`, each taken once. -/
theorem normalizedFactors_squarefreeFactor (f : F[X]) (i : ℕ) :
    normalizedFactors (squarefreeFactor f i) =
      ((primeFactors f).filter fun p ↦ (normalizedFactors f).count p = i).val :=
  (monic_squarefree_normalizedFactors_squarefreeFactor f i).2.2

/-- A polynomial is a normalized factor of the `i`-th squarefree factor of `f` exactly when it is
a normalized factor of `f` of multiplicity `i`. -/
@[simp]
theorem mem_normalizedFactors_squarefreeFactor {f p : F[X]} {i : ℕ} :
    p ∈ normalizedFactors (squarefreeFactor f i) ↔
      p ∈ normalizedFactors f ∧ (normalizedFactors f).count p = i := by
  simp [normalizedFactors_squarefreeFactor, mem_primeFactors]

/-- Each squarefree factor is monic. -/
@[simp]
theorem monic_squarefreeFactor (f : F[X]) (i : ℕ) : (squarefreeFactor f i).Monic :=
  (monic_squarefree_normalizedFactors_squarefreeFactor f i).1

/-- Each squarefree factor is nonzero. -/
theorem squarefreeFactor_ne_zero (f : F[X]) (i : ℕ) : squarefreeFactor f i ≠ 0 :=
  (monic_squarefreeFactor f i).ne_zero

/-- Each squarefree factor is squarefree. -/
theorem squarefree_squarefreeFactor (f : F[X]) (i : ℕ) : Squarefree (squarefreeFactor f i) :=
  (monic_squarefree_normalizedFactors_squarefreeFactor f i).2.1

/-- Squarefree factors of distinct indices are coprime. -/
theorem isCoprime_squarefreeFactor (f : F[X]) {i j : ℕ} (hij : i ≠ j) :
    IsCoprime (squarefreeFactor f i) (squarefreeFactor f j) := by
  rw [squarefreeFactor_def, squarefreeFactor_def]
  refine IsCoprime.prod_left fun p hp ↦ IsCoprime.prod_right fun q hq ↦ ?_
  rw [Finset.mem_filter] at hp hq
  refine (pairwise_primeFactors_isRelPrime hp.1 hq.1 ?_).isCoprime
  rintro rfl
  exact hij (hp.2.symm.trans hq.2)

/-- The multiplicity of a normalized factor of `f` lies between `1` and `deg f`. -/
private theorem count_normalizedFactors_mem_Icc {f p : F[X]} (hp : p ∈ normalizedFactors f) :
    (normalizedFactors f).count p ∈ Finset.Icc 1 f.natDegree :=
  Finset.mem_Icc.mpr ⟨Multiset.count_pos.mpr hp,
    (Multiset.count_le_card p _).trans (card_normalizedFactors_le_natDegree f)⟩

/-- The squarefree factors of index `0` or of index larger than `deg f` are `1`: a normalized
factor has positive multiplicity, and at most `deg f`. -/
theorem squarefreeFactor_eq_one {f : F[X]} {i : ℕ} (hi : i = 0 ∨ f.natDegree < i) :
    squarefreeFactor f i = 1 := by
  refine Finset.prod_eq_one fun p hp ↦ ?_
  rw [Finset.mem_filter, mem_primeFactors] at hp
  have := Finset.mem_Icc.mp (hp.2 ▸ count_normalizedFactors_mem_Icc hp.1)
  omega

/-- The squarefree factor of index `0` is `1`. -/
@[simp]
theorem squarefreeFactor_zero_right (f : F[X]) : squarefreeFactor f 0 = 1 :=
  squarefreeFactor_eq_one (.inl rfl)

/-- The squarefree factors of the zero polynomial are `1`: its normalized factorization is
empty. -/
@[simp]
theorem squarefreeFactor_zero_left (i : ℕ) : squarefreeFactor (0 : F[X]) i = 1 := by
  simp [squarefreeFactor_def]

/-- The product of the squarefree factors of `f` is the radical of `f`. -/
theorem prod_squarefreeFactor_eq_radical (f : F[X]) :
    ∏ i ∈ Finset.Icc 1 f.natDegree, squarefreeFactor f i = radical f := by
  simp only [squarefreeFactor_def]
  rw [Finset.prod_fiberwise_of_maps_to
    fun p hp ↦ count_normalizedFactors_mem_Icc (mem_primeFactors.mp hp)]
  simp [radical]

/-- The squarefree decomposition `f = lc(f) ∏_{1 ≤ i ≤ deg f} gᵢⁱ`. Both sides vanish for
`f = 0`. -/
theorem C_leadingCoeff_mul_prod_squarefreeFactor_pow (f : F[X]) :
    C f.leadingCoeff * ∏ i ∈ Finset.Icc 1 f.natDegree, squarefreeFactor f i ^ i = f := by
  -- Regroup `∏_p p ^ (count p)` according to the multiplicity of `p`.
  have h : ∏ i ∈ Finset.Icc 1 f.natDegree, squarefreeFactor f i ^ i =
      ∏ p ∈ primeFactors f, p ^ (normalizedFactors f).count p := by
    rw [← Finset.prod_fiberwise_of_maps_to
      fun p hp ↦ count_normalizedFactors_mem_Icc (mem_primeFactors.mp hp)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [squarefreeFactor_def, ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]
  rw [h, ← toFinset_normalizedFactors, ← Finset.prod_multiset_count,
    leadingCoeff_mul_prod_normalizedFactors]

/-- The quotient of `f` by its radical is `lc(f) ∏_{1 ≤ i ≤ deg f} gᵢ^(i-1)`. Both sides vanish
for `f = 0`. -/
theorem C_leadingCoeff_mul_prod_squarefreeFactor_pow_sub_one (f : F[X]) :
    C f.leadingCoeff * ∏ i ∈ Finset.Icc 1 f.natDegree, squarefreeFactor f i ^ (i - 1) =
      EuclideanDomain.divRadical f := by
  refine EuclideanDomain.eq_divRadical ?_
  rw [← prod_squarefreeFactor_eq_radical, mul_left_comm, ← Finset.prod_mul_distrib]
  conv_rhs => rw [← C_leadingCoeff_mul_prod_squarefreeFactor_pow f]
  congr 1
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [← pow_succ', Nat.sub_add_cancel (Finset.mem_Icc.mp hi).1]

/-- If a non-unit divides the `j`-th squarefree factor of `f`, then `1 ≤ j ≤ deg f`: otherwise
that factor is `1`. In particular `f ≠ 0`. -/
theorem mem_Icc_of_dvd_squarefreeFactor {f p : F[X]} (hp : ¬IsUnit p) {j : ℕ}
    (hpj : p ∣ squarefreeFactor f j) : j ∈ Finset.Icc 1 f.natDegree := by
  by_contra hj
  rw [Finset.mem_Icc, not_and_or, not_le, not_le, Nat.lt_one_iff] at hj
  exact hp (isUnit_of_dvd_one (squarefreeFactor_eq_one hj ▸ hpj))

/-- If `p` divides the `j`-th squarefree factor of `f`, then `f = pʲ h` for some `h`
coprime to `p`. -/
theorem exists_eq_pow_mul_of_dvd_squarefreeFactor {f p : F[X]} {j : ℕ}
    (hpj : p ∣ squarefreeFactor f j) : ∃ h, f = p ^ j * h ∧ IsCoprime p h := by
  by_cases hp : IsUnit p
  · obtain ⟨h, hh⟩ : p ^ j ∣ f := (hp.pow j).dvd
    exact ⟨h, hh, hp.isRelPrime_left.isCoprime⟩
  have hj := mem_Icc_of_dvd_squarefreeFactor hp hpj
  have hf : f ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by have := Finset.mem_Icc.mp hj; omega)
  obtain ⟨r, hr⟩ := hpj
  have hpr : IsCoprime p r :=
    (squarefree_mul_iff.mp (hr ▸ squarefree_squarefreeFactor f j)).1.isCoprime
  refine ⟨C f.leadingCoeff * r ^ j *
    ∏ i ∈ (Finset.Icc 1 f.natDegree).erase j, squarefreeFactor f i ^ i, ?_, ?_⟩
  · conv_lhs => rw [← C_leadingCoeff_mul_prod_squarefreeFactor_pow f,
      ← Finset.mul_prod_erase _ _ hj, hr]
    ring
  · apply IsCoprime.mul_right
    · rw [isCoprime_mul_unit_left_right (isUnit_C.mpr (leadingCoeff_ne_zero.mpr hf).isUnit)]
      exact hpr.pow_right
    · refine IsCoprime.prod_right fun i hi ↦ ?_
      apply IsCoprime.pow_right
      exact (isCoprime_squarefreeFactor f (Finset.mem_erase.mp hi).1).symm.of_isCoprime_of_dvd_left
        (hr ▸ dvd_mul_right p r)

section Uniqueness

variable {f : F[X]} {c : F} {m : ℕ} {g : ℕ → F[X]}

/-- The normalized factorization of `c ∏_{1 ≤ i ≤ m} gᵢⁱ` for `c ≠ 0` and nonzero `gᵢ`. -/
private theorem normalizedFactors_C_mul_prod_pow (hc : c ≠ 0)
    (hg : ∀ i ∈ Finset.Icc 1 m, g i ≠ 0) :
    normalizedFactors (C c * ∏ i ∈ Finset.Icc 1 m, g i ^ i) =
      ∑ i ∈ Finset.Icc 1 m, i • normalizedFactors (g i) := by
  rw [(associated_unit_mul_left _ _ (isUnit_C.mpr (IsUnit.mk0 c hc))).normalizedFactors_eq,
    Finset.prod_eq_multiset_prod, normalizedFactors_multiset_prod, Multiset.map_map,
    Finset.sum_map_val]
  · exact Finset.sum_congr rfl fun i _ ↦ normalizedFactors_pow _
  · simp only [Multiset.mem_map, Finset.mem_val, not_exists, not_and]
    exact fun i hi h ↦ pow_ne_zero i (hg i hi) h

variable (hc : c ≠ 0) (hmonic : ∀ i ∈ Finset.Icc 1 m, (g i).Monic)
    (hsq : ∀ i ∈ Finset.Icc 1 m, Squarefree (g i))
    (hcop : ∀ i ∈ Finset.Icc 1 m, ∀ j ∈ Finset.Icc 1 m, i ≠ j → IsCoprime (g i) (g j))
    (hf : C c * ∏ i ∈ Finset.Icc 1 m, g i ^ i = f)
include hc hmonic hsq hcop hf

/-- A normalized factor of `gⱼ` has multiplicity exactly `j` in `f = c ∏ gᵢⁱ`. -/
private theorem count_normalizedFactors_eq_of_mem {p : F[X]} {j : ℕ}
    (hj : j ∈ Finset.Icc 1 m) (hp : p ∈ normalizedFactors (g j)) :
    (normalizedFactors f).count p = j := by
  rw [← hf, normalizedFactors_C_mul_prod_pow hc fun i hi ↦ (hmonic i hi).ne_zero,
    Multiset.count_sum', Finset.sum_eq_single j]
  · rw [Multiset.count_nsmul, Multiset.count_eq_one_of_mem
      ((squarefree_iff_nodup_normalizedFactors (hmonic j hj).ne_zero).mp (hsq j hj)) hp, mul_one]
  · -- `p` divides no other `gᵢ`, since `gᵢ` and `gⱼ` are coprime.
    refine fun i hi hij ↦ ?_
    rw [Multiset.count_nsmul, Multiset.count_eq_zero.mpr fun hp' ↦ ?_, mul_zero]
    exact (irreducible_of_normalized_factor p hp).not_isUnit <|
      (hcop i hi j hj hij).isUnit_of_dvd' (dvd_of_mem_normalizedFactors hp')
        (dvd_of_mem_normalizedFactors hp)
  · exact fun hj' ↦ absurd hj hj'

omit hsq hcop in
/-- Every normalized factor of `f = c ∏ gᵢⁱ` is a normalized factor of some `gⱼ`. -/
private theorem exists_mem_normalizedFactors_of_mem {p : F[X]} (hp : p ∈ normalizedFactors f) :
    ∃ j ∈ Finset.Icc 1 m, p ∈ normalizedFactors (g j) := by
  rw [← hf, normalizedFactors_C_mul_prod_pow hc fun i hi ↦ (hmonic i hi).ne_zero,
    Multiset.mem_sum] at hp
  obtain ⟨j, hj, hp⟩ := hp
  exact ⟨j, hj, Multiset.mem_of_mem_nsmul hp⟩

/-- Uniqueness of the squarefree decomposition: if `f = c ∏_{1 ≤ i ≤ m} gᵢⁱ` with `c ≠ 0` and
`g₁, …, gₘ` monic, squarefree and pairwise coprime, then `gᵢ` is the `i`-th squarefree factor of
`f` for `1 ≤ i ≤ m`, and the squarefree factors of index `i > m` are `1`. -/
theorem squarefreeFactor_eq_of_C_mul_prod_pow_eq {i : ℕ} (hi : 1 ≤ i) :
    squarefreeFactor f i = if i ≤ m then g i else 1 := by
  -- Both sides are monic and squarefree, so it suffices to compare their normalized factors.
  have hmonic' : (if i ≤ m then g i else 1).Monic := by
    split_ifs with him
    exacts [hmonic i (Finset.mem_Icc.mpr ⟨hi, him⟩), monic_one]
  have hsq' : Squarefree (if i ≤ m then g i else 1) := by
    split_ifs with him
    exacts [hsq i (Finset.mem_Icc.mpr ⟨hi, him⟩), squarefree_one]
  refine eq_of_monic_of_associated (monic_squarefreeFactor f i) hmonic'
    ((associated_iff_normalizedFactors_eq_normalizedFactors (squarefreeFactor_ne_zero f i)
      hmonic'.ne_zero).mpr ?_)
  rw [Multiset.Nodup.ext ((squarefree_iff_nodup_normalizedFactors
    (squarefreeFactor_ne_zero f i)).mp (squarefree_squarefreeFactor f i))
    ((squarefree_iff_nodup_normalizedFactors hmonic'.ne_zero).mp hsq')]
  intro p
  rw [mem_normalizedFactors_squarefreeFactor]
  constructor
  · rintro ⟨hp, hcount⟩
    obtain ⟨j, hj, hpj⟩ := exists_mem_normalizedFactors_of_mem hc hmonic hf hp
    obtain rfl : j = i :=
      (count_normalizedFactors_eq_of_mem hc hmonic hsq hcop hf hj hpj).symm.trans hcount
    simpa [(Finset.mem_Icc.mp hj).2] using hpj
  · intro hp
    split_ifs at hp with him
    · have hcount := count_normalizedFactors_eq_of_mem hc hmonic hsq hcop hf
        (Finset.mem_Icc.mpr ⟨hi, him⟩) hp
      exact ⟨Multiset.count_pos.mp (by omega), hcount⟩
    · simp at hp

end Uniqueness

end Polynomial

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.RingTheory.Polynomial.Content
public import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.Extension
import TauCeti.RingTheory.Polynomial.Factors
import TauCeti.RingTheory.Polynomial.Roots
import TauCeti.RingTheory.UniqueFactorizationDomain.NormalizedFactors

/-!
# Distinct-degree factorization over a finite field

Let `K` be a finite field with `q` elements and let `f ∈ K[X]` be squarefree. The gcd of
`X ^ q ^ i - X` with `f` is the product of the monic irreducible factors of `f` whose degree
divides `i`. Distinct-degree factorization uses this to split `f` into the products `gᵢ` of its
monic irreducible factors of degree `i`: with `f₀ = f`, it sets
`gᵢ = gcd (X ^ q ^ i - X) f_{i-1}` and `fᵢ = f_{i-1} / gᵢ`.

## Main definitions

* `Polynomial.distinctDegreeRemainder f i`: the remainder `fᵢ`.
* `Polynomial.distinctDegreeFactor f i`: the factor `gᵢ`.

## Main statements

* `Polynomial.gcd_X_pow_card_pow_sub_X_eq_prod`: for `f` squarefree, `gcd (X ^ q ^ i - X) f` is
  the product of the monic irreducible factors of `f` whose degree divides `i`.
* `Polynomial.card_roots_toFinset_eq_natDegree_gcd`: for `f ≠ 0`, the number of distinct roots
  of `f` in `K` is the degree of `gcd (X ^ q - X) f`.
* `Polynomial.distinctDegreeRemainder_eq_C_leadingCoeff_mul_prod`: for `f` squarefree, `fⱼ` is the
  leading coefficient of `f` times the product of the monic irreducible factors of `f` of degree
  greater than `j`.
* `Polynomial.distinctDegreeRemainder_eq_prod`: for `f` monic and squarefree, `fⱼ` is the product
  of the monic irreducible factors of `f` of degree greater than `j`.
* `Polynomial.distinctDegreeFactor_eq_prod`: for `f` squarefree and `i ≥ 1`, `gᵢ` is the product
  of the monic irreducible factors of `f` of degree `i`.
* `Polynomial.distinctDegreeRemainder_eq_one`: for `f` monic and squarefree, `fᵢ = 1` once every
  irreducible factor of `f` has degree at most `i`.
* `Polynomial.prod_distinctDegreeFactor_mul_distinctDegreeRemainder`: `g₁ ⋯ gₙ fₙ = f`.
* `Polynomial.isUnit_distinctDegreeRemainder_natDegree`: for `f ≠ 0`, `f_{deg f}` is a unit.
* `Polynomial.prod_distinctDegreeFactor`: for `f` monic, `∏_{i=1}^{deg f} gᵢ = f`.

## References

* J. von zur Gathen and J. Gerhard, *Modern Computer Algebra*, 3rd ed., Cambridge University
  Press, 2013. Used: Theorem 14.2, p. 380; Algorithm 14.3 and Theorem 14.4, p. 381.
* V. Shoup, *A Computational Introduction to Number Theory and Algebra*, version 2, 2008.
  Used: Theorem 19.10, p. 513; section 20.4.1, pp. 530-531.
-/

public section

noncomputable section

open UniqueFactorizationMonoid

namespace Polynomial

variable {K : Type*} [Field K] [DecidableEq K]

/-- The gcd formula of a unique factorization monoid, for polynomials over a field. -/
example {f : K[X]} (hsq : Squarefree f) (P : K[X]) [DecidablePred (· ∣ P)] :
    gcd P f = ((normalizedFactors f).filter (· ∣ P)).prod :=
  gcd_eq_prod_filter_normalizedFactors hsq P

section Gcd

variable [Finite K]

/-- For `f` squarefree over a field with `q` elements, `gcd (X ^ q ^ i - X) f` is the product of
the monic irreducible factors of `f` whose degree divides `i`. -/
theorem gcd_X_pow_card_pow_sub_X_eq_prod {f : K[X]} (hsq : Squarefree f) (i : ℕ) :
    gcd (X ^ Nat.card K ^ i - X) f =
      ((normalizedFactors f).filter (·.natDegree ∣ i)).prod := by
  classical
  rw [gcd_eq_prod_filter_normalizedFactors hsq]
  exact congrArg Multiset.prod <| Multiset.filter_congr fun g hg ↦
    (irreducible_of_normalized_factor g hg).natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.symm

/-- For `f ≠ 0` over a field with `q` elements, the number of distinct roots of `f` is the degree
of `gcd (X ^ q - X) f`. -/
theorem card_roots_toFinset_eq_natDegree_gcd {f : K[X]} (hf : f ≠ 0) :
    f.roots.toFinset.card = (gcd (X ^ Nat.card K - X) f).natDegree := by
  let _ : Fintype K := Fintype.ofFinite K
  have hq : Nat.card K = Fintype.card K := Nat.card_eq_fintype_card
  have hX : (X ^ Nat.card K - X : K[X]) ≠ 0 := X_pow_sub_X_ne_zero Finite.one_lt_card
  have hroots : (X ^ Nat.card K - X : K[X]).roots = Finset.univ.val := by
    rw [hq]
    exact FiniteField.roots_X_pow_card_sub_X K
  have hsplit : (X ^ Nat.card K - X : K[X]).Splits := by
    rw [splits_iff_card_roots, hroots, natDegree_X_pow_sub_X Finite.one_lt_card, hq]
    exact Finset.card_univ
  -- The gcd of `GCDMonoid` and the Euclidean gcd are associated.
  have hassoc : Associated (gcd (X ^ Nat.card K - X) f)
      (EuclideanDomain.gcd (X ^ Nat.card K - X) f) :=
    associated_of_dvd_dvd (EuclideanDomain.dvd_gcd (gcd_dvd_left _ _) (gcd_dvd_right _ _))
      (dvd_gcd (EuclideanDomain.gcd_dvd_left _ _) (EuclideanDomain.gcd_dvd_right _ _))
  rw [natDegree_eq_of_degree_eq (degree_eq_degree_of_associated hassoc),
    natDegree_gcd_eq_card_roots_inter_of_splits hX hf hsplit, hroots, Multiset.card_toFinset]
  congr 1
  ext g
  rw [Multiset.count_dedup, Multiset.count_inter, Multiset.count_univ]
  split_ifs with h
  · exact (min_eq_left (Multiset.one_le_count_iff_mem.mpr h)).symm
  · rw [Multiset.count_eq_zero.mpr h, min_zero]

end Gcd

/-- The remainders `f₀ = f`, `f_{i+1} = fᵢ / gcd (X ^ (q ^ (i+1)) - X) fᵢ` of distinct-degree
factorization. The definition is meant for a finite `K` with `q = Nat.card K`; over an infinite
field `Nat.card K = 0`, and it has `1 - X` in place of `X ^ (q ^ (i+1)) - X`. -/
def distinctDegreeRemainder (f : K[X]) : ℕ → K[X]
  | 0 => f
  | i + 1 => distinctDegreeRemainder f i /
      gcd (X ^ Nat.card K ^ (i + 1) - X) (distinctDegreeRemainder f i)

/-- The factors `gᵢ = gcd (X ^ (q ^ i) - X) f_{i-1}` of distinct-degree factorization, for
`i ≥ 1`. The value at `i = 0` is `gcd 0 f`, the normalization of `f`. The definition is meant for
a finite `K` with `q = Nat.card K`; over an infinite field `Nat.card K = 0`, and for `i ≥ 1` it has
`1 - X` in place of `X ^ (q ^ i) - X`. -/
def distinctDegreeFactor (f : K[X]) (i : ℕ) : K[X] :=
  gcd (X ^ Nat.card K ^ i - X) (distinctDegreeRemainder f (i - 1))

/-- The remainder `f₀` is `f`. -/
@[simp]
theorem distinctDegreeRemainder_zero (f : K[X]) : distinctDegreeRemainder f 0 = f := by
  rw [distinctDegreeRemainder]

/-- The recursion step of the remainders. -/
theorem distinctDegreeRemainder_succ (f : K[X]) (i : ℕ) :
    distinctDegreeRemainder f (i + 1) = distinctDegreeRemainder f i /
      gcd (X ^ Nat.card K ^ (i + 1) - X) (distinctDegreeRemainder f i) := by
  rw [distinctDegreeRemainder]

/-- The factor `gᵢ` is the gcd of `X ^ (q ^ i) - X` with the remainder `f_{i-1}`. -/
theorem distinctDegreeFactor_def (f : K[X]) (i : ℕ) :
    distinctDegreeFactor f i =
      gcd (X ^ Nat.card K ^ i - X) (distinctDegreeRemainder f (i - 1)) := by
  rw [distinctDegreeFactor]

/-- The factor `g_{i+1}` is the gcd of `X ^ (q ^ (i+1)) - X` with the remainder `fᵢ`. -/
theorem distinctDegreeFactor_succ (f : K[X]) (i : ℕ) :
    distinctDegreeFactor f (i + 1) =
      gcd (X ^ Nat.card K ^ (i + 1) - X) (distinctDegreeRemainder f i) := by
  rw [distinctDegreeFactor_def, Nat.add_sub_cancel]

/-- Each step of distinct-degree factorization splits the remainder: `g_{i+1} f_{i+1} = fᵢ`. -/
theorem distinctDegreeFactor_succ_mul_distinctDegreeRemainder_succ (f : K[X]) (i : ℕ) :
    distinctDegreeFactor f (i + 1) * distinctDegreeRemainder f (i + 1) =
      distinctDegreeRemainder f i := by
  rw [distinctDegreeFactor_succ, distinctDegreeRemainder_succ]
  obtain h | h := eq_or_ne (gcd (X ^ Nat.card K ^ (i + 1) - X) (distinctDegreeRemainder f i)) 0
  · rw [h, zero_mul, ((gcd_eq_zero_iff _ _).mp h).2]
  · exact EuclideanDomain.mul_div_cancel' h (gcd_dvd_right _ _)

/-- The distinct-degree factors and the remainder multiply back: `g₁ ⋯ gₙ fₙ = f`. -/
theorem prod_distinctDegreeFactor_mul_distinctDegreeRemainder (f : K[X]) (n : ℕ) :
    (∏ i ∈ Finset.Icc 1 n, distinctDegreeFactor f i) * distinctDegreeRemainder f n = f := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_Icc_succ_top (by omega), mul_assoc,
      distinctDegreeFactor_succ_mul_distinctDegreeRemainder_succ, ih]

/-- For a squarefree `f`, the product of the normalized factors of `f` that satisfy a predicate
`p` is monic and squarefree, and its normalized factors are these factors. -/
theorem monic_squarefree_prod_filter_normalizedFactors {f : K[X]} (hsq : Squarefree f)
    (p : K[X] → Prop) [DecidablePred p] :
    ((normalizedFactors f).filter p).prod.Monic ∧
      Squarefree ((normalizedFactors f).filter p).prod ∧
      normalizedFactors ((normalizedFactors f).filter p).prod = (normalizedFactors f).filter p :=
  monic_squarefree_normalizedFactors_prod
    (fun _ hg ↦ ((Polynomial.mem_normalizedFactors_iff hsq.ne_zero).mp
      (Multiset.mem_of_mem_filter hg)).2.1)
    (fun g hg ↦ irreducible_of_normalized_factor g (Multiset.mem_of_mem_filter hg))
    (((squarefree_iff_nodup_normalizedFactors hsq.ne_zero).mp hsq).filter p)

/-- The factors of degree greater than `j` split into those of degree greater than `j + 1` and
those of degree `j + 1`. -/
private theorem prod_filter_lt_natDegree_eq_mul (f : K[X]) (j : ℕ) :
    ((normalizedFactors f).filter (j < ·.natDegree)).prod =
      ((normalizedFactors f).filter (j + 1 < ·.natDegree)).prod *
        ((normalizedFactors f).filter (·.natDegree = j + 1)).prod := by
  have h := Multiset.filter_add_not (·.natDegree = j + 1)
    ((normalizedFactors f).filter (j < ·.natDegree))
  rw [Multiset.filter_filter, Multiset.filter_filter] at h
  rw [← h, Multiset.prod_add, mul_comm]
  congr 2 <;> exact Multiset.filter_congr fun g _ ↦ ⟨fun h ↦ by omega, fun h ↦ by omega⟩

variable [Finite K]

/-- For `f` squarefree with leading coefficient `c`, the gcd of `X ^ q ^ (j + 1) - X` with `c` times
the product of the factors of `f` of degree greater than `j` is the product of the factors of
degree `j + 1`. -/
private theorem gcd_X_pow_card_pow_succ_sub_X_C_mul_prod_filter {f : K[X]} (hsq : Squarefree f)
    (j : ℕ) :
    gcd (X ^ Nat.card K ^ (j + 1) - X)
        (C f.leadingCoeff * ((normalizedFactors f).filter (j < ·.natDegree)).prod) =
      ((normalizedFactors f).filter (·.natDegree = j + 1)).prod := by
  have hu : IsUnit (C f.leadingCoeff) :=
    isUnit_C.mpr (leadingCoeff_ne_zero.mpr hsq.ne_zero).isUnit
  obtain ⟨-, hsq', hfac⟩ := monic_squarefree_prod_filter_normalizedFactors hsq (j < ·.natDegree)
  rw [(associated_unit_mul_left _ _ hu).gcd_eq_right, gcd_X_pow_card_pow_sub_X_eq_prod hsq', hfac,
    Multiset.filter_filter]
  -- A degree `d > j` divides `j + 1` exactly when `d = j + 1`.
  exact congrArg Multiset.prod <| Multiset.filter_congr fun g _ ↦
    ⟨fun h ↦ le_antisymm (Nat.le_of_dvd j.succ_pos h.1) h.2, fun h ↦ ⟨by rw [h], by omega⟩⟩

/-- For `f` squarefree, the remainder `fⱼ` is the leading coefficient of `f` times the product of
the monic irreducible factors of `f` of degree greater than `j`. -/
theorem distinctDegreeRemainder_eq_C_leadingCoeff_mul_prod {f : K[X]} (hsq : Squarefree f)
    (j : ℕ) :
    distinctDegreeRemainder f j =
      C f.leadingCoeff * ((normalizedFactors f).filter (j < ·.natDegree)).prod := by
  induction j with
  | zero =>
    have h0 : (normalizedFactors f).filter (0 < ·.natDegree) = normalizedFactors f :=
      Multiset.filter_eq_self.mpr fun g hg ↦ (irreducible_of_normalized_factor g hg).natDegree_pos
    rw [distinctDegreeRemainder_zero, h0, leadingCoeff_mul_prod_normalizedFactors]
  | succ j ih =>
    rw [distinctDegreeRemainder_succ, ih, gcd_X_pow_card_pow_succ_sub_X_C_mul_prod_filter hsq,
      prod_filter_lt_natDegree_eq_mul, ← mul_assoc]
    exact mul_div_cancel_right₀ _
      (monic_squarefree_prod_filter_normalizedFactors hsq (·.natDegree = j + 1)).1.ne_zero

/-- For `f` monic and squarefree, the remainder `fⱼ` is the product of the monic irreducible
factors of `f` of degree greater than `j`. -/
theorem distinctDegreeRemainder_eq_prod {f : K[X]} (hm : f.Monic) (hsq : Squarefree f)
    (j : ℕ) :
    distinctDegreeRemainder f j = ((normalizedFactors f).filter (j < ·.natDegree)).prod := by
  rw [distinctDegreeRemainder_eq_C_leadingCoeff_mul_prod hsq, hm.leadingCoeff, C_1, one_mul]

/-- For `f` squarefree and `i ≥ 1`, the factor `gᵢ` is the product of the monic irreducible
factors of `f` of degree `i`. -/
theorem distinctDegreeFactor_eq_prod {f : K[X]} (hsq : Squarefree f) {i : ℕ} (hi : 1 ≤ i) :
    distinctDegreeFactor f i = ((normalizedFactors f).filter (·.natDegree = i)).prod := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  rw [distinctDegreeFactor_succ, distinctDegreeRemainder_eq_C_leadingCoeff_mul_prod hsq,
    gcd_X_pow_card_pow_succ_sub_X_C_mul_prod_filter hsq]

/-- For `f` monic and squarefree, the remainder `fᵢ` is `1` once every monic irreducible factor
of `f` has degree at most `i`. -/
theorem distinctDegreeRemainder_eq_one {f : K[X]} (hm : f.Monic) (hsq : Squarefree f) {i : ℕ}
    (hi : ∀ g ∈ normalizedFactors f, g.natDegree ≤ i) :
    distinctDegreeRemainder f i = 1 := by
  have h0 : (normalizedFactors f).filter (i < ·.natDegree) = 0 :=
    Multiset.filter_eq_nil.mpr fun g hg ↦ not_lt.mpr (hi g hg)
  rw [distinctDegreeRemainder_eq_prod hm hsq, h0, Multiset.prod_zero]

/-- If an irreducible `p` of degree `d` divides the remainder `fₘ`, then `p ^ (m / d)` divides
`g₁ ⋯ gₘ`: each step `i ≤ m` with `d ∣ i` takes one factor `p` into `gᵢ`. -/
private theorem pow_div_natDegree_dvd_prod_distinctDegreeFactor (f : K[X]) {p : K[X]}
    (hp : Irreducible p) {m : ℕ} (hpm : p ∣ distinctDegreeRemainder f m) :
    p ^ (m / p.natDegree) ∣ ∏ i ∈ Finset.Icc 1 m, distinctDegreeFactor f i := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hdvd : p ∣ distinctDegreeRemainder f m := by
      rw [← distinctDegreeFactor_succ_mul_distinctDegreeRemainder_succ]
      exact dvd_mul_of_dvd_right hpm _
    rw [Finset.prod_Icc_succ_top (by omega)]
    by_cases hd : p.natDegree ∣ m + 1
    · rw [Nat.succ_div_of_dvd hd, pow_succ, distinctDegreeFactor_succ]
      exact mul_dvd_mul (ih hdvd)
        (dvd_gcd (hp.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp hd) hdvd)
    · rw [Nat.succ_div_of_not_dvd hd]
      exact dvd_mul_of_dvd_left (ih hdvd) _

/-- For `f ≠ 0`, the remainder `f_{deg f}` is a unit. -/
theorem isUnit_distinctDegreeRemainder_natDegree {f : K[X]} (hf : f ≠ 0) :
    IsUnit (distinctDegreeRemainder f f.natDegree) := by
  have hprod := prod_distinctDegreeFactor_mul_distinctDegreeRemainder f f.natDegree
  have hR : distinctDegreeRemainder f f.natDegree ≠ 0 := fun h ↦ hf (by rw [← hprod, h, mul_zero])
  by_contra hnu
  obtain ⟨p, hp, hpR⟩ := WfDvdMonoid.exists_irreducible_factor hnu hR
  -- Then `p ^ (deg f / deg p + 1)` divides `f`, which has too large a degree.
  have hpf := mul_dvd_mul (pow_div_natDegree_dvd_prod_distinctDegreeFactor f hp hpR) hpR
  rw [← pow_succ, hprod] at hpf
  have hle := natDegree_le_of_dvd hpf hf
  rw [natDegree_pow, add_mul, one_mul] at hle
  exact (Nat.lt_div_mul_add hp.natDegree_pos).not_ge hle

/-- For `f` monic, the distinct-degree factors `g₁, ..., g_{deg f}` multiply to `f`. -/
theorem prod_distinctDegreeFactor {f : K[X]} (hm : f.Monic) :
    ∏ i ∈ Finset.Icc 1 f.natDegree, distinctDegreeFactor f i = f := by
  have hprod := prod_distinctDegreeFactor_mul_distinctDegreeRemainder f f.natDegree
  -- Each factor is a gcd, hence normalized, and the remainder is a unit.
  have hnorm : normalize ((∏ i ∈ Finset.Icc 1 f.natDegree, distinctDegreeFactor f i) *
      distinctDegreeRemainder f f.natDegree) = ∏ i ∈ Finset.Icc 1 f.natDegree,
        distinctDegreeFactor f i := by
    rw [← coe_normalizeHom, map_mul, map_prod, coe_normalizeHom,
      normalize_eq_one.mpr (isUnit_distinctDegreeRemainder_natDegree hm.ne_zero), mul_one]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [distinctDegreeFactor_def, normalize_gcd]
  rw [← hnorm, hprod, hm.normalize_eq_self]

/-- Over a finite field, every distinct-degree factor of `1` of positive index is `1`. -/
example {i : ℕ} (hi : 1 ≤ i) : distinctDegreeFactor (1 : K[X]) i = 1 := by
  rw [distinctDegreeFactor_eq_prod squarefree_one hi, normalizedFactors_one, Multiset.filter_zero,
    Multiset.prod_zero]

end Polynomial

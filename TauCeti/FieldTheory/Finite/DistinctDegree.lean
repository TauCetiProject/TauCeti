/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.RingTheory.Polynomial.Content

import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.Algebra.BigOperators.Intervals
import TauCeti.Data.Multiset.Filter
import TauCeti.FieldTheory.Finite.Irreducible
import TauCeti.RingTheory.Polynomial.Factors
import TauCeti.RingTheory.UniqueFactorizationDomain.NormalizedFactors

/-!
# Distinct-degree factorization over a finite field

Let `K` be a finite field with `q` elements and let `f ∈ K[X]` be squarefree. The gcd of
`X ^ q ^ i - X` with `f` is the product of the monic irreducible factors of `f` whose degree
divides `i`. Distinct-degree factorization uses this to split `f` into the products `gᵢ` of its
monic irreducible factors of degree `i`: with `f₀ = f`, it sets
`gᵢ = gcd (X ^ q ^ i - X) f_{i-1}` and `fᵢ = f_{i-1} / gᵢ`. The products `gᵢ` for `i ≥ 1`
reconstruct the monic normalization of `f`, and the final remainder carries the leading
coefficient of `f` (`Polynomial.leadingCoeff_distinctDegreeRemainder`).

Mathlib's irreducible-degree criterion `Irreducible.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X`
drives both arguments: it identifies the factors of `f` that divide `X ^ q ^ i - X` in the gcd
formula `Polynomial.gcd_X_pow_card_pow_sub_X_eq_prod`, and it puts an irreducible factor of a
remainder `fₘ` into each factor `gᵢ` with `i ≤ m` and `deg p ∣ i` in the multiplicity bound
behind `Polynomial.isUnit_distinctDegreeRemainder`.

## Main definitions

* `Polynomial.distinctDegreeRemainder f i`: the remainder `fᵢ`.
* `Polynomial.distinctDegreeFactor f i`: the factor `gᵢ`.

## Main statements

* `Polynomial.distinctDegreeRemainder_eq_C_leadingCoeff_mul_prod`: for `f` squarefree, `fⱼ` is the
  leading coefficient of `f` times the product of the monic irreducible factors of `f` of degree
  greater than `j`.
* `Polynomial.distinctDegreeRemainder_eq_prod`: for `f` monic and squarefree, `fⱼ` is the product
  of the monic irreducible factors of `f` of degree greater than `j`.
* `Polynomial.distinctDegreeFactor_eq_prod`: for `f` squarefree and `i ≥ 1`, `gᵢ` is the product
  of the monic irreducible factors of `f` of degree `i`.
* `Polynomial.normalizedFactors_distinctDegreeRemainder`,
  `Polynomial.normalizedFactors_distinctDegreeFactor`: for `f` squarefree, the normalized factors
  of `fⱼ` are those of `f` of degree greater than `j`, and for `i ≥ 1` the normalized factors of
  `gᵢ` are those of `f` of degree `i`.
* `Polynomial.squarefree_distinctDegreeRemainder`, `Polynomial.squarefree_distinctDegreeFactor`:
  for `f` squarefree, every `fᵢ` and every `gᵢ` is squarefree.
* `Polynomial.leadingCoeff_distinctDegreeRemainder`: every `fᵢ` has the leading coefficient of `f`.
* `Polynomial.monic_distinctDegreeRemainder`, `Polynomial.monic_distinctDegreeFactor`: every `fᵢ`
  is monic for `f` monic, and every `gᵢ` is monic for `f ≠ 0`.
* `Polynomial.distinctDegreeRemainder_dvd_of_le`: `fⱼ ∣ fᵢ` for `i ≤ j`.
* `Polynomial.distinctDegreeRemainder_eq_C_leadingCoeff`: for `f` squarefree, `fᵢ` is the leading
  coefficient of `f` once every irreducible factor of `f` has degree at most `i`.
* `Polynomial.distinctDegreeRemainder_eq_one`: for `f` monic and squarefree, `fᵢ = 1` once every
  irreducible factor of `f` has degree at most `i`.
* `Polynomial.prod_distinctDegreeFactor_mul_distinctDegreeRemainder`: `g₁ ⋯ gₙ fₙ = f`.
* `Polynomial.dvd_distinctDegreeFactor_succ_iff`: an irreducible `p` divides `g_{i+1}` exactly
  when `deg p ∣ i + 1` and `p ∣ fᵢ`.
* `Polynomial.isUnit_distinctDegreeRemainder`: for `f ≠ 0` and `deg f ≤ n`, `fₙ` is a unit.
* `Polynomial.prod_distinctDegreeFactor_eq_normalize`: for `f ≠ 0` and `deg f ≤ n`,
  `∏_{i=1}^{n} gᵢ = normalize f`.
* `Polynomial.prod_distinctDegreeFactor`: for `f` monic, `∏_{i=1}^{deg f} gᵢ = f`.

## References

* J. von zur Gathen and J. Gerhard, *Modern Computer Algebra*, 3rd ed., Cambridge University
  Press, 2013. Used: Theorem 14.2, p. 380; Algorithm 14.3 and Theorem 14.4, p. 381.
* V. Shoup, *A Computational Introduction to Number Theory and Algebra*, version 2, 2008.
  Used: Theorem 19.10, p. 513; section 20.4.1, pp. 530-531.
* B. J. Braams, `lean-POLY` (<https://github.com/bjbraams/lean-POLY>), commit `be3d095`,
  `POLY/FactorizationAlgorithms/DistinctDegree.lean` and `Basic.lean`, a prior formalization.
  The definitions `distinctDegreeRemainder` and `distinctDegreeFactor` and the statements of
  `distinctDegreeRemainder_eq_prod`, `distinctDegreeFactor_eq_prod`,
  `distinctDegreeRemainder_eq_one` and `prod_distinctDegreeFactor` for monic squarefree `f`
  follow it. It has the same induction on the remainders, through products of filtered
  normalized factors. `TauCeti.RingTheory.UniqueFactorizationDomain.GCDMonoid` generalizes the
  gcd formula of its `Basic.lean`. Its `DistinctDegree.lean` also has counterparts of
  `Polynomial.gcd_X_pow_card_pow_sub_X_eq_prod` (in `TauCeti.FieldTheory.Finite.Irreducible`) and
  `Polynomial.card_roots_toFinset_eq_natDegree_gcd` (in `TauCeti.FieldTheory.Finite.ProdXSubC`).
-/

public section

noncomputable section

open UniqueFactorizationMonoid

namespace Polynomial

variable {K : Type*} [Field K] [DecidableEq K]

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

/-- The factor `g₀` is the normalization of `f`. -/
@[simp]
theorem distinctDegreeFactor_zero (f : K[X]) : distinctDegreeFactor f 0 = normalize f := by
  simp [distinctDegreeFactor_def]

/-- Every distinct-degree factor is a gcd, so normalization fixes it. -/
@[simp]
theorem normalize_distinctDegreeFactor (f : K[X]) (i : ℕ) :
    normalize (distinctDegreeFactor f i) = distinctDegreeFactor f i := by
  rw [distinctDegreeFactor_def, normalize_gcd]

/-- Every remainder of `0` is `0`. -/
@[simp]
theorem distinctDegreeRemainder_zero_left (i : ℕ) : distinctDegreeRemainder (0 : K[X]) i = 0 := by
  induction i with
  | zero => rw [distinctDegreeRemainder_zero]
  | succ i ih => rw [distinctDegreeRemainder_succ, ih, EuclideanDomain.zero_div]

/-- Every remainder of `1` is `1`. -/
@[simp]
theorem distinctDegreeRemainder_one_left (i : ℕ) : distinctDegreeRemainder (1 : K[X]) i = 1 := by
  induction i with
  | zero => rw [distinctDegreeRemainder_zero]
  | succ i ih => rw [distinctDegreeRemainder_succ, ih, gcd_one_right, EuclideanDomain.div_one]

/-- Every distinct-degree factor of `1` is `1`. -/
@[simp]
theorem distinctDegreeFactor_one_left (i : ℕ) : distinctDegreeFactor (1 : K[X]) i = 1 := by
  rw [distinctDegreeFactor_def, distinctDegreeRemainder_one_left, gcd_one_right]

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
  rw [Finset.prod_Icc_one_eq_prod_range]
  simpa using TauCeti.prod_range_mul_eq_prod_range_mul (a := fun k ↦ distinctDegreeFactor f (k + 1))
    (b := 1) (t := distinctDegreeRemainder f)
    (by simp [distinctDegreeFactor_succ_mul_distinctDegreeRemainder_succ]) 0 n

/-- Later remainders divide earlier ones: `fⱼ ∣ fᵢ` for `i ≤ j`. -/
theorem distinctDegreeRemainder_dvd_of_le (f : K[X]) {i j : ℕ} (hij : i ≤ j) :
    distinctDegreeRemainder f j ∣ distinctDegreeRemainder f i :=
  Nat.rel_of_forall_rel_succ_of_le (Function.swap (· ∣ ·)) (f := distinctDegreeRemainder f)
    (fun k ↦ Dvd.intro_left _
      (distinctDegreeFactor_succ_mul_distinctDegreeRemainder_succ f k)) hij

/-- Every remainder of a squarefree `f` is squarefree. -/
theorem squarefree_distinctDegreeRemainder {f : K[X]} (hsq : Squarefree f) (i : ℕ) :
    Squarefree (distinctDegreeRemainder f i) :=
  hsq.squarefree_of_dvd <| by simpa using distinctDegreeRemainder_dvd_of_le f i.zero_le

/-- Every distinct-degree factor of a squarefree `f` is squarefree. -/
theorem squarefree_distinctDegreeFactor {f : K[X]} (hsq : Squarefree f) (i : ℕ) :
    Squarefree (distinctDegreeFactor f i) := by
  rw [distinctDegreeFactor_def]
  exact (squarefree_distinctDegreeRemainder hsq (i - 1)).squarefree_of_dvd (gcd_dvd_right _ _)

/-- Every distinct-degree factor of a nonzero `f` is monic. -/
theorem monic_distinctDegreeFactor {f : K[X]} (hf : f ≠ 0) (i : ℕ) :
    (distinctDegreeFactor f i).Monic := by
  have hR : distinctDegreeRemainder f (i - 1) ≠ 0 :=
    ne_zero_of_dvd_ne_zero hf <| by simpa using distinctDegreeRemainder_dvd_of_le f (i - 1).zero_le
  have hg : distinctDegreeFactor f i ≠ 0 := by
    rw [distinctDegreeFactor_def]
    exact gcd_ne_zero_of_right hR
  exact normalize_distinctDegreeFactor f i ▸ monic_normalize hg

/-- Every remainder of `f` has the leading coefficient of `f`. -/
@[simp]
theorem leadingCoeff_distinctDegreeRemainder (f : K[X]) (i : ℕ) :
    (distinctDegreeRemainder f i).leadingCoeff = f.leadingCoeff := by
  obtain rfl | hf := eq_or_ne f 0
  · rw [distinctDegreeRemainder_zero_left]
  · conv_rhs => rw [← prod_distinctDegreeFactor_mul_distinctDegreeRemainder f i,
      leadingCoeff_monic_mul (monic_prod_of_monic _ _ fun j _ ↦ monic_distinctDegreeFactor hf j)]

/-- Every remainder of a monic `f` is monic. -/
theorem monic_distinctDegreeRemainder {f : K[X]} (hm : f.Monic) (i : ℕ) :
    (distinctDegreeRemainder f i).Monic :=
  (leadingCoeff_distinctDegreeRemainder f i).trans hm

variable [Finite K]

/-- Over a finite field, an irreducible `p` divides `g_{i+1}` exactly when `deg p ∣ i + 1` and
`p` divides the remainder `fᵢ`. -/
theorem dvd_distinctDegreeFactor_succ_iff (f : K[X]) {p : K[X]} (hp : Irreducible p) (i : ℕ) :
    p ∣ distinctDegreeFactor f (i + 1) ↔
      p.natDegree ∣ i + 1 ∧ p ∣ distinctDegreeRemainder f i := by
  rw [distinctDegreeFactor_succ, dvd_gcd_iff, hp.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X]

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
  have hnodup := hsq.nodup_filter_normalizedFactors (j < ·.natDegree)
  obtain ⟨hm, -, hfac⟩ :=
    monic_squarefree_prod_of_subset_normalizedFactors (Multiset.filter_subset _ _) hnodup
  rw [(associated_unit_mul_left _ _ hu).gcd_eq_right,
    gcd_X_pow_card_pow_sub_X_eq_prod hm.ne_zero _ (hfac.symm ▸ hnodup.filter _), hfac,
    Multiset.filter_filter]
  -- A degree `d > j` divides `j + 1` exactly when `d = j + 1`.
  exact congrArg Multiset.prod <| Multiset.filter_congr fun g _ ↦
    ⟨fun h ↦ le_antisymm (Nat.le_of_dvd j.succ_pos h.1) h.2, fun h ↦ ⟨by rw [h], by omega⟩⟩

/-- Over a finite field, for `f` squarefree, the remainder `fⱼ` is the leading coefficient of `f`
times the product of the monic irreducible factors of `f` of degree greater than `j`. -/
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
      Multiset.filter_lt_eq_filter_succ_lt_add _ natDegree j, Multiset.prod_add, ← mul_assoc]
    exact mul_div_cancel_right₀ _
      (prod_ne_zero_of_subset_normalizedFactors (Multiset.filter_subset _ _))

/-- Over a finite field, for `f` monic and squarefree, the remainder `fⱼ` is the product of the
monic irreducible factors of `f` of degree greater than `j`. -/
theorem distinctDegreeRemainder_eq_prod {f : K[X]} (hm : f.Monic) (hsq : Squarefree f)
    (j : ℕ) :
    distinctDegreeRemainder f j = ((normalizedFactors f).filter (j < ·.natDegree)).prod := by
  rw [distinctDegreeRemainder_eq_C_leadingCoeff_mul_prod hsq, hm.leadingCoeff, C_1, one_mul]

/-- Over a finite field, for `f` squarefree and `i ≥ 1`, the factor `gᵢ` is the product of the
monic irreducible factors of `f` of degree `i`. -/
theorem distinctDegreeFactor_eq_prod {f : K[X]} (hsq : Squarefree f) {i : ℕ} (hi : 1 ≤ i) :
    distinctDegreeFactor f i = ((normalizedFactors f).filter (·.natDegree = i)).prod := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  rw [distinctDegreeFactor_succ, distinctDegreeRemainder_eq_C_leadingCoeff_mul_prod hsq,
    gcd_X_pow_card_pow_succ_sub_X_C_mul_prod_filter hsq]

/-- Over a finite field, for `f` squarefree, the normalized factors of the remainder `fⱼ` are those
of `f` of degree greater than `j`. -/
theorem normalizedFactors_distinctDegreeRemainder {f : K[X]} (hsq : Squarefree f) (j : ℕ) :
    normalizedFactors (distinctDegreeRemainder f j) =
      (normalizedFactors f).filter (j < ·.natDegree) := by
  have hu : IsUnit (C f.leadingCoeff) :=
    isUnit_C.mpr (leadingCoeff_ne_zero.mpr hsq.ne_zero).isUnit
  rw [distinctDegreeRemainder_eq_C_leadingCoeff_mul_prod hsq,
    (associated_unit_mul_left _ _ hu).normalizedFactors_eq]
  exact (monic_squarefree_prod_of_subset_normalizedFactors (Multiset.filter_subset _ _)
    (hsq.nodup_filter_normalizedFactors _)).2.2

/-- Over a finite field, for `f` squarefree and `i ≥ 1`, the normalized factors of the factor `gᵢ`
are those of `f` of degree `i`. -/
theorem normalizedFactors_distinctDegreeFactor {f : K[X]} (hsq : Squarefree f) {i : ℕ}
    (hi : 1 ≤ i) :
    normalizedFactors (distinctDegreeFactor f i) =
      (normalizedFactors f).filter (·.natDegree = i) := by
  rw [distinctDegreeFactor_eq_prod hsq hi]
  exact (monic_squarefree_prod_of_subset_normalizedFactors (Multiset.filter_subset _ _)
    (hsq.nodup_filter_normalizedFactors _)).2.2

/-- Over a finite field, for `f` squarefree, the remainder `fᵢ` is the leading coefficient of `f`
once every monic irreducible factor of `f` has degree at most `i`. -/
theorem distinctDegreeRemainder_eq_C_leadingCoeff {f : K[X]} (hsq : Squarefree f) {i : ℕ}
    (hi : ∀ g ∈ normalizedFactors f, g.natDegree ≤ i) :
    distinctDegreeRemainder f i = C f.leadingCoeff := by
  have h0 : (normalizedFactors f).filter (i < ·.natDegree) = 0 :=
    Multiset.filter_eq_nil.mpr fun g hg ↦ not_lt.mpr (hi g hg)
  rw [distinctDegreeRemainder_eq_C_leadingCoeff_mul_prod hsq, h0, Multiset.prod_zero, mul_one]

/-- Over a finite field, for `f` monic and squarefree, the remainder `fᵢ` is `1` once every monic
irreducible factor of `f` has degree at most `i`. -/
theorem distinctDegreeRemainder_eq_one {f : K[X]} (hm : f.Monic) (hsq : Squarefree f) {i : ℕ}
    (hi : ∀ g ∈ normalizedFactors f, g.natDegree ≤ i) :
    distinctDegreeRemainder f i = 1 := by
  rw [distinctDegreeRemainder_eq_C_leadingCoeff hsq hi, hm.leadingCoeff, C_1]

/-- If an irreducible `p` of degree `d` divides the remainder `fₘ`, then `p ^ (m / d)` divides
`g₁ ⋯ gₘ`: each step `i ≤ m` with `d ∣ i` takes one factor `p` into `gᵢ`. -/
private theorem pow_div_natDegree_dvd_prod_distinctDegreeFactor (f : K[X]) {p : K[X]}
    (hp : Irreducible p) {m : ℕ} (hpm : p ∣ distinctDegreeRemainder f m) :
    p ^ (m / p.natDegree) ∣ ∏ i ∈ Finset.Icc 1 m, distinctDegreeFactor f i := by
  have hcard : ((Finset.Icc 1 m).filter (p.natDegree ∣ ·)).card = m / p.natDegree := by
    rw [← Nat.Ioc_filter_dvd_card_eq_div, ← Finset.Icc_add_one_left_eq_Ioc, zero_add]
  calc p ^ (m / p.natDegree)
      = ∏ _i ∈ (Finset.Icc 1 m).filter (p.natDegree ∣ ·), p := by rw [Finset.prod_const, hcard]
    _ ∣ ∏ i ∈ (Finset.Icc 1 m).filter (p.natDegree ∣ ·), distinctDegreeFactor f i := by
      refine Finset.prod_dvd_prod_of_dvd _ _ fun i hi ↦ ?_
      obtain ⟨hi, hd⟩ := Finset.mem_filter.mp hi
      obtain ⟨h1, him⟩ := Finset.mem_Icc.mp hi
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h1
      exact (dvd_distinctDegreeFactor_succ_iff f hp j).mpr
        ⟨hd, hpm.trans (distinctDegreeRemainder_dvd_of_le f (by omega))⟩
    _ ∣ ∏ i ∈ Finset.Icc 1 m, distinctDegreeFactor f i :=
      Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)

/-- Over a finite field, for `f ≠ 0` and `deg f ≤ n`, the remainder `fₙ` is a unit. -/
theorem isUnit_distinctDegreeRemainder {f : K[X]} (hf : f ≠ 0) {n : ℕ} (hn : f.natDegree ≤ n) :
    IsUnit (distinctDegreeRemainder f n) := by
  have hprod := prod_distinctDegreeFactor_mul_distinctDegreeRemainder f n
  by_contra hnu
  obtain ⟨p, -, hp, hpR⟩ := exists_monic_irreducible_factor _ hnu
  -- Then `p ^ (n / deg p + 1)` divides `f`, which has too large a degree.
  have hpf := mul_dvd_mul (pow_div_natDegree_dvd_prod_distinctDegreeFactor f hp hpR) hpR
  rw [← pow_succ, hprod] at hpf
  have hle := natDegree_le_of_dvd hpf hf
  rw [natDegree_pow, add_mul, one_mul] at hle
  exact (Nat.lt_div_mul_add hp.natDegree_pos).not_ge (hle.trans hn)

/-- Over a finite field, for `f ≠ 0` and `deg f ≤ n`, the distinct-degree factors `g₁, ..., gₙ`
multiply to the normalization of `f`. -/
theorem prod_distinctDegreeFactor_eq_normalize {f : K[X]} (hf : f ≠ 0) {n : ℕ}
    (hn : f.natDegree ≤ n) :
    ∏ i ∈ Finset.Icc 1 n, distinctDegreeFactor f i = normalize f := by
  -- Each factor is a gcd, so normalization fixes the product.
  have hfix : normalize (∏ i ∈ Finset.Icc 1 n, distinctDegreeFactor f i) =
      ∏ i ∈ Finset.Icc 1 n, distinctDegreeFactor f i := by
    rw [← coe_normalizeHom, map_prod]
    exact Finset.prod_congr rfl fun i _ ↦ normalize_distinctDegreeFactor f i
  -- The remainder is a unit, so it normalizes to `1`.
  calc ∏ i ∈ Finset.Icc 1 n, distinctDegreeFactor f i
      = normalize ((∏ i ∈ Finset.Icc 1 n, distinctDegreeFactor f i) *
          distinctDegreeRemainder f n) := by
        rw [normalize_mul, hfix, normalize_eq_one.mpr (isUnit_distinctDegreeRemainder hf hn),
          mul_one]
    _ = normalize f := by rw [prod_distinctDegreeFactor_mul_distinctDegreeRemainder]

/-- Over a finite field, for `f` monic, the distinct-degree factors `g₁, ..., g_{deg f}` multiply
to `f`. -/
theorem prod_distinctDegreeFactor {f : K[X]} (hm : f.Monic) :
    ∏ i ∈ Finset.Icc 1 f.natDegree, distinctDegreeFactor f i = f := by
  rw [prod_distinctDegreeFactor_eq_normalize hm.ne_zero le_rfl, hm.normalize_eq_self]

/-- Over a finite field, every distinct-degree factor of `1` of positive index is `1`. -/
example {i : ℕ} (hi : 1 ≤ i) : distinctDegreeFactor (1 : K[X]) i = 1 := by
  rw [distinctDegreeFactor_eq_prod squarefree_one hi, normalizedFactors_one, Multiset.filter_zero,
    Multiset.prod_zero]

end Polynomial

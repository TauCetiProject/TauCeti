/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Cyclotomic.RootEvaluation
public import TauCeti.RingTheory.Polynomial.Gauss.Valuation.Basic
import TauCeti.Algebra.Polynomial.Degree.Operations

/-!
# Euler factor congruences on a cyclotomic line

A norm relation evaluated at finite-order characters along a line has factors of the form
`(1 - a * z) * (1 - b / z)`. Clear the denominator of each factor to get a polynomial in
`z - 1`. The missing inverse powers of `z` can be represented by positive powers on the
roots of unity. This gives a polynomial congruence over the original coefficient ring,
to which Gauss valuation estimates can be applied.

The cleared factors, their Gauss bound and the congruence generalize
`exists_polynomial_one_sub_mul_one_sub_inv`, `exists_polynomial_eulerFactor` and the congruence
step of `New.Selmer.StickelbergerSystem.exists_congruence_lineChar_element` in
`New/Congruences/Selmer/StickelbergerLine.lean` of grh-lean (https://github.com/lsernau/grh-lean,
at commit `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC).
Adapted from [Tau Ceti PR #51607](https://github.com/TauCetiProject/TauCeti/pull/51607) by
@sqrt-of-2, at commit `9173d61ce6ddaa47194a1bc771acc526b96d65d1`.
-/

public section

open Polynomial

namespace TauCeti.Stickelberger

/-- The product of Euler factor pairs on a line, with one denominator `1 + X` cleared per pair.
In the symmetric Euler factor, `a` and `b` are the same norm power times reciprocal character
values. The algebraic construction does not require that relation. -/
noncomputable def clearedEulerProduct {R ι : Type*} [CommRing R]
    (s : Finset ι) (a b : ι → R) : R[X] :=
  ∏ i ∈ s, (1 - C (a i) * (1 + X)) * ((1 + X) - C (b i))

theorem clearedEulerProduct_def {R ι : Type*} [CommRing R] (s : Finset ι) (a b : ι → R) :
    clearedEulerProduct s a b = ∏ i ∈ s, (1 - C (a i) * (1 + X)) * ((1 + X) - C (b i)) := (rfl)

@[simp]
theorem clearedEulerProduct_empty {R ι : Type*} [CommRing R] (a b : ι → R) :
    clearedEulerProduct ∅ a b = 1 := by
  rw [clearedEulerProduct_def, Finset.prod_empty]

/-- Inserting a new index multiplies the cleared product by its cleared Euler pair. -/
@[simp]
theorem clearedEulerProduct_insert {R ι : Type*} [CommRing R] [DecidableEq ι] {s : Finset ι}
    {i : ι} (hi : i ∉ s) (a b : ι → R) :
    clearedEulerProduct (insert i s) a b =
      (1 - C (a i) * (1 + X)) * ((1 + X) - C (b i)) * clearedEulerProduct s a b := by
  rw [clearedEulerProduct_def, clearedEulerProduct_def, Finset.prod_insert hi]

/-- Over a single index, the cleared product is that index's cleared Euler pair. -/
@[simp]
theorem clearedEulerProduct_singleton {R ι : Type*} [CommRing R] (i : ι) (a b : ι → R) :
    clearedEulerProduct {i} a b = (1 - C (a i) * (1 + X)) * ((1 + X) - C (b i)) := by
  rw [clearedEulerProduct_def, Finset.prod_singleton]

/-- Over a disjoint union of index sets, the cleared product is the product of the two cleared
products. -/
theorem clearedEulerProduct_union {R ι : Type*} [CommRing R] [DecidableEq ι] {s t : Finset ι}
    (h : Disjoint s t) (a b : ι → R) :
    clearedEulerProduct (s ∪ t) a b = clearedEulerProduct s a b * clearedEulerProduct t a b := by
  rw [clearedEulerProduct_def, clearedEulerProduct_def, clearedEulerProduct_def,
    Finset.prod_union h]

/-- Mapping the coefficients along a ring hom maps `a` and `b` pointwise. -/
@[simp]
theorem map_clearedEulerProduct {R S ι : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (s : Finset ι) (a b : ι → R) :
    (clearedEulerProduct s a b).map f = clearedEulerProduct s (f ∘ a) (f ∘ b) := by
  simp [clearedEulerProduct_def, Polynomial.map_prod]

/-- At `z - 1` for `z ≠ 0`, the cleared product evaluates to the original product times
`z ^ s.card`. -/
theorem eval₂_sub_one_clearedEulerProduct {R K ι : Type*} [CommRing R] [Field K]
    (f : R →+* K) (s : Finset ι) (a b : ι → R) {z : K} (hz : z ≠ 0) :
    (clearedEulerProduct s a b).eval₂ f (z - 1) =
      z ^ s.card * ∏ i ∈ s, (1 - f (a i) * z) * (1 - f (b i) / z) := by
  rw [clearedEulerProduct_def, eval₂_finsetProd, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [eval₂_mul, eval₂_sub, eval₂_add, eval₂_one, eval₂_C, eval₂_X, add_sub_cancel]
  field_simp

private theorem natDegree_eulerPair_factors_le {R : Type*} [CommRing R] (a b : R) :
    ((1 : R[X]) - C a * (1 + X)).natDegree ≤ 1 ∧ ((1 + X : R[X]) - C b).natDegree ≤ 1 := by
  have hX : (1 + X : R[X]).natDegree ≤ 1 := by simpa only [natDegree_one_add] using natDegree_X_le
  exact ⟨(natDegree_one_sub_C_mul_le a (1 + X)).trans hX,
    by simpa only [natDegree_sub_C] using hX⟩

private theorem natDegree_eulerPair_le {R : Type*} [CommRing R] (a b : R) :
    ((1 - C a * (1 + X)) * ((1 + X) - C b) : R[X]).natDegree ≤ 2 :=
  natDegree_mul_le_of_le (natDegree_eulerPair_factors_le a b).1
    (natDegree_eulerPair_factors_le a b).2

/-- The cleared product has degree at most `2 * s.card`. -/
theorem natDegree_clearedEulerProduct_le {R ι : Type*} [CommRing R]
    (s : Finset ι) (a b : ι → R) : (clearedEulerProduct s a b).natDegree ≤ 2 * s.card := by
  rw [clearedEulerProduct_def]
  refine (natDegree_prod_le s _).trans ?_
  simpa [mul_comm] using Finset.sum_le_sum fun i (_ : i ∈ s) ↦ natDegree_eulerPair_le (a i) (b i)

/-- The coefficient in degree `2 * s.card`, the maximum possible degree, is the product of the
negatives of `a i`. This formula still holds when some `a i` vanishes. -/
theorem coeff_two_mul_card_clearedEulerProduct {R ι : Type*} [CommRing R] (s : Finset ι)
    (a b : ι → R) : (clearedEulerProduct s a b).coeff (2 * s.card) = ∏ i ∈ s, -a i := by
  rw [clearedEulerProduct_def, mul_comm,
    coeff_prod_of_natDegree_le s _ 2 fun i _ ↦ natDegree_eulerPair_le _ _]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [coeff_mul_add_eq_of_natDegree_le (natDegree_eulerPair_factors_le (a i) (b i)).1
    (natDegree_eulerPair_factors_le (a i) (b i)).2]
  simp [coeff_one, coeff_C_mul, coeff_X]

/-- If the product of the `a i` is nonzero, the cleared product has degree exactly
`2 * s.card`. -/
theorem natDegree_clearedEulerProduct {R ι : Type*} [CommRing R] {s : Finset ι} {a : ι → R}
    (ha : ∏ i ∈ s, a i ≠ 0) (b : ι → R) :
    (clearedEulerProduct s a b).natDegree = 2 * s.card := by
  refine natDegree_eq_of_le_of_coeff_ne_zero (natDegree_clearedEulerProduct_le s a b) ?_
  rwa [coeff_two_mul_card_clearedEulerProduct, Finset.prod_neg, Ne,
    (isUnit_neg_one.pow _).mul_right_eq_zero]

/-- If the product of the `a i` is nonzero, the leading coefficient of the cleared product is the
product of the negatives of `a i`. -/
theorem leadingCoeff_clearedEulerProduct {R ι : Type*} [CommRing R] {s : Finset ι} {a : ι → R}
    (ha : ∏ i ∈ s, a i ≠ 0) (b : ι → R) :
    (clearedEulerProduct s a b).leadingCoeff = ∏ i ∈ s, -a i := by
  rw [leadingCoeff, natDegree_clearedEulerProduct ha, coeff_two_mul_card_clearedEulerProduct]

/-- If all `a i` and `b i` lie in the range of `f`, the cleared product lifts along `f`. -/
theorem clearedEulerProduct_mem_lifts {R S ι : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {s : Finset ι} {a b : ι → S} (ha : ∀ i ∈ s, a i ∈ Set.range f)
    (hb : ∀ i ∈ s, b i ∈ Set.range f) : clearedEulerProduct s a b ∈ lifts f := by
  have hC {x : S} (hx : x ∈ Set.range f) : C x ∈ liftsRing f := by
    obtain ⟨r, rfl⟩ := hx
    exact (lifts_iff_liftsRing f _).1 (C_mem_lifts f r)
  have hX : (1 + X : S[X]) ∈ liftsRing f :=
    add_mem (one_mem _) ((lifts_iff_liftsRing f _).1 (X_mem_lifts f))
  rw [lifts_iff_liftsRing, clearedEulerProduct_def]
  exact prod_mem fun i hi ↦ mul_mem (sub_mem (one_mem _) (mul_mem (hC (ha i hi)) hX))
    (sub_mem hX (hC (hb i hi)))

/-- If `1 ≤ ∏ i ∈ s, v (a i)`, the Gauss valuation of the cleared product at radius `r` is at
least `r ^ (2 * s.card)`, regardless of the constant terms. -/
theorem pow_le_gaussValuation_clearedEulerProduct {R ι Γ₀ : Type*} [CommRing R]
    [LinearOrderedCommMonoidWithZero Γ₀] (v : Valuation R Γ₀) (r : Γ₀)
    (s : Finset ι) (a b : ι → R) (ha : 1 ≤ ∏ i ∈ s, v (a i)) :
    r ^ (2 * s.card) ≤ (clearedEulerProduct s a b).gaussValuation v r := by
  have h := le_gaussValuation v r (clearedEulerProduct s a b) (2 * s.card)
  simp only [coeff_two_mul_card_clearedEulerProduct, map_prod, Valuation.map_neg] at h
  exact (le_mul_of_one_le_left' ha).trans h

/-- For `f : R →+* K` injective into a field with a primitive `n`th root of unity, `n > 0`, the
Euler-factor norm relation at the `n`th roots of unity is a congruence modulo `(1 + X)^n - 1`;
the power of `1 + X` stands for the inverses of the cleared denominators. -/
theorem one_add_X_pow_sub_one_dvd_sub_mul_mul_clearedEulerProduct_iff
    {R K ι : Type*} [CommRing R] [Field K] (f : R →+* K) (hf : Function.Injective f)
    {n : ℕ} (hn : 0 < n) {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    (P P₀ : R[X]) (s : Finset ι) (a b : ι → R) :
    (1 + X) ^ n - 1 ∣ P - (1 + X) ^ ((n - 1) * s.card) * (P₀ * clearedEulerProduct s a b) ↔
      ∀ z : K, z ^ n = 1 → P.eval₂ f (z - 1) =
        P₀.eval₂ f (z - 1) * ∏ i ∈ s, (1 - f (a i) * z) * (1 - f (b i) / z) := by
  rw [one_add_X_pow_sub_one_dvd_iff_forall_eval₂_sub_one_eq_zero _ f hf hn hζ]
  refine forall_congr' fun z ↦ imp_congr_right fun hz ↦ ?_
  have hz₀ : z ≠ 0 := fun h ↦ by simp [h, hn.ne'] at hz
  have hpow : z ^ ((n - 1) * s.card) * z ^ s.card = 1 := by
    rw [pow_mul, ← mul_pow, pow_sub_one_mul hn.ne', hz, one_pow]
  simp only [eval₂_sub, eval₂_mul, eval₂_pow, eval₂_add, eval₂_one, eval₂_X,
    add_comm (1 : K) (z - 1), sub_add_cancel, eval₂_sub_one_clearedEulerProduct f s a b hz₀,
    sub_eq_zero]
  -- The cleared powers of `z` cancel, as `z ^ n = 1`.
  rw [mul_left_comm _ (z ^ s.card), ← mul_assoc, hpow, one_mul]

end TauCeti.Stickelberger

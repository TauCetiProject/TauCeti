/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Cyclotomic.RootEvaluation
public import TauCeti.RingTheory.Polynomial.Gauss.Valuation.Basic
import TauCeti.Algebra.Polynomial.BigOperators

/-!
# Euler factor congruences on a cyclotomic line

A norm relation evaluated at finite-order characters along a line has factors of the form
`(1 - a * z) * (1 - b / z)`. Clear the denominator of each factor to get a polynomial in
`z - 1`. The missing inverse powers of `z` can be represented by positive powers on the
roots of unity. This gives a polynomial congruence over the original coefficient ring,
to which Gauss valuation estimates can be applied.

This is the congruence step of `New.Selmer.StickelbergerSystem.exists_congruence_lineChar_element`
in `New/Congruences/Selmer/StickelbergerLine.lean` of grh-lean
(https://github.com/lsernau/grh-lean, at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC).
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

/-- The factor indexed by `i` is obtained by multiplying its Euler pair by `1 + X`. -/
theorem clearedEulerProduct_def {R ι : Type*} [CommRing R] (s : Finset ι) (a b : ι → R) :
    clearedEulerProduct s a b =
      ∏ i ∈ s, (1 - C (a i) * (1 + X)) * ((1 + X) - C (b i)) := (rfl)

@[simp]
theorem clearedEulerProduct_empty {R ι : Type*} [CommRing R] (a b : ι → R) :
    clearedEulerProduct ∅ a b = 1 :=
  Finset.prod_empty

/-- Inserting a new index multiplies the cleared product by its cleared Euler pair. -/
@[simp]
theorem clearedEulerProduct_insert {R ι : Type*} [CommRing R] [DecidableEq ι] {s : Finset ι}
    {i : ι} (hi : i ∉ s) (a b : ι → R) :
    clearedEulerProduct (insert i s) a b =
      (1 - C (a i) * (1 + X)) * ((1 + X) - C (b i)) * clearedEulerProduct s a b :=
  Finset.prod_insert hi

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

/-- The coefficient in the maximum possible degree is the product of the negatives of
`a i`. This formula still holds when some `a i` vanishes. -/
theorem coeff_clearedEulerProduct {R ι : Type*} [CommRing R]
    (s : Finset ι) (a b : ι → R) :
    (clearedEulerProduct s a b).coeff (2 * s.card) = ∏ i ∈ s, -a i := by
  let A (i : ι) := (1 : R[X]) - C (a i) * (1 + X)
  let B (i : ι) := (1 + X : R[X]) - C (b i)
  have hX : (1 + X : R[X]).natDegree ≤ 1 := by
    simpa only [add_comm (1 : R[X]), C_1] using
      ((natDegree_add_C (p := (X : R[X])) (a := 1)).trans_le natDegree_X_le)
  have hA (i : ι) : (A i).natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans hX))
  have hB (i : ι) : (B i).natDegree ≤ 1 := by
    simpa only [B, natDegree_sub_C] using hX
  have hdeg (i : ι) (_ : i ∈ s) : (A i * B i).natDegree ≤ 2 :=
    natDegree_mul_le.trans (add_le_add (hA i) (hB i))
  have hcoeff (i : ι) : (A i * B i).coeff 2 = -a i := by
    rw [coeff_mul_add_eq_of_natDegree_le (hA i) (hB i)]
    simp [A, B, coeff_one, coeff_C_mul, coeff_X]
  rw [clearedEulerProduct_def]
  calc
    _ = ∏ i ∈ s, (A i * B i).coeff 2 := by
      have hsum : ∑ _ ∈ s, (2 : ℕ) = 2 * s.card := by
        simp [Nat.mul_comm]
      simpa only [A, B, hsum] using
        coeff_prod_sum_eq_of_natDegree_le s (fun i ↦ A i * B i) (fun _ ↦ 2) hdeg
    _ = _ := Finset.prod_congr rfl fun i _ ↦ hcoeff i

/-- If the `a i` are valuation units, the Gauss valuation of the cleared product at radius
`r` is at least `r ^ (2 * s.card)`, regardless of the constant terms. -/
theorem pow_le_gaussValuation_clearedEulerProduct {R ι Γ₀ : Type*} [CommRing R]
    [LinearOrderedCommMonoidWithZero Γ₀] (v : Valuation R Γ₀) (r : Γ₀)
    (s : Finset ι) (a b : ι → R) (ha : ∀ i ∈ s, v (a i) = 1) :
    r ^ (2 * s.card) ≤ (clearedEulerProduct s a b).gaussValuation v r := by
  have h := le_gaussValuation v r (clearedEulerProduct s a b) (2 * s.card)
  simpa only [coeff_clearedEulerProduct, map_prod, Valuation.map_neg, Finset.prod_eq_one ha,
    one_mul] using h

/-- The Euler-factor norm relation at all `n`th roots of unity is equivalent to a congruence
of polynomials modulo `(1 + X)^n - 1`. The power of `1 + X` in the congruence represents the
inverse of the denominators that were cleared, and needs no inverse in the coefficient ring. -/
theorem one_add_X_pow_sub_one_dvd_sub_clearedEulerProduct_iff
    {R K ι : Type*} [CommRing R] [Field K] (f : R →+* K) (hf : Function.Injective f)
    {n : ℕ} (hn : 0 < n) {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    (P P₀ : R[X]) (s : Finset ι) (a b : ι → R) :
    (1 + X) ^ n - 1 ∣ P - (1 + X) ^ ((n - 1) * s.card) * (P₀ * clearedEulerProduct s a b) ↔
      ∀ z : K, z ^ n = 1 → P.eval₂ f (z - 1) =
        P₀.eval₂ f (z - 1) * ∏ i ∈ s, (1 - f (a i) * z) * (1 - f (b i) / z) := by
  rw [one_add_X_pow_sub_one_dvd_iff_forall_eval₂_sub_one_eq_zero f hf hn hζ]
  refine forall_congr' fun z ↦ imp_congr_right fun hz ↦ ?_
  have hz₀ : z ≠ 0 := by
    rintro rfl
    simp [hn.ne'] at hz
  have hpow : z ^ ((n - 1) * s.card) * z ^ s.card = 1 := by
    have hsucc : (n - 1).succ = n := by omega
    rw [← pow_add, ← Nat.succ_mul, hsucc, pow_mul, hz, one_pow]
  simp only [eval₂_sub, eval₂_mul, eval₂_pow, eval₂_add, eval₂_one, eval₂_X,
    add_comm (1 : K) (z - 1), sub_add_cancel, eval₂_sub_one_clearedEulerProduct f s a b hz₀,
    sub_eq_zero]
  -- The cleared powers of `z` cancel, as `z ^ n = 1`.
  rw [show ∀ Q E : K, z ^ ((n - 1) * s.card) * (Q * (z ^ s.card * E)) = Q * E from
    fun Q E ↦ by linear_combination Q * E * hpow]

end TauCeti.Stickelberger

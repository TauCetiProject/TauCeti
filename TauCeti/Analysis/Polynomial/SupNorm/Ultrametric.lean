/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.Analysis.Polynomial.Norm
import Mathlib.Algebra.Polynomial.BigOperators
import TauCeti.Analysis.Polynomial.SupNorm.Basic
import TauCeti.Analysis.Polynomial.Ultra

/-!
# Ultrametric coefficient sup-norm estimates and monic-factor cancellation

This file develops `Polynomial.supNorm` over ultrametric seminormed rings and ultrametric normed
rings with multiplicative norm. Over an ultrametric seminormed ring, `supNorm` satisfies the strong
triangle inequality and is submultiplicative (derived from the weighted coefficient bounds in
`TauCeti.Analysis.Polynomial.Ultra` at radius `1`). Over an ultrametric normed ring with
multiplicative norm, Gauss's lemma makes `supNorm` multiplicative, so multiplying by a polynomial
of sup norm at least `1` (in particular, any monic polynomial) never decreases `supNorm`. This
yields coefficient-bound cancellation for monic factors and divisor bounds between monic
polynomials.

## Main results

* `Polynomial.supNorm_add_le_max`, `Polynomial.supNorm_sub_le_max`, `Polynomial.supNorm_sum_le`:
  the ultrametric triangle inequality for `Polynomial.supNorm`.
* `Polynomial.supNorm_mul_le`, `Polynomial.supNorm_pow_le`, `Polynomial.supNorm_prod_le`:
  submultiplicativity of `Polynomial.supNorm` over ultrametric seminormed rings.
* `Polynomial.supNorm_mul`, `Polynomial.supNorm_pow`, `Polynomial.supNorm_prod`:
  multiplicativity of `Polynomial.supNorm` over ultrametric normed rings with multiplicative norm
  (Gauss's lemma).
* `Polynomial.supNorm_le_supNorm_mul_of_one_le_supNorm`,
  `Polynomial.supNorm_le_supNorm_mul_of_monic`, `Polynomial.supNorm_le_of_dvd_of_monic`:
  monic factors do not decrease `Polynomial.supNorm`.
* `Polynomial.norm_coeff_le_of_mul_monic`, `Polynomial.norm_coeff_sub_le_of_mul_monic`:
  cancelling a monic factor from ultrametric coefficient bounds.

## Attribution

`Polynomial.norm_coeff_le_of_mul_monic` is adapted from `New.norm_coeff_le_of_mul_monic` in
`src/Lib/GaloisRep/Main/AttachedRepresentations.lean` of
[grh-lean](https://github.com/lsernau/grh-lean)
(commit `cf8d57980d503952316f62ee86a46790e7d60e8c`, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

namespace Polynomial

section SeminormedRing

variable {R : Type*} [SeminormedRing R] [IsUltrametricDist R]

/-- Strong triangle inequality for `Polynomial.supNorm` over an ultrametric seminormed ring. -/
theorem supNorm_add_le_max (p q : R[X]) :
    (p + q).supNorm ≤ max p.supNorm q.supNorm := by
  refine supNorm_le_iff.mpr fun i ↦ ?_
  rw [coeff_add]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max (p.le_supNorm i) (q.le_supNorm i))

/-- Strong triangle inequality for differences under `Polynomial.supNorm`. -/
theorem supNorm_sub_le_max (p q : R[X]) :
    (p - q).supNorm ≤ max p.supNorm q.supNorm := by
  refine supNorm_le_iff.mpr fun i ↦ ?_
  rw [coeff_sub, sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans
    (by simpa only [norm_neg] using max_le_max (p.le_supNorm i) (q.le_supNorm i))

/-- Strong triangle inequality for finite sums under `Polynomial.supNorm`. -/
theorem supNorm_sum_le {ι : Type*} (s : Finset ι) (f : ι → R[X]) {η : ℝ}
    (hη : 0 ≤ η) (h : ∀ i ∈ s, (f i).supNorm ≤ η) : (∑ i ∈ s, f i).supNorm ≤ η :=
  supNorm_le_iff.mpr fun n ↦ by
    simpa using norm_coeff_sum_mul_pow_le s f zero_le_one hη fun i hi ↦ by
      simpa using ((f i).le_supNorm n).trans (h i hi)

/-- Over an ultrametric seminormed ring, `Polynomial.supNorm` is submultiplicative. -/
theorem supNorm_mul_le (p q : R[X]) :
    (p * q).supNorm ≤ p.supNorm * q.supNorm :=
  supNorm_le_iff.mpr fun n ↦ by
    simpa using norm_coeff_mul_mul_pow_le zero_le_one
      (fun k ↦ by simpa using p.le_supNorm k) (fun k ↦ by simpa using q.le_supNorm k) n

/-- Over an ultrametric seminormed ring with `‖1‖ = 1`, `(p ^ n).supNorm ≤ p.supNorm ^ n`. -/
theorem supNorm_pow_le [NormOneClass R] (p : R[X]) (n : ℕ) :
    (p ^ n).supNorm ≤ p.supNorm ^ n :=
  supNorm_le_iff.mpr fun k ↦ by
    simpa using norm_coeff_pow_mul_pow_le zero_le_one
      (fun j ↦ by simpa using p.le_supNorm j) n k

/-- Submultiplicativity of `Polynomial.supNorm` on finite products over an ultrametric ring. -/
theorem supNorm_prod_le {A ι : Type*} [SeminormedCommRing A] [IsUltrametricDist A] [NormOneClass A]
    (s : Finset ι) (f : ι → A[X]) : (∏ i ∈ s, f i).supNorm ≤ ∏ i ∈ s, (f i).supNorm :=
  supNorm_le_iff.mpr fun k ↦ by
    simpa using norm_coeff_prod_mul_pow_le s f zero_le_one
      (fun i _ j ↦ by simpa using (f i).le_supNorm j) k

end SeminormedRing

section NormMulClass

variable {K : Type*} [NormedRing K] [NormMulClass K] [IsUltrametricDist K]

/-- Gauss's lemma: `Polynomial.supNorm` is multiplicative over an ultrametric normed ring with
multiplicative norm. -/
@[simp]
theorem supNorm_mul (p q : K[X]) : (p * q).supNorm = p.supNorm * q.supNorm := by
  let v : AbsoluteValue K ℝ :=
    { toFun := norm
      map_mul' := norm_mul
      nonneg' := norm_nonneg
      eq_zero' := fun _ ↦ norm_eq_zero
      add_le' := norm_add_le }
  have hv : ∀ x : K, v x = ‖x‖ := fun _ ↦ rfl
  rw [supNorm_eq_gaussNorm v hv, supNorm_eq_gaussNorm v hv, supNorm_eq_gaussNorm v hv]
  exact p.gaussNorm_mul (v := v) IsUltrametricDist.isNonarchimedean_norm one_pos q

/-- Over an ultrametric normed ring with multiplicative norm and `‖1‖ = 1`,
`(p ^ n).supNorm = p.supNorm ^ n`. -/
@[simp]
theorem supNorm_pow [NormOneClass K] (p : K[X]) (n : ℕ) : (p ^ n).supNorm = p.supNorm ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, ← C_1, supNorm_C, norm_one]
  | succ n ih => rw [pow_succ, pow_succ, supNorm_mul, ih]

/-- Over an ultrametric normed commutative ring with multiplicative norm and `‖1‖ = 1`,
`Polynomial.supNorm` is multiplicative on finite products. -/
@[simp]
theorem supNorm_prod {A ι : Type*} [NormedCommRing A] [NormMulClass A] [IsUltrametricDist A]
    [NormOneClass A] (s : Finset ι) (f : ι → A[X]) :
    (∏ i ∈ s, f i).supNorm = ∏ i ∈ s, (f i).supNorm := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, ← C_1, supNorm_C, norm_one]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, supNorm_mul, ih]

/-- Multiplying by a polynomial of sup norm at least `1` does not decrease `Polynomial.supNorm`
over an ultrametric normed ring with multiplicative norm. -/
theorem supNorm_le_supNorm_mul_of_one_le_supNorm {p q : K[X]} (hq : 1 ≤ q.supNorm) :
    p.supNorm ≤ (p * q).supNorm := by
  rw [supNorm_mul]
  exact le_mul_of_one_le_right p.supNorm_nonneg hq

/-- Multiplying by a monic polynomial does not decrease `Polynomial.supNorm` over an ultrametric
normed ring with multiplicative norm and `‖1‖ = 1`. -/
theorem supNorm_le_supNorm_mul_of_monic [NormOneClass K] {p q : K[X]} (hq : q.Monic) :
    p.supNorm ≤ (p * q).supNorm :=
  supNorm_le_supNorm_mul_of_one_le_supNorm (one_le_supNorm_of_monic hq)

/-- If a monic polynomial `p` divides a monic polynomial `q` over an ultrametric normed ring with
multiplicative norm and `‖1‖ = 1`, then `p.supNorm ≤ q.supNorm`. -/
theorem supNorm_le_of_dvd_of_monic [NormOneClass K] {p q : K[X]} (hp : p.Monic) (hq : q.Monic)
    (h : p ∣ q) : p.supNorm ≤ q.supNorm := by
  obtain ⟨r, rfl⟩ := h
  exact supNorm_le_supNorm_mul_of_monic (hp.of_mul_monic_left hq)

/-- Over an ultrametric normed ring with multiplicative norm and `‖1‖ = 1`, if `q` is monic and
every coefficient of `p * q` has norm at most `η`, then every coefficient of `p` has norm at
most `η`. -/
theorem norm_coeff_le_of_mul_monic [NormOneClass K] {p q : K[X]} {η : ℝ} (hq : q.Monic)
    (h : ∀ i : ℕ, ‖(p * q).coeff i‖ ≤ η) (i : ℕ) : ‖p.coeff i‖ ≤ η :=
  (p.le_supNorm i).trans ((supNorm_le_supNorm_mul_of_monic hq).trans (supNorm_le_iff.mpr h))

/-- Over an ultrametric normed ring with multiplicative norm and `‖1‖ = 1`, cancelling a common
monic factor preserves uniform coefficient bounds on differences of polynomials. -/
theorem norm_coeff_sub_le_of_mul_monic [NormOneClass K] {p₁ p₂ q : K[X]} {η : ℝ} (hq : q.Monic)
    (h : ∀ i : ℕ, ‖(p₁ * q - p₂ * q).coeff i‖ ≤ η) (i : ℕ) : ‖(p₁ - p₂).coeff i‖ ≤ η :=
  norm_coeff_le_of_mul_monic hq (by simpa [sub_mul] using h) i

end NormMulClass

end Polynomial

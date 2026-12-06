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

This file develops `Polynomial.supNorm` over ultrametric seminormed rings, including those with
multiplicative norm. Over an ultrametric seminormed ring, `supNorm` satisfies the strong triangle
inequality and is submultiplicative (derived from the weighted coefficient bounds in
`TauCeti.Analysis.Polynomial.Ultra` at radius `1`). When the seminorm is multiplicative
(`[NormMulClass K]`), Gauss's lemma makes `supNorm` multiplicative, so multiplying by a polynomial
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
  simpa only [supNorm] using
    Polynomial.isNonarchimedean_gaussNorm (SeminormedRing.toRingSeminorm R)
      IsUltrametricDist.isNonarchimedean_norm (c := 1) zero_le_one p q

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

variable {K : Type*} [SeminormedRing K] [NormMulClass K] [IsUltrametricDist K]

/-- Gauss's lemma: `Polynomial.supNorm` is multiplicative over an ultrametric seminormed ring with
multiplicative norm. -/
@[simp]
theorem supNorm_mul (p q : K[X]) : (p * q).supNorm = p.supNorm * q.supNorm := by
  classical
  refine le_antisymm (supNorm_mul_le p q) ?_
  by_cases hp : p.supNorm = 0; · simp [hp, supNorm_nonneg]
  by_cases hq : q.supNorm = 0; · simp [hq, supNorm_nonneg]
  have hp_pos : 0 < p.supNorm := lt_of_le_of_ne p.supNorm_nonneg (Ne.symm hp)
  have hq_pos : 0 < q.supNorm := lt_of_le_of_ne q.supNorm_nonneg (Ne.symm hq)
  have hex_p : ∃ i, ‖p.coeff i‖ = p.supNorm := let ⟨i, hi⟩ := p.exists_eq_supNorm; ⟨i, hi.symm⟩
  have hex_q : ∃ j, ‖q.coeff j‖ = q.supNorm := let ⟨j, hj⟩ := q.exists_eq_supNorm; ⟨j, hj.symm⟩
  let i := Nat.find hex_p; let j := Nat.find hex_q
  have hi_lt : ∀ k < i, ‖p.coeff k‖ < p.supNorm := fun k hk ↦
    lt_of_le_of_ne (p.le_supNorm k) (Nat.find_min hex_p hk)
  have hj_lt : ∀ l < j, ‖q.coeff l‖ < q.supNorm := fun l hl ↦
    lt_of_le_of_ne (q.le_supNorm l) (Nat.find_min hex_q hl)
  have hmain : ‖p.coeff i * q.coeff j‖ = p.supNorm * q.supNorm := by
    rw [norm_mul, Nat.find_spec hex_p, Nat.find_spec hex_q]
  let rest := (Finset.antidiagonal (i + j)).erase (i, j)
  have hrest : ‖∑ x ∈ rest, p.coeff x.fst * q.coeff x.snd‖ < ‖p.coeff i * q.coeff j‖ := by
    rw [hmain]
    rcases rest.eq_empty_or_nonempty with h_empty | h_ne
    · simpa [h_empty] using mul_pos hp_pos hq_pos
    · obtain ⟨x, hx_mem, hx_le⟩ :=
        IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty h_ne
          (fun x ↦ p.coeff x.fst * q.coeff x.snd)
      refine hx_le.trans_lt ?_
      rw [norm_mul]
      have hne : x ≠ (i, j) := (Finset.mem_erase.mp hx_mem).1
      have hsum : x.fst + x.snd = i + j := Finset.mem_antidiagonal.mp (Finset.mem_erase.mp hx_mem).2
      have hx1 : x.fst ≠ i := fun h1 ↦ hne (Prod.ext h1 (by omega))
      rcases lt_or_gt_of_ne hx1 with h1 | h1
      · exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos (hi_lt x.fst h1) (q.le_supNorm x.snd)
          (norm_nonneg _) hq_pos
      · exact (mul_le_mul_of_nonneg_right (p.le_supNorm x.fst) (norm_nonneg _)).trans_lt
          (mul_lt_mul_of_pos_left (hj_lt x.snd (by omega)) hp_pos)
  have hcoeff : (p * q).coeff (i + j) =
      p.coeff i * q.coeff j + ∑ x ∈ rest, p.coeff x.fst * q.coeff x.snd := by
    rw [coeff_mul, ← Finset.add_sum_erase _ _ ((Finset.mem_antidiagonal (a := (i, j))).mpr rfl)]
  have hnorm : ‖(p * q).coeff (i + j)‖ = p.supNorm * q.supNorm := by
    rw [hcoeff, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hrest.ne',
      max_eq_left hrest.le, hmain]
  exact hnorm.symm.trans_le ((p * q).le_supNorm (i + j))

/-- Over an ultrametric seminormed ring with multiplicative norm and `‖1‖ = 1`,
`(p ^ n).supNorm = p.supNorm ^ n`. -/
@[simp]
theorem supNorm_pow [NormOneClass K] (p : K[X]) (n : ℕ) : (p ^ n).supNorm = p.supNorm ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, ← C_1, supNorm_C, norm_one]
  | succ n ih => rw [pow_succ, pow_succ, supNorm_mul, ih]

/-- Over an ultrametric seminormed commutative ring with multiplicative norm and `‖1‖ = 1`,
`Polynomial.supNorm` is multiplicative on finite products. -/
@[simp]
theorem supNorm_prod {A ι : Type*} [SeminormedCommRing A] [NormMulClass A] [IsUltrametricDist A]
    [NormOneClass A] (s : Finset ι) (f : ι → A[X]) :
    (∏ i ∈ s, f i).supNorm = ∏ i ∈ s, (f i).supNorm := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, ← C_1, supNorm_C, norm_one]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, supNorm_mul, ih]

/-- Multiplying by a polynomial of sup norm at least `1` does not decrease `Polynomial.supNorm`
over an ultrametric seminormed ring with multiplicative norm. -/
theorem supNorm_le_supNorm_mul_of_one_le_supNorm {p q : K[X]} (hq : 1 ≤ q.supNorm) :
    p.supNorm ≤ (p * q).supNorm := by
  rw [supNorm_mul]
  exact le_mul_of_one_le_right p.supNorm_nonneg hq

/-- Multiplying by a monic polynomial does not decrease `Polynomial.supNorm` over an ultrametric
seminormed ring with multiplicative norm and `‖1‖ = 1`. -/
theorem supNorm_le_supNorm_mul_of_monic [NormOneClass K] {p q : K[X]} (hq : q.Monic) :
    p.supNorm ≤ (p * q).supNorm :=
  supNorm_le_supNorm_mul_of_one_le_supNorm (one_le_supNorm_of_monic hq)

/-- If a monic polynomial `p` divides a monic polynomial `q` over an ultrametric seminormed ring
with multiplicative norm and `‖1‖ = 1`, then `p.supNorm ≤ q.supNorm`. -/
theorem supNorm_le_of_dvd_of_monic [NormOneClass K] {p q : K[X]} (hp : p.Monic) (hq : q.Monic)
    (h : p ∣ q) : p.supNorm ≤ q.supNorm := by
  obtain ⟨r, rfl⟩ := h
  exact supNorm_le_supNorm_mul_of_monic (hp.of_mul_monic_left hq)

/-- Over an ultrametric seminormed ring with multiplicative norm and `‖1‖ = 1`, if `q` is monic and
every coefficient of `p * q` has norm at most `η`, then every coefficient of `p` has norm at
most `η`. -/
theorem norm_coeff_le_of_mul_monic [NormOneClass K] {p q : K[X]} {η : ℝ} (hq : q.Monic)
    (h : ∀ i : ℕ, ‖(p * q).coeff i‖ ≤ η) (i : ℕ) : ‖p.coeff i‖ ≤ η :=
  (p.le_supNorm i).trans ((supNorm_le_supNorm_mul_of_monic hq).trans (supNorm_le_iff.mpr h))

/-- Over an ultrametric seminormed ring with multiplicative norm and `‖1‖ = 1`, cancelling a common
monic factor preserves uniform coefficient bounds on differences of polynomials. -/
theorem norm_coeff_sub_le_of_mul_monic [NormOneClass K] {p₁ p₂ q : K[X]} {η : ℝ} (hq : q.Monic)
    (h : ∀ i : ℕ, ‖(p₁ * q - p₂ * q).coeff i‖ ≤ η) (i : ℕ) : ‖(p₁ - p₂).coeff i‖ ≤ η :=
  norm_coeff_le_of_mul_monic hq (by simpa [sub_mul] using h) i

end NormMulClass

end Polynomial

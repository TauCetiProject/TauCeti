/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.AdmissibleData
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.OfInt
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.PrimeSumBounds

/-!
# Capped prime sums at cyclotomic places

Fix the cutoff, caps, and place and write `S y` for the sum at order `y`.
For the jet size `J` at order `y` (cf. `New.Data.jetSize_sub_primeSum_mem_Icc` in grh-lean),
`placePrimeSum_nonneg` gives `J - S y ≤ J`, and `placePrimeSum_monotone` gives
`J - S a ≤ J - S y` when `y ≤ a`.

At a place `τ`, each prime power `n` is charged against the cutoff weight at the
translated place `[-n] * τ`. The cap can therefore depend on `n`, unlike in a Riesz
sum with a single cutoff. A common lower bound on the weights shows when enlarging
the ambient cutoff does not change the sum. This lets the same finite sum be used
at the full order and at smaller derivative orders.

The sum is nonnegative for arbitrary real orders and caps.
`Parameters.placePrimeSum_mem_Icc` applies `sum_primeWeight_mul_max_mem_Icc` to bound
nonnegative orders `y` by `4 * y * log X` when `1 ≤ X` and every contributing cap
is at least `y / X`. This is the cutoff-scale estimate of `New.Data.primeSum_le`.
For admissible data, `Parameters.primeSum` uses the full cutoff `x * b`.
The two-cutoff estimate `sum_primeWeight_mul_max_mem_Icc_of_two_cutoffs` gives
`Parameters.primeSum_le_log_bound`, and `AdmissibleData.four_mul_log_x₁_le_log_b`
compares the two logarithmic scales in the admissible-data module.

The convention is that of `New.Data.primeSum` in
`grh/src/New/Reduction/Data/AdmissibleData.lean` of [grh-lean](https://github.com/lsernau/grh-lean)
(Apache 2.0, Copyright 2026 Anthropic, PBC) at revision `72fead1`.
-/

public section

open Finset
open scoped NNReal

namespace TauCeti.OneSidedBound.Parameters

/-- The Legendre-weighted prime sum at order `y` and place `τ`, with varying caps `κ`
and natural cutoff `N`. The labels of the places are the cyclotomic units at level `s`. -/
noncomputable def placePrimeSum (P : Parameters) (s N : ℕ)
    (κ : (ZMod (P.q₁ s))ˣ → ℝ) (y : ℝ) (τ : (ZMod (P.q₁ s))ˣ) : ℝ :=
  ∑ n ∈ Icc 1 N, primeWeight P.d 1 n * max (y / n - κ (P.placeOfInt s (-(n : ℤ)) * τ)) 0

/-- Expand the capped prime sum as a sum over integers from `1` to `N`. -/
theorem placePrimeSum_def (P : Parameters) (s N : ℕ)
    (κ : (ZMod (P.q₁ s))ˣ → ℝ) (y : ℝ) (τ : (ZMod (P.q₁ s))ˣ) :
    P.placePrimeSum s N κ y τ =
      ∑ n ∈ Icc 1 N, primeWeight P.d 1 n * max (y / n - κ (P.placeOfInt s (-(n : ℤ)) * τ)) 0 :=
  (rfl)

/-- Write the capped prime sum over `Ioc 0 N`, the interval used by the prime-weight bounds. -/
theorem placePrimeSum_eq_sum_Ioc (P : Parameters) (s N : ℕ)
    (κ : (ZMod (P.q₁ s))ˣ → ℝ) (y : ℝ) (τ : (ZMod (P.q₁ s))ˣ) :
    P.placePrimeSum s N κ y τ =
      ∑ n ∈ Ioc 0 N, primeWeight P.d 1 n * max (y / n - κ (P.placeOfInt s (-(n : ℤ)) * τ)) 0 := by
  rw [placePrimeSum_def, ← Icc_add_one_left_eq_Ioc, zero_add]

/-- At order zero, nonnegative cap weights give no contribution. -/
@[simp] theorem placePrimeSum_zero (P : Parameters) {s : ℕ} (N : ℕ)
    {κ : (ZMod (P.q₁ s))ˣ → ℝ} (hκ : ∀ τ, 0 ≤ κ τ) (τ : (ZMod (P.q₁ s))ˣ) :
    P.placePrimeSum s N κ 0 τ = 0 := by
  simp [placePrimeSum_def, max_eq_right (neg_nonpos.mpr (hκ _))]

/-- The capped prime sum at `τ` is nonnegative at every real order `y`. -/
theorem placePrimeSum_nonneg (P : Parameters) {s : ℕ} (N : ℕ)
    (κ : (ZMod (P.q₁ s))ˣ → ℝ) (y : ℝ) (τ : (ZMod (P.q₁ s))ˣ) :
    0 ≤ P.placePrimeSum s N κ y τ := by
  rw [placePrimeSum_def]
  exact Finset.sum_nonneg fun n _ ↦ mul_nonneg (primeWeight_nonneg P.d 1 n) (le_max_right ..)

/-- With cutoff `N`, caps `κ`, and place `τ` fixed, the capped prime sum is monotone
in the order. -/
theorem placePrimeSum_monotone (P : Parameters) {s : ℕ} (N : ℕ)
    (κ : (ZMod (P.q₁ s))ˣ → ℝ) (τ : (ZMod (P.q₁ s))ˣ) :
    Monotone (fun y ↦ P.placePrimeSum s N κ y τ) := by
  intro y z hyz
  simp only [placePrimeSum_def]
  refine Finset.sum_le_sum fun n _ ↦ ?_
  have hweight : 0 ≤ primeWeight P.d 1 n := primeWeight_nonneg P.d 1 n
  gcongr

/-- Scaling the order and all cap weights by the same nonnegative factor scales the prime
sum by that factor. -/
theorem placePrimeSum_mul (P : Parameters) {s : ℕ} (N : ℕ) (κ : (ZMod (P.q₁ s))ˣ → ℝ)
    (y : ℝ) (τ : (ZMod (P.q₁ s))ˣ) {c : ℝ} (hc : 0 ≤ c) :
    P.placePrimeSum s N (fun σ ↦ c * κ σ) (c * y) τ = c * P.placePrimeSum s N κ y τ := by
  rw [placePrimeSum_def, placePrimeSum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have h (z : ℝ) : max (c * z) 0 = c * max z 0 := by
    simpa only [mul_zero] using (mul_max_of_nonneg z 0 hc).symm
  rw [mul_div_assoc, ← mul_sub, h]
  ring

/-- If the cap weights are at least `c ≥ 0`, then indices past `N` contribute nothing at
orders at most `(N + 1) * c`. Thus an increased cutoff leaves the prime sum unchanged. -/
theorem placePrimeSum_eq_of_le_cutoff (P : Parameters) {s N M : ℕ}
    {κ : (ZMod (P.q₁ s))ˣ → ℝ} {y c : ℝ} (τ : (ZMod (P.q₁ s))ˣ)
    (hNM : N ≤ M) (hc : 0 ≤ c) (hκ : ∀ σ, c ≤ κ σ) (hy : y ≤ ((N : ℝ) + 1) * c) :
    P.placePrimeSum s N κ y τ = P.placePrimeSum s M κ y τ := by
  simp only [placePrimeSum_def]
  refine sum_subset (Icc_subset_Icc_right hNM) fun n hn hn' ↦ ?_
  have hn₁ := (mem_Icc.mp hn).1
  have hN : N + 1 ≤ n := by
    by_contra! h
    exact hn' (mem_Icc.mpr ⟨hn₁, by omega⟩)
  have hn₀ : (0 : ℝ) < n := Nat.cast_pos.mpr hn₁
  have hc' : y / (n : ℝ) ≤ c := (div_le_iff₀ hn₀).mpr <| by
    rw [mul_comm c]
    exact hy.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hN) hc)
  rw [max_eq_right (sub_nonpos.mpr (hc'.trans (hκ _))), mul_zero]

/-- If the caps limit contributing prime powers to `X` and the scale `c` dominates
`4 * Real.log X`, the sum at nonnegative order `y` lies in `[0, y * c]`.
This is the place-wise estimate of `New.Data.primeSum_mem_Icc` in
[grh-lean](https://github.com/lsernau/grh-lean) (Apache 2.0, Copyright 2026 Anthropic, PBC). -/
theorem placePrimeSum_mem_Icc (P : Parameters) {s N : ℕ}
    {κ : (ZMod (P.q₁ s))ˣ → ℝ} {y X c : ℝ} (τ : (ZMod (P.q₁ s))ˣ)
    (hy : 0 ≤ y) (hX : 1 ≤ X) (hc : 4 * Real.log X ≤ c)
    (hcap : ∀ n ∈ Icc 1 N, y ≤ X * κ (P.placeOfInt s (-(n : ℤ)) * τ)) :
    P.placePrimeSum s N κ y τ ∈ Set.Icc 0 (y * c) := by
  rw [placePrimeSum_eq_sum_Ioc]
  have hbound := sum_primeWeight_mul_max_mem_Icc P.d 1 hy hX
    (fun n hn ↦ hcap n (by simpa only [← Icc_add_one_left_eq_Ioc, zero_add] using hn))
  refine ⟨hbound.1, hbound.2.trans ?_⟩
  calc
    4 * y * Real.log X = y * (4 * Real.log X) := by ring
    _ ≤ y * c := mul_le_mul_of_nonneg_left hc hy

/-- The finite prime sum at order `y` for admissible data, with cutoff `x * b`.
The cap is `b` on the sparse places and `(x * b) / x₁` elsewhere. -/
noncomputable def primeSum (P : Parameters) {vacuumBound : ℝ≥0} {x : ℕ}
    (D : AdmissibleData P vacuumBound x) (y : ℝ) (τ : (ZMod (P.q₁ (22 * D.e)))ˣ) : ℝ :=
  P.placePrimeSum (22 * D.e) (x * D.b)
    (fun σ ↦ ↑(if σ ∈ D.bPlaces then D.b else x * D.b / D.x₁ : ℕ)) y τ

/-- Express the admissible-data sum as a capped place prime sum. -/
theorem primeSum_def (P : Parameters) {vacuumBound : ℝ≥0} {x : ℕ}
    (D : AdmissibleData P vacuumBound x) (y : ℝ) (τ : (ZMod (P.q₁ (22 * D.e)))ˣ) :
    P.primeSum D y τ = P.placePrimeSum (22 * D.e) (x * D.b)
      (fun σ ↦ ↑(if σ ∈ D.bPlaces then D.b else x * D.b / D.x₁ : ℕ)) y τ := (rfl)

/-- The finite prime sum for admissible data is nonnegative, even without restricting `y`. -/
@[simp] theorem primeSum_nonneg (P : Parameters) {vacuumBound : ℝ≥0} {x : ℕ}
    (D : AdmissibleData P vacuumBound x) (y : ℝ) (τ : (ZMod (P.q₁ (22 * D.e)))ˣ) :
    0 ≤ P.primeSum D y τ :=
  P.placePrimeSum_nonneg _ _ _ _

/-- For admissible data and orders `0 ≤ y ≤ x * b`, the finite prime sum is bounded by
`4 * y * Real.log x₁`. -/
theorem primeSum_le_log_bound (P : Parameters) {vacuumBound : ℝ≥0} {x : ℕ}
    (D : AdmissibleData P vacuumBound x) {y : ℝ} (τ : (ZMod (P.q₁ (22 * D.e)))ˣ)
    (hy : 0 ≤ y) (hyA : y ≤ (x : ℝ) * D.b) :
    P.primeSum D y τ ≤ 4 * y * Real.log D.x₁ := by
  have hxx₁ : x ≤ D.x₁ := (Nat.le_self_pow (by decide) x).trans D.pow_x_le_x₁
  have hdiv : D.x₁ ∣ x * D.b :=
    ((dvd_mul_left D.x₁ (P.q₁ (22 * D.e))).trans D.order_mul_dvd_b).mul_left x
  have hyA' : y ≤ ((x * D.b : ℕ) : ℝ) := by simpa only [Nat.cast_mul] using hyA
  have hbound := sum_primeWeight_mul_max_mem_Icc_of_two_cutoffs P.d D.bPlaces
    (fun n σ ↦ P.placeOfInt (22 * D.e) (-(n : ℤ)) * σ) τ hxx₁ hdiv hy hyA'
  rw [primeSum_def, placePrimeSum_eq_sum_Ioc]
  exact hbound.2

/-- Cutoff separation bounds the prime-sum loss by the order times `log b` throughout
the admissible order interval. -/
theorem primeSum_le_mul_log_b (P : Parameters) {vacuumBound : ℝ≥0} {x : ℕ}
    (D : AdmissibleData P vacuumBound x) {y : ℝ} (τ : (ZMod (P.q₁ (22 * D.e)))ˣ)
    (hy : 0 ≤ y) (hyA : y ≤ (x : ℝ) * D.b) :
    P.primeSum D y τ ≤ y * Real.log D.b := by
  calc
    _ ≤ 4 * y * Real.log D.x₁ := P.primeSum_le_log_bound D τ hy hyA
    _ = y * (4 * Real.log D.x₁) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left D.four_mul_log_x₁_le_log_b hy

end TauCeti.OneSidedBound.Parameters

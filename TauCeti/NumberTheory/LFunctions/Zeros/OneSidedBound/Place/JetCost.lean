/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.JetSize
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.PrimeSum
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Riesz.Bounds

/-!
# Capped prime sums and the remaining jet cost

For the two cutoff weights `a / x` and `a / X`, the cap at every shifted place is at
least `a / X` when `0 < x ≤ X`. At any order `y ≤ a`, this limits the contribution
to prime powers at most `X`. The resulting bound on the capped sum gives a lower
bound on the logarithmic derivative cost after accounting for divisibility.

The prime-sum and jet-cost estimates follow `New.Data.primeSum_mem_Icc` and
`New.Data.jetSize_sub_primeSum_mem_Icc` in `grh/src/New/Reduction/PrimeSums.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) at revision `72fead1`.
-/

public section

open Finset Real Set

namespace TauCeti.OneSidedBound.Parameters

/-- For caps `a / x` on the distinguished places and `a / X` elsewhere, an order
`0 ≤ y ≤ a` gives a capped prime sum between `0` and `4y log X`. The bound is
independent of the ambient summation cutoff `N`. -/
theorem placePrimeSum_mem_Icc_twoCutoffs (P : Parameters) {s : ℕ} (N : ℕ)
    (B : Finset (ZMod (P.q₁ s))ˣ) {a x X y : ℝ} (hx : 0 < x) (hxX : x ≤ X) (hX : 1 ≤ X)
    (hy : 0 ≤ y) (hya : y ≤ a) (τ : (ZMod (P.q₁ s))ˣ) :
    P.placePrimeSum s N (fun σ ↦ if σ ∈ B then a / x else a / X) y τ ∈
      Icc 0 (4 * y * log X) := by
  have hcap (σ : (ZMod (P.q₁ s))ˣ) : a / X ≤ (if σ ∈ B then a / x else a / X) := by
    split_ifs
    · exact div_le_div_of_nonneg_left (hy.trans hya) hx hxX
    · exact le_rfl
  have hinterval : Finset.Icc 1 N = Finset.Ioc 0 N := Finset.Icc_add_one_left_eq_Ioc 0 N
  rw [placePrimeSum_def, hinterval]
  refine sum_prime_weight_mul_max_mem_Icc hy hX
    (fun n _ ↦ ⟨primeWeight_nonneg P.d 1 n, primeWeight_le_two_mul_vonMangoldt P.d 1 n⟩)
    (fun n _ ↦ hya.trans ?_)
  calc
    a = X * (a / X) := by rw [← mul_div_assoc, mul_div_cancel_left₀ _ (by positivity)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (hcap _) (by positivity)

/-- After subtracting the capped prime sum at jet order `j`, the remaining logarithmic
cost is between `j log b` and `25 j log b`. The lower bound needs only enough scale
`c` to cover the logarithmic prime-sum rate and `log b`. -/
theorem jetSize_sub_placePrimeSum_mem_Icc (P : Parameters) {s : ℕ} (N : ℕ)
    (B : Finset (ZMod (P.q₁ s))ˣ) {a x X b c : ℝ} {j : ℕ}
    (hx : 0 < x) (hxX : x ≤ X) (hX : 1 ≤ X) (hja : (j : ℝ) ≤ a) (hj : (j : ℝ) ≤ b ^ 2)
    (hc₁ : log b + 4 * log X ≤ c) (hc₂ : c ≤ 23 * log b) (τ : (ZMod (P.q₁ s))ˣ) :
    jetSize c j - P.placePrimeSum s N (fun σ ↦ if σ ∈ B then a / x else a / X) j τ ∈
      Icc (j * log b) (25 * j * log b) := by
  obtain ⟨h₀, h₁⟩ := P.placePrimeSum_mem_Icc_twoCutoffs N B hx hxX hX (Nat.cast_nonneg j) hja τ
  refine ⟨?_, (sub_le_self _ h₀).trans ((jetSize_le hj).trans ?_)⟩
  · have hP : P.placePrimeSum s N (fun σ ↦ if σ ∈ B then a / x else a / X) j τ ≤
        j * (4 * log X) := by linarith only [h₁]
    exact (mul_le_mul_of_nonneg_left (by linarith only [hc₁]) (Nat.cast_nonneg j)).trans
      (mul_sub_le_jetSize_sub hP)
  · have h : (j : ℝ) * (c + 2 * log b) ≤ j * (25 * log b) := by
      gcongr
      linarith only [hc₂]
    simpa only [mul_assoc, mul_comm (25 : ℝ) (j : ℝ)] using h

end TauCeti.OneSidedBound.Parameters

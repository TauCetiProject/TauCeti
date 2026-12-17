/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.NearPairs.Losses

/-!
# Small-prime coupling budget for theta derivatives

Split a degree into the two contributions of the coupled copies and the remainder supplied
by the other six copies. The error from splitting the factorials is absorbed by the logarithmic
allowance in the near-pair estimate. This leaves a single interval loss per place.

This is the arithmetic comparison in `New.Data.leastValLE_twelve_localPrimeSumTotal_of_le` and
`New.Data.sum_padicValNat_factorial_le_add` in
[Cases.lean](https://github.com/lsernau/grh-lean/blob/72fead1/grh/src/New/Derivatives/Sharpness/Cases.lean)
(Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

namespace TauCeti.OneSidedBound

open Finset Real TauCeti.ComplexMultiplication

/-- Total factorial valuation after splitting a multi-index into three parts. The
logarithmic error is charged only at the places in the summation set. -/
theorem sum_multiplicity_factorial_le_add_log {ι : Type*} {p b : ℕ} [Fact p.Prime]
    (t : Finset ι) {l u v w : ι → ℕ} (hl : ∀ i ∈ t, l i ≤ 2 * b)
    (hsplit : ∀ i ∈ t, l i = u i + v i + w i) :
    ∑ i ∈ t, (multiplicity p (l i).factorial : ℝ) ≤
      ∑ i ∈ t, (multiplicity p (u i).factorial : ℝ) +
      ∑ i ∈ t, (multiplicity p (v i).factorial : ℝ) +
      ∑ i ∈ t, (multiplicity p (w i).factorial : ℝ) + 3 * t.card * (log b + 2) := by
  have h := sum_le_sum fun i hi ↦
    multiplicity_factorial_add_add_le_log (p := p) ((hsplit i hi).symm.le.trans (hl i hi))
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul] at h
  rw [sum_congr (show t = t from rfl) (fun i hi ↦ congrArg
    (fun n : ℕ ↦ (multiplicity p n.factorial : ℝ)) (hsplit i hi))]
  linarith only [h]

/-- At a small prime, the cost of combining the three parts of a jet degree plus its
linear rate, discounted by the near-pair multiplicities, is at most the local prime sum
and one loss product per place. Only the total degree must be close to the weights. -/
theorem Parameters.small_prime_coupling_budget {P : Parameters} {s p b : ℕ} [hp : Fact p.Prime]
    {S : Set (ZMod (P.q₁ s))ˣ}
    {κ : (ZMod (P.q₁ s))ˣ → ℝ} {x x₁ k : ℝ} (hx : 2 ≤ x) (hx₁ : x ^ 64 ≤ x₁) (hb : x₁ ≤ b)
    (hk : k ≤ 3 * x ^ 5) (hpk : (p : ℝ) ≤ k) (hs : (s : ℝ) ≤ 32 * log x) (hks : k ≤ 2 ^ s)
    (hκ : ∀ u, 0 ≤ κ u) (hκb : ∀ u, κ u ≤ b) (hκc : ∀ u ∉ S, κ u ≤ x * b / x₁)
    {l j e : (ZMod (P.q₁ s))ˣ → ℕ} (hl : ∀ u, κ u ≤ l u) (hl' : ∀ u, l u ≤ κ u + x ^ 42)
    (h_exponent : ∀ v e', P.IsNearPair s S p v e' → e' = e v)
    (h_floor : ∀ v e', P.IsNearPair s S p v e' → j v = l v / p ^ e')
    {u v w : (ZMod (P.q₁ s))ˣ → ℕ} (hsplit : ∀ i, l i = u i + v i + w i) :
    ∑ i, (multiplicity p (l i).factorial : ℝ) + gammaPrime P.d p * ∑ i, (l i : ℝ) -
        ∑ i, (j i : ℝ) - ∑ i, (multiplicity p (u i).factorial : ℝ) -
        ∑ i, (multiplicity p (v i).factorial : ℝ) - ∑ i, (multiplicity p (w i).factorial : ℝ) ≤
      ∑ i, localPrimeSum P.d p (fun n ↦ max (κ i / n - κ (P.placeOfInt s (-(n : ℤ)) * i)) 0) +
        ∑ i, (multiplicity p (lossProduct b k (l i)) : ℝ) := by
  have hpow : x ^ 42 ≤ b :=
    (pow_le_pow_right₀ (by linarith : 1 ≤ x) (by decide : 42 ≤ 64)).trans (hx₁.trans hb)
  have hbound (i) : l i ≤ 2 * b := by
    have : (l i : ℝ) ≤ 2 * b := by linarith [hl' i, hκb i]
    exact_mod_cast this
  have hfac := sum_multiplicity_factorial_le_add_log (p := p) univ
    (fun i _ ↦ hbound i) (fun i _ ↦ hsplit i)
  rw [card_univ] at hfac
  have hnear := gammaPrime_mul_sum_sub_sum_add_le_sum_localPrimeSum_add hp.out.one_lt
    hx hx₁ hb hk hpk hs hks hκ hκb hκc hl hl' h_exponent h_floor
  linarith only [hfac, hnear]

end TauCeti.OneSidedBound

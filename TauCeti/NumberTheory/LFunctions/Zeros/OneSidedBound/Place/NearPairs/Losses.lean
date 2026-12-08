/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.FactorialLoss
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.PartnerLoss
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.NearPairs.Basic
import Mathlib.Algebra.Order.Floor.Semifield

/-!
# Partner losses off the near pairs

Give the cyclotomic place labels weights `κ` with `0 ≤ κ ≤ b`, and at most `c` off a set `S`.
At a place `v` the partner loss is the local prime sum `R_v` of `min (κ(v) / p ^ e) (κ(-p ^ e v))`.
Each of its terms with `2 e < l₀ s` is at most `c` unless it comes from a near pair, and the
terms with larger `e` add up to at most `2 b / p ^ (s + 1)`. So if a near pair at `v` can only
occur at one exponent, with a controlled term, then `R_v` is at most that term plus
`l₀ s · c + 2 b / p ^ (s + 1)` (`localPrimeSum_min_le_of_isNearPair`).

With the weights `b` on `S` and at most `x b / x₁` off `S`, the loss budget of the interval
products `B_v(l_v)` of `FactorialLoss` absorbs these errors. For degrees `l_v` within `x ^ 42`
above the weights and numbers `j_v` that are the floors `⌊l_v / p ^ e⌋` at the near pairs,
`γ_p ∑ l_v - ∑ j_v + 3 |places| (log b + 2)` is at most the total local prime sum
`S_p = ∑_v s_p(κ(v), v)` plus `∑_v v_p(B_v(l_v))`
(`gammaPrime_mul_sum_sub_sum_add_le_sum_localPrimeSum_add`).

The partner-loss bound and the comparison with the total local prime sum follow
`New.Data.partnerMinSum_le` in `src/New/Derivatives/Sharpness/NearPairs.lean` and
`New.Data.gammaPrime_mul_degree_sub_le_localPrimeSumTotal_add` in
`src/New/Derivatives/Sharpness/Cases.lean` of
[leanprover-community/riemann-hypothesis][rh] at `bc0e48a9c6` (Apache 2.0; it descends from
`lsernau/grh-lean`).

[rh]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c6
-/

public section

namespace TauCeti.OneSidedBound.Parameters

open Finset Real TauCeti.ComplexMultiplication

variable {P : Parameters} {s p : ℕ} {S : Set (ZMod (P.q₁ s))ˣ}

/-- A nonnegative series whose terms are at most `b / x ^ e`, where `x ≥ 2`, is summable. -/
private theorem summable_of_le_div_pow {x b : ℝ} (hx : 2 ≤ x) {t : ℕ → ℝ} (ht : ∀ e, 0 ≤ t e)
    (htb : ∀ e, t e ≤ b / x ^ e) : Summable t :=
  ((summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ (by linarith))).mul_left
    b).of_nonneg_of_le ht fun e ↦ by simpa [div_eq_mul_inv] using htb e

/-- If the terms of a nonnegative series are at most `b / x ^ e`, where `x ≥ 2`, then its tail
from `n` adds up to at most `2 b / x ^ n`. -/
private theorem tsum_nat_add_le_of_le_div_pow {x b : ℝ} (hx : 2 ≤ x) {t : ℕ → ℝ}
    (ht : ∀ e, 0 ≤ t e) (htb : ∀ e, t e ≤ b / x ^ e) (n : ℕ) :
    ∑' e, t (e + n) ≤ 2 * b / x ^ n := by
  have hb : 0 ≤ b := by simpa using (ht 0).trans (htb 0)
  have h_geom (e : ℕ) : t (e + n) ≤ b / x ^ n * (1 / 2) ^ e := calc
    t (e + n) ≤ b / x ^ (e + n) := htb _
    _ ≤ b / (2 ^ e * x ^ n) := by grw [pow_add, ← pow_le_pow_left₀ zero_le_two hx e]
    _ = b / x ^ n * (1 / 2) ^ e := by rw [one_div_pow, mul_one_div, div_div, mul_comm (x ^ n)]
  calc ∑' e, t (e + n) ≤ ∑' e, b / x ^ n * (1 / 2) ^ e :=
        ((summable_nat_add_iff n).2 (summable_of_le_div_pow hx ht htb)).tsum_le_tsum h_geom
          ((summable_geometric_two).mul_left _)
    _ = 2 * b / x ^ n := by rw [tsum_mul_left, tsum_geometric_two]; ring

/-- With weights `κ ≥ 0` that are at most `c` off `S`, a term of the partner loss at an exponent
`e ∈ I_p` with `2 e < l₀ s` is at most `c` unless `(v, e)` is a near pair. -/
private theorem min_le_of_not_isNearPair {κ : (ZMod (P.q₁ s))ˣ → ℝ} {c : ℝ} {e : ℕ}
    {v : (ZMod (P.q₁ s))ˣ} (hκ : ∀ u, 0 ≤ κ u) (hκc : ∀ u ∉ S, κ u ≤ c)
    (hI : e ∈ positivePartnerExponents P.d p) (h2e : 2 * e < l₀ s)
    (hpair : ¬ P.IsNearPair s S p v e) :
    min (κ v / (p ^ e : ℕ)) (κ (P.placeOfInt s (-((p ^ e : ℕ) : ℤ)) * v)) ≤ c := by
  obtain ⟨hmem, hpos⟩ := mem_positivePartnerExponents_iff.1 hI
  have hp : 0 < p := Nat.pos_of_ne_zero fun h ↦ by
    subst h; simp [legendreSym.at_zero, P.prime_d.ne_zero.symm] at hmem
  by_cases hv : v ∈ S
  · refine (min_le_right _ _).trans (hκc _ ?_)
    push_cast
    exact fun hw ↦ hpair (.mk (mem_partnerExponents_iff.1 hmem) hpos h2e hv hw)
  · exact (min_le_left _ _).trans <| (div_le_self (hκ v) (mod_cast Nat.one_le_pow _ _ hp)).trans
      (hκc v hv)

/-- Let the weights satisfy `0 ≤ κ ≤ b`, with `κ ≤ c` off `S`, where `c ≥ 0`. Suppose that every
near pair `(v, e)` at `p` has `e = e₀` and `κ(v) / p ^ e ≤ r`, where `r ≥ 0`. Then the
partner loss at `v`, the local prime sum of `min (κ(v) / p ^ e) (κ(-p ^ e v))`, is at most
`r + l₀ s · c + 2 b / p ^ (s + 1)`. -/
theorem localPrimeSum_min_le_of_isNearPair {κ : (ZMod (P.q₁ s))ˣ → ℝ}
    {b c r : ℝ} {e₀ : ℕ} {v : (ZMod (P.q₁ s))ˣ} (hκ : ∀ u, 0 ≤ κ u) (hκb : ∀ u, κ u ≤ b)
    (hκc : ∀ u ∉ S, κ u ≤ c) (hc : 0 ≤ c) (hr : 0 ≤ r)
    (hnear : ∀ e, P.IsNearPair s S p v e → e = e₀ ∧ κ v / p ^ e ≤ r) :
    localPrimeSum P.d p (fun n ↦ min (κ v / n) (κ (P.placeOfInt s (-(n : ℤ)) * v))) ≤
      r + l₀ s * c + 2 * b / p ^ (s + 1) := by
  classical
  have hb : 0 ≤ b := (hκ v).trans (hκb v)
  -- Below `2` no exponent contributes.
  rcases lt_or_ge p 2 with hp | hp
  · have h₀ (f : ℕ → ℝ) : localPrimeSum P.d p f = 0 := by
      interval_cases p <;> simp [legendreSym.at_one]
    rw [h₀]
    positivity
  have hp1 : (1 : ℝ) ≤ p := mod_cast (by omega : 1 ≤ p)
  have hp2 : (2 : ℝ) ≤ p := mod_cast hp
  set t : ℕ → ℝ := (positivePartnerExponents P.d p).indicator
    fun e ↦ min (κ v / (p ^ e : ℕ)) (κ (P.placeOfInt s (-((p ^ e : ℕ) : ℤ)) * v))
  have ht_nonneg (e : ℕ) : 0 ≤ t e :=
    Set.indicator_nonneg (fun _ _ ↦ le_min (div_nonneg (hκ v) (by positivity)) (hκ _)) e
  have ht_le_div (e : ℕ) : t e ≤ κ v / p ^ e := by
    rw [← Nat.cast_pow]
    exact Set.indicator_le' (fun _ _ ↦ min_le_left _ _) (fun _ _ ↦ by positivity [hκ v]) e
  have ht_le_b (e : ℕ) : t e ≤ b / p ^ e := (ht_le_div e).trans (by grw [hκb v])
  -- Cut the series at `n = ⌈l₀ s / 2⌉`.
  set n := (l₀ s + 1) / 2
  have hsn : s + 1 ≤ n := by have := lt_l₀ s; omega
  have h_head (e : ℕ) (he : e < n) : t e ≤ (if e = e₀ then r else 0) + c := by
    have h2e : 2 * e < l₀ s := by omega
    by_cases hI : e ∈ positivePartnerExponents P.d p
    · by_cases hpair : P.IsNearPair s S p v e
      · obtain ⟨rfl, hterm⟩ := hnear e hpair
        rw [ite_eq_left rfl]
        linarith [ht_le_div e]
      · rw [show t e = _ from Set.indicator_of_mem hI _]
        have := min_le_of_not_isNearPair hκ hκc hI h2e hpair
        split_ifs <;> linarith
    · rw [show t e = 0 from Set.indicator_of_notMem hI _]
      split_ifs <;> linarith
  have h_sum : ∑ e ∈ range n, t e ≤ r + l₀ s * c := calc
    ∑ e ∈ range n, t e ≤ ∑ e ∈ range n, ((if e = e₀ then r else 0) + c) :=
        sum_le_sum fun e he ↦ h_head e (mem_range.1 he)
    _ ≤ r + n * c := by
        rw [sum_add_distrib, sum_ite_eq', sum_const, card_range, nsmul_eq_mul]
        split_ifs <;> linarith
    _ ≤ r + l₀ s * c := by
        have : (n : ℝ) ≤ l₀ s := mod_cast (show n ≤ l₀ s by omega)
        nlinarith
  have h_tail : ∑' e, t (e + n) ≤ 2 * b / p ^ (s + 1) :=
    (tsum_nat_add_le_of_le_div_pow hp2 ht_nonneg ht_le_b n).trans (by gcongr)
  rw [localPrimeSum_eq_mul_tsum_indicator]
  calc piPrimeValuation P.d p * ∑' e, t e ≤ ∑' e, t e :=
        mul_le_of_le_one_left (tsum_nonneg ht_nonneg) piPrimeValuation_le_one
    _ ≤ _ := by
        rw [← (summable_of_le_div_pow hp2 ht_nonneg ht_le_b).sum_add_tsum_nat_add n]
        linarith

/-- Comparison with the total local prime sum at `p ≤ k`, where `p > 1`. Let the weights satisfy
`0 ≤ κ ≤ b`, with `κ ≤ x b / x₁` off `S`, under the size conditions of the loss budget
`lossBudget_le_multiplicity_lossProduct`, and `k ≤ 2 ^ s`. Let `κ(v) ≤ l_v ≤ κ(v) + x ^ 42` at
every place, and suppose every near pair `(v, e')` has `e' = e_v` and `j_v = ⌊l_v / p ^ e'⌋`.
Then `γ_p ∑ l_v - ∑ j_v + 3 |places| (log b + 2)` is at most the total local prime sum
`∑_v s_p(κ(v), v)`, with `s_p(κ(v), v)` the local sum of `(κ(v) / p ^ e - κ(-p ^ e v))₊`, plus
`∑_v v_p(B_v(l_v))` for the interval products `B_v(l_v) = lossProduct b k l_v`. -/
theorem gammaPrime_mul_sum_sub_sum_add_le_sum_localPrimeSum_add (hp : 1 < p)
    {κ : (ZMod (P.q₁ s))ˣ → ℝ} {x x₁ b k : ℝ} (hx : 2 ≤ x) (hx₁ : x ^ 64 ≤ x₁) (hb : x₁ ≤ b)
    (hk : k ≤ 3 * x ^ 5) (hpk : (p : ℝ) ≤ k) (hs : (s : ℝ) ≤ 32 * log x) (hks : k ≤ 2 ^ s)
    (hκ : ∀ u, 0 ≤ κ u) (hκb : ∀ u, κ u ≤ b) (hκc : ∀ u ∉ S, κ u ≤ x * b / x₁)
    {l j e : (ZMod (P.q₁ s))ˣ → ℕ} (hl : ∀ u, κ u ≤ l u) (hl' : ∀ u, l u ≤ κ u + x ^ 42)
    (h_exponent : ∀ v e', P.IsNearPair s S p v e' → e' = e v)
    (h_floor : ∀ v e', P.IsNearPair s S p v e' → j v = l v / p ^ e') :
    gammaPrime P.d p * ∑ v, (l v : ℝ) - ∑ v, (j v : ℝ) +
        3 * Fintype.card (ZMod (P.q₁ s))ˣ * (log b + 2) ≤
      ∑ v, localPrimeSum P.d p (fun n ↦ max (κ v / n - κ (P.placeOfInt s (-(n : ℤ)) * v)) 0) +
        ∑ v, (multiplicity p (lossProduct b k (l v)) : ℝ) := by
  set γ := gammaPrime P.d p
  have hx0 : 0 < x := by linarith
  have hx₁0 : 0 < x₁ := (pow_pos hx0 64).trans_le hx₁
  have hp1 : (1 : ℝ) ≤ p := mod_cast hp.le
  have hk0 : 0 < k := zero_lt_one.trans_le (hp1.trans hpk)
  have hb0 : 0 ≤ b := (hx₁0.trans_le hb).le
  have hc : 0 ≤ x * b / x₁ := by positivity
  -- The geometric tail is at most `2 b / (k p)`, as `k p ≤ 2 ^ s p ≤ p ^ (s + 1)`.
  have h_tail : 2 * b / p ^ (s + 1) ≤ 2 * b / (k * p) := by
    gcongr
    calc k * p ≤ 2 ^ s * p := by gcongr
      _ ≤ p ^ s * p := by gcongr; exact_mod_cast hp
      _ = p ^ (s + 1) := (pow_succ _ _).symm
  -- The degrees exceed the weights by at most `x ^ 42`, at the rate `γ ≤ 1`.
  have h_excess : γ * ∑ v, (l v : ℝ) ≤ γ * ∑ v, κ v + ∑ _v : (ZMod (P.q₁ s))ˣ, x ^ 42 := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun v _ ↦ ?_
    nlinarith [hl v, hl' v, gammaPrime_nonneg (d := P.d) (p := p),
      gammaPrime_le_one (d := P.d) (p := p)]
  -- Each partner loss is covered by the error budget of the interval product, up to `j_v`.
  have h_place (v : (ZMod (P.q₁ s))ˣ) :
      localPrimeSum P.d p (fun n ↦ min (κ v / n) (κ (P.placeOfInt s (-(n : ℤ)) * v))) +
          (3 * (log b + 2) + x ^ 42) ≤
        j v + multiplicity p (lossProduct b k (l v)) := by
    have hmin := localPrimeSum_min_le_of_isNearPair (S := S) (e₀ := e v) (r := j v + 1) hκ hκb
      hκc hc (by positivity) fun e' he' ↦ ⟨h_exponent v e' he', by
        calc κ v / p ^ e' ≤ l v / ((p ^ e' : ℕ) : ℝ) := by rw [Nat.cast_pow]; grw [hl v]
          _ ≤ j v + 1 := by
              rw [h_floor v e' he', ← Nat.floor_div_eq_div (K := ℝ)]
              exact (Nat.lt_floor_add_one _).le⟩
    linarith [lossBudget_le_multiplicity_lossProduct (l := l v) hp
      hx hx₁ hb hk hpk hs, h_tail]
  have h_loss := mul_sum_weight_sub_localPrimeSum_total (d := P.d) (p := p) univ κ
    (fun n v ↦ κ (P.placeOfInt s (-(n : ℤ)) * v)) fun v _ ↦ .of_forall fun _ ↦ hκ _
  rw [localPrimeSum_inv_eq_gammaPrime] at h_loss
  have h_sum := sum_le_sum fun v (_ : v ∈ univ) ↦ h_place v
  simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at h_sum h_excess
  linarith

end TauCeti.OneSidedBound.Parameters

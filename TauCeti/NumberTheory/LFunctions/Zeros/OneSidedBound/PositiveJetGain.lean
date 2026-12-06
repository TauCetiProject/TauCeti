/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.ChainPrimeGain

/-!
# Positive-exponent gain in theta-lift diagrams

The positive parts in the jet count control the prime-sum gain of one lift. Erasing a
long row costs its reciprocal contribution, but at the first power of the prime this
charge leaves a surplus. A retained long row can lose its whole gain only if its partner
also has a retained long row, apart from the ordinary column and box errors. These
errors are charged separately at each prime power below the second cutoff.

The comparison is the positive-exponent step of `New.Data.le_divisibilityBound`, via
`New.Data.localPrimeSum_add_le_mul_tsum_partnerTerm_add` in
`New/UpperBound/Divisibility/JetExponent.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) at
`72fead102f663d5c7a407964a13dc0cf9d977207`.
-/

public section

open Finset

namespace TauCeti.OneSidedBound

/-- At one power, erasing a source long row costs at most its reciprocal contribution `t`,
even after reserving the surplus `s`. A collision is charged only when both long rows
are retained. The ordinary column and box errors are each bounded by `δ`. -/
private theorem positiveJetTerm_gain_le {a t q κ κ' C B B' δ s : ℝ} {k : ℕ}
    (hq : 0 ≤ q) (hs₀ : 0 ≤ s) (hst : s ≤ t) (hsκ : s ≤ κ') (hδ : 0 ≤ δ)
    (hC : C ≤ κ' + δ) (hB : (k : ℝ) * κ ≤ B) (hB' : B' ≤ (k : ℝ) * κ' + δ)
    (present marked partnerRetained : Prop)
    [Decidable present] [Decidable marked] [Decidable partnerRetained] :
    (if present then max (t - κ') 0 else 0) + (k : ℝ) * max (κ / q - κ') 0 +
        (if present ∧ marked then s else 0) ≤
      max ((if present ∧ ¬marked then t else 0) - (if partnerRetained then a else 0) - C) 0 +
        max (B / q - B') 0 + (if (present ∧ ¬marked) ∧ partnerRetained then t else 0) +
        (if present ∧ marked then t else 0) + 2 * δ := by
  have hmarked : max (t - κ') 0 + s ≤ t := by
    rw [← max_add_add_right]
    exact max_le (by linarith) (by simpa using hst)
  have hplain : max (t - κ') 0 ≤ max (t - C) 0 + δ :=
    max_le (by linarith [le_max_left (t - C) 0]) (add_nonneg (le_max_right _ _) hδ)
  have ht := max_le (sub_le_self t (hs₀.trans hsκ)) (hs₀.trans hst)
  have hdir : (k : ℝ) * max (κ / q - κ') 0 ≤ max (B / q - B') 0 + δ := by
    rw [mul_max_of_nonneg _ _ (Nat.cast_nonneg _), mul_zero, mul_sub, ← mul_div_assoc]
    have hdiv := div_le_div_of_nonneg_right hB hq
    exact max_le (by linarith [le_max_left (B / q - B') 0]) (add_nonneg (le_max_right _ _) hδ)
  by_cases hp : present <;> by_cases hm : marked <;> by_cases hr : partnerRetained <;>
    simp only [hp, hm, hr, and_true, and_false, not_true_eq_false, not_false_eq_true,
      ite_true, ite_false, add_zero, sub_zero, zero_sub] <;>
    linarith only [hdir, hmarked, hplain, ht, hδ, le_max_right (t - a - C) 0,
      le_max_right (-a - C) 0, le_max_right (-C) 0]

/-- A local prime sum with a supported range of powers can be bounded by dropping its
original cutoff inside that range. -/
private theorem placeLocalPrimeSum_le_sum_Ioo {ι : Type*} (d : ℕ) [Fact d.Prime]
    {p X N : ℕ} (hX : 0 < X) (y : ℝ)
    (κ : ι → ℝ) (next : ℕ → ι → ι) (τ : ι)
    (hκ : ∀ e, X ≤ p ^ e → max y 0 / X ≤ κ (next (p ^ e) τ)) :
    placeLocalPrimeSum d N κ next y τ p ≤
      (if p = d then (1 / 2 : ℝ) else 1) *
        ∑ e ∈ (Ioo 0 (Nat.clog p X)).filter (fun e ↦ p = d ∨ legendreSym d p = -1 ∧ Odd e),
          max (y / (p ^ e : ℕ) - κ (next (p ^ e) τ)) 0 := by
  classical
  have hd : 1 < d := (Fact.out : d.Prime).one_lt
  by_cases hp : 1 < p
  swap
  · obtain rfl | rfl : p = 0 ∨ p = 1 := by omega
    · simp [placeLocalPrimeSum_def, localPrimeSum_def, show 0 ≠ d by omega]
    · simp [show 1 ≠ d by omega, placeLocalPrimeSum_eq_zero_of_legendreSym_eq_one]
  rw [placeLocalPrimeSum_def, localPrimeSum_def]
  apply mul_le_mul_of_nonneg_left _ (by split <;> norm_num)
  let E := (Ioo 0 (Nat.clog p X)).filter (fun e ↦ p = d ∨ legendreSym d p = -1 ∧ Odd e)
  have hmem (e : ℕ) : e ∈ E ↔ (0 < e ∧ (p = d ∨ legendreSym d p = -1 ∧ Odd e)) ∧ p ^ e < X := by
    simp only [E, mem_filter, mem_Ioo, Nat.lt_clog_iff_pow_lt hp]
    tauto
  rw [tsum_eq_sum (s := E)]
  · apply sum_le_sum
    intro e he
    rw [ite_eq_left ((hmem e).mp he).1]
    split_ifs
    · rfl
    · exact le_max_right _ _
  · intro e he
    by_cases h : 0 < e ∧ (p = d ∨ legendreSym d p = -1 ∧ Odd e)
    · have hpow : X ≤ p ^ e := le_of_not_gt fun hlt ↦ he ((hmem e).mpr ⟨h, hlt⟩)
      have hle : y / (p ^ e : ℕ) ≤ κ (next (p ^ e) τ) := calc
        _ ≤ max y 0 / (p ^ e : ℕ) := div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)
        _ ≤ max y 0 / X := div_le_div_of_nonneg_left (le_max_right _ _)
          (by exact_mod_cast hX) (by exact_mod_cast hpow)
        _ ≤ _ := hκ e hpow
      simp only [h, max_eq_right (sub_nonpos.mpr hle), ite_self]
    · simp [h]

/-- At a small nonsplit prime, the per-place positive-exponent jet count pays the local
long-row and direction gains. Here `A` is the set of long-row places and `S` the set of
marks; `C` and `B` count ordinary columns and their boxes. The bound keeps the surplus
`v·a/X` for a marked long row, charges collisions only between retained long rows, and
charges at most `2δ` for each positive exponent below the second cutoff `X`. The
reciprocal charge for the erased row is shown separately. -/
theorem placeLocalPrimeSum_gain_le {ι : Type*} [DecidableEq ι]
    (d : ℕ) [Fact d.Prime] {p X : ℕ} (hpX : p < X)
    (hpns : p = d ∨ legendreSym d p = -1) (N k : ℕ) (A S : Finset ι)
    (a δ : ℝ) (κ C B : ι → ℝ) (next : ℕ → ι → ι) (τ : ι)
    (hκ : ∀ σ, a / X ≤ κ σ) (hκa : κ τ ≤ a)
    (hC : ∀ σ, C σ ≤ κ σ + δ) (hB₁ : (k : ℝ) * κ τ ≤ B τ)
    (hB₂ : ∀ σ, B σ ≤ (k : ℝ) * κ σ + δ) :
    let E := (Ioo 0 (Nat.clog p X)).filter (fun e ↦ p = d ∨ legendreSym d p = -1 ∧ Odd e)
    let v := if p = d then (1 / 2 : ℝ) else 1
    let L (σ : ι) := if σ ∈ A \ S then a else 0
    let R := if τ ∈ A ∩ S then a else 0
    (if τ ∈ A then placeLocalPrimeSum d N κ next a τ p else 0) +
        (k : ℝ) * placeLocalPrimeSum d N κ next (κ τ) τ p + v * (R / X) ≤
      v * ((∑ e ∈ E,
        let σ := next (p ^ e) τ
        let q := ((p ^ e : ℕ) : ℝ)
        max (L τ / q - L σ - C σ) 0 + max (B τ / q - B σ) 0 +
          (if τ ∈ A \ S ∧ σ ∈ A \ S then a / q else 0) + R / q) + 2 * δ * E.card) := by
  intro E v L R
  have hδ : 0 ≤ δ := by linarith only [hB₁, hB₂ τ]
  have hp : 1 < p := by
    rcases hpns with heq | hχ
    · exact heq ▸ (Fact.out : d.Prime).one_lt
    · by_contra! h; interval_cases p <;> simp at hχ
  have hp₀ : 0 < p := Nat.zero_lt_one.trans hp
  have hX : (1 : ℝ) < X := by exact_mod_cast hp.trans hpX
  have ha : 0 ≤ a := nonneg_of_mul_nonneg_left
    (by linarith only [(div_le_iff₀ (zero_lt_one.trans hX)).mp ((hκ τ).trans hκa)]) (sub_pos.mpr hX)
  have hsum (y : ℝ) (hy : y ≤ a) :=
    placeLocalPrimeSum_le_sum_Ioo d (p := p) (N := N) (hp₀.trans hpX) y κ next τ fun _ _ ↦
      (div_le_div_of_nonneg_right (max_le hy ha) (by positivity)).trans (hκ _)
  have h₁ : 1 ∈ E := by
    simpa [E, Nat.lt_clog_iff_pow_lt hp, (by decide : Odd (1 : ℕ))] using And.intro hpX hpns
  have hv : 0 ≤ v := by dsimp [v]; split <;> norm_num
  calc
    _ ≤ v * ((∑ e ∈ E, if τ ∈ A then max (a / (p ^ e : ℕ) - κ (next (p ^ e) τ)) 0 else 0) +
          (k : ℝ) * (∑ e ∈ E, max (κ τ / (p ^ e : ℕ) - κ (next (p ^ e) τ)) 0) + R / X) := by
      have hlong : (if τ ∈ A then placeLocalPrimeSum d N κ next a τ p else 0) ≤
          v * ∑ e ∈ E, if τ ∈ A then max (a / (p ^ e : ℕ) - κ (next (p ^ e) τ)) 0 else 0 := by
        by_cases hτ : τ ∈ A <;> simp only [hτ, ite_true, ite_false, sum_const_zero, mul_zero,
          le_refl]
        exact hsum a le_rfl
      have hdir := mul_le_mul_of_nonneg_left (hsum (κ τ) hκa) (Nat.cast_nonneg (α := ℝ) k)
      dsimp only [v, E] at hlong ⊢
      nlinarith only [hlong, hdir]
    _ ≤ _ := by
      have hR : R / X = ∑ e ∈ E, if e = 1 then R / X else 0 := by simp [h₁]
      conv_lhs => rw [hR, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      have hbudget : 2 * δ * E.card = ∑ _e ∈ E, 2 * δ := by rw [sum_const, nsmul_eq_mul, mul_comm]
      rw [hbudget, ← sum_add_distrib]
      apply mul_le_mul_of_nonneg_left _ hv
      refine sum_le_sum fun e _ ↦ ?_
      let σ := next (p ^ e) τ
      let q : ℝ := (p ^ e : ℕ)
      let s : ℝ := if e = 1 then a / X else 0
      have hq : 0 < q := Nat.cast_pos.mpr (pow_pos hp₀ e)
      have hs₀ : 0 ≤ s := ite_nonneg (by positivity) le_rfl
      have hsκ : s ≤ a / X := by dsimp [s]; split_ifs <;> first | rfl | positivity
      have hst : s ≤ a / q := by
        dsimp only [s]
        split_ifs with he
        · simpa only [q, he, pow_one] using
            div_le_div_of_nonneg_left ha (by exact_mod_cast hp₀) (by exact_mod_cast hpX.le)
        · exact div_nonneg ha hq.le
      simpa only [L, R, s, mem_sdiff, mem_inter, ite_div, zero_div, ← ite_and,
        and_comm (a := e = 1)] using
        positiveJetTerm_gain_le (a := a) hq.le hs₀ hst (hsκ.trans (hκ σ)) hδ (hC σ) hB₁ (hB₂ σ)
          (τ ∈ A) (τ ∈ S) (σ ∈ A \ S)

/-- The gain of a single lift at a small nonsplit prime is bounded by the positive-exponent
jet terms, collision charges, and column and box errors. The reciprocal term on the right
accounts for all erased long rows; their surplus at the first prime power is on the left. -/
theorem chainPrimeGain_one_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ℕ) [Fact d.Prime] {p X : ℕ} (hpX : p < X)
    (hpns : p = d ∨ legendreSym d p = -1) (N k : ℕ) (A S : Finset ι)
    (a δ : ℝ) (κ C B : ι → ℝ) (next : ℕ → ι → ι)
    (hκ : ∀ σ, a / X ≤ κ σ) (hκa : ∀ σ, κ σ ≤ a)
    (hC : ∀ σ, C σ ≤ κ σ + δ) (hB₁ : ∀ σ, (k : ℝ) * κ σ ≤ B σ)
    (hB₂ : ∀ σ, B σ ≤ (k : ℝ) * κ σ + δ) :
    let E := (Ioo 0 (Nat.clog p X)).filter (fun e ↦ p = d ∨ legendreSym d p = -1 ∧ Odd e)
    let v := if p = d then (1 / 2 : ℝ) else 1
    let L (σ : ι) := if σ ∈ A \ S then a else 0
    chainPrimeGain d N 1 k A a κ next p + v * ((A ∩ S).card * a / X) ≤
      v * ((∑ e ∈ E, ∑ τ,
        let σ := next (p ^ e) τ
        let q := ((p ^ e : ℕ) : ℝ)
        max (L τ / q - L σ - C σ) 0 + max (B τ / q - B σ) 0 +
          if τ ∈ A \ S ∧ σ ∈ A \ S then a / q else 0) +
        (A ∩ S).card * (∑ e ∈ E, a / (p ^ e : ℕ)) + Fintype.card ι * (2 * δ * E.card)) := by
  intro E v L
  have h := sum_le_sum (s := univ) fun τ _ ↦ placeLocalPrimeSum_gain_le d hpX hpns N k A S
    a δ κ C B next τ hκ (hκa τ) hC (hB₁ τ) hB₂
  have hret (z : ℝ) : (∑ τ, if τ ∈ A ∩ S then z else 0) = (A ∩ S).card * z := by
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
  -- Sum the local inequalities, separating the common reciprocal charge and the error.
  convert h using 1
  · simp only [chainPrimeGain_def, localPrimeSumTotal_def, Nat.cast_one, one_mul, sum_add_distrib,
      ← mul_sum, ite_div, zero_div, hret, ← sum_filter, filter_mem_eq_inter, univ_inter]
    ring
  · conv_rhs => rw [← mul_sum, sum_add_distrib, sum_comm]
    simp only [E, L, v, sum_add_distrib, ite_div, zero_div, hret, sum_const, card_univ,
      nsmul_eq_mul, ← mul_sum (a := ((A ∩ S).card : ℝ))]

end TauCeti.OneSidedBound

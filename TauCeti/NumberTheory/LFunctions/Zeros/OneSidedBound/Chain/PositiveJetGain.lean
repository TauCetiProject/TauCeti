/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Chain.PrimeGain
import TauCeti.NumberTheory.LegendreSymbol.NegOne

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
`72fead102f663d5c7a407964a13dc0cf9d977207`. The Tau Ceti statement and proof are by
sqrt-of-2.
-/

public section

open Finset
open TauCeti.ComplexMultiplication

namespace TauCeti.OneSidedBound

/-- At one power `q`, a long row at `τ` costs at most its reciprocal contribution `a / q`,
even after reserving the surplus `s` for a marked row (`τ ∈ A ∩ S`). A collision is charged
only when the rows at `τ` and at its partner `σ` are both retained (in `A \ S`). The
ordinary column and box errors are each bounded by `δ`. -/
private theorem positiveJetTerm_gain_le {ι : Type*} [DecidableEq ι] (A S : Finset ι)
    (τ σ : ι) {a q κ κ' C B B' δ s : ℝ} {k : ℕ}
    (hq : 0 ≤ q) (hs₀ : 0 ≤ s) (hst : s ≤ a / q) (hsκ : s ≤ κ') (hδ : 0 ≤ δ)
    (hC : C ≤ κ' + δ) (hB : (k : ℝ) * κ ≤ B) (hB' : B' ≤ (k : ℝ) * κ' + δ) :
    (if τ ∈ A then max (a / q - κ') 0 else 0) + (k : ℝ) * max (κ / q - κ') 0 +
        (if τ ∈ A ∩ S then s else 0) ≤
      max ((if τ ∈ A \ S then a else 0) / q - (if σ ∈ A \ S then a else 0) - C) 0 +
        max (B / q - B') 0 + (if τ ∈ A \ S ∧ σ ∈ A \ S then a / q else 0) +
        (if τ ∈ A ∩ S then a else 0) / q + 2 * δ := by
  have hmarked : max (a / q - κ') 0 + s ≤ a / q := by
    rw [← max_add_add_right]
    exact max_le (by linarith) (by simpa using hst)
  have hplain : max (a / q - κ') 0 ≤ max (a / q - C) 0 + δ :=
    max_le (by linarith [le_max_left (a / q - C) 0]) (add_nonneg (le_max_right _ _) hδ)
  have hdir : (k : ℝ) * max (κ / q - κ') 0 ≤ max (B / q - B') 0 + δ := by
    rw [mul_max_of_nonneg _ _ (Nat.cast_nonneg _), mul_zero, mul_sub, ← mul_div_assoc]
    have hdiv := div_le_div_of_nonneg_right hB hq
    exact max_le (by linarith [le_max_left (B / q - B') 0]) (add_nonneg (le_max_right _ _) hδ)
  have h₀ (z : ℝ) : 0 ≤ max z 0 := le_max_right _ _
  by_cases hA : τ ∈ A <;> by_cases hS : τ ∈ S <;> by_cases hσ : σ ∈ A \ S <;>
    simp only [mem_sdiff, mem_inter, hA, hS, hσ, and_true, and_false, not_true_eq_false,
      not_false_eq_true, ite_true, ite_false, zero_div, zero_sub, sub_zero, add_zero] <;>
    linarith [h₀ (a / q - a - C), h₀ (-a - C), h₀ (-C), h₀ (a / q - C)]

/-- A local prime sum whose summands vanish at the powers `p ^ e ≥ X` is bounded by the
finite sum over the exponents `0 < e < clog p X` of `I_p`; the original cutoff `N` is
dropped. -/
private theorem placeLocalPrimeSum_le_sum_Ioo {ι : Type*} (d : ℕ) [Fact d.Prime]
    {p X N : ℕ} (hX : 0 < X) (y : ℝ) (κ : ι → ℝ) (next : ℕ → ι → ι) (τ : ι)
    (hκ : ∀ e, X ≤ p ^ e → max y 0 / X ≤ κ (next (p ^ e) τ)) :
    placeLocalPrimeSum d N κ next y τ p ≤ piPrimeValuation d p *
      ∑ e ∈ (Ioo 0 (Nat.clog p X)).filter (fun e ↦ p = d ∨ legendreSym d p = -1 ∧ Odd e),
        max (y / (p ^ e : ℕ) - κ (next (p ^ e) τ)) 0 := by
  classical
  rw [placeLocalPrimeSum_def, localPrimeSum_eq_mul_tsum_indicator]
  refine mul_le_mul_of_nonneg_left ?_ piPrimeValuation_pos.le
  set E := (Ioo 0 (Nat.clog p X)).filter (fun e ↦ p = d ∨ legendreSym d p = -1 ∧ Odd e)
  have hI (e : ℕ) : e ∈ positivePartnerExponents d p ↔
      0 < e ∧ (p = d ∨ legendreSym d p = -1 ∧ Odd e) := by
    rw [mem_positivePartnerExponents_iff, mem_partnerExponents_iff, and_comm]
  rw [tsum_eq_sum (s := E)]
  · refine sum_le_sum fun e _ ↦ ?_
    rw [Set.indicator_apply]
    split_ifs
    exacts [le_rfl, le_max_right _ _, le_max_right _ _]
  · intro e he
    rw [Set.indicator_apply_eq_zero]
    intro heI
    have hp : 1 < p := one_lt_of_mem_partnerExponents ((mem_positivePartnerExponents_iff.mp heI).1)
    have hpow : X ≤ p ^ e := le_of_not_gt fun hlt ↦ he <| by
      simpa [E, Nat.lt_clog_iff_pow_lt hp, hlt] using (hI e).mp heI
    have hle : y / (p ^ e : ℕ) ≤ κ (next (p ^ e) τ) := calc
      _ ≤ max y 0 / (p ^ e : ℕ) := div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)
      _ ≤ max y 0 / X := div_le_div_of_nonneg_left (le_max_right _ _)
        (by exact_mod_cast hX) (by exact_mod_cast hpow)
      _ ≤ _ := hκ e hpow
    simp only [max_eq_right (sub_nonpos.mpr hle), ite_self]

/-- At a small nonsplit prime, the per-place positive-exponent jet count pays the local
long-row and direction gains. Here `A` is the set of long-row places and `S` the set of
marks; `C` and `B` count ordinary columns and their boxes. The bound keeps the surplus
`v(π_p)·a/X` for a marked long row, charges collisions only between retained long rows, and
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
    let L (σ : ι) := if σ ∈ A \ S then a else 0
    let R := if τ ∈ A ∩ S then a else 0
    (if τ ∈ A then placeLocalPrimeSum d N κ next a τ p else 0) +
        (k : ℝ) * placeLocalPrimeSum d N κ next (κ τ) τ p + piPrimeValuation d p * (R / X) ≤
      piPrimeValuation d p * ((∑ e ∈ E,
        let σ := next (p ^ e) τ
        let q := ((p ^ e : ℕ) : ℝ)
        max (L τ / q - L σ - C σ) 0 + max (B τ / q - B σ) 0 +
          (if τ ∈ A \ S ∧ σ ∈ A \ S then a / q else 0) + R / q) + 2 * δ * E.card) := by
  intro E L R
  set v := piPrimeValuation d p
  have hδ : 0 ≤ δ := by linarith only [hB₁, hB₂ τ]
  have hp : 1 < p := by
    rcases hpns with heq | hχ
    · exact heq ▸ (Fact.out : d.Prime).one_lt
    · exact two_le_of_legendreSym_eq_neg_one hχ
  have hp₀ : 0 < p := Nat.zero_lt_one.trans hp
  have hX : (1 : ℝ) < X := by exact_mod_cast hp.trans hpX
  have ha : 0 ≤ a := nonneg_of_mul_nonneg_left
    (by linarith only [(div_le_iff₀ (zero_lt_one.trans hX)).mp ((hκ τ).trans hκa)]) (sub_pos.mpr hX)
  have hsum (y : ℝ) (hy : y ≤ a) :=
    placeLocalPrimeSum_le_sum_Ioo d (p := p) (N := N) (hp₀.trans hpX) y κ next τ fun _ _ ↦
      (div_le_div_of_nonneg_right (max_le hy ha) (by positivity)).trans (hκ _)
  have h₁ : 1 ∈ E := by
    simpa [E, Nat.lt_clog_iff_pow_lt hp, (by decide : Odd (1 : ℕ))] using And.intro hpX hpns
  -- The surplus `a / X` is reserved at the first power only.
  let s (e : ℕ) : ℝ := if e = 1 then a / X else 0
  have hR : ∑ e ∈ E, (if τ ∈ A ∩ S then s e else 0) = R / X := by
    by_cases hτ : τ ∈ A ∩ S <;> simp [hτ, R, s, h₁]
  have hlong : (if τ ∈ A then placeLocalPrimeSum d N κ next a τ p else 0) ≤
      v * ∑ e ∈ E, if τ ∈ A then max (a / (p ^ e : ℕ) - κ (next (p ^ e) τ)) 0 else 0 := by
    split_ifs
    exacts [hsum a le_rfl, by simp]
  have hdir := mul_le_mul_of_nonneg_left (hsum (κ τ) hκa) (Nat.cast_nonneg (α := ℝ) k)
  calc
    _ ≤ v * ∑ e ∈ E, ((if τ ∈ A then max (a / (p ^ e : ℕ) - κ (next (p ^ e) τ)) 0 else 0) +
          (k : ℝ) * max (κ τ / (p ^ e : ℕ) - κ (next (p ^ e) τ)) 0 +
          (if τ ∈ A ∩ S then s e else 0)) := by
      rw [sum_add_distrib, sum_add_distrib, ← mul_sum, hR]
      linarith only [hlong, hdir]
    _ ≤ v * ∑ e ∈ E, ((let σ := next (p ^ e) τ
          let q := ((p ^ e : ℕ) : ℝ)
          max (L τ / q - L σ - C σ) 0 + max (B τ / q - B σ) 0 +
            (if τ ∈ A \ S ∧ σ ∈ A \ S then a / q else 0) + R / q) + 2 * δ) := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun e _ ↦ ?_) piPrimeValuation_pos.le
      have hq : (0 : ℝ) < (p ^ e : ℕ) := Nat.cast_pos.mpr (pow_pos hp₀ e)
      have hs₀ : 0 ≤ s e := ite_nonneg (by positivity) le_rfl
      have hsX : s e ≤ a / X := by dsimp only [s]; split_ifs <;> first | rfl | positivity
      have hst : s e ≤ a / (p ^ e : ℕ) := by
        dsimp only [s]; split_ifs with he
        · rw [he, pow_one]; exact div_le_div_of_nonneg_left ha (mod_cast hp₀) (mod_cast hpX.le)
        · positivity
      exact positiveJetTerm_gain_le A S τ (next (p ^ e) τ) hq.le hs₀ hst (hsX.trans (hκ _)) hδ
        (hC _) hB₁ (hB₂ _)
    _ = _ := by rw [sum_add_distrib, sum_const, nsmul_eq_mul]; ring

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
    let L (σ : ι) := if σ ∈ A \ S then a else 0
    chainPrimeGain d N 1 k A a κ next p + piPrimeValuation d p * ((A ∩ S).card * a / X) ≤
      piPrimeValuation d p * ((∑ e ∈ E, ∑ τ,
        let σ := next (p ^ e) τ
        let q := ((p ^ e : ℕ) : ℝ)
        max (L τ / q - L σ - C σ) 0 + max (B τ / q - B σ) 0 +
          if τ ∈ A \ S ∧ σ ∈ A \ S then a / q else 0) +
        (A ∩ S).card * (∑ e ∈ E, a / (p ^ e : ℕ)) + Fintype.card ι * (2 * δ * E.card)) := by
  intro E L
  set v := piPrimeValuation d p
  have h := sum_le_sum (s := univ) fun τ _ ↦ placeLocalPrimeSum_gain_le d hpX hpns N k A S
    a δ κ C B next τ hκ (hκa τ) hC (hB₁ τ) hB₂
  -- The marked long rows are counted by `(A ∩ S).card`.
  have hcount (z : ℝ) : (∑ τ, if τ ∈ A ∩ S then z else 0) = (A ∩ S).card * z := by
    rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
  have hlong : ∑ σ ∈ A, placeLocalPrimeSum d N κ next a σ p =
      ∑ τ, if τ ∈ A then placeLocalPrimeSum d N κ next a τ p else 0 := by
    rw [sum_ite_mem, univ_inter]
  have hmarked (z : ℝ) : (∑ τ, (if τ ∈ A ∩ S then a else 0) / z) = (A ∩ S).card * a / z := by
    rw [← sum_div, hcount, mul_comm]
  have hlhs : chainPrimeGain d N 1 k A a κ next p + v * ((A ∩ S).card * a / X) =
      ∑ τ, ((if τ ∈ A then placeLocalPrimeSum d N κ next a τ p else 0) +
        (k : ℝ) * placeLocalPrimeSum d N κ next (κ τ) τ p +
        v * ((if τ ∈ A ∩ S then a else 0) / X)) := by
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, hmarked, ← hlong,
      chainPrimeGain_def, localPrimeSumTotal_def, Nat.cast_one, one_mul]
  have hrhs : (∑ τ, v * ((∑ e ∈ E,
        (max (L τ / (p ^ e : ℕ) - L (next (p ^ e) τ) - C (next (p ^ e) τ)) 0 +
          max (B τ / (p ^ e : ℕ) - B (next (p ^ e) τ)) 0 +
          (if τ ∈ A \ S ∧ next (p ^ e) τ ∈ A \ S then a / (p ^ e : ℕ) else 0) +
          (if τ ∈ A ∩ S then a else 0) / (p ^ e : ℕ))) + 2 * δ * E.card)) =
      v * ((∑ e ∈ E, ∑ τ,
        (max (L τ / (p ^ e : ℕ) - L (next (p ^ e) τ) - C (next (p ^ e) τ)) 0 +
          max (B τ / (p ^ e : ℕ) - B (next (p ^ e) τ)) 0 +
          if τ ∈ A \ S ∧ next (p ^ e) τ ∈ A \ S then a / (p ^ e : ℕ) else 0)) +
        (A ∩ S).card * (∑ e ∈ E, a / (p ^ e : ℕ)) + Fintype.card ι * (2 * δ * E.card)) := by
    -- Exchange the sums over places and exponents, keeping the marked charge apart.
    have hsplit (Y W : ι → ℕ → ℝ) (c : ℝ) :
        ∑ τ, ((∑ e ∈ E, (Y τ e + W τ e)) + c) =
          ∑ e ∈ E, ∑ τ, Y τ e + ∑ τ, ∑ e ∈ E, W τ e + Fintype.card ι * c := by
      simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
      rw [sum_comm (s := E)]
    have hswap : (∑ τ, ∑ e ∈ E, (if τ ∈ A ∩ S then a else 0) / (p ^ e : ℕ)) =
        (A ∩ S).card * ∑ e ∈ E, a / (p ^ e : ℕ) := by
      rw [sum_comm, mul_sum]
      exact sum_congr rfl fun e _ ↦ by rw [hmarked, mul_div_assoc]
    rw [← mul_sum, ← hswap]
    exact congrArg (v * ·) (hsplit _ (fun τ e ↦ (if τ ∈ A ∩ S then a else 0) / (p ^ e : ℕ)) _)
  rw [hlhs]
  exact h.trans_eq hrhs

end TauCeti.OneSidedBound

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.UMD.Basic
import TauCeti.Analysis.Normed.Module.UMD.Burkholder.Envelope
import TauCeti.Analysis.Normed.Module.UMD.MeanReflection
import TauCeti.Analysis.Normed.Module.UMD.ScalarField
import TauCeti.Analysis.RCLike.Pi
import TauCeti.Analysis.SpecialFunctions.Log.OneAddInv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Odd harmonic sums as lower bounds for the UMD constant

In a supremum space of dimension `N`, keep `2k` coordinates active after an initial
reflection. From an even number of active coordinates at input zero, stop one at
`-1` and distribute its deficit equally among the others. Then stop a second at
`1`, returning the surviving inputs to zero. Opposite scalar signs on the two
increments increase every surviving output by twice the reciprocal of the
intermediate odd cardinality.

This gives a finite test at every positive exponent, using just one sign for the
whole vector at each step. Optimizing the number of active coordinates gives a
logarithmic bound with leading coefficient one. We use zigzag concavity of
`burkholderEnvelope` to select a branch after each uniform choice of survivors.

## References

* A. Osękowski, *Sharp inequalities for martingales with values in ℓ∞ᴺ*,
  Electron. J. Probab. 18 (2013), paper 73, Theorem 1.4 and §4.
  The paired eliminations here give a common-sign test with a loss in the additive
  constant compared to the logarithmic estimate in Theorem 1.4.
-/

public noncomputable section

open Finset Real
open scoped ENNReal NNReal

namespace TauCeti.UMD

variable {ι : Type*} {U : (ι → ℝ) → (ι → ℝ) → ℝ}

/-- A nonpositive state with `n` active coordinates at `(a,b)` and all other inputs
in `{-1, 1}`. -/
private def Active (U : (ι → ℝ) → (ι → ℝ) → ℝ) (n : ℕ) (a b : ℝ) : Prop :=
  ∃ (s : Finset ι) (x y : ι → ℝ), #s = n ∧ U x y ≤ 0 ∧
    (∀ i ∈ s, x i = a ∧ y i = b) ∧ ∀ i ∉ s, |x i| = 1

-- The increment is u - a on the k survivors and d - a on the stopped coordinates.
-- Each active coordinate survives in the same fraction k / #s of the branches.
private theorem Active.shrink {n k : ℕ} {a b : ℝ} (h : Active U n a b)
    (hU : ZigzagConcave ℝ U) (hk : 0 < k) (hkn : k ≤ n)
    {c d u : ℝ} (hc : ‖c‖ = 1) (hd : |d| = 1)
    (hmean : n * (a - d) = k * (u - d)) :
    Active U k u (b + c * (u - a)) := by
  classical
  obtain ⟨s, x, y, rfl, hxy, hs, hout⟩ := h
  let z (t : Finset ι) (i : ι) :=
    if i ∈ s then (if i ∈ t then u - d else 0) + (d - a) else 0
  have hz : ∑ t ∈ s.powersetCard k, z t = 0 := by
    ext i
    rw [Finset.sum_apply]
    by_cases hi : i ∈ s
    · have hcard : #{t ∈ s.powersetCard k | i ∈ t} = (#s - 1).choose (k - 1) := by
        simpa using card_filter_powersetCard_subset {i} s k
          (singleton_subset_iff.mpr hi) (by rw [card_singleton]; omega)
      have hcount : ((#s).choose k : ℝ) * k = (#s : ℝ) * (#s - 1).choose (k - 1) := by
        exact_mod_cast (by simpa using Nat.choose_mul (n := #s) (k := k) (s := 1) hk :
          (#s).choose k * k = #s * (#s - 1).choose (k - 1))
      simp only [z, hi, ite_true, sum_add_distrib, ← sum_filter, sum_const,
        nsmul_eq_mul, hcard, card_powersetCard, Pi.zero_apply]
      apply mul_left_cancel₀ (by exact_mod_cast (hk.trans_le hkn).ne' : (#s : ℝ) ≠ 0)
      linear_combination -((#s).choose k : ℝ) * hmean - (u - d) * hcount
    · simp [z, hi]
  have hpos : 0 < ∑ _ ∈ s.powersetCard k, (1 : ℝ) :=
    sum_pos (fun _ _ ↦ one_pos) (powersetCard_nonempty.mpr hkn)
  obtain ⟨t, ht, hle⟩ := (hU.concaveOn x y hc).exists_le_of_centerMass
    (p := z) (fun _ _ ↦ zero_le_one) hpos (fun _ _ ↦ Set.mem_univ _)
  simp only [centerMass, one_smul, hz, smul_zero, add_zero] at hle
  obtain ⟨hts, htk⟩ := mem_powersetCard.mp ht
  refine ⟨t, _, _, htk, hle.trans hxy, ?_, ?_⟩
  · intro i hi
    obtain ⟨hx, hy⟩ := hs i (hts hi)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, z, hi, hts hi, ite_true, hx, hy]
    constructor <;> ring
  · intro i hi
    by_cases his : i ∈ s
    · simpa [z, his, hi, (hs i his).1] using hd
    · simpa [z, his] using hout i his

-- Eliminate two coordinates with signs +1 and -1, then repeat. With only two
-- coordinates left the first elimination already puts the survivor at input one.
private theorem Active.finish (hU : ZigzagConcave ℝ U) {k : ℕ} (hk : 0 < k)
    {b : ℝ} (h : Active U (2 * k) 0 b) :
    Active U 1 1 (b - 1 + ∑ j ∈ range k, 2 / (2 * (j : ℝ) + 1)) := by
  induction k generalizing b with
  | zero => omega
  | succ k ih =>
    let r : ℝ := 1 / (2 * (k : ℝ) + 1)
    have hr : (2 * (k : ℝ) + 1) * r = 1 := mul_div_cancel₀ _ (by positivity)
    have h₁ := h.shrink hU (k := 2 * k + 1) (by omega) (by omega)
      (c := 1) (d := -1) (u := r) (by simp) (by simp) (by push_cast; linarith)
    rw [sum_range_succ]
    rcases Nat.eq_zero_or_pos k with rfl | hk'
    · norm_num [r] at h₁ ⊢
      convert h₁ using 1
      ring
    have h₂ := h₁.shrink hU (k := 2 * k) (by omega) (by omega) (c := -1) (d := 1) (u := 0)
      (by simp) (by simp) (by push_cast; linarith)
    convert ih hk' h₂ using 1
    unfold r
    ring

variable [Fintype ι] {p : ℝ} {C : ℝ≥0}

private theorem Active.le_of_cubeBound (hC : CubeBound ℝ (ι → ℝ) (.ofReal p) C)
    (hp : 0 < p) {b : ℝ} (h : Active (ι := ι) (burkholderEnvelope ℝ p C) 1 1 b) :
    b ≤ C := by
  obtain ⟨s, x, y, hs, hxy, hin, hout⟩ := h
  have hx : ‖x‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i ↦ ?_
    by_cases hi : i ∈ s
    · simp [(hin i hi).1]
    · exact (Real.norm_eq_abs _).trans_le (hout i hi).le
  obtain ⟨i, hi⟩ := card_pos.mp (by omega : 0 < #s)
  have hy := sub_nonpos.mp ((hC.le_burkholderEnvelope hp x y).trans hxy)
  rw [← Real.mul_rpow C.coe_nonneg (norm_nonneg _),
    rpow_le_rpow_iff (norm_nonneg _) (by positivity) hp] at hy
  calc
    b = y i := (hin i hi).2.symm
    _ ≤ ‖y i‖ := by rw [Real.norm_eq_abs]; exact le_abs_self _
    _ ≤ ‖y‖ := norm_le_pi_norm _ _
    _ ≤ C := hy.trans (mul_le_of_le_one_right C.coe_nonneg hx)

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Keeping `2k` of the `N` coordinates after the initial reflection gives a lower
bound for the real or complex UMD constant at every positive finite exponent.
The successive increments of this bound are `2 / (2k + 1) - 4 / N`. -/
theorem odd_harmonic_sum_le_beta_pi (hp : 0 < p) {k : ℕ} (hk : 0 < k)
    (hkn : 2 * k ≤ Fintype.card ι) :
    ENNReal.ofReal (1 - 4 * k / (Fintype.card ι : ℝ) +
      ∑ j ∈ range k, 2 / (2 * (j : ℝ) + 1)) ≤ beta 𝕜 (ι → 𝕜) (.ofReal p) := by
  refine le_trans ?_ (((piOfRealLI 𝕜 ι).beta_le _).trans beta_real_le)
  refine le_beta_iff.mpr fun C hC ↦ ENNReal.ofReal_le_coe.mpr ?_
  have hU := hC.zigzagConcave_burkholderEnvelope hp
  let a := 1 - 2 * k / (Fintype.card ι : ℝ)
  let x : ι → ℝ := fun _ ↦ a
  have h₀ : Active (ι := ι) (burkholderEnvelope ℝ p C) (Fintype.card ι) a a := by
    have h := hC.burkholderEnvelope_nonpos_of_norm_eq_one hp x (norm_one (α := ℝ))
    rw [one_smul] at h
    exact ⟨univ, x, x, card_univ, h, fun _ _ ↦ ⟨rfl, rfl⟩, by simp⟩
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by
    exact_mod_cast (by omega : Fintype.card ι ≠ 0)
  have h := h₀.shrink hU (by omega) hkn (c := -1) (d := 1) (u := 0)
    (by simp) (by simp) (by unfold a; push_cast; field_simp; ring)
  convert (h.finish hU hk).le_of_cubeBound hC hp using 1
  unfold a
  ring

-- At dimension 4k + 2, the tests with k and k + 1 pairs agree. Between
-- successive such dimensions the gain is the trapezoidal upper sum for 1/x.
private theorem odd_sum_threshold {k : ℕ} (hk : 0 < k) :
    7 / 3 + log ((2 * (k : ℝ) + 1) / 3) ≤
      1 - 2 * k / (2 * (k : ℝ) + 1) + ∑ j ∈ range k, 2 / (2 * (j : ℝ) + 1) := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k _ ih =>
    let r := 2 * (k : ℝ) + 1
    have hr : 0 < r := by unfold r; positivity
    have hl : log ((r + 2) / 3) - log (r / 3) ≤ 1 / r + 1 / (r + 2) := by
      rw [← log_div (by positivity) (by positivity),
        show (r + 2) / 3 / (r / 3) = 1 + (r / 2)⁻¹ by field_simp]
      refine (log_one_add_inv_le (by positivity)).trans_eq ?_
      field_simp
      ring
    rw [sum_range_succ, Nat.cast_succ, show 2 * ((k : ℝ) + 1) + 1 = r + 2 by unfold r; ring]
    have hdiff : 2 * ((k : ℝ) + 1) / (r + 2) - 2 * k / r = 1 / r - 1 / (r + 2) := by
      field_simp
      unfold r
      ring
    unfold r at *
    linear_combination ih + hl + hdiff

-- Interpolate in the reciprocal dimension, where the test is affine and the
-- desired logarithmic lower bound is convex.
private theorem odd_sum_between {k : ℕ} (hk : 0 < k) {N : ℝ}
    (hlo : 4 * (k : ℝ) + 2 ≤ N) (hhi : N ≤ 4 * (k : ℝ) + 6) :
    7 / 3 + log (N / 6) ≤ 1 - 4 * ((k : ℝ) + 1) / N +
      ∑ j ∈ range (k + 1), 2 / (2 * (j : ℝ) + 1) := by
  have hn : 0 < N := by linarith [(k.cast_nonneg (α := ℝ))]
  have hc : ConvexOn ℝ (Set.Ioi 0) (fun t : ℝ ↦ 2 * (k + 1) / 3 * t - log t) :=
    ((convexOn_id (convex_Ioi (0 : ℝ))).smul (by positivity : 0 ≤ 2 * ((k : ℝ) + 1) / 3)).sub
      strictConcaveOn_log_Ioi.concaveOn
  have ht : (N / 6)⁻¹ ∈ Set.Icc ((2 * ((k : ℝ) + 1) + 1) / 3)⁻¹
      ((2 * (k : ℝ) + 1) / 3)⁻¹ :=
    ⟨by gcongr ?_⁻¹; linarith,
      by gcongr ?_⁻¹; linarith⟩
  have hm := hc.le_max_of_mem_Icc (Set.mem_Ioi.mpr (by positivity))
    (Set.mem_Ioi.mpr (by positivity)) ht
  simp only [log_inv, sub_neg_eq_add] at hm
  rw [show 4 * ((k : ℝ) + 1) / N = 2 * (k + 1) / 3 * (N / 6)⁻¹ by ring]
  have h₁ := odd_sum_threshold (Nat.succ_pos k)
  have h₂ := odd_sum_threshold hk
  rw [Nat.cast_succ, sum_range_succ] at h₁
  rw [sum_range_succ]
  rcases le_max_iff.mp hm with hm | hm
  · rw [show 2 * ((k : ℝ) + 1) / 3 * ((2 * ((k : ℝ) + 1) + 1) / 3)⁻¹ =
        2 * (k + 1) / (2 * (k + 1) + 1) by rw [inv_div]; ring] at hm
    linarith
  · rw [show 2 * ((k : ℝ) + 1) / 3 * ((2 * (k : ℝ) + 1) / 3)⁻¹ =
        2 * k / (2 * k + 1) + 2 / (2 * k + 1) by rw [inv_div]; ring] at hm
    linarith

/-- The UMD constant of a real or complex supremum space of positive dimension `N` is at
least `7 / 3 + log (N / 6)` at every positive finite exponent. -/
theorem seven_div_three_add_log_div_six_le_beta_pi [Nonempty ι] (hp : 0 < p) :
    ENNReal.ofReal (7 / 3 + log (Fintype.card ι / 6)) ≤ beta 𝕜 (ι → 𝕜) (.ofReal p) := by
  rcases le_or_gt (Fintype.card ι) 6 with hn | hn
  · have hpos : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
    have h₆ : (Fintype.card ι : ℝ) ≤ 6 := by exact_mod_cast hn
    have hl := two_mul_sub_one_div_add_one_le_log
      ((one_le_div hpos).mpr h₆)
    rw [show 6 / (Fintype.card ι : ℝ) = (Fintype.card ι / 6 : ℝ)⁻¹ by rw [inv_div],
      log_inv] at hl
    by_cases h₁ : Fintype.card ι = 1
    · refine le_trans ?_ (one_le_beta (ENNReal.ofReal_pos.mpr hp).ne')
      rw [ENNReal.ofReal_le_one]
      norm_num [h₁] at hl ⊢
      linarith
    by_cases h₂ : Fintype.card ι = 2
    · refine le_trans (ENNReal.ofReal_le_ofReal ?_) (sqrt_two_le_beta_pi h₂.ge hp)
      norm_num [h₂] at hl ⊢
      refine le_trans (b := 4 / 3) (by linarith) ?_
      rw [Real.le_sqrt (by norm_num) (by norm_num)]
      norm_num
    have := Fintype.card_pos (α := ι)
    have h₃ : 3 ≤ Fintype.card ι := by omega
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (abs_three_sub_four_div_card_le_beta_pi hp)
    interval_cases Fintype.card ι <;> norm_num at hl ⊢ <;> linarith
  let k := (Fintype.card ι - 2) / 4
  have hlo : 4 * k + 2 ≤ Fintype.card ι := by unfold k; omega
  have hhi : Fintype.card ι ≤ 4 * k + 6 := by unfold k; omega
  refine le_trans (ENNReal.ofReal_le_ofReal ?_)
    (odd_harmonic_sum_le_beta_pi hp (k := k + 1) (by omega) (by omega))
  rw [Nat.cast_succ]
  exact odd_sum_between (by omega) (by exact_mod_cast hlo) (by exact_mod_cast hhi)

end TauCeti.UMD

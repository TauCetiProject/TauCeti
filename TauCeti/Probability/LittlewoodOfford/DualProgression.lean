/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Claude
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Topology.MetricSpace.Thickening
public import TauCeti.Probability.LittlewoodOfford.XNorm

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.MeasureTheory.Group.Measure
import TauCeti.Data.Pi.Interval

/-!
# Level sets of x-norms along a lacunary sequence

Let `x` be a complex random variable whose law `ν` has `κ`-controlled second moment, and let
`w₀, …, w_{d-1}` be complex numbers that are lacunary with ratio `K`, `K ‖w_{i+1}‖ ≤ ‖wᵢ‖`, and
not too short, `‖wᵢ‖ ≥ r > 0`. Let `w'₀, …, w'_{d-1}` be secondary vectors with `‖w'ᵢ‖ ≤ ‖wᵢ‖`
and put `Kᵢ = 1 + K |Im(w'ᵢ / wᵢ)|`. This file shows that the set of frequencies `ξ` at which all
the x-norms `‖ξ wᵢ‖ₓ` and `‖ξ w'ᵢ‖ₓ` are at most `s` is small:

  `(∏ᵢ K Kᵢ) · vol(S) ≤ 10^{4 d} · vol(S + B(0, (10 K r)⁻¹))`

whenever `K ≥ 2 κ` and `4 κ² K² s ≤ 1`, where `S + B(0, ρ)` is the closed `ρ`-thickening of `S`.

The proof follows Tao and Vu. The *dual progression* has generators
`ζᵢ = (K² wᵢ)⁻¹` and `ζ'ᵢ = i (K Kᵢ wᵢ)⁻¹` with dimensions `K / 100` and `Kᵢ / 100`. Since the
`wᵢ` are lacunary, the last generator pair with a nonzero coefficient dominates any nonzero
element `u` of the difference progression, and `Re(u wⱼ)` or `Re(u w'ⱼ)` is at least
`9 / (10 K²)` for that index `j`, while `‖u wⱼ‖ ≤ (10 K)⁻¹`. Near the origin the real part is
controlled by the x-norm, so `u` is never a difference of two frequencies of the level set. Hence
the translates of the level set by the elements of the dual progression are pairwise disjoint,
and they all lie in a small thickening of it.

## Main results

* `TauCeti.Probability.HasControlledSecondMoment.ofReal_prod_mul_volume_le`: the volume bound
  above.

## Implementation notes

The translates are indexed by coefficient vectors rather than by the elements of the dual
progression, so its properness (Tao and Vu's Lemma 8.1(i)) is never needed separately. The
level set is replaced by its closure, which satisfies the same x-norm bounds by
`TauCeti.Probability.continuous_xNorm`, so no measurability assumption is made.

## References

* T. Tao and V. Vu, *Random matrices: the circular law*, Commun. Contemp. Math. 10 (2008),
  261–307, §8 (Lemma 8.1 and the proof of Lemma 6.7), https://arxiv.org/abs/0708.2895.
-/

public section

open Complex Finset MeasureTheory Metric
open scoped ENNReal Pointwise

namespace TauCeti.Probability

/-- The term of the dual progression attached to the generator pair of `w` and `w'`, with
integer coefficients `n` and `m`: `n (K² w)⁻¹ + m i (K Kᵢ w)⁻¹` with `Kᵢ = 1 + K |Im(w' / w)|`. -/
private noncomputable def dualTerm (K : ℝ) (w w' : ℂ) (n m : ℤ) : ℂ :=
  n * ((K : ℂ) ^ 2 * w)⁻¹ + m * (I * ((K * (1 + K * |(w' / w).im|) : ℝ) * w)⁻¹)

/-- The element of the dual progression with coefficient vectors `n` and `m`. -/
private noncomputable def dualPoint {d : ℕ} (K : ℝ) (w w' : Fin d → ℂ) (n m : Fin d → ℤ) : ℂ :=
  ∑ i, dualTerm K (w i) (w' i) (n i) (m i)

/-- The element of the dual progression is additive in the coefficient vectors. -/
private theorem dualPoint_sub {d : ℕ} (K : ℝ) (w w' : Fin d → ℂ) (n m n' m' : Fin d → ℤ) :
    dualPoint K w w' (n - n') (m - m') = dualPoint K w w' n m - dualPoint K w w' n' m' := by
  simp only [dualPoint, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [dualTerm, Pi.sub_apply, Int.cast_sub]
  ring

/-- Multiplying the term of a generator pair by `w` gives `n / K² + (m / (K Kᵢ)) i`. -/
private theorem dualTerm_mul_self {K : ℝ} (hK : 0 < K) {w : ℂ} (hw : w ≠ 0) (w' : ℂ) (n m : ℤ) :
    dualTerm K w w' n m * w =
      ((n / K ^ 2 : ℝ) : ℂ) + ((m / (K * (1 + K * |(w' / w).im|)) : ℝ) : ℂ) * I := by
  simp only [dualTerm]
  push_cast
  field_simp

/-- The term of a generator pair with coefficients `|n| ≤ β K` and `|m| ≤ β Kᵢ` satisfies
`‖t w‖ ≤ 2 β / K`. -/
private theorem norm_dualTerm_mul_self_le {K β : ℝ} (hK : 0 < K) {w : ℂ} (hw : w ≠ 0) {w' : ℂ}
    {n m : ℤ} (hn : |(n : ℝ)| ≤ β * K) (hm : |(m : ℝ)| ≤ β * (1 + K * |(w' / w).im|)) :
    ‖dualTerm K w w' n m * w‖ ≤ 2 * β / K := by
  rw [dualTerm_mul_self hK hw]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_div, abs_div, abs_of_pos (by positivity : 0 < K ^ 2),
    abs_of_pos (by positivity : 0 < K * (1 + K * |(w' / w).im|))]
  calc |(n : ℝ)| / K ^ 2 + |(m : ℝ)| / (K * (1 + K * |(w' / w).im|))
      ≤ β * K / K ^ 2 + β * (1 + K * |(w' / w).im|) / (K * (1 + K * |(w' / w).im|)) := by
        gcongr
    _ = 2 * β / K := by field_simp; ring

/-- Bound on the norm of a sum of terms controlled by the reciprocals of a lacunary sequence:
if `K a_{i+1} ≤ aᵢ`, `K b ≤ a_{d-1}` and `‖tᵢ‖ ≤ c / aᵢ`, then `(K - 1) ‖∑ᵢ tᵢ‖ ≤ c / b`. -/
private theorem sub_one_mul_norm_sum_le {K c : ℝ} (hK : 1 ≤ K) (hc : 0 ≤ c) :
    ∀ {d : ℕ} (a : Fin d → ℝ) (b : ℝ) (t : Fin d → ℂ), 0 < b → (∀ i, 0 < a i) →
      (∀ i j : Fin d, (j : ℕ) = i + 1 → K * a j ≤ a i) →
      (∀ i : Fin d, (i : ℕ) + 1 = d → K * b ≤ a i) →
      (∀ i, ‖t i‖ ≤ c / a i) → (K - 1) * ‖∑ i, t i‖ ≤ c / b
  | 0, _, b, _, hb, _, _, _, _ => by simpa using div_nonneg hc hb.le
  | d + 1, a, b, t, hb, ha, hlac, hlast, ht => by
    have ih := sub_one_mul_norm_sum_le hK hc (fun i : Fin d ↦ a i.castSucc) (a (Fin.last d))
      (fun i ↦ t i.castSucc) (ha _) (fun _ ↦ ha _)
      (fun i j hij ↦ hlac _ _ (by simpa using hij))
      (fun i hi ↦ hlac _ _ (by simpa using hi.symm)) (fun i ↦ ht _)
    have hal := ha (Fin.last d)
    have hb' : K * b ≤ a (Fin.last d) := hlast (Fin.last d) (by simp)
    rw [Fin.sum_univ_castSucc]
    calc (K - 1) * ‖∑ i : Fin d, t i.castSucc + t (Fin.last d)‖
        ≤ (K - 1) * ‖∑ i : Fin d, t i.castSucc‖ + (K - 1) * ‖t (Fin.last d)‖ := by
          rw [← mul_add]
          exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by linarith)
      _ ≤ c / a (Fin.last d) + (K - 1) * (c / a (Fin.last d)) :=
          add_le_add ih (mul_le_mul_of_nonneg_left (ht _) (by linarith))
      _ = K * c / a (Fin.last d) := by ring
      _ ≤ c / b := by
          rw [div_le_div_iff₀ hal hb]
          nlinarith

/-- The leading term of a nonzero coefficient pair with `|m| ≤ Kᵢ / 50` has real part at least
`49 / (50 K²)` against `w` (when `n ≠ 0`) or against `w'` (when `n = 0`). -/
private theorem le_abs_re_dualTerm_mul {K : ℝ} (hK : 0 < K) {W W' : ℂ} (hW : W ≠ 0) {N M : ℤ}
    (hM : |(M : ℝ)| ≤ 1 / 50 * (1 + K * |(W' / W).im|)) (hNM : N ≠ 0 ∨ M ≠ 0) :
    49 / (50 * K ^ 2) ≤ |(dualTerm K W W' N M * W).re| ∨
      49 / (50 * K ^ 2) ≤ |(dualTerm K W W' N M * W').re| := by
  have htW := dualTerm_mul_self hK hW W' N M
  by_cases hN : N = 0
  · -- `Re(t w') = -(m / (K Kᵢ)) Im(w' / w)` and `K |Im(w' / w)| = Kᵢ - 1 ≥ 49`.
    right
    have hm1 : (1 : ℝ) ≤ |(M : ℝ)| := by exact_mod_cast Int.one_le_abs (hNM.resolve_left (· hN))
    have htW' : (dualTerm K W W' N M * W').re =
        -(M / (K * (1 + K * |(W' / W).im|)) * (W' / W).im) := by
      have : dualTerm K W W' N M * W' = dualTerm K W W' N M * W * (W' / W) := by field_simp
      rw [this, htW, hN]
      simp only [Int.cast_zero, zero_div, ofReal_zero, zero_add, mul_re, mul_im, ofReal_re,
        ofReal_im, I_re, I_im]
      ring
    rw [htW', abs_neg, abs_mul, abs_div,
      abs_of_pos (by positivity : 0 < K * (1 + K * |(W' / W).im|)), div_mul_eq_mul_div,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have hKy : 49 ≤ K * |(W' / W).im| := by nlinarith
    have key : 49 * (1 + K * |(W' / W).im|) ≤ 50 * |(M : ℝ)| * (K * |(W' / W).im|) := by
      nlinarith [mul_le_mul_of_nonneg_right hm1 (by positivity : 0 ≤ K * |(W' / W).im|)]
    linarith [mul_le_mul_of_nonneg_left key hK.le]
  · -- `Re(t w) = n / K²` with `|n| ≥ 1`.
    left
    have hn1 : (1 : ℝ) ≤ |(N : ℝ)| := by exact_mod_cast Int.one_le_abs hN
    rw [htW]
    simp only [add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im, mul_zero, zero_mul, sub_zero,
      add_zero]
    rw [abs_div, abs_of_pos (by positivity : 0 < K ^ 2),
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hn1 (by positivity : 0 ≤ K ^ 2)]

/-- If the earlier generator pairs contribute some `u₀` with `‖u₀ w‖ ≤ 2 / (25 K²)`, then adding
a leading pair with nonzero coefficients `|n| ≤ K / 50` and `|m| ≤ Kᵢ / 50` gives a point `u`
with `‖u w‖ ≤ (10 K)⁻¹` and `|Re(u w)| ≥ 9 / (10 K²)` or `|Re(u w')| ≥ 9 / (10 K²)`. -/
private theorem norm_add_dualTerm_mul_le {K : ℝ} (hK : 2 ≤ K) {W W' u₀ : ℂ} (hW : W ≠ 0)
    (hW' : ‖W'‖ ≤ ‖W‖) {N M : ℤ} (hN : |(N : ℝ)| ≤ 1 / 50 * K)
    (hM : |(M : ℝ)| ≤ 1 / 50 * (1 + K * |(W' / W).im|)) (hNM : N ≠ 0 ∨ M ≠ 0)
    (hu₀ : ‖u₀ * W‖ ≤ 2 / (25 * K ^ 2)) :
    ‖(u₀ + dualTerm K W W' N M) * W‖ ≤ (10 * K)⁻¹ ∧
      (9 / (10 * K ^ 2) ≤ |((u₀ + dualTerm K W W' N M) * W).re| ∨
        9 / (10 * K ^ 2) ≤ |((u₀ + dualTerm K W W' N M) * W').re|) := by
  have hK0 : 0 < K := by linarith
  have hu₀' : ‖u₀ * W'‖ ≤ 2 / (25 * K ^ 2) :=
    (by rw [norm_mul, norm_mul]; gcongr : ‖u₀ * W'‖ ≤ ‖u₀ * W‖).trans hu₀
  have h9 : 9 / (10 * K ^ 2) = 49 / (50 * K ^ 2) - 2 / (25 * K ^ 2) := by field_simp; norm_num
  refine ⟨?_, ?_⟩
  · rw [add_mul, inv_eq_one_div]
    refine (norm_add_le _ _).trans ?_
    calc ‖u₀ * W‖ + ‖dualTerm K W W' N M * W‖ ≤ 2 / (25 * K ^ 2) + 2 * (1 / 50) / K :=
          add_le_add hu₀ (norm_dualTerm_mul_self_le hK0 hW hN hM)
      _ ≤ 1 / (10 * K) := by
        rw [div_add_div _ _ (by positivity) (by positivity),
          div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
  · -- Reverse triangle inequality against the larger real part of the leading term.
    rw [add_mul, add_mul, add_re, add_re]
    rcases le_abs_re_dualTerm_mul hK0 hW hM hNM with h | h
    · have := abs_sub ((u₀ * W).re + (dualTerm K W W' N M * W).re) (u₀ * W).re
      rw [add_sub_cancel_left] at this
      exact Or.inl (by linarith [abs_re_le_norm (u₀ * W)])
    · have := abs_sub ((u₀ * W').re + (dualTerm K W W' N M * W').re) (u₀ * W').re
      rw [add_sub_cancel_left] at this
      exact Or.inr (by linarith [abs_re_le_norm (u₀ * W')])

/-- **Separation in the dual progression** (Tao–Vu, proof of Lemma 8.1). Let `w` be lacunary
with ratio `K ≥ 2` and nonzero terms, and `‖w'ᵢ‖ ≤ ‖wᵢ‖`. A nonzero coefficient pair with
`|nᵢ| ≤ K / 50` and `|mᵢ| ≤ Kᵢ / 50` gives a point `u` of the dual progression for which some
`j` has `‖u wⱼ‖ ≤ (10 K)⁻¹` and `|Re(u wⱼ)| ≥ 9 / (10 K²)` or `|Re(u w'ⱼ)| ≥ 9 / (10 K²)`. -/
private theorem exists_le_abs_re_dualPoint_mul {K : ℝ} (hK : 2 ≤ K) :
    ∀ {d : ℕ} {w w' : Fin d → ℂ}, (∀ i j : Fin d, (j : ℕ) = i + 1 → K * ‖w j‖ ≤ ‖w i‖) →
      (∀ i, w i ≠ 0) → (∀ i, ‖w' i‖ ≤ ‖w i‖) → ∀ {n m : Fin d → ℤ},
      (∀ i, |(n i : ℝ)| ≤ 1 / 50 * K) →
      (∀ i, |(m i : ℝ)| ≤ 1 / 50 * (1 + K * |(w' i / w i).im|)) → (n ≠ 0 ∨ m ≠ 0) →
      ∃ j, ‖dualPoint K w w' n m * w j‖ ≤ (10 * K)⁻¹ ∧
        (9 / (10 * K ^ 2) ≤ |(dualPoint K w w' n m * w j).re| ∨
          9 / (10 * K ^ 2) ≤ |(dualPoint K w w' n m * w' j).re|)
  | 0, _, _, _, _, _, n, m, _, _, hnm => by
    exfalso
    rcases hnm with h | h <;> exact h (Subsingleton.elim _ _)
  | d + 1, w, w', hlac, hw, hw', n, m, hn, hm, hnm => by
    have hK0 : 0 < K := by linarith
    set u₀ := dualPoint K (fun i : Fin d ↦ w i.castSucc) (fun i ↦ w' i.castSucc)
      (fun i ↦ n i.castSucc) (fun i ↦ m i.castSucc)
    have hsplit : dualPoint K w w' n m = u₀ + dualTerm K (w (Fin.last d)) (w' (Fin.last d))
        (n (Fin.last d)) (m (Fin.last d)) := by
      simp only [dualPoint, Fin.sum_univ_castSucc, u₀]
    by_cases hl : n (Fin.last d) = 0 ∧ m (Fin.last d) = 0
    · -- The last generator pair has zero coefficients: induct on the remaining pairs.
      obtain ⟨hnl, hml⟩ := hl
      have hcast {f : Fin (d + 1) → ℤ} (hf : f (Fin.last d) = 0) (h : f ≠ 0) :
          (fun i : Fin d ↦ f i.castSucc) ≠ 0 := fun h' ↦
        h <| funext fun i ↦ Fin.lastCases hf (fun j ↦ congrFun h' j) i
      obtain ⟨j, hj⟩ := exists_le_abs_re_dualPoint_mul hK (w := fun i : Fin d ↦ w i.castSucc)
        (w' := fun i ↦ w' i.castSucc) (fun i j hij ↦ hlac _ _ (by simpa using hij))
        (fun _ ↦ hw _) (fun _ ↦ hw' _) (fun _ ↦ hn _) (fun _ ↦ hm _)
        (hnm.imp (hcast hnl) (hcast hml))
      exact ⟨j.castSucc, by simpa [hsplit, dualTerm, hnl, hml] using hj⟩
    · -- The last generator pair is the leading one: the earlier pairs contribute at most
      -- `2 / (25 K²)` after multiplication by its primary vector.
      have hW : 0 < ‖w (Fin.last d)‖ := norm_pos_iff.2 (hw _)
      have htail : (K - 1) * ‖u₀‖ ≤ 2 * (1 / 50) / K / ‖w (Fin.last d)‖ :=
        sub_one_mul_norm_sum_le (by linarith) (by positivity) (fun i : Fin d ↦ ‖w i.castSucc‖)
          _ _ hW (fun _ ↦ norm_pos_iff.2 (hw _)) (fun i j hij ↦ hlac _ _ (by simpa using hij))
          (fun i hi ↦ hlac _ _ (by simpa using hi.symm)) fun i ↦ by
            rw [le_div_iff₀ (norm_pos_iff.2 (hw _)), ← norm_mul]
            exact norm_dualTerm_mul_self_le hK0 (hw _) (hn _) (hm _)
      have hu₀ : ‖u₀ * w (Fin.last d)‖ ≤ 2 / (25 * K ^ 2) := by
        rw [div_div, le_div_iff₀ (by positivity)] at htail
        rw [norm_mul, le_div_iff₀ (by positivity)]
        nlinarith [norm_nonneg u₀]
      exact ⟨Fin.last d, hsplit ▸
        norm_add_dualTerm_mul_le hK (hw _) (hw' _) (hn _) (hm _) (not_and_or.1 hl) hu₀⟩

/-- The box of coefficient pairs with `|nᵢ| ≤ K / 100` and `|mᵢ| ≤ kᵢ / 100` has at least
`10^{-4 d} ∏ᵢ K kᵢ` elements. -/
private theorem prod_mul_le_card_box {K : ℝ} (hK : 0 ≤ K) {d : ℕ} (k : Fin d → ℝ)
    (hk : ∀ i, 0 ≤ k i) :
    ∏ i, K * k i ≤ (10 : ℝ) ^ (4 * d) *
      #((Icc (fun _ : Fin d ↦ -(⌊K / 100⌋₊ : ℤ)) fun _ ↦ (⌊K / 100⌋₊ : ℤ)) ×ˢ
        (Icc (fun i ↦ -(⌊k i / 100⌋₊ : ℤ)) fun i ↦ (⌊k i / 100⌋₊ : ℤ))) := by
  have hfloor (x : ℝ) : x ≤ 100 * (2 * ⌊x / 100⌋₊ + 1) := by
    linarith [Nat.lt_floor_add_one (x / 100), (Nat.cast_nonneg _ : (0 : ℝ) ≤ ⌊x / 100⌋₊)]
  have h10 : (10 : ℝ) ^ (4 * d) = ∏ _i : Fin d, (10 : ℝ) ^ 4 := by
    rw [prod_const, card_univ, Fintype.card_fin, pow_mul]
  rw [card_product, Pi.card_Icc_neg_natCast, Pi.card_Icc_neg_natCast, Nat.cast_mul,
    Nat.cast_prod, Nat.cast_prod, ← prod_mul_distrib, h10, ← prod_mul_distrib]
  refine prod_le_prod₀ (fun i _ ↦ mul_nonneg hK (hk i)) fun i _ ↦ ?_
  push_cast
  calc K * k i ≤ (100 * (2 * ⌊K / 100⌋₊ + 1)) * (100 * (2 * ⌊k i / 100⌋₊ + 1)) :=
        mul_le_mul (hfloor K) (hfloor (k i)) (hk i) (by positivity)
    _ = 10 ^ 4 * ((2 * ⌊K / 100⌋₊ + 1) * (2 * ⌊k i / 100⌋₊ + 1)) := by ring

/-- Coefficient pairs in the box with dimensions `⌊K / 100⌋` and `⌊kᵢ / 100⌋` satisfy
`|nᵢ| ≤ K / 100` and `|mᵢ| ≤ kᵢ / 100`. -/
private theorem abs_le_of_mem_box {K : ℝ} (hK : 0 ≤ K) {d : ℕ} {k : Fin d → ℝ}
    (hk : ∀ i, 0 ≤ k i) {a : (Fin d → ℤ) × (Fin d → ℤ)}
    (ha : a ∈ (Icc (fun _ : Fin d ↦ -(⌊K / 100⌋₊ : ℤ)) fun _ ↦ (⌊K / 100⌋₊ : ℤ)) ×ˢ
      (Icc (fun i ↦ -(⌊k i / 100⌋₊ : ℤ)) fun i ↦ (⌊k i / 100⌋₊ : ℤ))) (i : Fin d) :
    |(a.1 i : ℝ)| ≤ 1 / 100 * K ∧ |(a.2 i : ℝ)| ≤ 1 / 100 * k i := by
  rw [mem_product, mem_Icc, mem_Icc] at ha
  have h1 : |(a.1 i : ℝ)| ≤ ⌊K / 100⌋₊ := by exact_mod_cast abs_le.2 ⟨ha.1.1 i, ha.1.2 i⟩
  have h2 : |(a.2 i : ℝ)| ≤ ⌊k i / 100⌋₊ := by exact_mod_cast abs_le.2 ⟨ha.2.1 i, ha.2.2 i⟩
  have hN : (⌊K / 100⌋₊ : ℝ) ≤ K / 100 := Nat.floor_le (by positivity)
  have hM : (⌊k i / 100⌋₊ : ℝ) ≤ k i / 100 := Nat.floor_le (div_nonneg (hk i) (by norm_num))
  exact ⟨by linarith, by linarith⟩

/-- Points of the dual progression with coefficients `|nᵢ| ≤ K / 100` and `|mᵢ| ≤ Kᵢ / 100` have
norm at most `(10 K r)⁻¹` when `K ≥ 2` and `‖wᵢ‖ ≥ r > 0`. -/
private theorem norm_dualPoint_le {K r : ℝ} (hK : 2 ≤ K) (hr : 0 < r) {d : ℕ} {w w' : Fin d → ℂ}
    (hlac : ∀ i j : Fin d, (j : ℕ) = i + 1 → K * ‖w j‖ ≤ ‖w i‖) (hw : ∀ i, r ≤ ‖w i‖)
    {n m : Fin d → ℤ} (hn : ∀ i, |(n i : ℝ)| ≤ 1 / 100 * K)
    (hm : ∀ i, |(m i : ℝ)| ≤ 1 / 100 * (1 + K * |(w' i / w i).im|)) :
    ‖dualPoint K w w' n m‖ ≤ (10 * K * r)⁻¹ := by
  have hK0 : 0 < K := by linarith
  have hw0 (i : Fin d) : 0 < ‖w i‖ := hr.trans_le (hw i)
  have h1 : (K - 1) * ‖dualPoint K w w' n m‖ ≤ 2 * (1 / 100) / K / (r / K) :=
    sub_one_mul_norm_sum_le (by linarith) (by positivity) (fun i ↦ ‖w i‖) (r / K) _
      (by positivity) hw0 hlac (fun i _ ↦ by rw [mul_div_cancel₀ _ hK0.ne']; exact hw i)
      fun i ↦ by
        rw [le_div_iff₀ (hw0 i), ← norm_mul]
        exact norm_dualTerm_mul_self_le hK0 (norm_pos_iff.1 (hw0 i)) (hn i) (hm i)
  rw [div_div_eq_mul_div, mul_div_assoc, div_mul_div_cancel₀ hK0.ne', le_div_iff₀ hr] at h1
  rw [← one_div, le_div_iff₀ (by positivity)]
  nlinarith [mul_nonneg (mul_nonneg (norm_nonneg (dualPoint K w w' n m)) hr.le)
    (by linarith : 0 ≤ K - 2)]

variable {ν : Measure ℂ} {κ : ℝ}

/-- A nonzero point of the difference progression, with coefficients `|nᵢ| ≤ K / 50` and
`|mᵢ| ≤ Kᵢ / 50`, is never the difference `ξ' - ξ` of two frequencies at which all the x-norms
`‖ξ wᵢ‖ₓ` and `‖ξ w'ᵢ‖ₓ` are at most `s`, when `K ≥ 2 κ` and `4 κ² K² s ≤ 1`. -/
private theorem HasControlledSecondMoment.dualPoint_ne_sub (h : HasControlledSecondMoment ν κ)
    {K s : ℝ} (hK : 2 * κ ≤ K) (hs : 4 * κ ^ 2 * K ^ 2 * s ≤ 1) {d : ℕ} {w w' : Fin d → ℂ}
    (hlac : ∀ i j : Fin d, (j : ℕ) = i + 1 → K * ‖w j‖ ≤ ‖w i‖) (hw : ∀ i, w i ≠ 0)
    (hw' : ∀ i, ‖w' i‖ ≤ ‖w i‖) {n m : Fin d → ℤ} (hn : ∀ i, |(n i : ℝ)| ≤ 1 / 50 * K)
    (hm : ∀ i, |(m i : ℝ)| ≤ 1 / 50 * (1 + K * |(w' i / w i).im|)) (hnm : n ≠ 0 ∨ m ≠ 0)
    {ξ ξ' : ℂ} (hξ : ∀ i, xNorm ν (ξ * w i) ≤ s ∧ xNorm ν (ξ * w' i) ≤ s)
    (hξ' : ∀ i, xNorm ν (ξ' * w i) ≤ s ∧ xNorm ν (ξ' * w' i) ≤ s) :
    dualPoint K w w' n m ≠ ξ' - ξ := by
  have hκ := h.one_le
  have hK0 : 0 < K := by linarith
  have := h.isFiniteMeasure
  intro hu
  obtain ⟨j, hj, hre⟩ := exists_le_abs_re_dualPoint_mul (by linarith) hlac hw hw' hn hm hnm
  rw [hu] at hj hre
  have hsmall : (10 * K)⁻¹ ≤ (4 * κ)⁻¹ := by
    rw [inv_le_inv₀ (by positivity) (by positivity)]
    linarith
  have hj' : ‖(ξ' - ξ) * w' j‖ ≤ (4 * κ)⁻¹ := by
    refine le_trans ?_ (hj.trans hsmall)
    rw [norm_mul, norm_mul]
    gcongr
    exact hw' j
  -- Near the origin the real part is at most `κ²` times the x-norm, which is at most `2 s`.
  have hlt (v : ℂ) (hv : ‖(ξ' - ξ) * v‖ ≤ (4 * κ)⁻¹) (hξv : xNorm ν (ξ * v) ≤ s)
      (hξ'v : xNorm ν (ξ' * v) ≤ s) : |((ξ' - ξ) * v).re| < 9 / (10 * K ^ 2) := by
    have hx : xNorm ν ((ξ' - ξ) * v) ≤ 2 * s := by
      rw [show (ξ' - ξ) * v = ξ' * v + -(ξ * v) by ring]
      linarith [xNorm_add_le ν (ξ' * v) (-(ξ * v)), xNorm_neg ν (ξ * v)]
    refine (h.abs_re_le_mul_xNorm hv).trans_lt ?_
    rw [lt_div_iff₀ (by positivity)]
    calc κ ^ 2 * xNorm ν ((ξ' - ξ) * v) * (10 * K ^ 2) ≤ κ ^ 2 * (2 * s) * (10 * K ^ 2) := by
          gcongr
      _ < 9 := by linarith
  rcases hre with hre | hre
  · exact (hre.trans_lt (hlt _ (hj.trans hsmall) (hξ j).1 (hξ' j).1)).false
  · exact (hre.trans_lt (hlt _ hj' (hξ j).2 (hξ' j).2)).false

/-- **Level sets of x-norms along a lacunary sequence** (Tao–Vu, Lemma 8.1 and the proof of
Lemma 6.7). Let `ν` have `κ`-controlled second moment, let `w₀, …, w_{d-1}` be lacunary with
ratio `K ≥ 2 κ`, that is `K ‖w_{i+1}‖ ≤ ‖wᵢ‖`, with `‖wᵢ‖ ≥ r > 0`, and let `‖w'ᵢ‖ ≤ ‖wᵢ‖`. If
`4 κ² K² s ≤ 1` and every `ξ ∈ S` has `‖ξ wᵢ‖ₓ ≤ s` and `‖ξ w'ᵢ‖ₓ ≤ s` for all `i`, then
`(∏ᵢ K Kᵢ) vol(S) ≤ 10^{4 d} vol(S_ρ)` with `Kᵢ = 1 + K |Im(w'ᵢ / wᵢ)|`, where `S_ρ` is the
closed `ρ`-thickening of `S` for `ρ = (10 K r)⁻¹`. -/
theorem HasControlledSecondMoment.ofReal_prod_mul_volume_le (h : HasControlledSecondMoment ν κ)
    {K r s : ℝ} (hK : 2 * κ ≤ K) (hr : 0 < r) (hs : 4 * κ ^ 2 * K ^ 2 * s ≤ 1) {d : ℕ}
    {w w' : Fin d → ℂ} (hlac : ∀ i j : Fin d, (j : ℕ) = i + 1 → K * ‖w j‖ ≤ ‖w i‖)
    (hw : ∀ i, r ≤ ‖w i‖) (hw' : ∀ i, ‖w' i‖ ≤ ‖w i‖) {S : Set ℂ}
    (hS : ∀ ξ ∈ S, ∀ i, xNorm ν (ξ * w i) ≤ s ∧ xNorm ν (ξ * w' i) ≤ s) :
    ENNReal.ofReal (∏ i, K * (1 + K * |(w' i / w i).im|)) * volume S ≤
      10 ^ (4 * d) * volume (cthickening (10 * K * r)⁻¹ S) := by
  have hK2 : 2 ≤ K := by linarith [h.one_le]
  have := h.isFiniteMeasure
  set k : Fin d → ℝ := fun i ↦ 1 + K * |(w' i / w i).im|
  -- The coefficient box of the dual progression, with dimensions `K / 100` and `Kᵢ / 100`.
  set box := (Icc (fun _ : Fin d ↦ -(⌊K / 100⌋₊ : ℤ)) fun _ ↦ (⌊K / 100⌋₊ : ℤ)) ×ˢ
    (Icc (fun i ↦ -(⌊k i / 100⌋₊ : ℤ)) fun i ↦ (⌊k i / 100⌋₊ : ℤ))
  have hbox {a : (Fin d → ℤ) × (Fin d → ℤ)} (ha : a ∈ box) :=
    abs_le_of_mem_box (by linarith) (k := k) (fun i ↦ by positivity) ha
  -- The closure `T` of `S` satisfies the same x-norm bounds, and is measurable.
  set T := closure S
  have hT (ξ : ℂ) (hξ : ξ ∈ T) (i : Fin d) : xNorm ν (ξ * w i) ≤ s ∧ xNorm ν (ξ * w' i) ≤ s := by
    have hcont (v : ℂ) : Continuous fun ξ : ℂ ↦ xNorm ν (ξ * v) :=
      (continuous_xNorm ν).comp (continuous_id.mul continuous_const)
    exact closure_minimal (fun ξ hξ ↦ hS ξ hξ i)
      ((isClosed_le (hcont _) continuous_const).inter (isClosed_le (hcont _) continuous_const)) hξ
  -- Translates of `T` by distinct points of the dual progression are disjoint.
  set Φ : (Fin d → ℤ) × (Fin d → ℤ) → ℂ := fun a ↦ dualPoint K w w' a.1 a.2
  have hdisj : (box : Set ((Fin d → ℤ) × (Fin d → ℤ))).PairwiseDisjoint fun a ↦ Φ a +ᵥ T := by
    intro a ha a' ha' hne
    refine Set.disjoint_left.2 fun x hx hx' ↦ ?_
    obtain ⟨ξ, hξ, rfl⟩ := Set.mem_vadd_set.1 hx
    obtain ⟨ξ', hξ', hxx⟩ := Set.mem_vadd_set.1 hx'
    have hcoef (i : Fin d) : |((a.1 - a'.1) i : ℝ)| ≤ 1 / 50 * K ∧
        |((a.2 - a'.2) i : ℝ)| ≤ 1 / 50 * k i := by
      simp only [Pi.sub_apply, Int.cast_sub]
      exact ⟨(abs_sub _ _).trans (by linarith [(hbox ha i).1, (hbox ha' i).1]),
        (abs_sub _ _).trans (by linarith [(hbox ha i).2, (hbox ha' i).2])⟩
    refine h.dualPoint_ne_sub hK hs hlac (fun i ↦ norm_pos_iff.1 (hr.trans_le (hw i))) hw'
      (fun i ↦ (hcoef i).1) (fun i ↦ (hcoef i).2) ?_ (hT ξ hξ) (hT ξ' hξ') ?_
    · by_contra! hc
      exact hne (Prod.ext (sub_eq_zero.1 hc.1) (sub_eq_zero.1 hc.2))
    · simp only [dualPoint_sub, vadd_eq_add, Φ] at hxx ⊢
      linear_combination -hxx
  -- The translates lie in the `(10 K r)⁻¹`-thickening of `T`.
  have hsub : (⋃ a ∈ box, Φ a +ᵥ T) ⊆ cthickening (10 * K * r)⁻¹ T := by
    refine Set.iUnion₂_subset fun a ha x hx ↦ ?_
    obtain ⟨ξ, hξ, rfl⟩ := Set.mem_vadd_set.1 hx
    refine mem_cthickening_of_dist_le _ ξ _ _ hξ ?_
    rw [vadd_eq_add, dist_add_self_left]
    exact norm_dualPoint_le hK2 hr hlac hw (fun i ↦ (hbox ha i).1) fun i ↦ (hbox ha i).2
  calc ENNReal.ofReal (∏ i, K * k i) * volume S
      ≤ ENNReal.ofReal ((10 : ℝ) ^ (4 * d) * #box) * volume T := by
        gcongr
        · exact prod_mul_le_card_box (by linarith) k fun i ↦ by positivity
        · exact subset_closure
    _ = 10 ^ (4 * d) * ∑ a ∈ box, volume (Φ a +ᵥ T) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num),
          ENNReal.ofReal_natCast, mul_assoc]
        simp [measure_vadd]
    _ = 10 ^ (4 * d) * volume (⋃ a ∈ box, Φ a +ᵥ T) := by
        rw [measure_biUnion_finset hdisj fun a _ ↦ isClosed_closure.measurableSet.const_vadd _]
    _ ≤ 10 ^ (4 * d) * volume (cthickening (10 * K * r)⁻¹ S) := by
        rw [← cthickening_closure]
        gcongr

end TauCeti.Probability

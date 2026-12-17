/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Inequalities.Carleman

/-!
# Quasi-analyticity: uniqueness in a Denjoy–Carleman class

Let `F 0, F 1, …` be functions on an interval `s ⊆ ℝ`, each the derivative of the one before, with
`‖F n t‖ ≤ C M n` for a log-convex sequence `M`. If all the `F n` vanish at one point of `s`, then
`F 0` vanishes on `s` as soon as the bounds do not grow too fast: it is enough that
`∑ M n / M (n + 1)` diverges, or that `∑ M n ^ (-1/n)` does. This is the uniqueness half of the
Denjoy–Carleman theorem. The functions take values in an arbitrary real normed space.

The proof is Bang's. Normalize the interval to `[0, 1]` and the functions to
`G j = (2 ^ j M j)⁻¹ F j`, so that `‖G j‖ ≤ 2 ^ (-j)`. If `F 0 ≠ 0` at the right endpoint, then for
every large `l` there is a first point `t l` at which some `‖G j‖` reaches `2 ^ (-l)`. Between
`t (l + 1)` and `t l` one of the functions `G j`, `j ≤ l`, grows by `2 ^ (-(l + 1))`, while its
derivative is at most a multiple of `2 ^ (-l) M (l + 1) / M l`. So `t l - t (l + 1)` is at least a
multiple of `M l / M (l + 1)`, and these ratios are summable. Carleman's inequality
compares the two series.

## Main results

* `TauCeti.eqOn_zero_of_not_summable_div_of_hasDerivWithinAt`: uniqueness when
  `∑ M n / M (n + 1)` diverges.
* `TauCeti.eqOn_zero_of_tsum_rpow_eq_top_of_hasDerivWithinAt`: uniqueness when
  `∑ M (n + 1) ^ (-1 / (n + 1)) = ∞`, in `ℝ≥0∞`.

## References

* F. Nazarov, M. Sodin, A. Volberg, *Lower bounds for quasianalytic functions, I. How to control
  smooth functions*, Math. Scand. 95 (2004), 59–79, §2.
* P. Koosis, *The Logarithmic Integral I*, Cambridge Studies in Advanced Mathematics 12, Cambridge
  University Press, 1988, Chapter IV.

The proof is adapted from B. Braams, `lean-CKMA`
(<https://github.com/bjbraams/lean-CKMA>).
-/

public section

open Finset Set
open scoped ENNReal NNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E]

/-! ### The first crossings of dyadic levels -/

/-- A continuous function on `[0, 1]` that starts below `c` and ends at or above `c` has a first
point at which it reaches `c`; up to that point it is at most `c`. -/
private theorem exists_first_level {B : ℝ → ℝ} (hB : ContinuousOn B (Icc 0 1)) {c : ℝ}
    (h0 : B 0 ≤ c) (h1 : c ≤ B 1) :
    ∃ t ∈ Icc (0 : ℝ) 1, c ≤ B t ∧ (∀ u ∈ Icc (0 : ℝ) 1, c ≤ B u → t ≤ u) ∧
      ∀ u ∈ Icc (0 : ℝ) t, B u ≤ c := by
  have hS : IsCompact (Icc (0 : ℝ) 1 ∩ B ⁻¹' Ici c) :=
    isCompact_Icc.of_isClosed_subset (hB.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici)
      inter_subset_left
  obtain ⟨t, ht, htmin⟩ := hS.exists_isLeast ⟨1, right_mem_Icc.2 zero_le_one, h1⟩
  refine ⟨t, ht.1, ht.2, fun u hu huB ↦ htmin ⟨hu, huB⟩, fun u hu ↦ ?_⟩
  by_contra! h
  obtain ⟨v, hv, hvB⟩ := intermediate_value_Icc hu.1
    (hB.mono (Icc_subset_Icc_right (hu.2.trans ht.1.2))) ⟨h0, h.le⟩
  have huv : u ≤ v := hu.2.trans (htmin ⟨⟨hv.1, hv.2.trans (hu.2.trans ht.1.2)⟩, hvB.ge⟩)
  rw [le_antisymm huv hv.2, hvB] at h
  exact h.false

/-- For functions `G j` on `[0, 1]` with `‖G j‖ ≤ 2 ^ (-j)` that vanish at `0`, and a level
`2 ^ (-l) ≤ ‖G 0 1‖`, there is a first point at which one of the norms `‖G j‖`, `j ≤ l`, reaches
the level; up to that point all the norms are at most `2 ^ (-l)`. -/
private theorem exists_first_crossing {G : ℕ → ℝ → E} (hG : ∀ j, ContinuousOn (G j) (Icc 0 1))
    (hG0 : ∀ j, G j 0 = 0) (hle : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, ‖G j t‖ ≤ (1 / 2) ^ j) {l : ℕ}
    (hl : (1 / 2 : ℝ) ^ l ≤ ‖G 0 1‖) :
    ∃ t ∈ Icc (0 : ℝ) 1, (∃ j ≤ l, (1 / 2 : ℝ) ^ l ≤ ‖G j t‖) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, (∃ j ≤ l, (1 / 2 : ℝ) ^ l ≤ ‖G j u‖) → t ≤ u) ∧
      ∀ u ∈ Icc (0 : ℝ) t, ∀ j, ‖G j u‖ ≤ (1 / 2) ^ l := by
  have hne : (range (l + 1)).Nonempty := nonempty_range_add_one
  obtain ⟨t, ht, htB, htmin, htle⟩ := exists_first_level
    (B := fun t ↦ (range (l + 1)).sup' hne fun j ↦ ‖G j t‖) (c := (1 / 2) ^ l)
    (ContinuousOn.finset_sup'_apply hne fun j _ ↦ (hG j).norm)
    (sup'_le _ _ fun j _ ↦ by rw [hG0, norm_zero]; positivity)
    (hl.trans (le_sup' (fun j ↦ ‖G j 1‖) (Finset.mem_range.2 l.succ_pos)))
  simp only [le_sup'_iff, Finset.mem_range, Nat.lt_succ_iff, sup'_le_iff] at htB htmin htle
  refine ⟨t, ht, htB, htmin, fun u hu j ↦ ?_⟩
  rcases le_or_gt j l with hj | hj
  · exact htle u hu j hj
  · exact (hle j u ⟨hu.1, hu.2.trans ht.2⟩).trans
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hj.le)

variable [NormedSpace ℝ E]

/-- Functions `G j` on `[0, 1]` with `‖G j‖ ≤ 2 ^ (-j)` that vanish at `0` and satisfy
`(G j)′ = c j • G (j + 1)` with `|c j| ≤ K j` and `K` positive and monotone: if `G 0 1 ≠ 0`, then
`∑ (K j)⁻¹` converges. -/
private theorem summable_inv_of_ne_zero {G : ℕ → ℝ → E} {c K : ℕ → ℝ}
    (hG : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (G j) (c j • G (j + 1) t) (Icc 0 1) t)
    (hG0 : ∀ j, G j 0 = 0) (hle : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, ‖G j t‖ ≤ (1 / 2) ^ j)
    (hK : ∀ j, 0 < K j) (hc : ∀ j, |c j| ≤ K j) (hmono : Monotone K) (h1 : G 0 1 ≠ 0) :
    Summable fun j ↦ (K j)⁻¹ := by
  obtain ⟨q, hq⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 h1) (one_half_lt_one (α := ℝ))
  have hlevel (k : ℕ) : (1 / 2 : ℝ) ^ (k + q) ≤ ‖G 0 1‖ :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_left q k)).trans hq.le
  choose t ht hreach hmin hbelow using fun k ↦ exists_first_crossing
    (fun j u hu ↦ (hG j u hu).continuousWithinAt) hG0 hle (hlevel k)
  have hgap (k : ℕ) : (K (k + q))⁻¹ ≤ 2 * (t k - t (k + 1)) := by
    obtain ⟨j, hj, hjt⟩ := hreach k
    have hsucc : (1 / 2 : ℝ) ^ (k + 1 + q) = (1 / 2) ^ (k + q) / 2 := by
      rw [add_right_comm, pow_succ]
      ring
    have hpos : (0 : ℝ) < (1 / 2) ^ (k + q) := by positivity
    have htk : t (k + 1) ≤ t k := hmin (k + 1) _ (ht k) ⟨j, by lia, by rw [hsucc]; linarith⟩
    have hdiff := norm_image_sub_le_of_norm_deriv_le_segment'
      (C := K (k + q) * (1 / 2) ^ (k + q))
      (fun u hu ↦ (hG j u ⟨(ht (k + 1)).1.trans hu.1, hu.2.trans (ht k).2⟩).mono
        (Icc_subset_Icc (ht (k + 1)).1 (ht k).2))
      (fun u hu ↦ by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul ((hc j).trans (hmono hj))
          (hbelow k u ⟨(ht (k + 1)).1.trans hu.1, hu.2.le⟩ _) (norm_nonneg _) (hK _).le)
      (t k) (right_mem_Icc.2 htk)
    have hnext := hbelow (k + 1) (t (k + 1)) (right_mem_Icc.2 (ht (k + 1)).1) j
    rw [hsucc] at hnext
    have hhalf : (1 / 2 : ℝ) ^ (k + q) * 1 ≤
        (1 / 2) ^ (k + q) * (2 * (t k - t (k + 1)) * K (k + q)) := by
      linarith [norm_sub_norm_le (G j (t k)) (G j (t (k + 1)))]
    rw [inv_le_iff_one_le_mul₀ (hK _)]
    exact le_of_mul_le_mul_left hhalf hpos
  refine (summable_nat_add_iff q).1 (summable_of_sum_range_le (c := 2)
    (fun k ↦ (inv_pos.2 (hK _)).le) fun m ↦ (sum_le_sum fun k _ ↦ hgap k).trans ?_)
  rw [← mul_sum, sum_range_sub']
  linarith [(ht 0).2, (ht m).1]

/-! ### Uniqueness -/

/-- If one of the functions in a chain of derivatives on an interval vanishes identically and all
of them vanish at one point, then the first one vanishes identically. -/
private theorem eqOn_zero_of_exists_eqOn_zero {F : ℕ → ℝ → E} {s : Set ℝ} (hs : Convex ℝ s)
    (hF : ∀ n, ∀ t ∈ s, HasDerivWithinAt (F n) (F (n + 1) t) s t) {a : ℝ} (ha : a ∈ s)
    (h0 : ∀ n, F n a = 0) {n : ℕ} (hn : EqOn (F n) 0 s) : EqOn (F 0) 0 s := by
  induction n with
  | zero => exact hn
  | succ n ih =>
    refine ih fun t ht ↦ ?_
    have h := hs.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) (hF n)
      (fun u hu ↦ by simp [hn hu]) ha ht
    simpa [h0] using h

/-- The case of positive bounds in
`TauCeti.eqOn_zero_of_not_summable_div_of_hasDerivWithinAt`. -/
private theorem summable_div_of_ne_zero {F : ℕ → ℝ → E} {M : ℕ → ℝ} {s : Set ℝ}
    (hs : Convex ℝ s) (hF : ∀ n, ∀ t ∈ s, HasDerivWithinAt (F n) (F (n + 1) t) s t)
    (hM : ∀ n, ∀ t ∈ s, ‖F n t‖ ≤ M n) (hlog : ∀ n, M (n + 1) ^ 2 ≤ M n * M (n + 2))
    (hpos : ∀ n, 0 < M n) {a : ℝ} (ha : a ∈ s) (h0 : ∀ n, F n a = 0) {x : ℝ} (hx : x ∈ s)
    (hne : F 0 x ≠ 0) : Summable fun n ↦ M n / M (n + 1) := by
  have hax : x - a ≠ 0 := fun h ↦ hne (by rw [sub_eq_zero.1 h, h0])
  have hmaps : MapsTo (fun t ↦ a + t * (x - a)) (Icc 0 1) s := fun t ht ↦ by
    simpa using hs.add_smul_sub_mem ha hx ht
  have hmono : Monotone fun n ↦ M (n + 1) / M n := monotone_nat_of_le_succ fun n ↦ by
    rw [div_le_div_iff₀ (hpos n) (hpos (n + 1))]
    linarith [hlog n]
  have hsum := summable_inv_of_ne_zero
    (G := fun j t ↦ (2 ^ j * M j)⁻¹ • F j (a + t * (x - a)))
    (c := fun j ↦ 2 * (x - a) * (M (j + 1) / M j))
    (K := fun j ↦ 2 * |x - a| * (M (j + 1) / M j)) (fun j t ht ↦ ?_) (fun j ↦ by simp [h0])
    (fun j t ht ↦ ?_) (fun j ↦ ?_) (fun j ↦ ?_) (hmono.const_mul (by positivity)) ?_
  · refine (hsum.mul_left (2 * |x - a|)).congr fun n ↦ ?_
    have := abs_pos.2 hax
    have := hpos n
    have := hpos (n + 1)
    field_simp
  · have hline : HasDerivWithinAt (fun t ↦ a + t * (x - a)) (x - a) (Icc 0 1) t := by
      simpa using (((hasDerivAt_id t).mul_const (x - a)).const_add a).hasDerivWithinAt
    refine (((hF j _ (hmaps ht)).scomp t hline hmaps).const_smul (2 ^ j * M j)⁻¹).congr_deriv ?_
    simp only [smul_smul]
    congr 1
    have := hpos j
    have := hpos (j + 1)
    field_simp
    ring
  · have := hpos j
    rw [norm_smul, Real.norm_of_nonneg (by positivity), one_div, inv_pow, mul_inv, mul_assoc]
    exact mul_le_of_le_one_right (by positivity)
      ((inv_mul_le_one₀ this).2 (hM j _ (hmaps ht)))
  · have := hpos j
    have := hpos (j + 1)
    have := abs_pos.2 hax
    positivity
  · rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos (div_pos (hpos (j + 1)) (hpos j))]
  · simpa using ⟨(hpos 0).ne', hne⟩

/-- **Quasi-analyticity, ratio form.** Let `F 0, F 1, …` be functions on an interval `s`, each the
derivative of the one before, with `‖F n‖ ≤ C M n` for a log-convex sequence `M`. If
`∑ M n / M (n + 1)` diverges and all the `F n` vanish at one point of `s`, then `F 0` vanishes
on `s`. The divergence is only assumed when all the `M n` are positive: if one of them is not, the
corresponding `F n` is zero, and the conclusion holds. -/
theorem eqOn_zero_of_not_summable_div_of_hasDerivWithinAt {F : ℕ → ℝ → E} {M : ℕ → ℝ} {C : ℝ≥0}
    {s : Set ℝ} (hs : Convex ℝ s) (hF : ∀ n, ∀ t ∈ s, HasDerivWithinAt (F n) (F (n + 1) t) s t)
    (hM : ∀ n, ∀ t ∈ s, ‖F n t‖ ≤ C * M n) (hlog : ∀ n, M (n + 1) ^ 2 ≤ M n * M (n + 2))
    (hsum : (∀ n, 0 < M n) → ¬ Summable fun n ↦ M n / M (n + 1)) {a : ℝ} (ha : a ∈ s)
    (h0 : ∀ n, F n a = 0) : EqOn (F 0) 0 s := by
  by_cases hpos : ∀ n, 0 < C * M n
  · have hC : 0 < (C : ℝ) := C.coe_nonneg.lt_of_ne fun h ↦ by
      simpa only [← h, zero_mul, lt_self_iff_false] using hpos 0
    by_contra hne
    obtain ⟨x, hx, hne⟩ : ∃ x ∈ s, F 0 x ≠ 0 := by simpa [EqOn] using hne
    refine hsum (fun n ↦ (mul_pos_iff_of_pos_left hC).1 (hpos n)) ?_
    refine (summable_div_of_ne_zero hs hF hM (fun n ↦ ?_) hpos ha h0 hx hne).congr fun n ↦
      mul_div_mul_left _ _ hC.ne'
    linarith [mul_le_mul_of_nonneg_left (hlog n) (sq_nonneg (C : ℝ))]
  · obtain ⟨n, hn⟩ := not_forall.1 hpos
    exact eqOn_zero_of_exists_eqOn_zero hs hF ha h0 fun t ht ↦
      norm_le_zero_iff.1 ((hM n t ht).trans (not_lt.1 hn))

/-- **The uniqueness half of the Denjoy–Carleman theorem.** Let `F 0, F 1, …` be functions on an
interval `s`, each the derivative of the one before, with `‖F n‖ ≤ C M n` for a log-convex
sequence `M`. If `∑ M (n + 1) ^ (-1 / (n + 1)) = ∞` and all the `F n` vanish at one point of `s`,
then `F 0` vanishes on `s`. The sum is taken in `ℝ≥0∞`, so that a bound `M (n + 1) = 0`
contributes the term `∞`. -/
theorem eqOn_zero_of_tsum_rpow_eq_top_of_hasDerivWithinAt {F : ℕ → ℝ → E} {M : ℕ → ℝ} {C : ℝ≥0}
    {s : Set ℝ} (hs : Convex ℝ s) (hF : ∀ n, ∀ t ∈ s, HasDerivWithinAt (F n) (F (n + 1) t) s t)
    (hM : ∀ n, ∀ t ∈ s, ‖F n t‖ ≤ C * M n) (hlog : ∀ n, M (n + 1) ^ 2 ≤ M n * M (n + 2))
    (hsum : ∑' n : ℕ, ENNReal.ofReal (M (n + 1)) ^ (-((n : ℝ) + 1)⁻¹) = ∞) {a : ℝ} (ha : a ∈ s)
    (h0 : ∀ n, F n a = 0) : EqOn (F 0) 0 s := by
  refine eqOn_zero_of_not_summable_div_of_hasDerivWithinAt hs hF hM hlog (fun hpos hS ↦ ?_) ha h0
  have hprod (n : ℕ) : ∏ k ∈ range n, ENNReal.ofReal (M k / M (k + 1)) =
      ENNReal.ofReal (M 0 / M n) := by
    rw [← ENNReal.ofReal_prod_of_nonneg fun k _ ↦ (div_pos (hpos k) (hpos (k + 1))).le]
    congr 1
    induction n with
    | zero => simp [(hpos 0).ne']
    | succ n ih => rw [prod_range_succ, ih, div_mul_div_cancel₀ (hpos n).ne']
  set c : ℝ≥0∞ := min 1 (ENNReal.ofReal (M 0))
  have hc : c ≠ 0 := by simp [c, hpos 0]
  have hterm (n : ℕ) : c * ENNReal.ofReal (M (n + 1)) ^ (-((n : ℝ) + 1)⁻¹) ≤
      (∏ k ∈ range (n + 1), ENNReal.ofReal (M k / M (k + 1))) ^ ((n : ℝ) + 1)⁻¹ := by
    have hn : (0 : ℝ) ≤ ((n : ℝ) + 1)⁻¹ := by positivity
    have hid : ENNReal.ofReal (M 0 / M (n + 1)) ^ ((n : ℝ) + 1)⁻¹ =
        ENNReal.ofReal (M 0) ^ ((n : ℝ) + 1)⁻¹ *
          ENNReal.ofReal (M (n + 1)) ^ (-((n : ℝ) + 1)⁻¹) := by
      simp only [ENNReal.ofReal_div_of_pos (hpos _), ENNReal.div_rpow_of_nonneg _ _ hn,
        ENNReal.rpow_neg, ← div_eq_mul_inv]
    rw [hprod, hid]
    gcongr
    calc c = c ^ (1 : ℝ) := (ENNReal.rpow_one c).symm
      _ ≤ c ^ ((n : ℝ) + 1)⁻¹ := ENNReal.rpow_le_rpow_of_exponent_ge (min_le_left _ _)
          (inv_le_one_of_one_le₀ (by linarith [n.cast_nonneg (α := ℝ)]))
      _ ≤ _ := ENNReal.rpow_le_rpow (min_le_right _ _) hn
  have htop := tsum_le_tsum hterm
  rw [ENNReal.tsum_mul_left, hsum, ENNReal.mul_top hc, top_le_iff] at htop
  refine (carleman_lt hS.tsum_ofReal_ne_top fun h ↦ ?_).ne_top htop
  simpa using (ENNReal.ofReal_pos.2 (div_pos (hpos 0) (hpos 1))).ne' (congrFun h 0)

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.NumberTheory.Harmonic.Bounds
import TauCeti.Algebra.Order.BigOperators.Sum.ByParts
import TauCeti.Analysis.Fourier.ZMod
import TauCeti.Analysis.SpecialFunctions.Complex.CircleAddChar
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Cosecant.CosineSum
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Sinc
import TauCeti.Data.ZMod.FinEquiv
import TauCeti.NumberTheory.Harmonic.Basic

/-!
# Interval sums of periodic functions with bounded mean-square Fourier coefficients

Let `f` be a function on `ZMod q` with values in the closed unit disc and sum zero. Its sums over
intervals are controlled by the mean squares of its Fourier coefficients over initial segments: if
`∑_{a=1}^m (‖𝓕 f a‖ ^ 2 + ‖𝓕 f (-a)‖ ^ 2) ≤ 2 q m` for all `m ≤ q / 2`, then every sum of `f` over
`N` consecutive residues is at most `(1 / (π √2)) √q (log q + 6) + √q`
(`ZMod.norm_sum_range_add_le_of_sum_norm_sq_dft_le`). No pointwise bound on the coefficients is
needed, so the estimate applies to functions whose coefficients have very different sizes, such as
imprimitive Dirichlet characters.

## The argument

The sum over an interval of length `N` is replaced by its average over the translates by `i - j`
with `0 ≤ i, j < H`, where `H` is about `√q`; this costs at most `2 H / 3`. By Fourier inversion
(`ZMod.sum_range_add_eq_inv_mul_sum_erase`) the average is a sum over the nonzero frequencies `a`
of `𝓕 f a` times a geometric sum of modulus `|sin (π a N / q)| / sin (π a / q)` times the Fejér
weight, which is at most `min (1, 1 / (H sin (π a / q)) ^ 2)`. The inequality between the
arithmetic and geometric means separates `‖𝓕 f a‖ ^ 2`, handled by the hypothesis and Abel's
inequality, from `sin² (π a N / q) = (1 - cos (2 π a N / q)) / 2`, whose cosine part is bounded
by `Real.neg_le_sum_cos_mul_inv_sin`. The mean value `1 / 2` of `sin²` is the source of the
factor `1 / √2` in the leading constant.

## References

* D. A. Frolenkov, K. Soundararajan, *A generalization of the Pólya–Vinogradov inequality*,
  Ramanujan J. 31 (2013), 271–279, Theorem 1.
-/

public section

open Finset
open scoped Real

namespace ZMod

variable {q : ℕ} [NeZero q]

/-- **Fourier expansion of an interval sum.** If `f` has sum zero over `ZMod q`, then its sum over
`N` consecutive residues is `q⁻¹` times the sum over the nonzero frequencies `a` of `𝓕 f a` times
the corresponding geometric sum. -/
theorem sum_range_add_eq_inv_mul_sum_erase {f : ZMod q → ℂ} (h₀ : ∑ x, f x = 0) (x : ZMod q)
    (N : ℕ) :
    ∑ j ∈ range N, f (x + j) = (q : ℂ)⁻¹ *
      ∑ a ∈ univ.erase (0 : ZMod q),
        (∑ j ∈ range N, stdAddChar (a * (x + (j : ZMod q)))) * 𝓕 f a := by
  have hi (y : ZMod q) : f y = (q : ℂ)⁻¹ *
      ∑ a ∈ univ.erase (0 : ZMod q), stdAddChar (a * y) * 𝓕 f a := by
    have h := congr_fun ((dft (N := q) (E := ℂ)).symm_apply_apply f) y
    rw [invDFT_apply] at h
    rw [← h, smul_eq_mul, ← sum_erase_add _ _ (mem_univ (0 : ZMod q))]
    simp only [dft_apply_zero, h₀, mul_zero, add_zero, smul_eq_mul]
  simp_rw [hi, ← mul_sum]
  rw [sum_comm]
  simp_rw [sum_mul]

/-! ### The frequencies -/

/-- The sine at the frequency `a`. -/
private noncomputable def freqSin (a : ZMod q) : ℝ := Real.sin (π * a.val / q)

private theorem freqSin_pos {a : ZMod q} (ha : a ≠ 0) : 0 < freqSin a := by
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hv : (0 : ℝ) < a.val := by exact_mod_cast Nat.pos_of_ne_zero (val_ne_zero a |>.mpr ha)
  refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
  rw [div_lt_iff₀ hq]
  exact mul_lt_mul_of_pos_left (by exact_mod_cast a.val_lt) Real.pi_pos

private theorem freqSin_neg (a : ZMod q) : freqSin (-a) = freqSin a := by
  have h (b : ZMod q) : freqSin b = ‖stdAddChar b - 1‖ / 2 := by
    rw [norm_stdAddChar_sub_one, freqSin]
    ring
  rw [h, h, AddChar.map_neg_eq_conj, ← map_one (starRingEnd ℂ), ← map_sub, Complex.norm_conj,
    map_one]

omit [NeZero q] in
private theorem freqSin_natCast {b : ℕ} (hb : b < q) :
    freqSin (b : ZMod q) = Real.sin (π * b / q) := by
  rw [freqSin, val_natCast_of_lt hb]

omit [NeZero q] in
private theorem natCast_ne_zero_of_le_half {b : ℕ} (hb₁ : 1 ≤ b) (hb₂ : b ≤ q / 2) :
    (b : ZMod q) ≠ 0 := by
  rw [Ne, natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt hb₁ (by omega)

/-- A nonnegative sum over the nonzero frequencies is at most the sum over `±b`, `b ≤ q / 2`. -/
private theorem sum_erase_zero_le {G : ZMod q → ℝ} (hG : ∀ a, 0 ≤ G a) :
    ∑ a ∈ univ.erase (0 : ZMod q), G a ≤ ∑ b ∈ Icc 1 (q / 2), (G b + G (-b)) := by
  classical
  have hinj : Set.InjOn (Nat.cast : ℕ → ZMod q) (Icc 1 (q / 2) : Finset ℕ) := by
    intro b hb c hc h
    simp only [coe_Icc, Set.mem_Icc] at hb hc
    have := congrArg val h
    rwa [val_natCast_of_lt (by omega), val_natCast_of_lt (by omega)] at this
  have hsub : univ.erase (0 : ZMod q) ⊆ (Icc 1 (q / 2)).image (Nat.cast : ℕ → ZMod q) ∪
      (Icc 1 (q / 2)).image fun b : ℕ ↦ -(b : ZMod q) := by
    intro a ha
    have ha₀ : a ≠ 0 := (mem_erase.mp ha).1
    have hv := Nat.pos_of_ne_zero ((val_ne_zero a).mpr ha₀)
    have hlt := a.val_lt
    simp only [mem_union, mem_image, mem_Icc]
    rcases le_or_gt a.val (q / 2) with h | h
    · exact .inl ⟨a.val, ⟨hv, h⟩, natCast_zmod_val a⟩
    · refine .inr ⟨q - a.val, ⟨by omega, by omega⟩, ?_⟩
      rw [Nat.cast_sub hlt.le, natCast_self, natCast_zmod_val, zero_sub, neg_neg]
  calc _ ≤ ∑ a ∈ (Icc 1 (q / 2)).image (Nat.cast : ℕ → ZMod q) ∪
        (Icc 1 (q / 2)).image (fun b : ℕ ↦ -(b : ZMod q)), G a :=
        sum_le_sum_of_subset_of_nonneg hsub fun a _ _ ↦ hG a
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_image hinj, ← sum_image (f := G) (g := fun b : ℕ ↦ -(b : ZMod q))
        fun b hb c hc h ↦ hinj hb hc (neg_injective h), ← sum_union_inter]
      exact le_add_of_nonneg_right (sum_nonneg fun a _ ↦ hG a)

/-! ### The Fejér weight -/

/-- The unnormalized Fejér weight `‖∑_{j < H} e(a j / q)‖ ^ 2`. -/
private noncomputable def fejerWeight (H : ℕ) (a : ZMod q) : ℝ :=
  ‖∑ j ∈ range H, stdAddChar (a * (0 + (j : ZMod q)))‖ ^ 2

private theorem fejerWeight_nonneg (H : ℕ) (a : ZMod q) : 0 ≤ fejerWeight H a := sq_nonneg _

private theorem fejerWeight_div_freqSin_nonneg (H : ℕ) (a : ZMod q) :
    0 ≤ fejerWeight H a / freqSin a := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [freqSin]
  · exact div_nonneg (fejerWeight_nonneg H a) (freqSin_pos ha).le

private theorem fejerWeight_eq_sum (H : ℕ) (a : ZMod q) :
    (fejerWeight H a : ℂ) =
      ∑ i ∈ range H, ∑ j ∈ range H, stdAddChar (a * ((i : ZMod q) - (j : ZMod q))) := by
  rw [fejerWeight, Complex.ofReal_pow, ← Complex.mul_conj', map_sum, sum_mul_sum]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul]
  congr 1
  ring

private theorem fejerWeight_neg (H : ℕ) (a : ZMod q) : fejerWeight H (-a) = fejerWeight H a := by
  rw [fejerWeight, ← Complex.norm_conj, map_sum, fejerWeight]
  simp only [← AddChar.map_neg_eq_conj, neg_mul, neg_neg]

/-- The antitone majorant of the Fejér weight over the sine, normalized by `H ^ 2`. -/
private noncomputable def majorant (q H b : ℕ) : ℝ :=
  min (Real.sin (π * b / q))⁻¹ ((Real.sin (π * b / q))⁻¹ ^ 3 / H ^ 2)

private theorem fejerWeight_div_freqSin_le {H b : ℕ} (hH : 0 < H) (hb : b ∈ Icc 1 (q / 2)) :
    fejerWeight H (b : ZMod q) / freqSin (b : ZMod q) ≤ H ^ 2 * majorant q H b := by
  obtain ⟨hb₁, hb₂⟩ := mem_Icc.mp hb
  have hbq : b < q := by omega
  have hb₀ := natCast_ne_zero_of_le_half hb₁ hb₂
  have hs := freqSin_pos hb₀
  have hP := norm_sum_range_stdAddChar_mul_add_le_min 0 (b : ZMod q) H hb₀
  have hH' : (0 : ℝ) < H := by exact_mod_cast hH
  rw [← freqSin] at hP
  obtain ⟨hP₁, hP₂⟩ := le_min_iff.mp hP
  rw [majorant, ← freqSin_natCast hbq, mul_min_of_nonneg _ _ (by positivity), div_eq_mul_inv,
    fejerWeight]
  refine le_min ?_ ?_
  · gcongr
  · calc _ ≤ (freqSin (b : ZMod q))⁻¹ ^ 2 * (freqSin (b : ZMod q))⁻¹ := by gcongr
      _ = _ := by field_simp

private theorem sin_pi_mul_div_pos {b : ℕ} (hb₁ : 1 ≤ b) (hb₂ : b ≤ q / 2) :
    0 < Real.sin (π * b / q) := by
  have hbq : b < q := by omega
  rw [← freqSin_natCast hbq]
  exact freqSin_pos (natCast_ne_zero_of_le_half hb₁ hb₂)

private theorem majorant_succ_le {H b : ℕ} (hb₁ : 1 ≤ b) (hb₂ : b + 1 ≤ q / 2) :
    majorant q H (b + 1) ≤ majorant q H b := by
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have h₀ := sin_pi_mul_div_pos (q := q) hb₁ (by omega)
  have h₁ : Real.sin (π * b / q) ≤ Real.sin (π * (b + 1 : ℕ) / q) := by
    refine Real.sin_le_sin_of_le_of_le_pi_div_two ?_ ?_ ?_
    · have : 0 ≤ π * b / q := by positivity
      linarith [Real.pi_pos]
    · rw [div_le_div_iff₀ hq two_pos, mul_assoc]
      have : (b + 1 : ℕ) * 2 ≤ q := by omega
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast this) Real.pi_pos.le
    · gcongr
      omega
  have h₂ : (Real.sin (π * (b + 1 : ℕ) / q))⁻¹ ≤ (Real.sin (π * b / q))⁻¹ := inv_anti₀ h₀ h₁
  have h₃ : 0 ≤ (Real.sin (π * (b + 1 : ℕ) / q))⁻¹ := inv_nonneg.mpr (h₀.le.trans h₁)
  unfold majorant
  gcongr

private theorem majorant_nonneg {H b : ℕ} (hb₁ : 1 ≤ b) (hb₂ : b ≤ q / 2) :
    0 ≤ majorant q H b := by
  have := sin_pi_mul_div_pos (q := q) hb₁ hb₂
  unfold majorant
  positivity

private theorem pi_mul_div_le_pi_div_two {b : ℕ} (hb : b ≤ q / 2) : π * b / q ≤ π / 2 := by
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  rw [div_le_div_iff₀ hq two_pos, mul_assoc]
  have : b * 2 ≤ q := by omega
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast this) Real.pi_pos.le

private theorem majorant_le_inv_add (H : ℕ) {b : ℕ} (hb₁ : 1 ≤ b) (hb₂ : b ≤ q / 2) :
    majorant q H b ≤ q / π * (b : ℝ)⁻¹ + π ^ 2 / 24 := by
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have _ : (0 : ℝ) < b := by exact_mod_cast hb₁
  refine (min_le_left _ _).trans
    ((Real.inv_sin_le_inv_add (by positivity) (pi_mul_div_le_pi_div_two hb₂)).trans_eq ?_)
  field_simp

private theorem majorant_le_inv_sq {H b : ℕ} (hH : 0 < H) (hbH : H < b) (hb₂ : b ≤ q / 2) :
    majorant q H b ≤ q ^ 3 / (8 * H ^ 3) * ((b : ℝ) ^ 2)⁻¹ := by
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have _ : (0 : ℝ) < H := by exact_mod_cast hH
  have hb₀ : (0 : ℝ) < b := by exact_mod_cast hH.trans hbH
  have hjordan : 2 * b / q ≤ Real.sin (π * b / q) := by
    refine (Eq.le ?_).trans (Real.mul_le_sin (by positivity) (pi_mul_div_le_pi_div_two hb₂))
    field_simp
  have hsin : 0 ≤ (Real.sin (π * b / q))⁻¹ :=
    inv_nonneg.mpr ((by positivity : (0 : ℝ) ≤ 2 * b / q).trans hjordan)
  calc majorant q H b ≤ (Real.sin (π * b / q))⁻¹ ^ 3 / H ^ 2 := min_le_right _ _
    _ ≤ (2 * b / q : ℝ)⁻¹ ^ 3 / H ^ 2 := by gcongr
    _ = q ^ 3 / (8 * H ^ 2) * (((b : ℝ) ^ 2)⁻¹ * (b : ℝ)⁻¹) := by field_simp; norm_num
    _ ≤ q ^ 3 / (8 * H ^ 2) * (((b : ℝ) ^ 2)⁻¹ * (H : ℝ)⁻¹) := by gcongr
    _ = _ := by field_simp

/-- The sum of the majorant over `1 ≤ b ≤ q / 2`, split at `H`. -/
private theorem sum_majorant_le {H : ℕ} (hH : q ≤ H ^ 2) :
    ∑ b ∈ Icc 1 (q / 2), majorant q H b ≤
      q / π * (1 + Real.log H) + π ^ 2 / 24 * H + q / 8 := by
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hH₀ : 0 < H := by
    refine Nat.pos_of_ne_zero ?_
    rintro rfl
    exact NeZero.ne q (by simpa using hH)
  have _ : (0 : ℝ) < H := by exact_mod_cast hH₀
  have hHq : (q : ℝ) ≤ H ^ 2 := by exact_mod_cast hH
  let g (b : ℕ) : ℝ := q / π * (b : ℝ)⁻¹ + π ^ 2 / 24
  let t (b : ℕ) : ℝ := q ^ 3 / (8 * H ^ 3) * ((b : ℝ) ^ 2)⁻¹
  have hg₀ (b : ℕ) : 0 ≤ g b := by positivity
  have ht₀ (b : ℕ) : 0 ≤ t b := by positivity
  calc ∑ b ∈ Icc 1 (q / 2), majorant q H b
      ≤ ∑ b ∈ Icc 1 (q / 2), ((if b ≤ H then g b else 0) + if H < b then t b else 0) := by
        refine sum_le_sum fun b hb ↦ ?_
        obtain ⟨hb₁, hb₂⟩ := mem_Icc.mp hb
        rcases le_or_gt b H with h | h
        · simpa [h, h.not_gt] using majorant_le_inv_add H hb₁ hb₂
        · simpa [h, h.not_ge] using majorant_le_inv_sq hH₀ h hb₂
    _ ≤ ∑ b ∈ Ioc 0 H, g b + ∑ b ∈ Ioc H (max H (q / 2)), t b := by
        rw [sum_add_distrib, ← sum_filter, ← sum_filter]
        refine add_le_add (sum_le_sum_of_subset_of_nonneg ?_ fun b _ _ ↦ hg₀ b)
          (sum_le_sum_of_subset_of_nonneg ?_ fun b _ _ ↦ ht₀ b)
        all_goals
          intro b hb
          simp only [mem_filter, mem_Icc, mem_Ioc, le_max_iff] at hb ⊢
          omega
    _ ≤ (q / π * (1 + Real.log H) + π ^ 2 / 24 * H) + q ^ 3 / (8 * H ^ 3) * (H : ℝ)⁻¹ := by
        refine add_le_add ?_ ?_
        · rw [sum_add_distrib, ← mul_sum, ← TauCeti.cast_harmonic_eq_sum_Ioc, sum_const,
            Nat.card_Ioc, nsmul_eq_mul, Nat.sub_zero, mul_comm (H : ℝ)]
          gcongr
          exact harmonic_le_one_add_log H
        · rw [← mul_sum]
          gcongr
          exact (sum_Ioc_inv_sq_le_sub hH₀.ne' (le_max_left _ _)).trans
            (sub_le_self _ (by positivity))
    _ ≤ _ := by
        gcongr
        rw [← div_eq_mul_inv, div_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        calc (q : ℝ) ^ 3 * 8 = 8 * q * (q * q) := by ring
          _ ≤ 8 * q * (H ^ 2 * H ^ 2) := by gcongr
          _ = _ := by ring

/-! ### The two weighted sums -/

/-- The mean-square part: Abel's inequality against the antitone majorant. -/
private theorem sum_norm_sq_dft_mul_le {F : ZMod q → ℂ}
    (hF : ∀ m ≤ q / 2, ∑ a ∈ Icc 1 m, (‖F (a : ℕ)‖ ^ 2 + ‖F (-(a : ℕ))‖ ^ 2) ≤ 2 * q * m)
    {H : ℕ} (hH : 0 < H) :
    ∑ a ∈ univ.erase (0 : ZMod q), ‖F a‖ ^ 2 * (fejerWeight H a / freqSin a) ≤
      H ^ 2 * (2 * q * ∑ b ∈ Icc 1 (q / 2), majorant q H b) := by
  refine (sum_erase_zero_le fun a ↦
    mul_nonneg (sq_nonneg _) (fejerWeight_div_freqSin_nonneg H a)).trans ?_
  calc _ ≤ ∑ b ∈ Icc 1 (q / 2), H ^ 2 * (majorant q H b * (‖F b‖ ^ 2 + ‖F (-b)‖ ^ 2)) := by
        refine sum_le_sum fun b hb ↦ ?_
        rw [fejerWeight_neg, freqSin_neg, ← add_mul, mul_comm (majorant q H b), mul_left_comm]
        exact mul_le_mul_of_nonneg_left (fejerWeight_div_freqSin_le hH hb) (by positivity)
    _ ≤ _ := by
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rcases Nat.eq_zero_or_pos (q / 2) with hq | hq
      · simp [hq]
      have hshift (h : ℕ → ℝ) (m : ℕ) : ∑ b ∈ Icc 1 m, h b = ∑ i ∈ range m, h (1 + i) := by
        rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
      rw [hshift, hshift, mul_sum]
      have h := TauCeti.sum_range_smul_le_sum_range_smul
        (f := fun i ↦ ‖F ((1 + i : ℕ) : ZMod q)‖ ^ 2 + ‖F (-((1 + i : ℕ) : ZMod q))‖ ^ 2)
        (g := fun _ ↦ (2 * q : ℝ)) (w := fun i ↦ majorant q H (1 + i)) (N := q / 2)
        (fun k hk ↦ by
          rw [← hshift fun b ↦ ‖F (b : ZMod q)‖ ^ 2 + ‖F (-(b : ZMod q))‖ ^ 2, sum_const,
            card_range, nsmul_eq_mul, mul_comm (k : ℝ)]
          exact hF k hk)
        (fun i hi ↦ majorant_succ_le (b := 1 + i) (by omega) (by omega))
        (majorant_nonneg (b := 1 + (q / 2 - 1)) (by omega) (by omega))
      simpa only [smul_eq_mul, mul_comm (2 * (q : ℝ))] using h

/-- The cosine sum against the cosecant, over the nonzero frequencies. -/
private theorem neg_le_sum_re_stdAddChar_div (n : ℤ) :
    -(2 * q / π * (Real.log 2 + 3 / 2)) ≤
      ∑ a ∈ univ.erase (0 : ZMod q), (stdAddChar (a * (n : ZMod q)) : ℂ).re / freqSin a := by
  let g (b : ℕ) : ℝ := Real.cos (2 * π * b * n / q) * (Real.sin (π * b / q))⁻¹
  have hg : g 0 = 0 := by simp [g]
  refine (Real.neg_le_sum_cos_mul_inv_sin n).trans_eq ?_
  calc ∑ b ∈ Ico 1 q, g b = ∑ b ∈ range q, g b := by
        rw [sum_range_eq_add_Ico _ (NeZero.pos q), hg, zero_add]
    _ = ∑ a : ZMod q, g a.val := (sum_val_eq_sum_range g).symm
    _ = ∑ a ∈ univ.erase (0 : ZMod q), g a.val := by
        rw [← sum_erase_add _ _ (mem_univ (0 : ZMod q)), val_zero, hg, add_zero]
    _ = _ := by
        refine sum_congr rfl fun a _ ↦ ?_
        rw [stdAddChar_mul_intCast, Real.fourierChar_apply, Complex.exp_ofReal_mul_I_re,
          div_eq_mul_inv, freqSin]
        simp only [g]
        congr 2
        ring

/-- The part with `sin²`, written as `(1 - cos) / 2`. -/
private theorem sum_one_sub_re_mul_le {H : ℕ} (hH : 0 < H) (N : ℕ) :
    ∑ a ∈ univ.erase (0 : ZMod q),
        (1 - (stdAddChar (a * (N : ZMod q)) : ℂ).re) * (fejerWeight H a / freqSin a) ≤
      H ^ 2 * (2 * ∑ b ∈ Icc 1 (q / 2), majorant q H b +
        2 * q / π * (Real.log 2 + 3 / 2)) := by
  have hmain : ∑ a ∈ univ.erase (0 : ZMod q), fejerWeight H a / freqSin a ≤
      H ^ 2 * (2 * ∑ b ∈ Icc 1 (q / 2), majorant q H b) := by
    refine (sum_erase_zero_le (fejerWeight_div_freqSin_nonneg H)).trans ?_
    rw [mul_sum, mul_sum]
    refine sum_le_sum fun b hb ↦ ?_
    rw [fejerWeight_neg, freqSin_neg]
    linarith [fejerWeight_div_freqSin_le hH hb]
  -- Expanding the Fejér weight turns the cosine part into an average of shifted cosine sums.
  have hcos : -(H ^ 2 * (2 * q / π * (Real.log 2 + 3 / 2))) ≤
      ∑ a ∈ univ.erase (0 : ZMod q),
        (stdAddChar (a * (N : ZMod q)) : ℂ).re * (fejerWeight H a / freqSin a) := by
    have hexp (a : ZMod q) :
        (stdAddChar (a * (N : ZMod q)) : ℂ).re * (fejerWeight H a / freqSin a) =
          ∑ i ∈ range H, ∑ j ∈ range H,
            (stdAddChar (a * ((N + i - j : ℤ) : ZMod q)) : ℂ).re / freqSin a := by
      rw [← mul_div_assoc, ← Complex.re_mul_ofReal, fejerWeight_eq_sum]
      simp_rw [← sum_div, ← Complex.re_sum, mul_sum, ← AddChar.map_add_eq_mul]
      congr 2
      refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
      push_cast
      ring_nf
    simp_rw [hexp]
    rw [sum_comm]
    simp_rw [sum_comm (s := univ.erase (0 : ZMod q))]
    calc _ = ∑ _i ∈ range H, ∑ _j ∈ range H, -(2 * q / π * (Real.log 2 + 3 / 2)) := by
          simp only [sum_const, card_range, nsmul_eq_mul]
          ring
      _ ≤ _ := sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ neg_le_sum_re_stdAddChar_div _
  simp_rw [sub_mul, one_mul]
  rw [sum_sub_distrib]
  linarith

/-- The interval geometric sum at a nonzero frequency: its squared modulus is
`(1 - cos (2 π a N / q)) / (2 sin² (π a / q))`. -/
private theorem norm_sq_geom_sum {a : ZMod q} (ha : a ≠ 0) (x : ZMod q) (N : ℕ) :
    ‖∑ j ∈ range N, stdAddChar (a * (x + (j : ZMod q)))‖ ^ 2 =
      (1 - (stdAddChar (a * (N : ZMod q)) : ℂ).re) / (2 * freqSin a ^ 2) := by
  have hs := freqSin_pos ha
  have hchord : ‖stdAddChar a - 1‖ = 2 * freqSin a := norm_stdAddChar_sub_one a
  have hgeom : (∑ j ∈ range N, stdAddChar (a * (x + (j : ZMod q)))) * (stdAddChar a - 1) =
      stdAddChar (a * x) * (stdAddChar (a * (N : ZMod q)) - 1) := by
    have hpow (j : ℕ) : stdAddChar (a * (j : ZMod q)) = stdAddChar a ^ j := by
      rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_comm]
    simp_rw [mul_add, AddChar.map_add_eq_mul, ← mul_sum, hpow, mul_assoc, geom_sum_mul]
  have hnorm := congrArg (‖·‖ ^ 2) hgeom
  simp only [norm_mul, AddChar.norm_apply, one_mul, hchord] at hnorm
  have hunit : ‖stdAddChar (a * (N : ZMod q)) - 1‖ ^ 2 =
      2 * (1 - (stdAddChar (a * (N : ZMod q)) : ℂ).re) := by
    have h₁ : Complex.normSq (stdAddChar (a * (N : ZMod q))) = 1 := by
      rw [Complex.normSq_eq_norm_sq, AddChar.norm_apply, one_pow]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, h₁]
    simp
    ring
  rw [hunit] at hnorm
  rw [eq_div_iff (by positivity)]
  linear_combination hnorm / 2

/-! ### Averaging over translates -/

omit [NeZero q] in
private theorem norm_sum_range_add_le_length {f : ZMod q → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) (x : ZMod q)
    (N : ℕ) : ‖∑ j ∈ range N, f (x + j)‖ ≤ N := by
  simpa using norm_sum_le_of_le (range N) fun j _ ↦ hf (x + j)

omit [NeZero q] in
private theorem sum_range_add_split (f : ZMod q → ℂ) (x : ZMod q) (k l : ℕ) :
    ∑ j ∈ range (k + l), f (x + j) =
      ∑ j ∈ range k, f (x + j) + ∑ j ∈ range l, f (x + k + j) := by
  simpa only [Nat.cast_add, add_assoc] using sum_range_add (fun j ↦ f (x + (j : ℕ))) k l

omit [NeZero q] in
/-- Translating an interval by `k` steps changes the sum by at most `2 k`. -/
private theorem norm_sum_range_add_sub_le {f : ZMod q → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) (x : ZMod q)
    (N k : ℕ) :
    ‖∑ j ∈ range N, f (x + j) - ∑ j ∈ range N, f (x + k + j)‖ ≤ 2 * k := by
  have hsplit : ∑ j ∈ range N, f (x + j) + ∑ j ∈ range k, f (x + N + j) =
      ∑ j ∈ range k, f (x + j) + ∑ j ∈ range N, f (x + k + j) := by
    rw [← sum_range_add_split, ← sum_range_add_split, add_comm]
  have hdiff : ∑ j ∈ range N, f (x + j) - ∑ j ∈ range N, f (x + k + j) =
      ∑ j ∈ range k, f (x + j) - ∑ j ∈ range k, f (x + N + j) :=
    sub_eq_sub_iff_add_eq_add.mpr hsplit
  rw [hdiff, two_mul]
  exact (norm_sub_le _ _).trans
    (add_le_add (norm_sum_range_add_le_length hf _ _) (norm_sum_range_add_le_length hf _ _))

private theorem sum_sum_abs_sub_le (H : ℕ) :
    ∑ i ∈ range H, ∑ j ∈ range H, |(i : ℝ) - j| ≤ H ^ 3 / 3 := by
  induction H with
  | zero => simp
  | succ H ih =>
    have hrow : ∑ j ∈ range H, |(H : ℝ) - j| = H * (H + 1) / 2 := by
      have hterm : ∀ j ∈ range H, |(H : ℝ) - j| = H - j := fun j hj ↦
        abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast (mem_range.mp hj).le))
      have hsum : ∑ j ∈ range H, (j : ℝ) = H * (H - 1) / 2 := by
        have h := congrArg (Nat.cast : ℕ → ℝ) (sum_range_id_mul_two H)
        rw [Nat.cast_mul, Nat.cast_sum, Nat.cast_mul, Nat.cast_two] at h
        rcases Nat.eq_zero_or_pos H with rfl | hH
        · simp
        · rw [Nat.cast_sub hH, Nat.cast_one] at h
          linarith
      rw [sum_congr rfl hterm, sum_sub_distrib, hsum, sum_const, card_range, nsmul_eq_mul]
      ring
    have hcol : ∑ i ∈ range H, |(i : ℝ) - H| = H * (H + 1) / 2 := by
      simp_rw [abs_sub_comm _ (H : ℝ), hrow]
    simp_rw [sum_range_succ, sum_add_distrib]
    rw [hrow, hcol, sub_self, abs_zero]
    push_cast
    linarith

omit [NeZero q] in
/-- The average over the translates by `i - j`, `0 ≤ i, j < H`, is within `2 H / 3`. -/
private theorem norm_sq_mul_sub_sum_le {f : ZMod q → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) (x : ZMod q)
    (N H : ℕ) :
    ‖(H : ℂ) ^ 2 * ∑ j ∈ range N, f (x + j) -
      ∑ i ∈ range H, ∑ k ∈ range H, ∑ j ∈ range N, f (x + (i - k) + j)‖ ≤ H ^ 2 * (2 * H / 3) := by
  have hterm (i k : ℕ) : ‖∑ j ∈ range N, f (x + j) - ∑ j ∈ range N, f (x + (i - k) + j)‖ ≤
      2 * |(i : ℝ) - k| := by
    rcases le_total k i with h | h
    · have := norm_sum_range_add_sub_le hf x N (i - k)
      rwa [Nat.cast_sub h, Nat.cast_sub h, ← abs_of_nonneg (sub_nonneg.mpr
        (Nat.cast_le (α := ℝ).mpr h))] at this
    · have := norm_sum_range_add_sub_le hf (x + (i - k)) N (k - i)
      rw [Nat.cast_sub h, Nat.cast_sub h, add_assoc x, sub_add_sub_cancel, sub_self, add_zero,
        ← abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le (α := ℝ).mpr h)), abs_sub_comm,
        norm_sub_rev] at this
      exact this
  have hconst : (H : ℂ) ^ 2 * ∑ j ∈ range N, f (x + j) =
      ∑ _i ∈ range H, ∑ _k ∈ range H, ∑ j ∈ range N, f (x + j) := by
    simp only [sum_const, card_range, nsmul_eq_mul]
    ring
  rw [hconst]
  simp_rw [← sum_sub_distrib (s := range H)]
  calc _ ≤ ∑ i ∈ range H, ∑ k ∈ range H, 2 * |(i : ℝ) - k| :=
        norm_sum_le_of_le _ fun i _ ↦ norm_sum_le_of_le _ fun k _ ↦ hterm i k
    _ = 2 * ∑ i ∈ range H, ∑ k ∈ range H, |(i : ℝ) - k| := by simp_rw [mul_sum]
    _ ≤ 2 * (H ^ 3 / 3) := by gcongr; exact sum_sum_abs_sub_le H
    _ = _ := by ring

/-- Fourier expansion of the sum over translates, with the Fejér weight. -/
private theorem sum_translates_eq {f : ZMod q → ℂ} (h₀ : ∑ x, f x = 0) (x : ZMod q) (N H : ℕ) :
    ∑ i ∈ range H, ∑ k ∈ range H, ∑ j ∈ range N, f (x + (i - k) + j) =
      (q : ℂ)⁻¹ * ∑ a ∈ univ.erase (0 : ZMod q),
        (∑ j ∈ range N, stdAddChar (a * (x + (j : ZMod q)))) * fejerWeight H a * 𝓕 f a := by
  simp_rw [sum_range_add_eq_inv_mul_sum_erase h₀, ← mul_sum]
  congr 1
  simp_rw [sum_comm (t := univ.erase (0 : ZMod q))]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [fejerWeight_eq_sum, mul_sum, sum_mul]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [mul_sum, sum_mul]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [sum_mul (range N) _ (stdAddChar _)]
  congr 1
  refine sum_congr rfl fun j _ ↦ ?_
  rw [← AddChar.map_add_eq_mul]
  congr 1
  ring

/-- The averaged sum, bounded by the two weighted sums. -/
private theorem norm_sum_translates_le {f : ZMod q → ℂ} (h₀ : ∑ x, f x = 0)
    (hF : ∀ m ≤ q / 2, ∑ a ∈ Icc 1 m, (‖𝓕 f (a : ℕ)‖ ^ 2 + ‖𝓕 f (-(a : ℕ))‖ ^ 2) ≤ 2 * q * m)
    (x : ZMod q) (N : ℕ) {H : ℕ} (hH : 0 < H) :
    ‖∑ i ∈ range H, ∑ k ∈ range H, ∑ j ∈ range N, f (x + (i - k) + j)‖ ≤
      H ^ 2 * (√(2 * q) / q * (∑ b ∈ Icc 1 (q / 2), majorant q H b +
        q / (2 * π) * (Real.log 2 + 3 / 2))) := by
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  let D (a : ZMod q) : ℂ := ∑ j ∈ range N, stdAddChar (a * (x + (j : ZMod q)))
  set r := √(2 * q)
  have hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hr₂ : r ^ 2 = 2 * q := Real.sq_sqrt (by positivity)
  -- The inequality between the arithmetic and geometric means at each frequency.
  have hterm : ∀ a ∈ univ.erase (0 : ZMod q), ‖D a * fejerWeight H a * 𝓕 f a‖ ≤
      (2 * r)⁻¹ * (‖𝓕 f a‖ ^ 2 * (fejerWeight H a / freqSin a)) +
        r / 4 * ((1 - (stdAddChar (a * (N : ZMod q)) : ℂ).re) *
          (fejerWeight H a / freqSin a)) := by
    intro a ha
    have hs := freqSin_pos (mem_erase.mp ha).1
    have hP := fejerWeight_nonneg H a
    have hD : 1 - (stdAddChar (a * (N : ZMod q)) : ℂ).re = ‖D a‖ ^ 2 * (2 * freqSin a ^ 2) := by
      rw [norm_sq_geom_sum (mem_erase.mp ha).1, div_mul_cancel₀ _ (by positivity)]
    rw [hD, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hP]
    have hsq : 0 ≤ fejerWeight H a / (2 * r * freqSin a) *
        (‖𝓕 f a‖ - r * freqSin a * ‖D a‖) ^ 2 := by positivity
    refine sub_nonneg.mp (hsq.trans_eq ?_)
    field_simp
    ring
  rw [sum_translates_eq h₀, norm_mul, norm_inv, Complex.norm_natCast]
  calc _ ≤ (q : ℝ)⁻¹ * ((2 * r)⁻¹ * (H ^ 2 * (2 * q * ∑ b ∈ Icc 1 (q / 2), majorant q H b)) +
        r / 4 * (H ^ 2 * (2 * ∑ b ∈ Icc 1 (q / 2), majorant q H b +
          2 * q / π * (Real.log 2 + 3 / 2)))) := by
        gcongr
        refine (norm_sum_le_of_le _ hterm).trans ?_
        rw [sum_add_distrib, ← mul_sum, ← mul_sum]
        gcongr
        · exact sum_norm_sq_dft_mul_le hF hH
        · exact sum_one_sub_re_mul_le hH N
    _ = _ := by
        field_simp
        rw [hr₂]
        ring

/-- A sum over consecutive residues of a function bounded by `1` with sum zero is at most half the
period. -/
private theorem norm_sum_range_add_le_half {f : ZMod q → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1)
    (h₀ : ∑ x, f x = 0) (x : ZMod q) (N : ℕ) :
    ‖∑ j ∈ range N, f (x + j)‖ ≤ q / 2 := by
  have hfull (y : ZMod q) : ∑ j ∈ range q, f (y + j) = 0 := by
    rw [← sum_val_eq_sum_range (fun j ↦ f (y + j))]
    simp only [natCast_zmod_val]
    rw [← h₀]
    exact Equiv.sum_comp (Equiv.addLeft y) f
  -- Remove whole periods, then compare with the complementary interval.
  have hper : Function.Periodic (fun k ↦ ∑ j ∈ range k, f (x + j)) q := fun k ↦ by
    simp only [sum_range_add_split, hfull, add_zero]
  rw [← hper.map_mod_nat N]
  have hr := Nat.mod_lt N (NeZero.pos q)
  set r := N % q
  rcases le_total (2 * r) q with h | h
  · have : (2 * r : ℝ) ≤ q := by exact_mod_cast h
    exact (norm_sum_range_add_le_length hf x r).trans (by linarith)
  · have hcompl := sum_range_add_split f x r (q - r)
    rw [Nat.add_sub_cancel' hr.le, hfull] at hcompl
    rw [eq_neg_of_add_eq_zero_left hcompl.symm, norm_neg]
    refine (norm_sum_range_add_le_length hf _ _).trans ?_
    have : (q : ℝ) ≤ 2 * r := by exact_mod_cast h
    rw [Nat.cast_sub hr.le]
    linarith

private theorem half_le_of_le {q : ℕ} (hq₀ : 0 < q) (hq : q ≤ 36) :
    (q / 2 : ℝ) ≤ 1 / (π * √2) * √q * (Real.log q + 6) + √q := by
  have hq₁ : (1 : ℝ) ≤ q := by exact_mod_cast hq₀
  have hy : 0 < √(q : ℝ) := Real.sqrt_pos.mpr (by linarith)
  have hconst : 0.225 ≤ 1 / (π * √2) := by
    rw [le_div_iff₀ (by positivity)]
    have h₂ : √2 ≤ 1.4143 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    calc 0.225 * (π * √2) ≤ 0.225 * (3.1416 * 1.4143) := by gcongr; exact Real.pi_lt_d4.le
      _ ≤ 1 := by norm_num
  have hlog₀ := Real.log_nonneg hq₁
  have key : √q / 2 ≤ 0.225 * (Real.log q + 6) + 1 := by
    rcases le_or_gt q 20 with h | h
    · have : √(q : ℝ) ≤ 4.5 := Real.sqrt_le_iff.mpr
        ⟨by norm_num, (Nat.cast_le (α := ℝ).mpr h).trans (by norm_num)⟩
      linarith
    · have h₆ : √(q : ℝ) ≤ 6 := Real.sqrt_le_iff.mpr
        ⟨by norm_num, (Nat.cast_le (α := ℝ).mpr hq).trans (by norm_num)⟩
      have h₃ : 3 ≤ Real.log q := by
        rw [Real.le_log_iff_exp_le (by linarith)]
        calc Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_natCast_mul]; norm_num
          _ ≤ 2.7182818286 ^ 3 := by gcongr; exact Real.exp_one_lt_d9.le
          _ ≤ (21 : ℕ) := by norm_num
          _ ≤ q := by exact_mod_cast h
      linarith
  calc (q / 2 : ℝ) = √q * (√q / 2) := by
        rw [← mul_div_assoc, Real.mul_self_sqrt (by linarith)]
    _ ≤ √q * (1 / (π * √2) * (Real.log q + 6) + 1) := by
        refine mul_le_mul_of_nonneg_left (key.trans ?_) hy.le
        gcongr
    _ = _ := by ring

private theorem numerical_bound {q H : ℕ} (hq : 36 < q) (hH : (H : ℝ) ≤ √q + 1) (hH₀ : 0 < H) :
    q / π * (1 + Real.log H) + π ^ 2 / 24 * H + q / 8 +
      q / (2 * π) * (Real.log 2 + 3 / 2) ≤ q / (2 * π) * (Real.log q + 6) := by
  have hq' : (37 : ℝ) ≤ q := by exact_mod_cast hq
  have hq₀ : (0 : ℝ) < q := by linarith
  have hH' : (0 : ℝ) < H := by exact_mod_cast hH₀
  set y := √(q : ℝ)
  have hy : 6.08 ≤ y := Real.le_sqrt_of_sq_le (by linarith)
  have hy₀ : 0 < y := by linarith
  have hy₂ : y ^ 2 = q := Real.sq_sqrt hq₀.le
  have hinv : y⁻¹ ≤ 0.1645 := (inv_anti₀ (by norm_num) hy).trans (by norm_num)
  have hlogH : 2 * Real.log H ≤ Real.log q + 2 * y⁻¹ := by
    have h₁ : Real.log H ≤ Real.log y + Real.log (1 + y⁻¹) := by
      rw [← Real.log_mul hy₀.ne' (by positivity), mul_add, mul_one, mul_inv_cancel₀ hy₀.ne']
      exact Real.log_le_log hH' hH
    have h₂ : Real.log (1 + y⁻¹) ≤ y⁻¹ := by
      linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + y⁻¹ by positivity)]
    have h₃ : Real.log q = 2 * Real.log y := by rw [← hy₂, Real.log_pow]; norm_num
    linarith
  have hHq : H / (q : ℝ) ≤ 0.1916 := by
    calc H / (q : ℝ) ≤ (y + 1) / y ^ 2 := by rw [hy₂]; gcongr
      _ = y⁻¹ + y⁻¹ ^ 2 := by field_simp
      _ ≤ 0.1645 + 0.1645 ^ 2 := by gcongr
      _ ≤ 0.1916 := by norm_num
  have hπ₃ : π ^ 3 / 12 * (H / q) ≤ 3.1416 ^ 3 / 12 * 0.1916 := by
    gcongr
    exact Real.pi_lt_d4.le
  have hsum : 2 * (1 + Real.log H) + π ^ 3 / 12 * (H / q) + π / 4 + (Real.log 2 + 3 / 2) ≤
      Real.log q + 6 := by
    norm_num at hπ₃ hinv
    linarith [Real.pi_lt_d4, Real.log_two_lt_d9]
  calc _ = q / (2 * π) *
        (2 * (1 + Real.log H) + π ^ 3 / 12 * (H / q) + π / 4 + (Real.log 2 + 3 / 2)) := by
        field_simp
        ring
    _ ≤ _ := by gcongr

/-- **Frolenkov–Soundararajan's bound for periodic functions.** Let `f : ZMod q → ℂ` be bounded by
`1` and have sum zero, and suppose that its Fourier coefficients satisfy
`∑_{a=1}^m (‖𝓕 f a‖ ^ 2 + ‖𝓕 f (-a)‖ ^ 2) ≤ 2 q m` for all `m ≤ q / 2`. Then every sum of `f` over
consecutive residues has norm at most `(1 / (π √2)) √q (log q + 6) + √q`. -/
theorem norm_sum_range_add_le_of_sum_norm_sq_dft_le {f : ZMod q → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1)
    (h₀ : ∑ x, f x = 0)
    (hF : ∀ m ≤ q / 2, ∑ a ∈ Icc 1 m, (‖𝓕 f (a : ℕ)‖ ^ 2 + ‖𝓕 f (-(a : ℕ))‖ ^ 2) ≤ 2 * q * m)
    (x : ZMod q) (N : ℕ) :
    ‖∑ j ∈ range N, f (x + j)‖ ≤ 1 / (π * √2) * √q * (Real.log q + 6) + √q := by
  rcases le_or_gt q 36 with hq | hq
  · exact (norm_sum_range_add_le_half hf h₀ x N).trans (half_le_of_le (NeZero.pos q) hq)
  have hq₀ : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have _ : 0 < √(q : ℝ) := Real.sqrt_pos.mpr hq₀
  have hy : 2 ≤ √(q : ℝ) := Real.le_sqrt_of_sq_le <| by
    have : (36 : ℝ) < q := by exact_mod_cast hq
    linarith
  -- Average over translates of length `H = ⌊√q⌋ + 1`.
  let H := q.sqrt + 1
  have hH₀ : 0 < H := Nat.succ_pos _
  have _ : (0 : ℝ) < H := by exact_mod_cast hH₀
  have hHy : (H : ℝ) ≤ √q + 1 := by
    simpa only [H, Nat.cast_add, Nat.cast_one] using add_le_add_left (Real.nat_sqrt_le_real_sqrt) 1
  have hqH : q ≤ H ^ 2 := (Nat.lt_succ_sqrt' q).le
  have hfreq : √(2 * q) / q * (∑ b ∈ Icc 1 (q / 2), majorant q H b +
      q / (2 * π) * (Real.log 2 + 3 / 2)) ≤ 1 / (π * √2) * √q * (Real.log q + 6) := by
    calc _ ≤ √(2 * q) / q * (q / (2 * π) * (Real.log q + 6)) := by
          gcongr
          exact (add_le_add_left (sum_majorant_le hqH) _).trans (numerical_bound hq hHy hH₀)
      _ = _ := by
          rw [Real.sqrt_mul zero_le_two]
          field_simp
          rw [Real.sq_sqrt zero_le_two]
  have h₁ := norm_sq_mul_sub_sum_le hf x N H
  have h₂ := norm_sum_translates_le h₀ hF x N hH₀
  have h₃ := (norm_le_norm_add_norm_sub' _ _).trans (add_le_add h₂ h₁)
  rw [norm_mul, norm_pow, Complex.norm_natCast, ← mul_add] at h₃
  have h₄ := le_of_mul_le_mul_left h₃ (by positivity)
  linarith

end ZMod

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ExponentialSum.Interval
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Cotangent.Bounds
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Cotangent.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv

/-!
# The sharp Kusmin–Landau inequality

A real phase with monotone successive differences in `[θ, 1 - θ]`, where `0 < θ ≤ 1/2`,
has exponential sum of modulus at most `cot (π θ / 2)`. The bound is independent of the
number of terms. Applying the mean value theorem gives the same estimate for a phase
with monotone derivative separated from the integers.

The reciprocal of `1 - e(t)` has constant real part `1/2` and imaginary part `cot (π t)/2`.
Summation by parts therefore bounds its variation by its endpoint difference. Keeping
the endpoint norms gives Landau's sharp constant, including the case `θ = 1/2`.

## References

* J. Arias de Reyna, *Explicit van der Corput's d-th derivative estimate*,
  arXiv:2407.02094v1, Lemma 1 and Remark 2.
* E. Landau, *Über eine trigonometrische Summe*, Nachrichten von der Gesellschaft der
  Wissenschaften zu Göttingen, Mathematisch-Physikalische Klasse (1928), 21–24.
-/

public section

noncomputable section

open Finset Complex
open scoped Real

namespace TauCeti

private theorem inverse_one_sub_expTwoPiI {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    (1 - expTwoPiI t)⁻¹ = 1 / 2 + (Real.cot (Real.pi * t) : ℂ) * I / 2 := by
  have hs : Real.sin (Real.pi * t) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])).ne'
  have he : 1 - expTwoPiI t ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_sub_rev, norm_expTwoPiI_sub_one]
    positivity
  have hc := Complex.cot_pi_eq_exp_ratio (t : ℂ)
  rw [← Complex.ofReal_mul, ← Complex.ofReal_cot, ← expTwoPiI_def] at hc
  field_simp [he] at hc ⊢
  linear_combination -hc

private theorem norm_inverse_one_sub_expTwoPiI {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    ‖(1 - expTwoPiI t)⁻¹‖ = 1 / (2 * Real.sin (Real.pi * t)) := by
  rw [norm_inv, norm_sub_rev, norm_expTwoPiI_sub_one, abs_of_pos
    (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])), one_div]

private theorem norm_one_sub_inverse_one_sub_expTwoPiI {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    ‖1 - (1 - expTwoPiI t)⁻¹‖ = 1 / (2 * Real.sin (Real.pi * t)) := by
  have he : 1 - expTwoPiI t ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_sub_rev, norm_expTwoPiI_sub_one]
    have hs := Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ht)
      (mul_lt_of_lt_one_right Real.pi_pos ht1)
    positivity
  calc
    ‖1 - (1 - expTwoPiI t)⁻¹‖ = ‖-expTwoPiI t * (1 - expTwoPiI t)⁻¹‖ := by
      congr 1
      field_simp
      ring
    _ = ‖(1 - expTwoPiI t)⁻¹‖ := by simp
    _ = _ := norm_inverse_one_sub_expTwoPiI ht ht1

private theorem norm_inverse_sub_inverse {s t : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (ht : 0 < t) (ht1 : t < 1) :
    ‖(1 - expTwoPiI s)⁻¹ - (1 - expTwoPiI t)⁻¹‖ =
      |Real.cot (Real.pi * s) - Real.cot (Real.pi * t)| / 2 := by
  rw [inverse_one_sub_expTwoPiI hs hs1, inverse_one_sub_expTwoPiI ht ht1]
  have h : (1 / 2 + (Real.cot (Real.pi * s) : ℂ) * I / 2) -
      (1 / 2 + (Real.cot (Real.pi * t) : ℂ) * I / 2) =
      ((Real.cot (Real.pi * s) - Real.cot (Real.pi * t) : ℝ) : ℂ) * I / 2 := by
    push_cast
    ring
  rw [h, norm_div, norm_mul]
  simp only [norm_real, Real.norm_eq_abs, norm_I, mul_one, norm_ofNat]

private theorem kusminLandau_norm_sum_le {δ : ℕ → ℝ} {z : ℕ → ℂ} {n : ℕ}
    (hδ : ∀ i ≤ n, 0 < δ i ∧ δ i < 1)
    (hz : ∀ i ≤ n + 1, ‖z i‖ = 1)
    (hstep : ∀ i ≤ n, z (i + 1) = z i * expTwoPiI (δ i)) :
    ‖∑ i ∈ range (n + 2), z i‖ ≤
      1 / (2 * Real.sin (Real.pi * δ 0)) + 1 / (2 * Real.sin (Real.pi * δ n)) +
        (∑ i ∈ range n, |Real.cot (Real.pi * δ (i + 1)) - Real.cot (Real.pi * δ i)|) / 2 := by
  let q i := (1 - expTwoPiI (δ i))⁻¹
  have hq i (hi : i ≤ n) : q i * (z i - z (i + 1)) = z i := by
    have he : 1 - expTwoPiI (δ i) ≠ 0 := by
      rw [← norm_ne_zero_iff, norm_sub_rev, norm_expTwoPiI_sub_one]
      have hs := Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (hδ i hi).1)
        (mul_lt_of_lt_one_right Real.pi_pos (hδ i hi).2)
      positivity
    rw [hstep i hi, ← mul_one_sub, mul_left_comm, inv_mul_cancel₀ he, mul_one]
  have hsum : ∑ i ∈ range (n + 2), z i = q 0 * z 0 + (1 - q n) * z (n + 1) +
      ∑ i ∈ range n, (q (i + 1) - q i) * z (i + 1) := by
    have hp := sum_range_by_parts q (fun i ↦ z i - z (i + 1)) (n + 1)
    simp only [smul_eq_mul, Nat.add_sub_cancel] at hp
    rw [sum_congr rfl (fun i hi ↦ hq i (by have := mem_range.mp hi; omega))] at hp
    simp_rw [sum_range_sub', mul_sub, sum_sub_distrib, ← sum_mul, sum_range_sub] at hp
    rw [sum_range_succ]
    linear_combination hp
  rw [hsum]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  simp only [norm_mul, hz 0 (by omega), hz (n + 1) le_rfl, mul_one]
  rw [norm_inverse_one_sub_expTwoPiI (hδ 0 (by omega)).1 (hδ 0 (by omega)).2,
    norm_one_sub_inverse_one_sub_expTwoPiI (hδ n le_rfl).1 (hδ n le_rfl).2]
  gcongr
  refine (norm_sum_le _ _).trans_eq ?_
  simp only [norm_mul]
  rw [sum_div]
  apply sum_congr rfl
  intro i hi
  have hin : i < n := mem_range.mp hi
  rw [hz (i + 1) (by omega), mul_one]
  exact norm_inverse_sub_inverse (hδ (i + 1) (by omega)).1 (hδ (i + 1) (by omega)).2
    (hδ i (by omega)).1 (hδ i (by omega)).2

private theorem kusminLandau_cot_variation {δ : ℕ → ℝ} {n : ℕ} {θ : ℝ}
    (hδ : ∀ i ≤ n, 0 < δ i ∧ δ i < 1)
    (hc : ∀ i ≤ n, |Real.cot (Real.pi * δ i)| ≤ Real.cot (Real.pi * θ))
    (hm : MonotoneOn δ (Set.Iic n) ∨ AntitoneOn δ (Set.Iic n)) :
    (∑ i ∈ range n, |Real.cot (Real.pi * δ (i + 1)) - Real.cot (Real.pi * δ i)|) ≤
      2 * Real.cot (Real.pi * θ) := by
  have horder i (hi : i ≤ n) j (hj : j ≤ n) (hij : δ i ≤ δ j) :
      Real.cot (Real.pi * δ j) ≤ Real.cot (Real.pi * δ i) :=
    Real.strictAntiOn_cot.antitoneOn
      ⟨mul_pos Real.pi_pos (hδ i hi).1, mul_lt_of_lt_one_right Real.pi_pos (hδ i hi).2⟩
      ⟨mul_pos Real.pi_pos (hδ j hj).1, mul_lt_of_lt_one_right Real.pi_pos (hδ j hj).2⟩
      (mul_le_mul_of_nonneg_left hij Real.pi_pos.le)
  rcases hm with hm | hm
  · have hsum : (∑ i ∈ range n, |Real.cot (Real.pi * δ (i + 1)) - Real.cot (Real.pi * δ i)|) =
        Real.cot (Real.pi * δ 0) - Real.cot (Real.pi * δ n) := by
      rw [← sum_range_sub' (fun i ↦ Real.cot (Real.pi * δ i)) n]
      apply sum_congr rfl
      intro i hi
      have hin := mem_range.mp hi
      rw [abs_of_nonpos (sub_nonpos.mpr (horder i (by omega) (i + 1) (by omega)
        (hm hin.le
          (Nat.succ_le_of_lt hin) (by omega)))), neg_sub]
    rw [hsum]
    linarith [(abs_le.mp (hc 0 (by omega))).2, (abs_le.mp (hc n le_rfl)).1]
  · have hsum : (∑ i ∈ range n, |Real.cot (Real.pi * δ (i + 1)) - Real.cot (Real.pi * δ i)|) =
        Real.cot (Real.pi * δ n) - Real.cot (Real.pi * δ 0) := by
      rw [← sum_range_sub (fun i ↦ Real.cot (Real.pi * δ i)) n]
      apply sum_congr rfl
      intro i hi
      have hin := mem_range.mp hi
      exact abs_of_nonneg (sub_nonneg.mpr (horder (i + 1) (by omega) i (by omega)
        (hm hin.le
          (Nat.succ_le_of_lt hin) (by omega))))
    rw [hsum]
    linarith [(abs_le.mp (hc n le_rfl)).2, (abs_le.mp (hc 0 (by omega))).1]

/-- **The discrete Kusmin–Landau inequality.** Monotone successive phase differences in
`[θ, 1 - θ]` give Landau's sharp bound, independently of the length of the sum. -/
theorem norm_sum_range_expTwoPiI_le_cot {f : ℕ → ℝ} {N : ℕ} {θ : ℝ}
    (hθ : 0 < θ) (hθh : θ ≤ 1 / 2)
    (hf : ∀ i < N - 1, θ ≤ f (i + 1) - f i ∧ f (i + 1) - f i ≤ 1 - θ)
    (hm : MonotoneOn (fun i ↦ f (i + 1) - f i) (Set.Iio (N - 1)) ∨
      AntitoneOn (fun i ↦ f (i + 1) - f i) (Set.Iio (N - 1))) :
    ‖∑ i ∈ range N, expTwoPiI (f i)‖ ≤ Real.cot (Real.pi * θ / 2) := by
  have hθ1 : θ < 1 := by linarith
  have hpθ : 0 < Real.pi * θ := mul_pos Real.pi_pos hθ
  have hpθπ : Real.pi * θ < Real.pi := mul_lt_of_lt_one_right Real.pi_pos hθ1
  have hone : 1 ≤ Real.cot (Real.pi * θ / 2) := by
    have h := Real.strictAntiOn_cot.antitoneOn
      (by constructor <;> linarith [Real.pi_pos] : Real.pi * θ / 2 ∈ Set.Ioo 0 Real.pi)
      (by constructor <;> linarith [Real.pi_pos] : Real.pi / 4 ∈ Set.Ioo 0 Real.pi)
      (by nlinarith [Real.pi_pos] : Real.pi * θ / 2 ≤ Real.pi / 4)
    simpa [Real.cot_eq_cos_div_sin, Real.cos_pi_div_four, Real.sin_pi_div_four] using h
  rcases N with _ | _ | n
  · simpa using (zero_le_one.trans hone)
  · simpa using hone
  let δ i := f (i + 1) - f i
  have hd i (hi : i ≤ n) : θ ≤ δ i ∧ δ i ≤ 1 - θ := hf i (by omega)
  have hd01 i (hi : i ≤ n) : 0 < δ i ∧ δ i < 1 := by
    constructor <;> linarith [(hd i hi).1, (hd i hi).2]
  have hmn : Set.Iic n ⊆ Set.Iio (n + 1 + 1 - 1) := by
    intro i hi
    simp only [Set.mem_Iic, Set.mem_Iio] at *
    omega
  have hvar := kusminLandau_cot_variation hd01
    (fun i hi ↦ Real.abs_cot_le_cot hpθ
      (mul_le_mul_of_nonneg_left (hd i hi).1 Real.pi_pos.le)
      (by nlinarith [(hd i hi).2, Real.pi_pos]))
    (hm.imp (fun h ↦ h.mono hmn) (fun h ↦ h.mono hmn))
  have hb := kusminLandau_norm_sum_le hd01 (fun i _ ↦ norm_expTwoPiI (f i))
    (fun i _ ↦ by rw [expTwoPiI_sub]; exact (mul_div_cancel₀ _ (expTwoPiI_ne_zero _)).symm)
  refine hb.trans ?_
  have hhalf : 1 / Real.sin (Real.pi * θ) =
      Real.cot (Real.pi * θ / 2) - Real.cot (Real.pi * θ) := by
    have h := Complex.one_div_sin_two_mul (((Real.pi * θ / 2 : ℝ) : ℂ))
    have harg : 2 * (((Real.pi * θ / 2 : ℝ) : ℂ)) = ((Real.pi * θ : ℝ) : ℂ) := by
      push_cast; ring
    rw [harg] at h
    exact_mod_cast h
  have hsp := Real.sin_pos_of_pos_of_lt_pi hpθ hpθπ
  have hsin i (hi : i ≤ n) :
      2 * Real.sin (Real.pi * θ) ≤ 2 * Real.sin (Real.pi * δ i) := by
    have hs := strictConcaveOn_sin_Icc.concaveOn.min_le_of_mem_Icc
      ⟨hpθ.le, hpθπ.le⟩
      (by constructor <;> linarith : Real.pi - Real.pi * θ ∈ Set.Icc 0 Real.pi)
      (by constructor <;> nlinarith [(hd i hi).1, (hd i hi).2, Real.pi_pos] :
        Real.pi * δ i ∈ Set.Icc (Real.pi * θ) (Real.pi - Real.pi * θ))
    simp only [Real.sin_pi_sub, min_self] at hs
    linarith
  have h0 := one_div_le_one_div_of_le (mul_pos two_pos hsp) (hsin 0 (by omega))
  have hn := one_div_le_one_div_of_le (mul_pos two_pos hsp) (hsin n le_rfl)
  have he : 1 / (2 * Real.sin (Real.pi * θ)) = (1 / Real.sin (Real.pi * θ)) / 2 := by ring
  rw [he] at h0 hn
  linarith

/-- Integer shifts of the successive phase differences do not affect the Kusmin–Landau bound. -/
theorem norm_sum_range_expTwoPiI_le_cot_of_sub_int {f : ℕ → ℝ} {N : ℕ} {θ : ℝ}
    (hθ : 0 < θ) (hθh : θ ≤ 1 / 2) (k : ℤ)
    (hf : ∀ i < N - 1, θ ≤ f (i + 1) - f i - k ∧ f (i + 1) - f i - k ≤ 1 - θ)
    (hm : MonotoneOn (fun i ↦ f (i + 1) - f i) (Set.Iio (N - 1)) ∨
      AntitoneOn (fun i ↦ f (i + 1) - f i) (Set.Iio (N - 1))) :
    ‖∑ i ∈ range N, expTwoPiI (f i)‖ ≤ Real.cot (Real.pi * θ / 2) := by
  let g i := f i - k * i
  have hd i : g (i + 1) - g i = f (i + 1) - f i - k := by
    simp only [g, Nat.cast_add, Nat.cast_one]
    ring
  have he i : expTwoPiI (g i) = expTwoPiI (f i) := by
    rw [expTwoPiI_sub]
    have hk : expTwoPiI ((k : ℝ) * i) = 1 := by
      exact_mod_cast expTwoPiI_intCast (k * (i : ℤ))
    rw [hk, div_one]
  simpa only [he] using norm_sum_range_expTwoPiI_le_cot (f := g) hθ hθh
    (fun i hi ↦ by rw [hd]; exact hf i hi)
    (hm.imp (fun h i hi j hj hij ↦ by simpa only [hd] using sub_le_sub_right (h hi hj hij) (k : ℝ))
      (fun h i hi j hj hij ↦ by simpa only [hd] using sub_le_sub_right (h hi hj hij) (k : ℝ)))

/-- **Kusmin–Landau, first-derivative form on an arithmetic progression.** It suffices that
`f` is continuous on the interval containing the summation points and differentiable inside it;
the derivative may be monotone in either direction and lie between `k + θ` and `k + 1 - θ`. -/
theorem norm_sum_range_expTwoPiI_le_cot_of_hasDerivAt {f D : ℝ → ℝ} {x θ : ℝ} {N : ℕ}
    (hθ : 0 < θ) (hθh : θ ≤ 1 / 2) (k : ℤ)
    (hf : ContinuousOn f (Set.Icc x (x + (N - 1 : ℕ))))
    (hD : ∀ t ∈ Set.Ioo x (x + (N - 1 : ℕ)), HasDerivAt f (D t) t)
    (hb : ∀ t ∈ Set.Ioo x (x + (N - 1 : ℕ)), θ ≤ D t - k ∧ D t - k ≤ 1 - θ)
    (hm : MonotoneOn D (Set.Ioo x (x + (N - 1 : ℕ))) ∨
      AntitoneOn D (Set.Ioo x (x + (N - 1 : ℕ)))) :
    ‖∑ i ∈ range N, expTwoPiI (f (x + i))‖ ≤ Real.cot (Real.pi * θ / 2) := by
  have hsub i (hi : i < N - 1) :
      Set.Ioo (x + i) (x + (i + 1 : ℕ)) ⊆ Set.Ioo x (x + (N - 1 : ℕ)) := by
    have hir : (i + 1 : ℝ) ≤ (N - 1 : ℕ) := by exact_mod_cast hi
    intro t ht
    simp only [Set.mem_Ioo, Nat.cast_add, Nat.cast_one] at *
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) i]
  have hmean i (hi : i < N - 1) : ∃ c ∈ Set.Ioo (x + i) (x + (i + 1 : ℕ)),
      D c = f (x + (i + 1 : ℕ)) - f (x + i) := by
    have hir : (i + 1 : ℝ) ≤ (N - 1 : ℕ) := by exact_mod_cast hi
    have hcc : Set.Icc (x + i) (x + (i + 1 : ℕ)) ⊆ Set.Icc x (x + (N - 1 : ℕ)) := by
      intro t ht; simp only [Set.mem_Icc, Nat.cast_add, Nat.cast_one] at *
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) i]
    obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope f D
      (by push_cast; linarith : x + (i : ℝ) < x + (i + 1 : ℕ))
      (hf.mono hcc) (fun t ht ↦ hD t (hsub i hi ht))
    exact ⟨c, hc, by simpa using he⟩
  apply norm_sum_range_expTwoPiI_le_cot_of_sub_int hθ hθh k
  · intro i hi
    obtain ⟨c, hc, he⟩ := hmean i hi
    simpa only [← he] using hb c (hsub i hi hc)
  · have htransfer (R : ℝ → ℝ → Prop)
        (h : ∀ c ∈ Set.Ioo x (x + (N - 1 : ℕ)),
          ∀ d ∈ Set.Ioo x (x + (N - 1 : ℕ)), c ≤ d → R (D c) (D d)) :
        ∀ i < N - 1, ∀ j < N - 1, i < j →
          R (f (x + (i + 1 : ℕ)) - f (x + i))
            (f (x + (j + 1 : ℕ)) - f (x + j)) := by
      intro i hi j hj hij
      obtain ⟨c, hc, he⟩ := hmean i hi
      obtain ⟨d, hd, hd'⟩ := hmean j hj
      have hijr : (i + 1 : ℝ) ≤ j := by exact_mod_cast hij
      rw [← he, ← hd']
      exact h c (hsub i hi hc) d (hsub j hj hd) (by
        simp only [Set.mem_Ioo, Nat.cast_add, Nat.cast_one] at hc hd; linarith)
    rcases hm with hm | hm
    · left; intro i hi j hj hij
      rcases eq_or_lt_of_le hij with rfl | hij
      · exact le_rfl
      · exact htransfer (· ≤ ·) (fun _ hc _ hd hcd ↦ hm hc hd hcd) i hi j hj hij
    · right; intro i hi j hj hij
      rcases eq_or_lt_of_le hij with rfl | hij
      · exact le_rfl
      · exact htransfer (fun u v ↦ v ≤ u) (fun _ hc _ hd hcd ↦ hm hc hd hcd) i hi j hj hij

/-- **Kusmin–Landau on a real interval.** A monotone derivative between `k + θ` and
`k + 1 - θ` bounds the sum over all integers in `[a, b]` by `cot (π θ / 2)`. -/
theorem norm_intervalExpSum_le_cot_of_hasDerivAt {f D : ℝ → ℝ} {a b θ : ℝ}
    (hθ : 0 < θ) (hθh : θ ≤ 1 / 2) (k : ℤ) (hf : ContinuousOn f (Set.Icc a b))
    (hD : ∀ t ∈ Set.Ioo a b, HasDerivAt f (D t) t)
    (hb : ∀ t ∈ Set.Ioo a b, θ ≤ D t - k ∧ D t - k ≤ 1 - θ)
    (hm : MonotoneOn D (Set.Ioo a b) ∨ AntitoneOn D (Set.Ioo a b)) :
    ‖intervalExpSum f a b‖ ≤ Real.cot (Real.pi * θ / 2) := by
  let N := (⌊b⌋ + 1 - ⌈a⌉).toNat
  have he : intervalExpSum f a b =
      ∑ i ∈ range N, expTwoPiI (f ((⌈a⌉ : ℝ) + i)) := by
    simp [intervalExpSum_def, Int.Icc_eq_finset_map, sum_map, N]
  rw [he]
  by_cases hN : N = 0
  · apply norm_sum_range_expTwoPiI_le_cot hθ hθh
    · simp [hN]
    · left; simp [hN, MonotoneOn]
  have hlast : ⌈a⌉ + (N - 1 : ℕ) ≤ ⌊b⌋ := by dsimp [N] at *; omega
  have hlast' : (⌈a⌉ : ℝ) + (N - 1 : ℕ) ≤ b :=
    (by exact_mod_cast hlast : (⌈a⌉ : ℝ) + (N - 1 : ℕ) ≤ (⌊b⌋ : ℝ)).trans (Int.floor_le b)
  have hcc : Set.Icc (⌈a⌉ : ℝ) ((⌈a⌉ : ℝ) + (N - 1 : ℕ)) ⊆ Set.Icc a b :=
    Set.Icc_subset_Icc (Int.le_ceil a) hlast'
  have hoo : Set.Ioo (⌈a⌉ : ℝ) ((⌈a⌉ : ℝ) + (N - 1 : ℕ)) ⊆ Set.Ioo a b :=
    Set.Ioo_subset_Ioo (Int.le_ceil a) hlast'
  exact norm_sum_range_expTwoPiI_le_cot_of_hasDerivAt hθ hθh k (hf.mono hcc)
    (fun t ht ↦ hD t (hoo ht)) (fun t ht ↦ hb t (hoo ht))
    (hm.imp (fun h ↦ h.mono hoo) (fun h ↦ h.mono hoo))

/-- The reciprocal form of the first-derivative estimate, with the explicit constant `2/π`. -/
theorem norm_intervalExpSum_le_two_div_pi_mul_of_hasDerivAt {f D : ℝ → ℝ} {a b θ : ℝ}
    (hθ : 0 < θ) (hθh : θ ≤ 1 / 2) (k : ℤ) (hf : ContinuousOn f (Set.Icc a b))
    (hD : ∀ t ∈ Set.Ioo a b, HasDerivAt f (D t) t)
    (hb : ∀ t ∈ Set.Ioo a b, θ ≤ D t - k ∧ D t - k ≤ 1 - θ)
    (hm : MonotoneOn D (Set.Ioo a b) ∨ AntitoneOn D (Set.Ioo a b)) :
    ‖intervalExpSum f a b‖ ≤ 2 / (Real.pi * θ) := by
  refine (norm_intervalExpSum_le_cot_of_hasDerivAt hθ hθh k hf hD hb hm).trans ?_
  convert Real.cot_le_inv (by positivity : 0 < Real.pi * θ / 2)
    (by nlinarith [Real.pi_pos] : Real.pi * θ / 2 < Real.pi) using 1; ring

/-- **Kusmin–Landau on a half-open interval.** This is the form for sums over `a < n ≤ b`;
no value or continuity at the excluded left endpoint is required. -/
theorem norm_sum_Ioc_expTwoPiI_le_cot_of_hasDerivAt {f D : ℝ → ℝ} {a b θ : ℝ}
    (hθ : 0 < θ) (hθh : θ ≤ 1 / 2) (k : ℤ) (hf : ContinuousOn f (Set.Ioc a b))
    (hD : ∀ t ∈ Set.Ioo a b, HasDerivAt f (D t) t)
    (hb : ∀ t ∈ Set.Ioo a b, θ ≤ D t - k ∧ D t - k ≤ 1 - θ)
    (hm : MonotoneOn D (Set.Ioo a b) ∨ AntitoneOn D (Set.Ioo a b)) :
    ‖∑ n ∈ Ioc ⌊a⌋ ⌊b⌋, expTwoPiI (f n)‖ ≤ Real.cot (Real.pi * θ / 2) := by
  have hcc : Set.Icc ((⌊a⌋ : ℝ) + 1) b ⊆ Set.Ioc a b := by
    intro t ht
    exact ⟨(Int.lt_floor_add_one a).trans_le ht.1, ht.2⟩
  have hoo : Set.Ioo ((⌊a⌋ : ℝ) + 1) b ⊆ Set.Ioo a b :=
    fun _ ht ↦ ⟨(Int.lt_floor_add_one a).trans ht.1, ht.2⟩
  have h := norm_intervalExpSum_le_cot_of_hasDerivAt hθ hθh k (hf.mono hcc)
    (fun t ht ↦ hD t (hoo ht)) (fun t ht ↦ hb t (hoo ht))
    (hm.imp (fun h ↦ h.mono hoo) (fun h ↦ h.mono hoo))
  simpa only [intervalExpSum_def, Int.ceil_add_one, Int.ceil_intCast,
    Icc_add_one_left_eq_Ioc] using h

end TauCeti


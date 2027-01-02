/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.NumberTheory.ExponentialSum.FirstDerivativeCount
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import TauCeti.Data.Finset.Card

/-!
# Second-derivative test for near-integer points

For a real phase `f`, the near-integer count `R(f, a, N, δ)` (`TauCeti.nearIntegerCount`) counts
the integers `n ∈ [a, a + N]` with `‖f(n)‖ < δ`. This file bounds it when `|f''|` is comparable to a
constant `λ > 0`.

* `TauCeti.nearIntegerCount_le_div_add_sum_nearIntegerCount` is Huxley's reduction: for real
  `A > 0` and `N ≥ -A`,
  `R(f, a, N, δ) ≤ N / A + ∑_{1 ≤ h ≤ A} R(Δ_h f, a, N - h, 2δ) + 1`, where
  `Δ_h f(x) = f(x + h) - f(x)`. Among the counted integers, those followed by another counted
  integer at distance `h ≤ A` are counted by `R(Δ_h f, a, N - h, 2δ)`, and the others are more
  than `A` apart.
* `TauCeti.nearIntegerCount_le_of_hasDerivAt_of_hasDerivAt` and
  `TauCeti.nearIntegerCount_le_of_contDiffOn_two` are the second-derivative test: if
  `λ ≤ |f''| ≤ c λ` on `[a, a + N]` (on its interior `(a, a + N)` for the `HasDerivAt` form),
  `N ≥ 0`, `λ > 0` and `c N λ ≥ 1`, then
  `R(f, a, N, δ) ≤ 3 ((3c)^{1/3} N λ^{1/3} + (12c)^{1/2} N δ^{1/2}) + 1`. Each differenced phase
  `Δ_h f` satisfies the first-derivative test (`TauCeti.nearIntegerCount_le_of_hasDerivAt`) with
  `h λ ≤ |(Δ_h f)'| ≤ c h λ`, and `A` is the least of `(3cλ)^{-1/3}` and `(12cδ)^{-1/2}`.
  The bound is below the bound `6 ((3c)^{1/3} N λ^{1/3} + (12c)^{1/2} N δ^{1/2} + 1)` of the
  sources.

## References

* M. N. Huxley, *Area, Lattice Points, and Exponential Sums*, Oxford University Press, 1996.
* O. Bordellès, *Arithmetic Tales*, Springer, 2012, Lemma 5.7 and Theorem 5.8.
* Z. C. Zhao, *Integral Points Close to Smooth Plane Curves*, arXiv:2407.01778, Lemma 2.6 and
  Theorem 2.7.
-/

public section

open Finset

namespace TauCeti

/-- **Huxley's reduction.** For real `A > 0` and `N ≥ -A`, the near-integer count of `f` is at
most `N / A + ∑_{1 ≤ h ≤ A} R(Δ_h f, a, N - h, 2δ) + 1`, where `Δ_h f(x) = f(x + h) - f(x)`. -/
theorem nearIntegerCount_le_div_add_sum_nearIntegerCount (f : ℝ → ℝ) (a δ : ℝ) {N A : ℝ}
    (hA : 0 < A) (hN : -A ≤ N) :
    (nearIntegerCount f a N δ : ℝ) ≤ N / A + ∑ h ∈ Icc 1 ⌊A⌋₊,
      (nearIntegerCount (fun x ↦ f (x + h) - f x) a (N - h) (2 * δ) : ℝ) + 1 := by
  set s := {n ∈ Icc ⌈a⌉ ⌊a + N⌋ | distInt (f (n : ℤ)) < δ}
  have hmem (n : ℤ) (hn : n ∈ s) : (n : ℝ) ∈ Set.Icc a (a + N) :=
    Int.cast_mem_Icc_iff.mpr (mem_filter.mp hn).1
  -- `P n`: the counted integer `n` is followed by a counted integer at distance at most `A`.
  let P (n : ℤ) : Prop := ∃ h ∈ Icc 1 ⌊A⌋₊, n + h ∈ s
  have hP : #(s.filter P) ≤ ∑ h ∈ Icc 1 ⌊A⌋₊,
      nearIntegerCount (fun x ↦ f (x + h) - f x) a (N - h) (2 * δ) := by
    simp only [nearIntegerCount_def]
    refine (card_le_card fun n hn ↦ ?_).trans card_biUnion_le
    obtain ⟨hns, h, hh, hnh⟩ := mem_filter.mp hn
    have hn' := hmem n hns
    have hnh' := hmem _ hnh
    push_cast at hnh'
    refine mem_biUnion.mpr ⟨h, hh, mem_filter.mpr ⟨Int.cast_mem_Icc_iff.mp
      ⟨hn'.1, by linarith [hnh'.2]⟩, ?_⟩⟩
    have hdist := distInt_add_le (f (n + h : ℤ)) (-f n)
    rw [distInt_neg, ← sub_eq_add_neg] at hdist
    have hnhδ := (mem_filter.mp hnh).2
    push_cast at hdist hnhδ
    linarith [(mem_filter.mp hns).2]
  -- The integers not followed in this way are more than `A` apart.
  have hnotP : (#(s.filter fun n ↦ ¬P n) : ℝ) ≤ N / A + 1 := by
    refine Finset.cast_card_le_div_add_one_of_le_sub _ (Int.cast) hA hN (fun m hm n hn hmn ↦ ?_)
      fun m hm n hn _ ↦ by linarith [(hmem m (mem_filter.mp hm).1).1,
        (hmem n (mem_filter.mp hn).1).2]
    by_contra hlt
    refine (mem_filter.mp hm).2 ⟨(n - m).toNat, mem_Icc.mpr ⟨by omega, Nat.le_floor ?_⟩, ?_⟩
    · rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
      push_cast
      linarith
    · rw [Int.toNat_of_nonneg (by omega), add_sub_cancel]
      exact (mem_filter.mp hn).1
  have hcard := card_filter_add_card_filter_not (s := s) P
  rw [nearIntegerCount_def, ← hcard]
  push_cast
  linarith [(Nat.cast_le (α := ℝ)).mpr hP, Nat.cast_sum (R := ℝ) (Icc 1 ⌊A⌋₊)
    fun h : ℕ ↦ nearIntegerCount (fun x ↦ f (x + h) - f x) a (N - h) (2 * δ)]

section SecondDerivative

variable {f f' f'' : ℝ → ℝ} {a N δ L c : ℝ}

/-- The near-integer count of a differenced phase `Δ_h f`, for `1 ≤ h ≤ N`, from the
first-derivative test with `h λ ≤ |(Δ_h f)'| ≤ c h λ`. -/
private theorem nearIntegerCount_sub_le {h : ℕ} (hh : 1 ≤ h) (hhN : (h : ℝ) ≤ N) (hδ : 0 ≤ δ)
    (hL : 0 < L) (hNL : 1 ≤ c * N * L) (hf : ContinuousOn f (Set.Icc a (a + N)))
    (hf' : ∀ x ∈ Set.Ioo a (a + N), HasDerivAt f (f' x) x)
    (hf'' : ∀ x ∈ Set.Ioo a (a + N), HasDerivAt f' (f'' x) x)
    (hbound : ∀ x ∈ Set.Ioo a (a + N), L ≤ |f'' x| ∧ |f'' x| ≤ c * L) :
    (nearIntegerCount (fun x ↦ f (x + h) - f x) a (N - h) (2 * δ) : ℝ) ≤
      3 * c * N * L * h + 12 * c * N * δ := by
  have hh' : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hc : 0 < c := by nlinarith [mul_pos (by linarith : (0 : ℝ) < N) hL]
  have hsub : Set.Icc a (a + (N - h)) ⊆ Set.Icc a (a + N) :=
    Set.Icc_subset_Icc le_rfl (by linarith)
  have hcont : ContinuousOn (fun x ↦ f (x + h) - f x) (Set.Icc a (a + (N - h))) :=
    (hf.comp (by fun_prop : Continuous fun x : ℝ ↦ x + h).continuousOn fun x hx ↦
      ⟨by linarith [hx.1], by linarith [hx.2]⟩).sub (hf.mono hsub)
  have hderiv (x : ℝ) (hx : x ∈ Set.Ioo a (a + (N - h))) :
      HasDerivAt (fun x ↦ f (x + h) - f x) (f' (x + h) - f' x) x :=
    ((hf' (x + h) ⟨by linarith [hx.1], by linarith [hx.2]⟩).comp_add_const x _).sub
      (hf' x ⟨hx.1, by linarith [hx.2]⟩)
  -- By the mean value theorem for `f'`, `f'(x + h) - f'(x) = h f''(ξ)`.
  have hslope (x : ℝ) (hx : x ∈ Set.Ioo a (a + (N - h))) :
      h * L ≤ |f' (x + h) - f' x| ∧ |f' (x + h) - f' x| ≤ c * (h * L) := by
    have hIcc : Set.Icc x (x + h) ⊆ Set.Ioo a (a + N) := fun y hy ↦
      ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.2]⟩
    obtain ⟨ξ, hξ, heq⟩ := exists_hasDerivAt_eq_slope f' f'' (by linarith)
      (fun y hy ↦ (hf'' y (hIcc hy)).continuousAt.continuousWithinAt)
      (fun y hy ↦ hf'' y (hIcc (Set.Ioo_subset_Icc_self hy)))
    rw [add_sub_cancel_left, eq_div_iff (by positivity)] at heq
    have hb := hbound ξ (hIcc (Set.Ioo_subset_Icc_self hξ))
    rw [← heq, abs_mul, Nat.abs_cast]
    constructor <;> nlinarith [hb.1, hb.2]
  have hcount := nearIntegerCount_le_of_hasDerivAt (N := N - h) (δ := 2 * δ) (L := h * L)
    (by linarith) (by linarith) (by positivity) hcont hderiv hslope
  have hcNLh : 1 ≤ c * N * L * h := by nlinarith
  have hfrac : 2 * (2 * δ) / (h * L) ≤ 4 * c * N * δ := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hcNLh hδ]
  have hcL : 0 ≤ c * L := by positivity
  nlinarith [mul_nonneg (mul_nonneg hc.le hδ) (by positivity : (0 : ℝ) ≤ h),
    mul_nonneg hcL (by positivity : (0 : ℝ) ≤ h * h)]

/-- The second-derivative bound for a free parameter `1 ≤ A ≤ N`, from Huxley's reduction and the
first-derivative test for each differenced phase. -/
private theorem nearIntegerCount_le_of_le {A : ℝ} (hA : 1 ≤ A) (hAN : A ≤ N) (hδ : 0 ≤ δ)
    (hL : 0 < L) (hNL : 1 ≤ c * N * L) (hf : ContinuousOn f (Set.Icc a (a + N)))
    (hf' : ∀ x ∈ Set.Ioo a (a + N), HasDerivAt f (f' x) x)
    (hf'' : ∀ x ∈ Set.Ioo a (a + N), HasDerivAt f' (f'' x) x)
    (hbound : ∀ x ∈ Set.Ioo a (a + N), L ≤ |f'' x| ∧ |f'' x| ≤ c * L) :
    (nearIntegerCount f a N δ : ℝ) ≤ N / A + 3 * c * N * L * A ^ 2 + 12 * c * N * δ * A + 1 := by
  have hc : 0 < c := by nlinarith [mul_pos (by linarith : (0 : ℝ) < N) hL]
  have hsum : ∑ h ∈ Icc 1 ⌊A⌋₊,
      (nearIntegerCount (fun x ↦ f (x + h) - f x) a (N - h) (2 * δ) : ℝ) ≤
        A * (3 * c * N * L * A + 12 * c * N * δ) := by
    have hfloor : (⌊A⌋₊ : ℝ) ≤ A := Nat.floor_le (by linarith)
    have hcN : 0 < c * N := mul_pos hc (by linarith)
    have hcNL : 0 ≤ 3 * c * N * L := by nlinarith
    have hterm : 0 ≤ 3 * c * N * L * A + 12 * c * N * δ := by
      nlinarith [mul_nonneg hcNL (by linarith : (0 : ℝ) ≤ A), mul_nonneg hcN.le hδ]
    refine (sum_le_sum (g := fun _ ↦ 3 * c * N * L * A + 12 * c * N * δ) fun h hh ↦ ?_).trans ?_
    · have hhA : (h : ℝ) ≤ A := (Nat.cast_le.mpr (mem_Icc.mp hh).2).trans hfloor
      refine (nearIntegerCount_sub_le (mem_Icc.mp hh).1 (hhA.trans hAN) hδ hL hNL hf hf' hf''
        hbound).trans ?_
      nlinarith
    · rw [sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hfloor hterm
  have hred := nearIntegerCount_le_div_add_sum_nearIntegerCount f a δ (by linarith : 0 < A)
    (by linarith : -A ≤ N)
  linarith [hred, hsum]

/-- The second-derivative bound `3 N max(α, β) + 1` when `α = (3cL)^{1/3}` and
`β = (12cδ)^{1/2}` are both in `(0, 1)`, from the parameter `A = 1 / max(α, β)`. -/
private theorem nearIntegerCount_le_three_mul_max {α β : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hβ : 0 < β) (hβ1 : β < 1) (hα3 : α ^ 3 = 3 * c * L) (hβ2 : β ^ 2 = 12 * c * δ) (hN : 0 ≤ N)
    (hδ : 0 ≤ δ) (hL : 0 < L) (hNL : 1 ≤ c * N * L) (hf : ContinuousOn f (Set.Icc a (a + N)))
    (hf' : ∀ x ∈ Set.Ioo a (a + N), HasDerivAt f (f' x) x)
    (hf'' : ∀ x ∈ Set.Ioo a (a + N), HasDerivAt f' (f'' x) x)
    (hbound : ∀ x ∈ Set.Ioo a (a + N), L ≤ |f'' x| ∧ |f'' x| ≤ c * L) :
    (nearIntegerCount f a N δ : ℝ) ≤ 3 * N * max α β + 1 := by
  set μ := max α β
  have hμ : 0 < μ := lt_max_of_lt_left hα
  have hαμ : α ≤ μ := le_max_left α β
  have hβμ : β ≤ μ := le_max_right α β
  -- `A = 1 / μ` lies in `[1, N]`, because `α³ N = 3 c N L ≥ 3` and `α < 1` force `α N ≥ 1`.
  have hαN : 1 ≤ α * N := by
    refine le_of_not_gt fun hlt ↦ ?_
    nlinarith [mul_lt_mul_of_pos_left hlt (by positivity : 0 < α ^ 2), pow_le_one₀ hα.le hα1.le
      (n := 2)]
  have hA : 1 ≤ μ⁻¹ := one_le_inv₀ hμ |>.mpr (max_lt hα1 hβ1).le
  have hAN : μ⁻¹ ≤ N := by
    rw [inv_le_iff_one_le_mul₀' hμ]
    nlinarith
  refine (nearIntegerCount_le_of_le hA hAN hδ hL hNL hf hf' hf'' hbound).trans ?_
  have h₁ : 3 * c * L * μ⁻¹ ^ 2 ≤ μ := by
    rw [← hα3]
    calc α ^ 3 * μ⁻¹ ^ 2 ≤ μ ^ 3 * μ⁻¹ ^ 2 := by gcongr
      _ = μ := by field_simp
  have h₂ : 12 * c * δ * μ⁻¹ ≤ μ := by
    rw [← hβ2]
    calc β ^ 2 * μ⁻¹ ≤ μ ^ 2 * μ⁻¹ := by gcongr
      _ = μ := by field_simp
  rw [div_inv_eq_mul]
  linarith [mul_le_mul_of_nonneg_left h₁ hN, mul_le_mul_of_nonneg_left h₂ hN]

/-- **Second-derivative test for near-integer points.** If `f` is continuous on `[a, a + N]`, has
derivative `f'` and second derivative `f''` on the interior, and `L ≤ |f''| ≤ c L` there with
`N ≥ 0`, `L > 0` and `c N L ≥ 1`, then
`R(f, a, N, δ) ≤ 3 ((3c)^{1/3} N L^{1/3} + (12c)^{1/2} N δ^{1/2}) + 1`. -/
theorem nearIntegerCount_le_of_hasDerivAt_of_hasDerivAt (hN : 0 ≤ N) (hL : 0 < L)
    (hNL : 1 ≤ c * N * L) (hf : ContinuousOn f (Set.Icc a (a + N)))
    (hf' : ∀ x ∈ Set.Ioo a (a + N), HasDerivAt f (f' x) x)
    (hf'' : ∀ x ∈ Set.Ioo a (a + N), HasDerivAt f' (f'' x) x)
    (hbound : ∀ x ∈ Set.Ioo a (a + N), L ≤ |f'' x| ∧ |f'' x| ≤ c * L) :
    (nearIntegerCount f a N δ : ℝ) ≤
      3 * ((3 * c) ^ (1 / 3 : ℝ) * N * L ^ (1 / 3 : ℝ) + √(12 * c) * N * √δ) + 1 := by
  have hc : 0 < c := by nlinarith [mul_nonneg hN hL.le]
  set α := (3 * c) ^ (1 / 3 : ℝ) * L ^ (1 / 3 : ℝ) with hα_def
  set β := √(12 * c) * √δ with hβ_def
  have hα3 : α ^ 3 = 3 * c * L := by
    rw [hα_def, ← Real.mul_rpow (by positivity) hL.le, one_div]
    exact_mod_cast Real.rpow_inv_natCast_pow (n := 3) (by positivity) (by norm_num)
  have hα : 0 < α := by positivity
  have hβ : 0 ≤ β := by positivity
  rw [show 3 * ((3 * c) ^ (1 / 3 : ℝ) * N * L ^ (1 / 3 : ℝ) + √(12 * c) * N * √δ) + 1 =
    3 * N * (α + β) + 1 by ring]
  -- For `δ ≤ 0` nothing is counted.
  rcases le_or_gt δ 0 with hδ | hδ
  · rw [nearIntegerCount_def, filter_false_of_mem fun n _ ↦ (hδ.trans (distInt_nonneg _)).not_gt]
    simp only [card_empty, Nat.cast_zero]
    positivity
  have hβ2 : β ^ 2 = 12 * c * δ := by
    rw [hβ_def, ← Real.sqrt_mul (by positivity), Real.sq_sqrt (by positivity)]
  -- If `α ≥ 1` or `β ≥ 1`, the trivial bound `N + 1` suffices; otherwise choose `A`.
  by_cases hsmall : α < 1 ∧ β < 1
  swap
  · refine (nearIntegerCount_le f a δ (by linarith)).trans ?_
    have : 1 ≤ α + β := by
      rcases not_and_or.mp hsmall with h | h <;> linarith [not_lt.mp h]
    nlinarith
  obtain ⟨hα1, hβ1⟩ := hsmall
  refine (nearIntegerCount_le_three_mul_max hα hα1 (by positivity) hβ1 hα3 hβ2 hN hδ.le hL hNL hf
    hf' hf'' hbound).trans ?_
  nlinarith [max_le_add_of_nonneg hα.le hβ]

/-- **Second-derivative test for near-integer points, `C²` form.** If `f` is twice continuously
differentiable on `[a, a + N]` and its second derivative within this interval satisfies
`L ≤ |f''| ≤ c L` with `N ≥ 0`, `L > 0` and `c N L ≥ 1`, then
`R(f, a, N, δ) ≤ 3 ((3c)^{1/3} N L^{1/3} + (12c)^{1/2} N δ^{1/2}) + 1`. -/
theorem nearIntegerCount_le_of_contDiffOn_two (hN : 0 ≤ N) (hL : 0 < L) (hNL : 1 ≤ c * N * L)
    (hf : ContDiffOn ℝ 2 f (Set.Icc a (a + N)))
    (hbound : ∀ x ∈ Set.Icc a (a + N), L ≤ |iteratedDerivWithin 2 f (Set.Icc a (a + N)) x| ∧
      |iteratedDerivWithin 2 f (Set.Icc a (a + N)) x| ≤ c * L) :
    (nearIntegerCount f a N δ : ℝ) ≤
      3 * ((3 * c) ^ (1 / 3 : ℝ) * N * L ^ (1 / 3 : ℝ) + √(12 * c) * N * √δ) + 1 := by
  have hN0 : 0 < N := by
    rcases hN.eq_or_lt with rfl | hN
    · simp at hNL; linarith
    · exact hN
  have hs : UniqueDiffOn ℝ (Set.Icc a (a + N)) := uniqueDiffOn_Icc (by linarith)
  have hf1 : ContDiffOn ℝ 1 (derivWithin f (Set.Icc a (a + N))) (Set.Icc a (a + N)) :=
    hf.derivWithin hs (by norm_num)
  refine nearIntegerCount_le_of_hasDerivAt_of_hasDerivAt hN hL hNL hf.continuousOn
    (f' := derivWithin f (Set.Icc a (a + N)))
    (f'' := iteratedDerivWithin 2 f (Set.Icc a (a + N))) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    fun x hx ↦ hbound x (Set.Ioo_subset_Icc_self hx)
  · exact (hf.differentiableOn (by norm_num) x (Set.Ioo_subset_Icc_self hx)).hasDerivWithinAt
      |>.hasDerivAt (Icc_mem_nhds hx.1 hx.2)
  · rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]
    exact (hf1.differentiableOn one_ne_zero x (Set.Ioo_subset_Icc_self hx)).hasDerivWithinAt
      |>.hasDerivAt (Icc_mem_nhds hx.1 hx.2)

end SecondDerivative

end TauCeti

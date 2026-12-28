/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.BoundedVariation

import Mathlib.Order.SuccPred.IntervalSucc

/-!
# Riemann sums of functions of bounded variation on a half-line

If `f` is integrable and of bounded variation on `(a, ∞)`, then for every step `h > 0` the series
of its values at the points `a + (n + 1) h` converges absolutely, and the Riemann sum
`h ∑ f(a + (n + 1) h)` differs from `∫_a^∞ f` by at most `h` times the variation of `f`. No
continuity is assumed. For antitone functions the corresponding comparisons are in
`TauCeti.Analysis.SumIntegralComparisons`.

## Main results

* `BoundedVariationOn.summable_norm_comp_add_mul`: absolute convergence of the values on the grid.
* `BoundedVariationOn.norm_smul_tsum_sub_integral_Ioi_le`: the error bound.
-/

public section

open MeasureTheory Set

namespace BoundedVariationOn

variable {E : Type*} [NormedAddCommGroup E] {f : ℝ → E} {a h : ℝ}

/-- The grid `a + n h` of step `h > 0` is monotone. -/
private theorem monotone_grid (hh : 0 < h) : Monotone fun n : ℕ ↦ a + n * h := fun m n hmn ↦ by
  have : (m : ℝ) ≤ n := by exact_mod_cast hmn
  dsimp only
  gcongr

/-- The variations of `f` over the cells `(a, ∞) ∩ [a + n h, a + (n + 1) h]` of a grid add up to
at most the variation of `f` on `(a, ∞)`. -/
private theorem tsum_eVariationOn_grid_le (hh : 0 < h) :
    ∑' n : ℕ, eVariationOn f (Ioi a ∩ Icc (a + n * h) (a + (n + 1 : ℕ) * h)) ≤
      eVariationOn f (Ioi a) := by
  refine ENNReal.tsum_le_of_sum_range_le fun n ↦ ?_
  rw [eVariationOn.sum f (monotone_grid hh) fun i hi _ ↦ by
    have : (0 : ℝ) < i := by exact_mod_cast hi
    simpa using mul_pos this hh]
  exact eVariationOn.mono f inter_subset_left

/-- On one cell of the grid, `h f(a + (n + 1) h)` differs from the integral of `f` by at most `h`
times the variation of `f` on the cell. -/
private theorem norm_smul_sub_setIntegral_le [NormedSpace ℝ E] [CompleteSpace E]
    (hf : BoundedVariationOn f (Ioi a)) (hi : IntegrableOn f (Ioi a)) (hh : 0 < h) (n : ℕ) :
    ‖h • f (a + (n + 1 : ℕ) * h) - ∫ t in Ioc (a + n * h) (a + (n + 1 : ℕ) * h), f t‖ ≤
      h * (eVariationOn f (Ioi a ∩ Icc (a + n * h) (a + (n + 1 : ℕ) * h))).toReal := by
  have hn : (0 : ℝ) ≤ n * h := by positivity
  have hlen : a + (n + 1 : ℕ) * h - (a + n * h) = h := by push_cast; ring
  have hsub : Ioc (a + n * h) (a + (n + 1 : ℕ) * h) ⊆
      Ioi a ∩ Icc (a + n * h) (a + (n + 1 : ℕ) * h) := fun t ht ↦
    ⟨(le_add_of_nonneg_right hn).trans_lt ht.1, Ioc_subset_Icc_self ht⟩
  have hend : a + (n + 1 : ℕ) * h ∈ Ioc (a + n * h) (a + (n + 1 : ℕ) * h) :=
    ⟨by linarith, le_rfl⟩
  have hvol : volume.real (Ioc (a + n * h) (a + (n + 1 : ℕ) * h)) = h := by
    rw [Real.volume_real_Ioc_of_le (by linarith), hlen]
  have hconst : h • f (a + (n + 1 : ℕ) * h) =
      ∫ _ in Ioc (a + n * h) (a + (n + 1 : ℕ) * h), f (a + (n + 1 : ℕ) * h) := by
    rw [setIntegral_const, hvol]
  rw [hconst, ← integral_sub (integrableOn_const measure_Ioc_lt_top.ne)
    (hi.mono_set (hsub.trans inter_subset_left))]
  have hbound (t : ℝ) (ht : t ∈ Ioc (a + n * h) (a + (n + 1 : ℕ) * h)) :
      ‖f (a + (n + 1 : ℕ) * h) - f t‖ ≤
        (eVariationOn f (Ioi a ∩ Icc (a + n * h) (a + (n + 1 : ℕ) * h))).toReal := by
    rw [← dist_eq_norm, dist_edist]
    exact ENNReal.toReal_mono (hf.mono inter_subset_left)
      (eVariationOn.edist_le f (hsub hend) (hsub ht))
  exact (norm_setIntegral_le_of_norm_le_const measure_Ioc_lt_top hbound).trans_eq
    (by rw [hvol, mul_comm])

/-- The integrals of `f` over the cells `(a + n h, a + (n + 1) h]` add up to `∫_a^∞ f`. -/
private theorem hasSum_setIntegral_grid [NormedSpace ℝ E] (hi : IntegrableOn f (Ioi a))
    (hh : 0 < h) :
    HasSum (fun n : ℕ ↦ ∫ t in Ioc (a + n * h) (a + (n + 1 : ℕ) * h), f t)
      (∫ t in Ioi a, f t) := by
  have hunion : ⋃ n : ℕ, Ioc (a + n * h) (a + (n + 1 : ℕ) * h) = Ioi a := by
    have hbdd : ¬BddAbove (range fun n : ℕ ↦ a + n * h) := by
      rintro ⟨C, hC⟩
      obtain ⟨n, hn⟩ := exists_nat_gt ((C - a) / h)
      have h₁ : a + n * h ≤ C := hC ⟨n, rfl⟩
      rw [div_lt_iff₀ hh] at hn
      linarith
    simpa using iUnion_Ioc_map_succ_eq_Ioi (f := fun n : ℕ ↦ a + n * h)
      (fun n ↦ monotone_grid hh bot_le) hbdd
  rw [← hunion] at hi ⊢
  exact hasSum_integral_iUnion (fun _ ↦ measurableSet_Ioc)
    (monotone_grid hh).pairwise_disjoint_on_Ioc_succ hi

/-- If `f` is integrable and of bounded variation on `(a, ∞)`, its values on the grid
`a + (n + 1) h`, `n : ℕ`, are absolutely summable for every step `h > 0`. -/
theorem summable_norm_comp_add_mul (hf : BoundedVariationOn f (Ioi a))
    (hi : IntegrableOn f (Ioi a)) (hh : 0 < h) :
    Summable fun n : ℕ ↦ ‖f (a + (n + 1) * h)‖ := by
  have hg : BoundedVariationOn (fun t ↦ ‖f t‖) (Ioi a) :=
    lipschitzWith_one_norm.comp_boundedVariationOn hf
  have hV := ENNReal.summable_toReal (ne_top_of_le_ne_top hg (tsum_eVariationOn_grid_le hh))
  have hd := Summable.of_norm_bounded (hV.mul_left h) (hg.norm_smul_sub_setIntegral_le hi.norm hh)
  refine (summable_mul_left_iff hh.ne').mp
    ((hd.add (hasSum_setIntegral_grid hi.norm hh).summable).congr fun n ↦ ?_)
  simp

/-- **Riemann sums on a half-line.** If `f` is integrable and of bounded variation on `(a, ∞)`,
then for every step `h > 0` the Riemann sum `h ∑ f(a + (n + 1) h)` differs from `∫_a^∞ f` by at
most `h` times the variation of `f` on `(a, ∞)`. -/
theorem norm_smul_tsum_sub_integral_Ioi_le [NormedSpace ℝ E] [CompleteSpace E]
    (hf : BoundedVariationOn f (Ioi a)) (hi : IntegrableOn f (Ioi a)) (hh : 0 < h) :
    ‖h • ∑' n : ℕ, f (a + (n + 1) * h) - ∫ t in Ioi a, f t‖ ≤
      h * (eVariationOn f (Ioi a)).toReal := by
  have hle := tsum_eVariationOn_grid_le (f := f) (a := a) hh
  have hV := ENNReal.summable_toReal (ne_top_of_le_ne_top hf hle)
  have hs := (hf.summable_norm_comp_add_mul hi hh).of_norm
  have hd := (hs.hasSum.const_smul h).sub (hasSum_setIntegral_grid hi hh)
  rw [← hd.tsum_eq]
  refine (tsum_of_norm_bounded (hV.mul_left h).hasSum fun n ↦ ?_).trans ?_
  · simpa using hf.norm_smul_sub_setIntegral_le hi hh n
  · rw [tsum_mul_left, ← ENNReal.tsum_toReal_eq fun n ↦ hf.mono inter_subset_left]
    gcongr

end BoundedVariationOn

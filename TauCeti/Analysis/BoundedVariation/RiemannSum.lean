/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.BoundedVariation

import TauCeti.MeasureTheory.Integral.Bochner.Set
import TauCeti.Topology.EMetricSpace.BoundedVariation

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

/-- The grid `a + n h` of step `h > 0` is not bounded above. -/
private theorem not_bddAbove_grid (hh : 0 < h) :
    ¬BddAbove (range fun n : ℕ ↦ a + n * h) := fun ⟨C, hC⟩ ↦ by
  obtain ⟨n, hn⟩ := exists_nat_gt ((C - a) / h)
  have h₁ : a + n * h ≤ C := hC ⟨n, rfl⟩
  rw [div_lt_iff₀ hh] at hn
  linarith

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

/-- If `f` is integrable and of bounded variation on `(a, ∞)`, its values on the grid
`a + (n + 1) h`, `n : ℕ`, are absolutely summable for every step `h > 0`. -/
theorem summable_norm_comp_add_mul (hf : BoundedVariationOn f (Ioi a))
    (hi : IntegrableOn f (Ioi a)) (hh : 0 < h) :
    Summable fun n : ℕ ↦ ‖f (a + (n + 1) * h)‖ := by
  have hg : BoundedVariationOn (fun t ↦ ‖f t‖) (Ioi a) :=
    lipschitzWith_one_norm.comp_boundedVariationOn hf
  have hV := ENNReal.summable_toReal
    (ne_top_of_le_ne_top hg (eVariationOn.tsum_inter_Icc_le _ _ (monotone_grid (a := a) hh)))
  have hI := IntegrableOn.hasSum_setIntegral_Ioc (u := fun n : ℕ ↦ a + n * h)
    (by simpa [IntegrableOn] using hi.norm) (monotone_grid hh) (not_bddAbove_grid hh)
  have hd := Summable.of_norm_bounded (hV.mul_left h) (hg.norm_smul_sub_setIntegral_le hi.norm hh)
  refine (summable_mul_left_iff hh.ne').mp
    ((hd.add hI.summable).congr fun n ↦ ?_)
  simp

/-- **Riemann sums on a half-line.** If `f` is integrable and of bounded variation on `(a, ∞)`,
then for every step `h > 0` the Riemann sum `h ∑ f(a + (n + 1) h)` differs from `∫_a^∞ f` by at
most `h` times the variation of `f` on `(a, ∞)`. -/
theorem norm_smul_tsum_sub_integral_Ioi_le [NormedSpace ℝ E] [CompleteSpace E]
    (hf : BoundedVariationOn f (Ioi a)) (hi : IntegrableOn f (Ioi a)) (hh : 0 < h) :
    ‖h • ∑' n : ℕ, f (a + (n + 1) * h) - ∫ t in Ioi a, f t‖ ≤
      h * (eVariationOn f (Ioi a)).toReal := by
  have hle := eVariationOn.tsum_inter_Icc_le f (Ioi a) (monotone_grid (a := a) hh)
  have hI := IntegrableOn.hasSum_setIntegral_Ioc (u := fun n : ℕ ↦ a + n * h)
    (by simpa using hi) (monotone_grid hh) (not_bddAbove_grid hh)
  simp only [Nat.cast_zero, zero_mul, add_zero] at hI
  have hV := ENNReal.summable_toReal (ne_top_of_le_ne_top hf hle)
  have hs := (hf.summable_norm_comp_add_mul hi hh).of_norm
  have hd := (hs.hasSum.const_smul h).sub hI
  rw [← hd.tsum_eq]
  refine (tsum_of_norm_bounded (hV.mul_left h).hasSum fun n ↦ ?_).trans ?_
  · simpa using hf.norm_smul_sub_setIntegral_le hi hh n
  · rw [tsum_mul_left, ← ENNReal.tsum_toReal_eq fun n ↦ hf.mono inter_subset_left]
    gcongr

end BoundedVariationOn

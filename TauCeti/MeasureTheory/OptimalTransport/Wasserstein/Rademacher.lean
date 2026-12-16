/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
public import TauCeti.Probability.Distributions.Rademacher.Basic
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein

/-!
# The `W₁`-distance from the Rademacher law to a symmetric law

Let `μ` be a negation-invariant probability law on `ℝ` with a finite first moment. Its
`1`-Wasserstein distance to the Rademacher law, with masses `1/2` at `±1`, is `E | |X| - 1 |` for
`X ∼ μ`. For a `1`-Lipschitz test function `f`, negation invariance replaces `E f(X)` by
`E (f(|X|) + f(-|X|)) / 2`, and each of `f(1) - f(|X|)` and `f(-1) - f(-|X|)` is at most
`| |X| - 1 |`; so Kantorovich–Rubinstein duality bounds the distance by `E | |X| - 1 |`. The
`1`-Lipschitz function `x ↦ | |x| - 1 |`, which vanishes at both atoms, attains this bound.

## Main results

* `TauCeti.wassersteinEDist_rademacherMeasure_of_isNegInvariant`: the `W₁`-distance from the
  Rademacher law to a negation-invariant law with a finite first moment is `E | |X| - 1 |`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TauCeti

/-- The Rademacher law, with masses `1/2` at `±1`, is at `1`-Wasserstein distance
`E | |X| - 1 |` from a negation-invariant probability law `X ∼ μ` on `ℝ` with a finite first
moment. By Kantorovich–Rubinstein duality it suffices to compare expectations of `1`-Lipschitz
functions: symmetrizing `μ` bounds every such difference by `E | |X| - 1 |`, and the
`1`-Lipschitz function `x ↦ | |x| - 1 |`, which vanishes at both atoms, attains it. -/
theorem wassersteinEDist_rademacherMeasure_of_isNegInvariant {μ : Measure ℝ}
    [IsProbabilityMeasure μ] [μ.IsNegInvariant] (hμ : HasFiniteMoment 1 μ) :
    wassersteinEDist 1 Probability.rademacherMeasure μ = ENNReal.ofReal (∫ x, |(|x| - 1)| ∂μ) := by
  set g : ℝ → ℝ := fun x => |(|x| - 1)|
  have hg : LipschitzWith 1 g := LipschitzWith.of_dist_le_mul fun x y => by
    simp only [g, Real.dist_eq, NNReal.coe_one, one_mul]
    refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
    rw [sub_sub_sub_cancel_right]
    exact abs_abs_sub_abs_le_abs_sub x y
  have hgμ := hμ.integrable_of_lipschitzWith hg
  rw [wassersteinEDist_one_eq_iSup
    (hasFiniteMoment_iff_memLp_id.2 (memLp_one_iff_integrable.2
      (Probability.integrable_rademacherMeasure _))) hμ]
  refine le_antisymm (iSup₂_le fun f hf => ENNReal.ofReal_le_ofReal ?_) ?_
  · -- average `f` over `x` and `-x`, then compare `f(±1)` with `f(±|x|)`
    have hfμ := hμ.integrable_of_lipschitzWith hf
    have hle : ∀ a b, f a - f b ≤ |a - b| := fun a b =>
      (le_abs_self _).trans (by simpa [Real.dist_eq] using hf.dist_le_mul a b)
    have key : ∀ x, (f (-1) + f 1) / 2 - (f x + f (-x)) / 2 ≤ g x := fun x => by
      have h₁ := hle 1 x
      have h₂ := hle (-1) (-x)
      have h₃ := hle 1 (-x)
      have h₄ := hle (-1) x
      rcases le_or_gt 0 x with hx | hx
      · rw [abs_sub_comm] at h₁
        rw [show (-1 : ℝ) - -x = x - 1 by ring] at h₂
        simp only [g, abs_of_nonneg hx]
        linarith
      · rw [show (1 : ℝ) - -x = -(-x - 1) by ring, abs_neg] at h₃
        rw [show (-1 : ℝ) - x = -x - 1 by ring] at h₄
        simp only [g, abs_of_neg hx]
        linarith
    have hneg : Integrable (fun x => f (-x)) μ := hfμ.comp_neg
    have hsum : Integrable (fun x => (f x + f (-x)) / 2) μ := (hfμ.add hneg).div_const 2
    calc ∫ x, f x ∂Probability.rademacherMeasure - ∫ x, f x ∂μ
        = ∫ x, ((f (-1) + f 1) / 2 - (f x + f (-x)) / 2) ∂μ := by
          rw [integral_sub (integrable_const _) hsum, integral_const, integral_div,
            integral_add hfμ hneg, integral_neg_eq_self,
            Probability.integral_rademacherMeasure]
          simp only [probReal_univ, smul_eq_mul, one_mul]
          ring
      _ ≤ ∫ x, g x ∂μ :=
          integral_mono ((integrable_const _).sub hsum) hgμ key
  · -- the test function `-g` vanishes at `±1`
    refine le_iSup₂_of_le (fun x => -g x) hg.neg (le_of_eq ?_)
    simp [g, Probability.integral_rademacherMeasure, integral_neg]

end TauCeti

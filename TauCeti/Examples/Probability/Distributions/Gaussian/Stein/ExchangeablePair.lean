/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.Stein.ExchangeablePair
public import TauCeti.Probability.Distributions.Rademacher.Basic
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Gaussian.Real

/-!
# Checks for the exchangeable-pair normal approximation

Let `γ = gaussianReal 0 1`. The bound
`W₁(law of W, γ) ≤ √(2/π) E|1 - E[(W′ - W)² | m] / (2a)| + E|W′ - W|³ / (3a)` of
`TauCeti.Probability.wassersteinEDist_le_of_steinPair` is evaluated for two pairs.

* A Rademacher sign `W` and `W′ = -W`: the pair is exchangeable with `E[W′ | m] = (1 - 2) W`, so
  `a = 2`, a value above `1`. Here `(W′ - W)² = 4 = 2a`, and the bound is `8/6 = 4/3`.
* `W = W′ = 0`, with any `a > 0`: the bound is `√(2/π)`, which is the distance `E|Z|` from the unit
  mass at `0` to `γ`. So the constant `√(2/π)` cannot be lowered.
-/

open MeasureTheory ProbabilityTheory Real TauCeti.Probability

public section

namespace TauCeti.Examples.SteinExchangeablePair

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- **A pair with `a = 2`.** For a Rademacher sign `W`, the pair `(W, -W)` bounds the distance of
the law of `W` from the standard normal law by `4/3`. -/
example {W : Ω → ℝ} (hW : HasLaw W rademacherMeasure P) :
    wassersteinEDist 1 (P.map W) (gaussianReal 0 1) ≤ ENNReal.ofReal (4 / 3) := by
  have hWm : AEStronglyMeasurable W P := hW.aemeasurable.aestronglyMeasurable
  have habs : ∀ᵐ ω ∂P, |W ω| = 1 := hW.ae_norm_eq_one_of_rademacherMeasure
  have hbd : MemLp W 3 P := .of_bound hWm 1 (habs.mono fun ω hω => hω.le)
  have hdiff : ∀ᵐ ω ∂P, |-W ω - W ω| = 2 := habs.mono fun ω hω => by
    rw [show -W ω - W ω = -(2 * W ω) by ring, abs_neg, abs_mul, hω]
    norm_num
  -- the pair is exchangeable since the law of `W` is symmetric
  have hneg : IdentDistrib W (fun ω => -W ω) P P := by
    refine hW.identDistrib ⟨hW.aemeasurable.neg, ?_⟩
    rw [← rademacherMeasure_map_neg, ← hW.map_eq,
      AEMeasurable.map_map_of_aemeasurable measurable_neg.aemeasurable hW.aemeasurable]
    rfl
  have hexch : P.map (fun ω => (W ω, -W ω)) = P.map fun ω => (-W ω, W ω) := by
    simpa [Function.comp_def] using (hneg.comp (measurable_id.prodMk measurable_neg)).map_eq
  have hcond : P[fun ω => -W ω | mΩ] =ᵐ[P] fun ω => (1 - 2) * W ω :=
    (condExp_of_aestronglyMeasurable' le_rfl hWm.neg (hbd.integrable (by norm_num)).neg).trans
      (.of_forall fun ω => by norm_num)
  have hsq : P[fun ω => (-W ω - W ω) ^ 2 | mΩ] =ᵐ[P] fun _ => 4 :=
    (condExp_congr_ae (g := fun _ => (4 : ℝ)) (hdiff.mono fun ω hω => by
      rw [← sq_abs, hω]
      norm_num)).trans (condExp_const le_rfl _).eventuallyEq
  have h1 : ∫ ω, |1 - P[fun ω => (-W ω - W ω) ^ 2 | mΩ] ω / (2 * 2)| ∂P = 0 :=
    integral_eq_const (hsq.mono fun ω hω => by rw [hω]; norm_num)
  have h2 : ∫ ω, |-W ω - W ω| ^ 3 ∂P = 2 ^ 3 :=
    integral_eq_const (hdiff.mono fun ω hω => congrArg (· ^ 3) hω)
  refine (wassersteinEDist_le_of_steinPair (W' := fun ω => -W ω) le_rfl hWm hexch
    (hbd.integrable (by norm_num)) (hbd.neg.sub hbd) two_pos hcond).trans_eq ?_
  rw [h1, h2]
  norm_num

/-- **The constant `√(2/π)` is sharp.** For `W = W′ = 0` and every `a > 0`, the bound is an
equality. -/
example {a : ℝ} :
    wassersteinEDist 1 (P.map fun _ => (0 : ℝ)) (gaussianReal 0 1) =
      ENNReal.ofReal (√(2 / π) * ∫ ω, |1 - P[fun _ : Ω => ((0 : ℝ) - 0) ^ 2 | mΩ] ω / (2 * a)| ∂P +
        (∫ _, |(0 : ℝ) - 0| ^ 3 ∂P) / (3 * a)) := by
  have h : P[fun _ : Ω => ((0 : ℝ) - 0) ^ 2 | mΩ] = fun _ => ((0 : ℝ) - 0) ^ 2 :=
    condExp_const le_rfl _
  rw [h, Measure.map_const, measure_univ, one_smul, wassersteinEDist_dirac_gaussianReal]
  simp

end TauCeti.Examples.SteinExchangeablePair

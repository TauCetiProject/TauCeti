/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.UMD.Tangent
public import TauCeti.Probability.IdentDistrib.Independent

/-!
# UMD comparison for conditionally independent tangent martingales

Two martingales starting at the same value and having conditionally independent, tangent
increments have comparable terminal Lᵖ seminorms, with the real-sign UMD constant. Indeed,
their increment pairs are conditionally exchangeable. Interchanging the paths gives the
reverse comparison with the same constant.

The finite-measure theorem uses Mathlib's conditional independence directly. On an infinite
measure space, independence is tested on finite-measure past events, while the conditioning
levels are sigma-finite. No separability of the Banach space or terminal Lᵖ assumption is
needed. Complex Banach spaces use their underlying real spaces.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §4.4, Theorems 4.4.9–4.4.14, pp. 324–328.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace TauCeti.UMD

variable {Ω E : Type*} {m : MeasurableSpace Ω} [StandardBorelSpace Ω] {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E]
  {F : Filtration ℕ m} {f g : ℕ → Ω → E} {p : ℝ≥0∞} {C : ℝ≥0}

/-- Conditionally independent tangent martingales starting at the same value satisfy the
terminal comparison with the real-sign cube bound, on any finite measure space. Only
increments before the chosen horizon are tested. -/
theorem CubeBound.eLpNorm_le_of_condIndepFun_martingaleOnCover [IsFiniteMeasure μ]
    (hC : CubeBound ℝ E p C) (hf : MartingaleOnCover f F μ)
    (hg : MartingaleOnCover g F μ) (n : ℕ)
    (htangent : ∀ j < n, CondIdentDistrib (F j)
      (fun ω ↦ f (j + 1) ω - f j ω) (fun ω ↦ g (j + 1) ω - g j ω) μ)
    (hind : ∀ j < n, CondIndepFun (F j) (F.le j)
      (fun ω ↦ f (j + 1) ω - f j ω) (fun ω ↦ g (j + 1) ω - g j ω) μ)
    (hstart : f 0 =ᵐ[μ] g 0) (hp : 1 ≤ p) (hptop : p ≠ ∞) :
    eLpNorm (g n) p μ ≤ C * eLpNorm (f n) p μ := by
  apply hC.eLpNorm_le_of_exchangeable_martingaleOnCover hf hg n _ hstart hp hptop
  intro j hj
  exact (hind j hj).condIdentDistrib_swap (htangent j hj)

/-- The same terminal comparison on an infinite measure space, with conditional independence
tested after restriction to each finite-measure past event. Sigma-finiteness is required only
at the initial conditioning level; neither terminal value needs to belong to Lᵖ. -/
theorem CubeBound.eLpNorm_le_of_condIndepFun_restrict_martingaleOnCover
    [SigmaFinite (μ.trim (F.le 0))] (hC : CubeBound ℝ E p C)
    (hf : MartingaleOnCover f F μ) (hg : MartingaleOnCover g F μ) (n : ℕ)
    (htangent : ∀ j < n, CondIdentDistrib (F j)
      (fun ω ↦ f (j + 1) ω - f j ω) (fun ω ↦ g (j + 1) ω - g j ω) μ)
    (hind : ∀ j < n, ∀ s, MeasurableSet[F j] s → ∀ hs : μ s < ∞,
      letI : IsFiniteMeasure (μ.restrict s) := ⟨by simpa using hs⟩
      CondIndepFun (F j) (F.le j)
        (fun ω ↦ f (j + 1) ω - f j ω) (fun ω ↦ g (j + 1) ω - g j ω) (μ.restrict s))
    (hstart : f 0 =ᵐ[μ] g 0) (hp : 1 ≤ p) (hptop : p ≠ ∞) :
    eLpNorm (g n) p μ ≤ C * eLpNorm (f n) p μ := by
  apply hC.eLpNorm_le_of_exchangeable_martingaleOnCover hf hg n _ hstart hp hptop
  intro j hj
  have : SigmaFinite (μ.trim (F.le j)) :=
    sigmaFiniteTrim_mono (F.le j) (F.mono (Nat.zero_le j))
  exact (htangent j hj).swap_of_condIndepFun_restrict (F.le j) (hind j hj)

end TauCeti.UMD

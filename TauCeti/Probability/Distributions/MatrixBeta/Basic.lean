/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.HasLaw
public import TauCeti.MeasureTheory.Measure.SelfAdjointMatrix.Beta
import TauCeti.MeasureTheory.Measure.Prod.Map

/-!
# The matrix Beta law of the ratio of two matrix Gamma variables

Let `A` and `B` be independent random positive definite matrices over `ℝ` or `ℂ` with matrix Gamma
laws of the same rate. Then the ratio `(A + B) ^ (-1/2) * A * (A + B) ^ (-1/2)`
(`TauCeti.SelfAdjointMatrix.betaRatio`) has a matrix Beta law and is independent of `A + B`. The
laws are given up to normalization, as multiples of `TauCeti.SelfAdjointMatrix.detExpMeasure` and
`TauCeti.SelfAdjointMatrix.detBetaMeasure`.

## Main results

* `ProbabilityTheory.HasLaw.betaRatio_prodMk_add`: the joint law of the ratio and the sum.
* `ProbabilityTheory.HasLaw.indepFun_betaRatio_add`: the ratio is independent of the sum.
* `ProbabilityTheory.HasLaw.exists_hasLaw_betaRatio_smul_detBetaMeasure`: the law of the ratio.

## References

* R. J. Muirhead, *Aspects of Multivariate Statistical Theory*, Wiley (1982), Theorem 3.3.1.
-/

public section

open MeasureTheory TauCeti.SelfAdjointMatrix
open scoped ENNReal

namespace ProbabilityTheory.HasLaw

variable {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] {n : ℕ}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {A B : Ω → selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) 𝕜)} {a b θ : ℝ} {c₁ c₂ : ℝ≥0∞}

/-- **The joint law of the ratio and the sum, up to normalization.** If `A` and `B` are independent
with laws proportional to the matrix Gamma measures `detExpMeasure 𝕜 n a θ` and
`detExpMeasure 𝕜 n b θ`, then the joint law of `(A + B) ^ (-1/2) * A * (A + B) ^ (-1/2)` and `A + B`
is proportional to the product of a matrix Beta measure and a matrix Gamma measure. -/
theorem betaRatio_prodMk_add (hA : HasLaw A (c₁ • detExpMeasure 𝕜 n a θ) P)
    (hB : HasLaw B (c₂ • detExpMeasure 𝕜 n b θ) P) (hAB : IndepFun A B P) :
    HasLaw (fun ω ↦ (betaRatio (A ω) (B ω), A ω + B ω))
      ((c₁ * c₂) • (detBetaMeasure 𝕜 n a b).prod (detExpMeasure 𝕜 n (a + b) θ)) P := by
  refine HasLaw.fun_comp (Y := fun p ↦ (betaRatio p.1 p.2, p.1 + p.2)) ⟨by fun_prop, ?_⟩
    (hAB.hasLaw_prod hA hB)
  rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
    Measure.map_smul _ (by fun_prop), map_betaRatio_add_prod_detExpMeasure]

/-- **The ratio is independent of the sum.** Let `A` and `B` be independent random positive definite
matrices over `ℝ` or `ℂ` whose laws are proportional to `(det A) ^ a * exp (-θ tr A) d_* A` and
`(det B) ^ b * exp (-θ tr B) d_* B`, with the same `θ`. Then
`(A + B) ^ (-1/2) * A * (A + B) ^ (-1/2)` is independent of `A + B`. -/
theorem indepFun_betaRatio_add (hA : HasLaw A (c₁ • detExpMeasure 𝕜 n a θ) P)
    (hB : HasLaw B (c₂ • detExpMeasure 𝕜 n b θ) P) (hAB : IndepFun A B P) :
    IndepFun (fun ω ↦ betaRatio (A ω) (B ω)) (fun ω ↦ A ω + B ω) P := by
  have h := hA.betaRatio_prodMk_add hB hAB
  have : IsProbabilityMeasure (P.map fun ω ↦ (betaRatio (A ω) (B ω), A ω + B ω)) :=
    (Measure.isProbabilityMeasure_map_iff h.aemeasurable).2 inferInstance
  have h' := Measure.eq_prod_map_fst_map_snd_of_eq_smul_prod h.map_eq
  rw [← Measure.fst, ← Measure.snd, Measure.fst_map_prodMk₀ h.aemeasurable.fst h.aemeasurable.snd,
    Measure.snd_map_prodMk₀ h.aemeasurable.fst h.aemeasurable.snd] at h'
  exact (indepFun_iff_map_prod_eq_prod_map_map h.aemeasurable.fst h.aemeasurable.snd).2 h'

/-- **The matrix Beta law of the ratio, up to normalization.** Let `A` and `B` be independent random
positive definite matrices over `ℝ` or `ℂ` whose laws are proportional to
`(det A) ^ a * exp (-θ tr A) d_* A` and `(det B) ^ b * exp (-θ tr B) d_* B`, with the same `θ`. Then
the law of `(A + B) ^ (-1/2) * A * (A + B) ^ (-1/2)` is a multiple of
`(det U) ^ (a - h) * (det (1 - U)) ^ (b - h) dU` on `0 < U < 1`, where `h = dimDivRank 𝕜 n`. -/
theorem exists_hasLaw_betaRatio_smul_detBetaMeasure
    (hA : HasLaw A (c₁ • detExpMeasure 𝕜 n a θ) P)
    (hB : HasLaw B (c₂ • detExpMeasure 𝕜 n b θ) P) (hAB : IndepFun A B P) :
    ∃ c : ℝ≥0∞, HasLaw (fun ω ↦ betaRatio (A ω) (B ω)) (c • detBetaMeasure 𝕜 n a b) P := by
  refine ⟨c₁ * c₂ * detExpMeasure 𝕜 n (a + b) θ .univ, HasLaw.fun_comp
    ⟨measurable_fst.aemeasurable, ?_⟩ (hA.betaRatio_prodMk_add hB hAB)⟩
  rw [Measure.map_smul _ measurable_fst.aemeasurable, Measure.map_fst_prod, smul_smul]

end ProbabilityTheory.HasLaw

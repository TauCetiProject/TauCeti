/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.RBounded.Basic
public import TauCeti.Probability.RandomSums.Bochner
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.Probability.RandomSums.Norm.Semicontinuity

/-!
# Family bounds of pointwise operators on Bochner spaces

An operator `F` on `Lᵖ(μ; X)` acts pointwise if there is a function `A` from the measure space to
the bounded operators with `F f = A (·) (f ·)` almost everywhere, for every `f`. Fubini's theorem
identifies the random `Lᵖ` norm of a finite sum in `Lᵖ(μ; X)` with the `Lᵖ(μ)` norm of the random
`Lᵖ` norms of its values (`MeasureTheory.AEStronglyMeasurable.lawNorm_Lp_eq_eLpNorm_lawNorm`). So
finite tests for a family of pointwise operators reduce, at almost every point, to finite tests in
the fibres, provided the random moment equals the integrability exponent.

* `TauCeti.RBounded.familyBound_Lp_le_of_ae_eq_apply`: if every operator of a family `T` on
  `Lᵖ(μ; X) → Lᵖ(μ; Y)` acts pointwise by operators that lie in `S` almost everywhere, then
  `familyBound ν p p T ≤ familyBound ν p p S`. In particular, a family of bounded operators
  `X → Y` acting by composition on `Lᵖ(μ)` has at most its original bound.
* `TauCeti.RBounded.familyBound_Lp_le_of_ae_eq_smul`: scalar pointwise multipliers on
  `Lᵖ(μ; X)` that are almost everywhere bounded by `M` have family bound at most `M`. In
  particular the multipliers by functions in the closed unit ball of `L∞(μ)` have family
  bound at most one.

Both hold for every finite exponent `1 ≤ p < ∞` and an arbitrary measure `μ`; neither the
spaces nor the multipliers need to be complete or measurable. The first theorem holds for any
σ-finite coefficient law, and the second, which specializes it to the scalar multiples of the
identity and applies the contraction principle
(`MeasureTheory.Measure.lawNorm_smul_le_of_forall_norm_le`), for any field-symmetric probability
law. Both cover uniform signs or phases, which give R-bounds, and standard Gaussian
coefficients, which give γ-bounds.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §8.1.b, pp. 170–175.
-/

public noncomputable section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal

namespace TauCeti.RBounded

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0∞} [Fact (1 ≤ p)]

section NontriviallyNormedField

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [MeasurableSpace 𝕜] [OpensMeasurableSpace 𝕜]
  [SecondCountableTopology 𝕜] {X Y : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] {ν : Measure 𝕜} [SigmaFinite ν]

/-- Operators on `Lᵖ(μ; X) → Lᵖ(μ; Y)` that act pointwise by operators lying almost
everywhere in a family `S` have at most the bound of `S`, at every finite equal moment
`1 ≤ p < ∞`. The coefficient law is an arbitrary σ-finite measure. -/
theorem familyBound_Lp_le_of_ae_eq_apply (hp : p ≠ ∞) {S : Set (X →L[𝕜] Y)}
    {T : Set (Lp X p μ →L[𝕜] Lp Y p μ)}
    (hT : ∀ F ∈ T, ∃ A : Ω → X →L[𝕜] Y, (∀ᵐ t ∂μ, A t ∈ S) ∧
      ∀ f, F f =ᵐ[μ] fun t ↦ A t (f t)) :
    familyBound ν p p T ≤ familyBound ν p p S := by
  rcases eq_or_ne (familyBound ν p p S) ∞ with hS | hS
  · exact hS ▸ le_top
  rw [familyBound_def]
  refine iSup₂_le fun k F ↦ iSup₂_le fun hF x ↦ ?_
  -- A test with infinite input moment has ratio zero.
  rcases eq_or_ne (lawNorm ν p x) ∞ with hx | hx
  · simp [hx]
  refine ENNReal.div_le_of_le_mul ?_
  choose A hAS hA using fun i ↦ hT (F i) (hF i)
  rw [aestronglyMeasurable_id.lawNorm_Lp_eq_eLpNorm_lawNorm hp] at hx ⊢
  rw [aestronglyMeasurable_id.lawNorm_Lp_eq_eLpNorm_lawNorm hp]
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' p
    (measurable_lawNorm_apply fun i ↦ Lp.stronglyMeasurable _).aestronglyMeasurable ?_
  filter_upwards [ae_all_iff.2 hAS, ae_all_iff.2 fun i ↦ hA i (x i),
    ae_lt_top_of_eLpNorm_ne_top (zero_lt_one.trans_le Fact.out).ne' hx] with t hSt hFt hxt
  simp only [hFt, eNorm_eq_self]
  exact lawNorm_le_familyBound_mul hS hSt hxt.ne

end NontriviallyNormedField

section RCLike

variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  {ν : Measure 𝕜} [IsProbabilityMeasure ν]

/-- Scalar pointwise multipliers on `Lᵖ(μ; X)` that are almost everywhere bounded by `M` have
family bound at most `M`, at every finite equal moment `1 ≤ p < ∞` and for every field-symmetric
coefficient law. For `M = 1` this includes, in particular, the multipliers by functions in the
closed unit ball of `L∞(μ)`. -/
theorem familyBound_Lp_le_of_ae_eq_smul (hν : SymmetricLaw 𝕜 id ν) (hp : p ≠ ∞) {M : ℝ≥0}
    {T : Set (Lp X p μ →L[𝕜] Lp X p μ)}
    (hT : ∀ F ∈ T, ∃ m : Ω → 𝕜, (∀ᵐ t ∂μ, ‖m t‖ ≤ M) ∧ ∀ f, F f =ᵐ[μ] fun t ↦ m t • f t) :
    familyBound ν p p T ≤ M := by
  -- By the contraction principle, the multiples of the identity by scalars of norm at most `M`
  -- have bound at most `M`.
  have hS : familyBound ν p p
      {A : X →L[𝕜] X | ∃ c : 𝕜, ‖c‖ ≤ M ∧ A = c • ContinuousLinearMap.id 𝕜 X} ≤ M := by
    refine familyBound_le_of_forall fun k A hA x ↦ ?_
    choose c hc hAc using hA
    simp only [hAc, smul_apply, ContinuousLinearMap.id_apply]
    exact lawNorm_smul_le_of_forall_norm_le hν Fact.out hc x
  refine (familyBound_Lp_le_of_ae_eq_apply hp fun F hF ↦ ?_).trans hS
  obtain ⟨m, hm, hFm⟩ := hT F hF
  exact ⟨fun t ↦ m t • ContinuousLinearMap.id 𝕜 X, hm.mono fun t ht ↦ ⟨m t, ht, rfl⟩, hFm⟩

end RCLike

end TauCeti.RBounded

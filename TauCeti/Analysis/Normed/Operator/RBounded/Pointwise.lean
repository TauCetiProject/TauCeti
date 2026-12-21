/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.RBounded.Algebra
public import TauCeti.Probability.RandomSums.Bochner
import TauCeti.Probability.Independence.PhaseContraction

/-!
# Family bounds of pointwise operators on Bochner spaces

An operator `F` on `Lᵖ(μ; X)` acts pointwise if there is a function `A` from the measure space
to the bounded operators with `F f = A (·) (f ·)` almost everywhere, for every `f`. Fubini's
theorem identifies the random `Lᵖ` norm of a finite sum in `Lᵖ(μ; X)` with the `Lᵖ(μ)` norm of
the random `Lᵖ` norms of its values (`MeasureTheory.Measure.lawNorm_Lp_eq_eLpNorm_lawNorm`).
So finite tests for a family of pointwise operators reduce, at almost every point, to finite
tests in the fibres, provided the random moment equals the integrability exponent.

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
sign-symmetric probability law with a finite nonzero scalar `p`-moment, and the second for any
field-symmetric probability law. Both cover uniform signs or phases, which give R-bounds, and
standard Gaussian coefficients, which give γ-bounds.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §8.1.b, pp. 170–175.
-/

public noncomputable section

open MeasureTheory MeasureTheory.Measure ProbabilityTheory
open scoped ENNReal NNReal

namespace TauCeti.RBounded

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0∞} [Fact (1 ≤ p)]

section NontriviallyNormedField

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
  [SecondCountableTopology 𝕜] [NeZero (2 : 𝕜)]
  {X Y : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  {ν : Measure 𝕜} [ν.IsNegInvariant] [IsProbabilityMeasure ν]

/-- Operators on `Lᵖ(μ; X) → Lᵖ(μ; Y)` that act pointwise by operators lying almost
everywhere in a family `S` have at most the bound of `S`, at every finite equal moment
`1 ≤ p < ∞`. The coefficient law is sign-symmetric with a finite nonzero scalar `p`-moment. -/
theorem familyBound_Lp_le_of_ae_eq_apply (hp : p ≠ ∞) (hν : MemLp id p ν)
    (h0 : eLpNorm id p ν ≠ 0) {S : Set (X →L[𝕜] Y)} {T : Set (Lp X p μ →L[𝕜] Lp Y p μ)}
    (hT : ∀ F ∈ T, ∃ A : Ω → X →L[𝕜] Y, (∀ᵐ t ∂μ, A t ∈ S) ∧
      ∀ f, F f =ᵐ[μ] fun t ↦ A t (f t)) :
    familyBound ν p p T ≤ familyBound ν p p S := by
  refine familyBound_le_of_forall fun k F hF x ↦ ?_
  choose A hAS hA using fun i ↦ hT (F i) (hF i)
  rw [lawNorm_Lp_eq_eLpNorm_lawNorm hp, lawNorm_Lp_eq_eLpNorm_lawNorm hp,
    ← eLpNorm_const_mul_ennreal_of_pos (zero_lt_one.trans_le Fact.out)]
  refine eLpNorm_mono_eNorm_ae
    (measurable_lawNorm_apply fun i ↦ Lp.stronglyMeasurable _).aestronglyMeasurable ?_
  filter_upwards [ae_all_iff.2 hAS, ae_all_iff.2 fun i ↦ hA i (x i)] with t hSt hFt
  simp only [hFt, eNorm_eq_self]
  exact lawNorm_le_familyBound_mul_of_memLp hν h0 hSt _

end NontriviallyNormedField

section RCLike

variable {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  {ν : Measure 𝕜} [IsProbabilityMeasure ν]

/-- Scalar pointwise multipliers on `Lᵖ(μ; X)` that are almost everywhere bounded by `M` have
family bound at most `M`, at every finite equal moment `1 ≤ p < ∞` and for every field-symmetric
coefficient law. For `M = 1` these are the multipliers by the closed unit ball of `L∞(μ)`. -/
theorem familyBound_Lp_le_of_ae_eq_smul (hν : SymmetricLaw 𝕜 id ν) (hp : p ≠ ∞) {M : ℝ≥0}
    {T : Set (Lp X p μ →L[𝕜] Lp X p μ)}
    (hT : ∀ F ∈ T, ∃ m : Ω → 𝕜, (∀ᵐ t ∂μ, ‖m t‖ ≤ M) ∧ ∀ f, F f =ᵐ[μ] fun t ↦ m t • f t) :
    familyBound ν p p T ≤ M := by
  -- The contraction principle in `X`: scalars of norm at most `M` cost at most the factor `M`.
  have hcontr {k : ℕ} (c : Fin k → 𝕜) (hc : ∀ i, ‖c i‖ ≤ M) (y : Fin k → X) :
      lawNorm ν p (fun i ↦ c i • y i) ≤ M * lawNorm ν p y := by
    borelize X
    rcases isEmpty_or_nonempty (Fin k) with _ | ⟨⟨j⟩⟩
    · simp [lawNorm_of_isEmpty]
    -- The summands `zᵢ • yᵢ` are independent and field-symmetric under the product law.
    have hind : iIndepFun (fun i (z : Fin k → 𝕜) ↦ z i • y i) (Measure.pi fun _ ↦ ν) :=
      (iIndepFun_pi (X := fun _ (z : 𝕜) ↦ z) fun _ ↦ aemeasurable_id).comp
        (fun i (a : 𝕜) ↦ a • y i) fun _ ↦ by fun_prop
    have hsym (i : Fin k) (a : 𝕜) (ha : ‖a‖ = 1) : IdentDistrib (fun z : Fin k → 𝕜 ↦ a • z i • y i)
        (fun z ↦ z i • y i) (Measure.pi fun _ ↦ ν) (Measure.pi fun _ ↦ ν) := by
      have hcoord : IdentDistrib (fun z : Fin k → 𝕜 ↦ z i) id (Measure.pi fun _ ↦ ν) ν :=
        (measurePreserving_eval _ i).hasLaw.identDistrib (MeasurePreserving.id ν).hasLaw
      have h := symmetricLaw_iff.1 (hν.of_identDistrib hcoord) a ha
      simpa only [Function.comp_def, smul_assoc] using h.comp (measurable_smul_const (y i))
    have heq : (fun z : Fin k → 𝕜 ↦ ∑ i, z i • c i • y i) = fun z ↦ ∑ i, c i • z i • y i :=
      funext fun z ↦ Finset.sum_congr rfl fun i _ ↦ smul_comm _ _ _
    rw [lawNorm_def, lawNorm_def, heq]
    exact hind.eLpNorm_sum_smul_le_of_phase_invariant_except_one
      (fun i ↦ (by fun_prop : Continuous fun z : Fin k → 𝕜 ↦ z i • y i).aestronglyMeasurable) j
      (fun i _ ↦ hsym i) hc Fact.out
  refine familyBound_le_of_forall fun k F hF x ↦ ?_
  choose m hm hFm using fun i ↦ hT (F i) (hF i)
  rw [lawNorm_Lp_eq_eLpNorm_lawNorm hp, lawNorm_Lp_eq_eLpNorm_lawNorm hp,
    ← eLpNorm_const_mul_ennreal_of_pos (zero_lt_one.trans_le Fact.out)]
  refine eLpNorm_mono_eNorm_ae
    (measurable_lawNorm_apply fun i ↦ Lp.stronglyMeasurable _).aestronglyMeasurable ?_
  filter_upwards [ae_all_iff.2 hm, ae_all_iff.2 fun i ↦ hFm i (x i)] with t hmt hFt
  simp only [hFt, eNorm_eq_self]
  exact hcontr _ hmt _

end RCLike

end TauCeti.RBounded

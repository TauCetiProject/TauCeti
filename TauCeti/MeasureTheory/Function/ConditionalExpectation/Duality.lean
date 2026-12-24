/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.ConditionalExpectation.CondexpLp
public import TauCeti.MeasureTheory.Function.ConditionalExpectation.Linfty.Basic
public import TauCeti.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Topology.Instances.RealVectorSpace

/-!
# Transposing conditional expectation under integral pairings

Conditional expectation is its own transpose under integral pairings: `∫ B f μ[g | m]` equals
`∫ B μ[f | m] g` for every continuous bilinear map `B` and integrable `f` and `g`, whenever both
pairings are integrable (`TauCeti.integral_bilin_condExp_right_eq_left`).

On a finite measure space this gives the transpose identity for the operators on Bochner spaces at
conjugate exponents (`TauCeti.integral_bilin_condExpLpCLM`). Scalar multiplication gives
`∫ φ • E g = ∫ E φ • g` (`TauCeti.integral_smul_condExpLpCLM`), and evaluation gives the transpose
under the pairing between vector-valued and dual-valued Bochner spaces
(`TauCeti.bochnerDualMap_condExpLpCLM`). This includes the endpoint exponents and does not require
reflexivity of the fibre. Finite linear combinations of conditional differences can therefore be
transposed without identifying the whole continuous dual of a Bochner space.

At the endpoint `(1, ∞)` the measure need only be σ-finite on the sub-σ-algebra: the conditional
expectation on `L∞(μ; X⋆)` is the transpose of the conditional expectation on `L¹(μ; X)`
(`TauCeti.bochnerDualMap_condExpLinftyCLM`).

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  §1.3, pp. 50–51, and §4.2, pp. 292–294.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

variable {Ω : Type*} {m m0 : MeasurableSpace Ω} {μ : Measure Ω}

/-- **Conditional expectation is its own transpose** under integral pairings: for a continuous
bilinear map `B` and integrable `f` and `g` for which both mixed pairings are integrable,
`∫ B f μ[g | m] = ∫ B μ[f | m] g`. -/
theorem integral_bilin_condExp_right_eq_left {E F G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (B : E →L[ℝ] F →L[ℝ] G) {f : Ω → E} {g : Ω → F}
    (hf : Integrable f μ) (hg : Integrable g μ)
    (hfg : Integrable (fun ω ↦ B (f ω) (μ[g | m] ω)) μ)
    (hgf : Integrable (fun ω ↦ B (μ[f | m] ω) (g ω)) μ) :
    ∫ ω, B (f ω) (μ[g | m] ω) ∂μ = ∫ ω, B (μ[f | m] ω) (g ω) ∂μ := by
  by_cases hG : CompleteSpace G
  swap
  · simp only [integral_of_not_completeSpace hG]
  -- Without a σ-finite sub-σ-algebra both conditional expectations are zero.
  by_cases hm : m ≤ m0
  swap
  · simp [condExp_of_not_le hm]
  by_cases hσ : SigmaFinite (μ.trim hm)
  swap
  · simp [condExp_of_not_sigmaFinite hm hσ]
  -- Otherwise both pairings have conditional expectation `B μ[f | m] μ[g | m]`.
  rw [← integral_condExp hm, ← integral_condExp hm (f := fun ω ↦ B (μ[f | m] ω) (g ω))]
  exact integral_congr_ae
    ((condExp_bilin_of_aestronglyMeasurable_right B
      stronglyMeasurable_condExp.aestronglyMeasurable hfg hf).trans
    (condExp_bilin_of_aestronglyMeasurable_left B
      stronglyMeasurable_condExp.aestronglyMeasurable hgf hg).symm)

section Bilinear

variable {𝕜 𝕜' E F G : Type*} [RCLike 𝕜] [RCLike 𝕜']
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜' F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [IsFiniteMeasure μ] {p q : ℝ≥0∞}
  [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]

/-- **Conditional expectation is its own transpose.** On a finite measure space, for
`f ∈ Lᵖ(μ; E)` and `g ∈ L^q(μ; F)` at conjugate exponents, including the endpoints, and a continuous
bilinear map `B`, `∫ B f (E g) = ∫ B (E f) g`. -/
theorem integral_bilin_condExpLpCLM (B : E →L[ℝ] F →L[ℝ] G) (f : Lp E p μ) (g : Lp F q μ) :
    ∫ x, B (f x) (condExpLpCLM 𝕜' q m μ g x) ∂μ =
      ∫ x, B (condExpLpCLM 𝕜 p m μ f x) (g x) ∂μ := by
  have hf := Lp.memLp f
  have hg := Lp.memLp g
  calc ∫ x, B (f x) (condExpLpCLM 𝕜' q m μ g x) ∂μ = ∫ x, B (f x) (μ[g | m] x) ∂μ :=
        integral_congr_ae ((coeFn_condExpLpCLM (𝕜 := 𝕜') (m := m) g).mono fun x hx ↦ by
          simp only [hx])
    _ = ∫ x, B (μ[f | m] x) (g x) ∂μ :=
        integral_bilin_condExp_right_eq_left B (hf.integrable Fact.out)
          (hg.integrable Fact.out)
          (memLp_one_iff_integrable.1 (B.memLp_of_bilin 1 hf (hg.condExp Fact.out)))
          (memLp_one_iff_integrable.1 (B.memLp_of_bilin 1 (hf.condExp Fact.out) hg))
    _ = ∫ x, B (condExpLpCLM 𝕜 p m μ f x) (g x) ∂μ :=
        integral_congr_ae ((coeFn_condExpLpCLM (𝕜 := 𝕜) (m := m) f).mono fun x hx ↦ by
          simp only [hx])

/-- **Scalar pairing.** On a finite measure space, for a scalar class `φ ∈ Lᵖ(μ; 𝕜)` and
`g ∈ L^q(μ; F)` at conjugate exponents, `∫ φ • E g = ∫ E φ • g`. -/
theorem integral_smul_condExpLpCLM [NormedSpace 𝕜 F] (φ : Lp 𝕜 p μ) (g : Lp F q μ) :
    ∫ x, φ x • condExpLpCLM 𝕜' q m μ g x ∂μ = ∫ x, condExpLpCLM 𝕜 p m μ φ x • g x ∂μ := by
  simpa only [ContinuousLinearMap.lsmul_apply] using
    integral_bilin_condExpLpCLM (𝕜 := 𝕜) (𝕜' := 𝕜') (ContinuousLinearMap.lsmul ℝ 𝕜) φ g

end Bilinear

section Dual

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedSpace ℝ X]
  [CompleteSpace X]

/-- Conditional expectation on dual-valued `L^q` is the transpose of conditional
expectation on vector-valued `Lᵖ`, including at the conjugate endpoints. -/
theorem bochnerDualMap_condExpLpCLM [IsFiniteMeasure μ] {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    [Fact (1 ≤ q)] [q.HolderConjugate p] (g : Lp (StrongDual 𝕜 X) q μ) (f : Lp X p μ) :
    bochnerDualMap 𝕜 X μ p q (condExpLpCLM 𝕜 q m μ g) f =
      bochnerDualMap 𝕜 X μ p q g (condExpLpCLM 𝕜 p m μ f) := by
  simpa only [bochnerDualMap_apply, ContinuousLinearMap.bilinearRestrictScalars_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.coe_restrictScalars'] using
    (integral_bilin_condExpLpCLM (𝕜 := 𝕜) (𝕜' := 𝕜)
      ((ContinuousLinearMap.id 𝕜 (StrongDual 𝕜 X)).bilinearRestrictScalars ℝ ℝ) g f).symm

/-- Conditional expectation on dual-valued `L∞` is the transpose of conditional expectation on
vector-valued `L¹`, for a measure that is σ-finite on the sub-σ-algebra. -/
theorem bochnerDualMap_condExpLinftyCLM {hm : m ≤ m0} [SigmaFinite (μ.trim hm)]
    (g : Lp (StrongDual 𝕜 X) ∞ μ) (f : Lp X 1 μ) :
    bochnerDualMap 𝕜 X μ 1 ∞ (condExpLinftyCLM 𝕜 (StrongDual 𝕜 X) hm μ g) f =
      bochnerDualMap 𝕜 X μ 1 ∞ g (condExpL1CLM X hm μ f) := by
  simpa only [bochnerDualMap_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.bilinearRestrictScalars_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.coe_restrictScalars'] using
    integral_bilin_condExpLinftyCLM_eq_condExpL1CLM 𝕜 (hm := hm)
      ((ContinuousLinearMap.id 𝕜 (StrongDual 𝕜 X)).bilinearRestrictScalars ℝ ℝ).flip g f

end Dual

end TauCeti

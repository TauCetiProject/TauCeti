/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.SpecialFunctions.GramSchmidt.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner
import TauCeti.Analysis.InnerProductSpace.GramSchmidt.Ortho
import TauCeti.Analysis.InnerProductSpace.Projection.Alternating
import TauCeti.Analysis.Normed.Operator.FiniteDimensional

/-!
# Measurable projections onto finite-dimensional ranges

The orthogonal projection onto the span of a finite measurable family is measurable as an
operator. Consequently the projection onto the range of a measurable family of operators
with finite-dimensional source is measurable, even when the rank changes.

Use normalized Gram–Schmidt vectors and sum their rank-one operators. Mathlib's convention
that zero vectors stay zero makes this formula valid across rank changes. No choice of a
basis of each varying range is needed. These projections encode measurable plane fields,
for example the ranges of derivatives of rectifiable parametrizations.

The projection onto a subspace chosen measurably from a countable family, applied to a
measurable point, is measurable (`Submodule.measurable_starProjection_comp`).

The projection of an almost everywhere strongly measurable section onto the lines spanned by an
almost everywhere strongly measurable curve is almost everywhere strongly measurable
(`MeasureTheory.AEStronglyMeasurable.starProjection_span_singleton_apply`). No measurable
structure on the space is needed, since the projection onto `𝕜 ∙ v` is `w ↦ (⟪v, w⟫ / ‖v‖ ^ 2) v`.

In finite dimension the projection onto the intersection of two subspaces, each with an almost
everywhere strongly measurable projection, is almost everywhere strongly measurable
(`MeasureTheory.AEStronglyMeasurable.starProjection_inf`): by von Neumann's theorem it is the limit
of `(P Q)ⁿ`, where `P` and `Q` are the two projections.
-/

public section

open Filter InnerProductSpace Module Set

variable {𝕜 E X : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [MeasurableSpace X]

namespace TauCeti

/-- Orthogonal projections onto spans of finite measurable families are measurable,
including at parameters where the family is linearly dependent. -/
theorem measurable_starProjection_span {ι : Type*} [Finite ι]
    {v : ι → X → E} (hv : ∀ i, Measurable (v i))
    {U : X → Submodule 𝕜 E} [∀ x, (U x).HasOrthogonalProjection]
    (hU : ∀ x, Submodule.span 𝕜 (range fun i ↦ v i x) = U x) :
    Measurable fun x ↦ (U x).starProjection := by
  classical
  let := Fintype.ofFinite ι
  let e := (Fintype.equivFin ι).symm
  have hspan (x : X) : Submodule.span 𝕜 (range fun i ↦ v (e i) x) = U x := by
    rw [← hU x]
    exact congrArg (Submodule.span 𝕜) (e.surjective.range_comp (fun i ↦ v i x))
  have hformula (x : X) :=
    starProjection_eq_sum_rankOne_gramSchmidtNormed (fun i ↦ v (e i) x) (hspan x)
  simp only [hformula]
  have hc : Continuous fun w : Fin (Fintype.card ι) → E ↦ ∑ i, rankOne 𝕜 (w i) (w i) :=
    continuous_finsetSum _ fun i _ ↦ by
      simp only [rankOne_def]
      exact ((StrongDual.smulRightL 𝕜 E E).continuous.comp
        ((innerSL 𝕜).continuous.comp (continuous_apply i))).clm_apply (continuous_apply i)
  exact hc.measurable.comp (measurable_pi_iff.mpr fun i ↦
    Measurable.gramSchmidtNormed (𝕜 := 𝕜) (fun j ↦ hv (e j)) i)

end TauCeti

/-- Orthogonal projection onto the range of a measurable operator family with
finite-dimensional source is measurable. No constant-rank or injectivity hypothesis is
required, and the target may be infinite-dimensional. -/
@[fun_prop]
theorem Measurable.starProjection_range {F : Type*} [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F] {A : X → F →L[𝕜] E}
    (hA : Measurable A) : Measurable fun x ↦ (A x).range.starProjection := by
  let b := Module.finBasis 𝕜 F
  refine TauCeti.measurable_starProjection_span (𝕜 := 𝕜)
    (fun i ↦ hA.apply_continuousLinearMap (b i)) (fun x ↦ ?_)
  simpa only [Function.comp_def, ContinuousLinearMap.coe_coe] using
    (by rw [Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top] :
      Submodule.span 𝕜 (range ((A x).toLinearMap ∘ b)) = (A x).range)

omit [SecondCountableTopology E] in
/-- The orthogonal projection onto a subspace chosen measurably from a countable family, applied
to a measurable point, depends measurably on the parameter. -/
theorem Submodule.measurable_starProjection_comp {M : Type*} [Countable M] [MeasurableSpace M]
    [MeasurableSingletonClass M] (S : M → Submodule 𝕜 E) [∀ m, (S m).HasOrthogonalProjection]
    {mh : X → M} (hmh : Measurable mh) {g : X → E} (hg : Measurable g) :
    Measurable fun x ↦ (S (mh x)).starProjection (g x) := by
  have h : Measurable fun p : E × M ↦ (S p.2).starProjection p.1 :=
    measurable_from_prod_countable_left (f := fun p : E × M ↦ (S p.2).starProjection p.1)
      fun m ↦ (S m).starProjection.continuous.measurable
  exact Measurable.comp (g := fun p : E × M ↦ (S p.2).starProjection p.1)
    (f := fun x ↦ (g x, mh x)) h (hg.prodMk hmh)

namespace MeasureTheory.AEStronglyMeasurable

variable {μ : Measure X} {v w : X → E}

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
/-- The projection of an almost everywhere strongly measurable section `w` onto the lines
`𝕜 ∙ v x` spanned by an almost everywhere strongly measurable curve `v` is almost everywhere
strongly measurable. -/
@[fun_prop]
theorem starProjection_span_singleton_apply (hv : AEStronglyMeasurable v μ)
    (hw : AEStronglyMeasurable w μ) :
    AEStronglyMeasurable (fun x ↦ (𝕜 ∙ v x).starProjection (w x)) μ := by
  simp_rw [Submodule.starProjection_singleton]
  exact ((hv.inner hw).div₀ ((RCLike.continuous_ofReal (K := 𝕜)).comp_aestronglyMeasurable
    (hv.norm.pow 2))).smul hv

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
/-- In finite dimension, if the orthogonal projections onto `U x` and onto `V x` are almost
everywhere strongly measurable in `x`, then so is the projection onto `U x ⊓ V x`. -/
theorem starProjection_inf [FiniteDimensional 𝕜 E] {U V : X → Submodule 𝕜 E}
    (hU : AEStronglyMeasurable (fun x ↦ (U x).starProjection) μ)
    (hV : AEStronglyMeasurable (fun x ↦ (V x).starProjection) μ) :
    AEStronglyMeasurable (fun x ↦ (U x ⊓ V x).starProjection) μ := by
  have := FiniteDimensional.completeSpace 𝕜 E
  refine aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ (hU.mul hV).pow n)
    (ae_of_all _ fun x ↦ ?_)
  have h := Submodule.tendsto_toPointwiseConvergenceCLM_starProjection_mul_pow (U x) (V x)
  rw [PointwiseConvergenceCLM.tendsto_iff_forall_tendsto] at h
  simp only [ContinuousLinearMap.toPointwiseConvergenceCLM_apply] at h
  exact ContinuousLinearMap.tendsto_pointwise_iff_tendsto_of_finiteDimensional.1 h

end MeasureTheory.AEStronglyMeasurable

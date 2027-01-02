/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Automorphic.SmoothForm.GroupAction
public import TauCeti.RepresentationTheory.Continuous.Integrated.Lie.Schwartz
import TauCeti.RepresentationTheory.Automorphic.UniformGrowth.Frechet

/-!
# Schwartz functions of the archimedean group acting on smooth automorphic forms

Let `G` be a real Lie group with finitely many components, `D` a topological group, `H` a height on
`G × D` and `Γ` a subgroup of `G × D`. Suppose that the adjoint representation of `G` has moderate
growth for `H (·, 1)`, and that some negative power of `H (·, 1)` is integrable for a measure `μ` on
`G`. A Schwartz function `Φ` on `G` then acts on the smooth automorphic forms by
`(Φ • f) x = ∫ g, Φ g * f (x * (g, 1)) ∂μ`, and for a left-invariant `μ` the smooth automorphic
forms are a module over the convolution algebra of Schwartz functions.

The functions of uniform moderate growth with fixed level and exponent form a Fréchet
representation of `G` of moderate growth, on which the operators
`ContRepresentation.schwartzIntegratedOperator` are defined. They preserve the closed subspace of
the functions annihilated by an ideal of the centre of the enveloping algebra which is stable under
the adjoint action, and the smooth automorphic forms are the union of these subspaces.

## Main definitions

* `TauCeti.adelicSmoothFunctions.schwartzAction`: the action, as a bilinear map.

## Main results

* `TauCeti.UniformGrowthStage.toSmooth_schwartzIntegratedOperator_apply`: the integrated operator of
  a Schwartz function on a stage is an integral of right translates.
* `TauCeti.adelicSmoothFunctions.schwartzAction_apply`: the integral formula for the action.
* `TauCeti.adelicSmoothFunctions.schwartzAction_convolution`: convolution acts by composition.

## References

* J. Bernstein, B. Krötz, *Smooth Fréchet globalizations of Harish-Chandra modules*,
  Israel J. Math. 199 (2014), 45–111, §§2.1–2.5.
-/

public section

noncomputable section

open ContRepresentation Function MeasureTheory
open scoped ContDiff Manifold TensorProduct

namespace TauCeti

open adelicSmoothFunctions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M}
  {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G] [LieGroup I ∞ G]
  {D : Type*} [Group D] [TopologicalSpace D] [ContinuousConstSMul (ConjAct D) D]
  {H : GroupHeight (G × D)} {Γ : Subgroup (G × D)} {J : Subgroup D} {N : ℝ}

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance 100] LieRing.ofAssociativeRing

namespace UniformGrowthStage

variable [SecondCountableTopology G] [MeasurableSpace G] [OpensMeasurableSpace G] {μ : Measure G}
  [CompleteSpace (UniformGrowthStage I H Γ J N)]
  (hm : (contRepresentation I H Γ J N).IsOfModerateGrowth H.restrictFst)
  (hμ : H.restrictFst.HasIntegrableInvPow μ)

/-- **The action of a Schwartz function `Φ` on a stage is an integral of translates**:
`(π(Φ) f) x = ∫ g, Φ g * f (x * (g, 1)) ∂μ`. -/
theorem toSmooth_schwartzIntegratedOperator_apply (Φ : LieSchwartzFunction I H.restrictFst)
    (f : UniformGrowthStage I H Γ J N) (x : G × D) :
    (toSmooth I H Γ J N (schwartzIntegratedOperator hm
      (continuous_apply_of_continuous_apply_prod continuous_contRepresentation) hμ Φ f)).val x =
      ∫ g, Φ g * (toSmooth I H Γ J N f).val (x * (g, 1)) ∂μ := by
  rw [← evalCLM_apply, strongDual_apply_schwartzIntegratedOperator]
  simp only [evalCLM_apply, toSmooth_contRepresentation, rightTranslate_apply, Prod.mul_def]

end UniformGrowthStage

namespace adelicSmoothFunctions

open UniformGrowthStage

variable [MeasurableSpace G] {μ : Measure G}

section Action

variable [OpensMeasurableSpace G]

omit [FiniteDimensional ℝ E] [ContinuousConstSMul (ConjAct D) D] in
/-- The integral of the right translates of a smooth automorphic form against a Schwartz function
converges absolutely. -/
theorem integrable_schwartz_mul_smoothAutomorphicForm [CompleteSpace E]
    (hμ : H.restrictFst.HasIntegrableInvPow μ) (Φ : LieSchwartzFunction I H.restrictFst)
    {f : adelicSmoothFunctions I G D} (hf : f ∈ smoothAutomorphicForms I H Γ) (x : G × D) :
    Integrable (fun g ↦ Φ g * f.val (x * (g, 1))) μ := by
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  have h₁ : HasModerateGrowth H.restrictFst fun g : G ↦ H (g, 1) := by
    simpa only [← GroupHeight.restrictFst_apply] using .height H.restrictFst.nonneg
  have h₂ : HasModerateGrowth H.restrictFst fun g : G ↦ H (x * (g, 1)) :=
    (H.hasModerateGrowth_self_comp_mul_left x).comp (φ := fun g ↦ (g, 1)) h₁
      H.restrictFst.nonneg
  have hf' : Continuous fun g : G ↦ f.val (x * (g, 1)) := by
    simpa only [Prod.mul_def, mul_one, Function.comp_def] using
      (contMDiff_slice f x.2).continuous.comp (continuous_const_mul x.1)
  simpa only [smul_eq_mul] using
    Φ.integrable_smul_of_hasModerateGrowth hμ hf'.aestronglyMeasurable
      ((hasModerateGrowth_of_mem_smoothAutomorphicForms H.one_le hf).comp h₂ H.restrictFst.nonneg)

variable [I.Boundaryless] [IsTopologicalGroup G] [Finite (G ⧸ Subgroup.connectedComponentOfOne G)]
  [SecondCountableTopology G]
  (hAd : ∀ (X : GroupLieAlgebra I G) (l : GroupLieAlgebra I G →ₗ[ℝ] ℝ),
    HasModerateGrowth H.restrictFst fun g ↦ l (Lie.tangentAd (I := I) g X))
  (hμ : H.restrictFst.HasIntegrableInvPow μ)

include hAd hμ in
/-- Schwartz functions preserve the smooth automorphic forms. -/
private theorem exists_mem_smoothAutomorphicForms_schwartz (Φ : LieSchwartzFunction I H.restrictFst)
    {f : adelicSmoothFunctions I G D} (hf : f ∈ smoothAutomorphicForms I H Γ) :
    ∃ f' ∈ smoothAutomorphicForms I H Γ, ∀ x,
      f'.val x = ∫ g, Φ g * f.val (x * (g, 1)) ∂μ := by
  obtain ⟨J, N, 𝔞, _, h𝔞, g, hg, rfl⟩ := mem_smoothAutomorphicForms_iff_exists_stable_stage.1 hf
  have := completeSpace (H := H) (Γ := Γ) (N := N) (I := I) J.isOpen
  exact ⟨_, toSmooth_mem_smoothAutomorphicForms <| schwartzIntegratedOperator_mem
    (isOfModerateGrowth_contRepresentation hAd)
    (continuous_apply_of_continuous_apply_prod continuous_contRepresentation) hμ
    isClosed_smoothAutomorphicStage
    (fun g _ ↦ contRepresentation_mem_smoothAutomorphicStage (h𝔞 g⁻¹)) Φ hg, fun x ↦
      toSmooth_schwartzIntegratedOperator_apply _ hμ Φ g x⟩

/-- The smooth automorphic form `x ↦ ∫ g, Φ g * f (x * (g, 1)) ∂μ`: auxiliary to the bilinear map
`TauCeti.adelicSmoothFunctions.schwartzAction`. -/
private def schwartzActionAux (Φ : LieSchwartzFunction I H.restrictFst)
    (f : smoothAutomorphicForms I H Γ) : smoothAutomorphicForms I H Γ :=
  have h := exists_mem_smoothAutomorphicForms_schwartz hAd hμ Φ f.property
  ⟨h.choose, h.choose_spec.1⟩

private theorem schwartzActionAux_apply (Φ : LieSchwartzFunction I H.restrictFst)
    (f : smoothAutomorphicForms I H Γ) (x : G × D) :
    (schwartzActionAux hAd hμ Φ f).val.val x = ∫ g, Φ g * f.val.val (x * (g, 1)) ∂μ :=
  (exists_mem_smoothAutomorphicForms_schwartz hAd hμ Φ f.property).choose_spec.2 x

variable (Γ) in
/-- **The action of the Schwartz functions of `G` on the smooth automorphic forms**:
`(Φ • f) x = ∫ g, Φ g * f (x * (g, 1)) ∂μ`. -/
def schwartzAction : LieSchwartzFunction I H.restrictFst →ₗ[ℂ]
    smoothAutomorphicForms I H Γ →ₗ[ℂ] smoothAutomorphicForms I H Γ :=
  have hi Φ (f : smoothAutomorphicForms I H Γ) :=
    integrable_schwartz_mul_smoothAutomorphicForm hμ Φ f.property
  LinearMap.mk₂ ℂ (schwartzActionAux hAd hμ)
    (fun Φ Ψ f ↦ Subtype.ext <| Subtype.ext <| funext fun x ↦ by
      simpa [schwartzActionAux_apply, add_mul] using integral_add (hi Φ f x) (hi Ψ f x))
    (fun c Φ f ↦ Subtype.ext <| Subtype.ext <| funext fun x ↦ by
      simp [schwartzActionAux_apply, mul_assoc, integral_const_mul])
    (fun Φ f f' ↦ Subtype.ext <| Subtype.ext <| funext fun x ↦ by
      simpa [schwartzActionAux_apply, mul_add] using integral_add (hi Φ f x) (hi Φ f' x))
    (fun c Φ f ↦ Subtype.ext <| Subtype.ext <| funext fun x ↦ by
      simp [schwartzActionAux_apply, mul_left_comm _ c, integral_const_mul])

@[simp]
theorem schwartzAction_apply (Φ : LieSchwartzFunction I H.restrictFst)
    (f : smoothAutomorphicForms I H Γ) (x : G × D) :
    (schwartzAction Γ hAd hμ Φ f).val.val x = ∫ g, Φ g * f.val.val (x * (g, 1)) ∂μ := by
  rw [schwartzAction, LinearMap.mk₂_apply, schwartzActionAux_apply]

/-- On the image of a stage the action is that of the integrated operators of the stage. -/
theorem coe_schwartzAction_toSmooth {J : Subgroup D} {N : ℝ}
    [CompleteSpace (UniformGrowthStage I H Γ J N)] (Φ : LieSchwartzFunction I H.restrictFst)
    {f : UniformGrowthStage I H Γ J N} (hf : toSmooth I H Γ J N f ∈ smoothAutomorphicForms I H Γ) :
    (schwartzAction Γ hAd hμ Φ ⟨_, hf⟩).val = toSmooth I H Γ J N (schwartzIntegratedOperator
      (isOfModerateGrowth_contRepresentation hAd)
      (continuous_apply_of_continuous_apply_prod continuous_contRepresentation) hμ Φ f) :=
  Subtype.ext <| funext fun x ↦ by
    rw [schwartzAction_apply, toSmooth_schwartzIntegratedOperator_apply]

end Action

/-- **The smooth automorphic forms are a module over the convolution algebra of Schwartz
functions**: `(Φ ⋆ Ψ) • f = Φ • (Ψ • f)` for a left-invariant measure. -/
theorem schwartzAction_convolution [I.Boundaryless] [IsTopologicalGroup G]
    [Finite (G ⧸ Subgroup.connectedComponentOfOne G)] [SecondCountableTopology G] [BorelSpace G]
    [μ.IsMulLeftInvariant]
    (hAd : ∀ (X : GroupLieAlgebra I G) (l : GroupLieAlgebra I G →ₗ[ℝ] ℝ),
      HasModerateGrowth H.restrictFst fun g ↦ l (Lie.tangentAd (I := I) g X))
    (hμ : H.restrictFst.HasIntegrableInvPow μ) (Φ Ψ : LieSchwartzFunction I H.restrictFst) :
    schwartzAction Γ hAd hμ (LieSchwartzFunction.convolution hμ Φ Ψ) =
      schwartzAction Γ hAd hμ Φ ∘ₗ schwartzAction Γ hAd hμ Ψ := by
  ext1 ⟨f, hf⟩
  obtain ⟨J, N, 𝔞, -, g, -, rfl⟩ := mem_smoothAutomorphicForms_iff_exists_stage.1 hf
  have := completeSpace (H := H) (Γ := Γ) (N := N) (I := I) J.isOpen
  have h := coe_schwartzAction_toSmooth hAd hμ Ψ hf
  -- `Ψ • f` is again the image of a vector of the stage.
  have hmem := (schwartzAction Γ hAd hμ Ψ ⟨_, hf⟩).property
  rw [h] at hmem
  have hΨ : schwartzAction Γ hAd hμ Ψ ⟨_, hf⟩ = ⟨_, hmem⟩ := Subtype.ext h
  refine Subtype.ext ?_
  rw [LinearMap.comp_apply, hΨ, coe_schwartzAction_toSmooth, coe_schwartzAction_toSmooth,
    schwartzIntegratedOperator_convolution, ContinuousLinearMap.comp_apply]

end adelicSmoothFunctions

end TauCeti

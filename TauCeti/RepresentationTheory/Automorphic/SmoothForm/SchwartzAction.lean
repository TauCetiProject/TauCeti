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

* `TauCeti.UniformGrowthStage.isOfModerateGrowth_contRepresentation`,
  `TauCeti.UniformGrowthStage.isOfModerateGrowth_smoothAutomorphicStageContRepresentation`: the
  stages are representations of moderate growth.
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

/-- The functions of uniform moderate growth with fixed level and exponent form a representation of
moderate growth, if the matrix coefficients of the adjoint representation have moderate growth for
the height. -/
theorem isOfModerateGrowth_contRepresentation
    (hAd : ∀ (X : GroupLieAlgebra I G) (l : GroupLieAlgebra I G →ₗ[ℝ] ℝ),
      HasModerateGrowth H.restrictFst fun g ↦ l (Lie.tangentAd (I := I) g X)) :
    (contRepresentation I H Γ J N).IsOfModerateGrowth H.restrictFst :=
  isOfModerateGrowth_iff.2 fun _ hp ↦ by
    simpa using exists_seminorm_contRepresentation_le_pow hAd hp

/-- The functions of uniform moderate growth with fixed level and exponent form a representation of
moderate growth, if the height dominates a homomorphism `ρ` to a normed algebra, for instance a
matrix representation, whose differential at `1` is injective. -/
theorem isOfModerateGrowth_contRepresentation_of_injective {R : Type*} [NormedRing R]
    [NormedAlgebra ℝ R] (ρ : G →* R) (hρ : Injective (mvfderiv I ρ 1))
    (hH : HasModerateGrowth H.restrictFst ρ) :
    (contRepresentation I H Γ J N).IsOfModerateGrowth H.restrictFst :=
  isOfModerateGrowth_iff.2 fun _ hp ↦ by
    simpa using exists_seminorm_contRepresentation_le_pow_of_injective ρ hρ hH hp

/-- The smooth automorphic forms of fixed level and exponent annihilated by a stable ideal `𝔞` of
the centre form a representation of moderate growth, if the functions of uniform moderate growth
do. -/
theorem isOfModerateGrowth_smoothAutomorphicStageContRepresentation
    {𝔞 : Ideal (Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G)))}
    (h𝔞 : ∀ g, 𝔞.map (Lie.centerAd I G g) ≤ 𝔞)
    (hm : (contRepresentation I H Γ J N).IsOfModerateGrowth H.restrictFst) :
    (smoothAutomorphicStageContRepresentation H Γ J N h𝔞).IsOfModerateGrowth H.restrictFst :=
  hm.of_isInducing (T := (smoothAutomorphicStage I H Γ J N 𝔞).subtype) .subtypeVal
    fun g f ↦ by simp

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
  rw [← evalCLM_apply, strongDual_schwartzIntegratedOperator]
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
  have h₁ : HasModerateGrowth H.restrictFst fun g : G ↦ H (g, 1) :=
    (HasModerateGrowth.iff_nat H.restrictFst.one_le).2 ⟨1, 1, fun g ↦ by
      simp [abs_of_nonneg (H.nonneg (g, 1))]⟩
  have h₂ : HasModerateGrowth H.restrictFst fun g : G ↦ H (x * (g, 1)) :=
    (H.hasModerateGrowth_self_comp_mul_left x).comp (φ := fun g ↦ (g, 1)) h₁
      H.restrictFst.nonneg
  refine Φ.integrable_mul_of_hasModerateGrowth hμ ?_
    ((hasModerateGrowth_of_mem_smoothAutomorphicForms H.one_le hf).comp h₂ H.restrictFst.nonneg)
  exact ((contMDiff_slice f (x.2 * 1)).continuous.comp
    (continuous_const.mul continuous_id)).aestronglyMeasurable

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
  refine Subtype.ext ?_
  rw [coe_schwartzAction_toSmooth, schwartzIntegratedOperator_convolution, LinearMap.comp_apply,
    Subtype.ext (a2 := ⟨_, h ▸ (schwartzAction Γ hAd hμ Ψ ⟨_, hf⟩).property⟩) h,
    coe_schwartzAction_toSmooth, ContinuousLinearMap.comp_apply]

end adelicSmoothFunctions

end TauCeti

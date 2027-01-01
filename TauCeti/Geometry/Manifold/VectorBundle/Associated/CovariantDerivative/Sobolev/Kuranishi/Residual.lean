/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Continuous.Basic
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.DeformationComplex.Stabilizer
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.IneffectiveKernel
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Harmonic
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Sobolev.Kuranishi
import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.SectionTopology

/-!
# The residual stabilizer acting on harmonic one-forms

Let `P` be a principal `G`-bundle over a compact Riemannian manifold `M` and `Θ` a connection form
on `P`. The stabilizer `Z_Θ` of `Θ` in the gauge group acts linearly on the harmonic one-forms
`ℋ¹_Θ`, the finite-dimensional space on which Kuranishi's method models the connections near `Θ`.
The ineffective kernel `I_P`, the group of the gauge transformations that fix every connection, acts
trivially. This file defines the resulting representation of the residual group `Z_Θ / I_P` on
`ℋ¹_Θ`, as a subspace of `H^s(T^*M ⊗ ad P)`. If the curvature of `Θ` is central, Hodge theory
identifies `ℋ¹_Θ` with the first cohomology `H¹_Θ(M; ad P)` of the deformation complex, and the
representation with the action of `Z_Θ` on `H¹_Θ`.

## Main definitions

* `TauCeti.AssociatedBundle.harmonicOperator`: the operator of an element of `Z_Θ` on the harmonic
  one-forms in `H^s`.
* `TauCeti.AssociatedBundle.residualHarmonicRepresentation`: the representation of `Z_Θ / I_P` on
  the harmonic one-forms in `H^s`.
* `TauCeti.AssociatedBundle.sobolevHarmonicOneFormsEquiv`: the isomorphism `ℋ¹_Θ ≃ H¹_Θ`, for the
  harmonic one-forms in `H^s`.

## Main results

* `TauCeti.AssociatedBundle.sobolevGaugeTransform_eq_self_of_mem_gaugeIneffectiveKernel`: the
  ineffective kernel acts trivially on `H^s(T^*M ⊗ ad P)`.
* `TauCeti.AssociatedBundle.sobolevHarmonicOneFormsEquiv_harmonicOperator`: the
  isomorphism `ℋ¹_Θ ≃ H¹_Θ` commutes with the stabilizer of `Θ`.

## References

* J. Huebschmann, *The singularities of Yang–Mills connections for bundles on a surface. I. The
  local model*, Math. Z. 220 (1995), 595–609, arXiv:dg-ga/9411006, §2.
-/

public section

noncomputable section

open Bundle Module
open scoped Manifold ContDiff
open TauCeti.Lie (AdjointModule)
open CovariantDerivative (leviCivitaConnection)

namespace TauCeti.AssociatedBundle

open PrincipalBundle

variable {κ : Type*} [Fintype κ]
  {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  {EG : Type*} [NormedAddCommGroup EG] [InnerProductSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  {P : M → Type*} [TopologicalSpace (TotalSpace G P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle G P] [∀ x, MulAction Gᵐᵒᵖ (P x)] [PrincipalBundle G P]
  [ContMDiffFiberBundle ∞ G P 𝓘(ℝ, CoordinateSpace n) IG]
  [ContMDiffVectorBundle ∞ (AdjointModule IG G) (AdjointBundle IG G P) 𝓘(ℝ, CoordinateSpace n)]
  {Θ : SmoothForm (𝓘(ℝ, CoordinateSpace n).prod IG) (ManifoldTotalSpace G P) EG 1}
  (hΘ : IsConnectionForm Θ)
  (B : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n)
    ((CoordinateSpace n →L[ℝ] AdjointModule IG G) →L[ℝ] ℝ)
    (fun x : M ↦ (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] AdjointBundle IG G P x) →L[ℝ]
      DensityBundle 𝓘(ℝ, CoordinateSpace n) M x)) (s : ℝ)

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

/-- **The ineffective kernel acts trivially on `H^s`**: a gauge transformation that fixes every
smooth connection fixes every connection of class `H^s`. -/
theorem sobolevGaugeTransform_eq_self_of_mem_gaugeIneffectiveKernel {u : gaugeGroup G P I₀ IG}
    (hu : u ∈ gaugeIneffectiveKernel G P I₀ IG) (a : B.sobolevSpace s) :
    sobolevGaugeTransform hΘ B s u a = a := by
  refine congrFun ((denseRange_ofContMDiffSection_adTensorialOneFormsEquivSection B s).equalizer
    (continuous_sobolevGaugeTransform hΘ B s u) continuous_id (funext fun η ↦ ?_)) a
  have h : gaugeTransform hΘ u η = η := by
    refine Subtype.ext (add_right_injective Θ ?_)
    beta_reduce
    rw [add_coe_gaugeTransform, ← MulAction.mem_stabilizer_iff, stabilizer_eq_gaugeStabilizer]
    exact gaugeIneffectiveKernel_le_gaugeStabilizer
      (hΘ.add_isAdTensorialForm (mem_adTensorialForms.1 η.property)) hu
  rw [Function.comp_apply, sobolevGaugeTransform_ofContMDiffSection, h, Function.comp_apply, id_eq]

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty
  IsContMDiffRiemannianBundle.tangentOneOfInfty

/-- The harmonic tensorial one-forms, as a linear map to their classes in `H^s`. -/
private def adHarmonicOneFormsToSobolev :
    adHarmonicOneForms hΘ (leviCivitaConnection I₀ M) →ₗ[ℝ] sobolevHarmonicOneForms hΘ B s :=
  ((B.ofContMDiffSection s ∘ₗ adTensorialOneFormsEquivSection.toLinearMap) ∘ₗ
    (adHarmonicOneForms hΘ (leviCivitaConnection I₀ M)).subtype).codRestrict _ fun η ↦
      (ofContMDiffSection_mem_sobolevHarmonicOneForms_iff hΘ B).2 η.property

private theorem coe_adHarmonicOneFormsToSobolev_apply
    (η : adHarmonicOneForms hΘ (leviCivitaConnection I₀ M)) :
    (adHarmonicOneFormsToSobolev hΘ B s η : B.sobolevSpace s) =
      B.ofContMDiffSection s (adTensorialOneFormsEquivSection η.val) :=
  rfl

private theorem bijective_adHarmonicOneFormsToSobolev :
    Function.Bijective (adHarmonicOneFormsToSobolev hΘ B s) := by
  refine ⟨fun η η' h ↦ Subtype.ext ?_, fun a ↦ ?_⟩
  · have h' := congrArg Subtype.val h
    rw [coe_adHarmonicOneFormsToSobolev_apply, coe_adHarmonicOneFormsToSobolev_apply] at h'
    exact adTensorialOneFormsEquivSection.injective (B.ofContMDiffSection_injective s h')
  · obtain ⟨η, hη, h⟩ := (mem_sobolevHarmonicOneForms hΘ B).1 a.property
    exact ⟨⟨η, hη⟩, Subtype.ext ((coe_adHarmonicOneFormsToSobolev_apply hΘ B s _).trans h)⟩

variable [IG.Boundaryless]

variable {s} in
/-- The stabilizer of `Θ` preserves the harmonic one-forms in `H^s`. -/
theorem sobolevGaugeTransform_mem_sobolevHarmonicOneForms {u : gaugeGroup G P I₀ IG}
    (hu : u ∈ gaugeStabilizer Θ) {a : B.sobolevSpace s} (ha : a ∈ sobolevHarmonicOneForms hΘ B s) :
    sobolevGaugeTransform hΘ B s u a ∈ sobolevHarmonicOneForms hΘ B s := by
  obtain ⟨η, hη, rfl⟩ := (mem_sobolevHarmonicOneForms hΘ B).1 ha
  rw [sobolevGaugeTransform_ofContMDiffSection_of_mem_gaugeStabilizer hΘ B s hu,
    ofContMDiffSection_mem_sobolevHarmonicOneForms_iff]
  exact (gaugePullback_mem_adHarmonicOneForms_iff_of_mem_gaugeStabilizer hΘ _ (inv_mem hu)).2 hη

/-- The linear operator on the harmonic one-forms in `H^s` by which an element of the stabilizer of
`Θ` acts: the gauge action on connections in the coordinate `a ↦ Θ + a`. -/
def harmonicOperator (u : gaugeStabilizer Θ) :
    sobolevHarmonicOneForms hΘ B s →L[ℝ] sobolevHarmonicOneForms hΘ B s :=
  (B.sobolevMapCLM B (gaugeActionOneForm (AdjointModule IG G)
    (u : gaugeGroup G P I₀ IG)).contMDiff s).restrict fun a ha ↦ by
      have h := sobolevGaugeTransform_mem_sobolevHarmonicOneForms hΘ B u.property ha
      rwa [sobolevGaugeTransform_eq_sobolevMapCLM_of_mem_gaugeStabilizer hΘ B s u.property] at h

/-- The operator of `u` is the restriction of the gauge action of `u`. -/
@[simp]
theorem coe_harmonicOperator_apply (u : gaugeStabilizer Θ)
    (v : sobolevHarmonicOneForms hΘ B s) :
    (harmonicOperator hΘ B s u v : B.sobolevSpace s) = sobolevGaugeTransform hΘ B s u v :=
  (sobolevGaugeTransform_eq_sobolevMapCLM_of_mem_gaugeStabilizer hΘ B s u.property _).symm

/-- **The residual representation on harmonic one-forms.** The quotient of the stabilizer of the
connection form `Θ` by the ineffective kernel of the gauge action acts linearly on the harmonic
one-forms in `H^s`. The class of an element `u` of the stabilizer acts by
`TauCeti.AssociatedBundle.harmonicOperator`. -/
def residualHarmonicRepresentation :
    ContRepresentation ℝ (gaugeStabilizer Θ ⧸
      (gaugeIneffectiveKernel G P I₀ IG).subgroupOf (gaugeStabilizer Θ))
      (sobolevHarmonicOneForms hΘ B s) :=
  .ofMonoidHom <| QuotientGroup.lift _
    { toFun := harmonicOperator hΘ B s
      map_one' := ContinuousLinearMap.ext fun v ↦ Subtype.ext <|
        (coe_harmonicOperator_apply hΘ B s 1 v).trans (sobolevGaugeTransform_one hΘ B s _)
      map_mul' := fun u v ↦ ContinuousLinearMap.ext fun a ↦ Subtype.ext <| by
        rw [mul_apply_eq_comp, coe_harmonicOperator_apply, coe_harmonicOperator_apply,
          coe_harmonicOperator_apply]
        exact sobolevGaugeTransform_mul hΘ B s u v a }
    fun u hu ↦ ContinuousLinearMap.ext fun v ↦ Subtype.ext <|
      (coe_harmonicOperator_apply hΘ B s u v).trans <|
        sobolevGaugeTransform_eq_self_of_mem_gaugeIneffectiveKernel hΘ B s
          (Subgroup.mem_subgroupOf.1 hu) _

/-- The class of `u` in the residual group acts by the operator of `u`. -/
@[simp]
theorem residualHarmonicRepresentation_mk (u : gaugeStabilizer Θ) :
    residualHarmonicRepresentation hΘ B s u = harmonicOperator hΘ B s u :=
  (rfl)

/-- The orbits of the residual group on harmonic one-forms are those of the stabilizer of `Θ`. -/
theorem exists_residualHarmonicRepresentation_eq_iff {v w : sobolevHarmonicOneForms hΘ B s} :
    (∃ q, residualHarmonicRepresentation hΘ B s q v = w) ↔
      ∃ u : gaugeStabilizer Θ, harmonicOperator hΘ B s u v = w :=
  QuotientGroup.mk_surjective.exists.trans <| exists_congr fun u ↦
    Eq.congr_left (DFunLike.congr_fun (residualHarmonicRepresentation_mk hΘ B s u) v)

section Cohomology

variable [IsIsometricSMul G (AdjointModule IG G)]
  {β : EG →L[ℝ] EG →L[ℝ] EG} (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
  (hF : ∀ p v z, β ((gaugeCurvature β Θ).val p v) z = 0)

/-- **The Hodge isomorphism `ℋ¹_Θ ≃ H¹_Θ` in `H^s`.** At a connection form `Θ` with central
curvature, for instance a flat one, the harmonic one-forms, as a subspace of `H^s`, are isomorphic
to the first cohomology of the deformation complex of `Θ`. -/
def sobolevHarmonicOneFormsEquiv :
    sobolevHarmonicOneForms hΘ B s ≃ₗ[ℝ] adCohomologyOne hβ hΘ :=
  (LinearEquiv.ofBijective _ (bijective_adHarmonicOneFormsToSobolev hΘ B s)).symm.trans
    (adHarmonicOneFormsEquiv hβ hΘ hF)

/-- The Hodge isomorphism sends the class in `H^s` of a harmonic one-form to its cohomology
class. -/
@[simp]
theorem sobolevHarmonicOneFormsEquiv_ofContMDiffSection
    (η : adHarmonicOneForms hΘ (leviCivitaConnection I₀ M)) :
    sobolevHarmonicOneFormsEquiv hΘ B s hβ hF
        ⟨B.ofContMDiffSection s (adTensorialOneFormsEquivSection η.val),
          (ofContMDiffSection_mem_sobolevHarmonicOneForms_iff hΘ B).2 η.property⟩ =
      adHarmonicOneFormsEquiv hβ hΘ hF η := by
  refine congrArg (adHarmonicOneFormsEquiv hβ hΘ hF) ((LinearEquiv.symm_apply_eq _).2 ?_)
  exact Subtype.ext (coe_adHarmonicOneFormsToSobolev_apply hΘ B s η).symm

/-- **The Hodge isomorphism commutes with the stabilizer of `Θ`**, which acts on `H¹_Θ` by pullback
of forms. -/
theorem sobolevHarmonicOneFormsEquiv_harmonicOperator (u : gaugeStabilizer Θ)
    (v : sobolevHarmonicOneForms hΘ B s) :
    sobolevHarmonicOneFormsEquiv hΘ B s hβ hF (harmonicOperator hΘ B s u v) =
      adCohomologyOne.stabilizerRep hβ hΘ u (sobolevHarmonicOneFormsEquiv hΘ B s hβ hF v) := by
  obtain ⟨v, hv⟩ := v
  obtain ⟨η, hη, rfl⟩ := (mem_sobolevHarmonicOneForms hΘ B).1 hv
  have hη' := (gaugePullback_mem_adHarmonicOneForms_iff_of_mem_gaugeStabilizer hΘ
    (leviCivitaConnection I₀ M) (inv_mem u.property)).2 hη
  have hu : harmonicOperator hΘ B s u
      ⟨B.ofContMDiffSection s (adTensorialOneFormsEquivSection η), hv⟩ =
        ⟨B.ofContMDiffSection s (adTensorialOneFormsEquivSection
          (gaugePullback (u : gaugeGroup G P I₀ IG)⁻¹ η)),
          (ofContMDiffSection_mem_sobolevHarmonicOneForms_iff hΘ B).2 hη'⟩ := Subtype.ext <| by
    rw [coe_harmonicOperator_apply,
      sobolevGaugeTransform_ofContMDiffSection_of_mem_gaugeStabilizer hΘ B s u.property]
  rw [hu, sobolevHarmonicOneFormsEquiv_ofContMDiffSection hΘ B s hβ hF ⟨_, hη'⟩,
    sobolevHarmonicOneFormsEquiv_ofContMDiffSection hΘ B s hβ hF ⟨η, hη⟩,
    adHarmonicOneFormsEquiv_apply, adHarmonicOneFormsEquiv_apply, adCohomologyOne.stabilizerRep_mk]

end Cohomology

end TauCeti.AssociatedBundle

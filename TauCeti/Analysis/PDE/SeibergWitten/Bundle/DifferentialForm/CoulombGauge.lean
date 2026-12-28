/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.ASDDeformation.Section
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.DifferentialForm.SelfDual

/-!
# The self-dual exterior derivative of a `Spinᶜ` structure with the Coulomb gauge condition

Let `s` be a smooth `Spinᶜ` structure on the tangent bundle of an oriented Riemannian four-manifold
`M`, inducing the orientation. The self-dual two-forms on `M` have two models: the self-dual
subspaces of the spaces of alternating forms on the tangent spaces
(`TauCeti.SeibergWitten.selfDualSubspace`), in which the abelian deformation operator
`θ ↦ (-2 d*θ, d⁺θ)` is defined, and the bundle `Λ⁺_s` associated with `s`
(`TauCeti.SpinCStructure.selfDualTwoFormBundle`), in which the curvature equation `F_A⁺ = q(ψ) + η`
is stated. This file identifies the two models and transports the deformation operator to the second
one. The result is a first-order elliptic operator

`Γ(Λ¹ T*M) → Γ(Λ⁰ T*M ⊕ Λ⁺_s)`, `θ ↦ (-2 d*θ, d⁺θ)`,

the linear part of the curvature equation together with the Coulomb gauge condition `d*θ = 0`.

## Main definitions

* `TauCeti.SpinCStructure.selfDualFormEquiv`: the two models of the self-dual two-forms at a point.
* `TauCeti.SpinCStructure.coulombSelfDualSection`: the operator `θ ↦ (-2 d*θ, d⁺θ)`.

## Main results

* `TauCeti.SpinCStructure.coulombSelfDualSection_apply`: the components of the operator.
* `TauCeti.SpinCStructure.isSectionElliptic_coulombSelfDualSection`: it is elliptic.

## References

* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, Chapter 4.
* M. F. Atiyah, N. J. Hitchin and I. M. Singer, *Self-duality in four-dimensional Riemannian
  geometry*, Proc. R. Soc. Lond. A 362 (1978), 425–461, §6.
-/

public section

noncomputable section

open Bundle Module CliffordAlgebra CliffordAlgebra.spinCGroup TauCeti.CliffordAlgebra
open TauCeti.ManifoldTotalSpace (fiberwiseMap)
open TauCeti.SeibergWitten
open scoped Manifold ContDiff

namespace TauCeti.SpinCStructure

/-- The proof that the standard form on `ℝ⁴` is nonzero, on which `Spinᶜ(4)` depends. -/
local notation "hpos" => QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm 4 0)
local notation "SpinC" => spinCGroup (realCliffordForm 4 0) hpos

local notation "EuclideanOrthogonal" =>
  unitary (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))

local notation "IO" => Unitary.model (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))

local notation "IC" => ModelWithCorners.prod 𝓘(ℝ, realSpinLieModel 4) (𝓡 1)

attribute [local instance] selfDualFiberBundleTwo selfDualVectorBundleTwo
  selfDualContMDiffVectorBundleTwo

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 4)]
  {Q : QuadraticForm ℝ V} {o : Orientation ℝ V (Fin 4)} {hQ : ∀ v, Q v = -‖v‖ ^ 2}
  {b : OrthonormalBasis (Fin 4) ℝ V}
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ EM H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ EM (fun x : M ↦ TangentSpace I x)]
  {om : Manifold.Orientation I M (Fin (2 + 2))}
  {s : SpinCStructure EM (fun x : M ↦ TangentSpace I x) 4}

local notation "Λ⁺" => TwoFormModel.selfDual o hQ b

/-- **The two models of the self-dual two-forms**: when `s` induces the orientation of `M` at `x`,
taking the self-dual part in `Λ⁺_s x` (`TauCeti.SpinCStructure.selfDualPartForm`) is an equivalence
from the self-dual two-forms on `T_x M` to `Λ⁺_s x`. The inverse sends a vector of `Λ⁺_s x` to its
two-form. -/
def selfDualFormEquiv {x : M}
    (hs : OrthonormalFrameLift.fiberOrientation s (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x
      = om.orientationAt x) :
    selfDualSubspace om x ≃ₗ[ℝ] s.selfDualTwoFormBundle o hQ b x :=
  .ofBijective (s.selfDualPartForm o hQ b x ∘ₗ (selfDualSubspace om x).subtype) <| by
    refine ⟨fun β γ h ↦ Subtype.ext ?_, fun α ↦ ?_⟩
    · have h' := congrArg (fun α ↦ s.twoFormBundleEquivAlternatingForm hQ b x
        (s.selfDualTwoFormBundleInclusion o hQ b α)) h
      simpa only [LinearMap.comp_apply, Submodule.subtype_apply,
        twoFormBundleEquivAlternatingForm_selfDualPartForm hs,
        selfDualProjCLM_eq_self_of_mem β.property, selfDualProjCLM_eq_self_of_mem γ.property]
        using h'
    · have h :=
        s.selfDualPartForm_twoFormBundleEquivAlternatingForm_selfDualTwoFormBundleInclusion α
      refine ⟨⟨s.twoFormBundleEquivAlternatingForm hQ b x
        (s.selfDualTwoFormBundleInclusion o hQ b α), ?_⟩, h⟩
      rw [← h, twoFormBundleEquivAlternatingForm_selfDualPartForm hs]
      exact selfDualProjCLM_mem_selfDualSubspace om even_two x _

omit [IsContMDiffRiemannianBundle I ∞ EM (fun x : M ↦ TangentSpace I x)] in
/-- The vector of `Λ⁺_s` of a self-dual two-form is its self-dual part. -/
@[simp]
theorem selfDualFormEquiv_apply {x : M}
    (hs : OrthonormalFrameLift.fiberOrientation s (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x
      = om.orientationAt x) (β : selfDualSubspace om x) :
    selfDualFormEquiv (hQ := hQ) hs β = s.selfDualPartForm o hQ b x β :=
  (rfl)

omit [IsContMDiffRiemannianBundle I ∞ EM (fun x : M ↦ TangentSpace I x)] in
/-- The two-form of a vector of `Λ⁺_s`. -/
@[simp]
theorem coe_selfDualFormEquiv_symm_apply {x : M}
    (hs : OrthonormalFrameLift.fiberOrientation s (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x
      = om.orientationAt x) (α : s.selfDualTwoFormBundle o hQ b x) :
    ((selfDualFormEquiv hs).symm α : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) =
      s.twoFormBundleEquivAlternatingForm hQ b x (s.selfDualTwoFormBundleInclusion o hQ b α) := by
  obtain ⟨β, rfl⟩ := (selfDualFormEquiv (hQ := hQ) hs).surjective α
  rw [LinearEquiv.symm_apply_apply, selfDualFormEquiv_apply,
    twoFormBundleEquivAlternatingForm_selfDualPartForm hs,
    selfDualProjCLM_eq_self_of_mem β.property]

variable [ContinuousFiberNorm EM (fun x : M ↦ TangentSpace I x)]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ EM)]
  (hs : ContMDiff (I.prod IC) (I.prod IO) ∞
    (fiberwiseMap (F := SpinC) (F' := EuclideanOrthogonal) s.frameFiber))

local notation "Λ⁰" => fun x : M ↦ TangentSpace I x [⋀^Fin 0]→L[ℝ] Trivial M ℝ x
local notation "Λ⁺_s" => s.selfDualTwoFormBundle o hQ b

variable (om) in
/-- The operator of order zero `Γ(Λ⁰ T*M ⊕ Λ⁺) → Γ(Λ⁰ T*M ⊕ Λ⁺_s)`, `(f, β) ↦ (f, β⁺)`, between the
two models of the target of the deformation operator. -/
private def targetSection :
    DeformationTargetSection om →ₗ[ℝ] Cₛ^∞⟮I; (EM [⋀^Fin 0]→L[ℝ] ℝ) × Λ⁺, Λ⁰ ×ᵇ Λ⁺_s⟯ :=
  ContMDiffSection.inlLinearMap ℝ I _ _ ∞ _ _ ∘ₗ ContMDiffSection.fstLinearMap ℝ I _ _ ∞ _ _ +
    ContMDiffSection.inrLinearMap ℝ I _ _ ∞ _ _ ∘ₗ s.selfDualPartSection o hQ b hs ∘ₗ
      (SmoothBundleForm.toContMDiffSectionEquiv I ℝ (Trivial M ℝ) 2).toLinearMap ∘ₗ
        (SmoothForm.selfDualForms om).subtype ∘ₗ
          (selfDualContMDiffSectionEquivTwo om).toLinearMap ∘ₗ
            ContMDiffSection.sndLinearMap ℝ I _ _ ∞ _ _

private theorem targetSection_apply (β : DeformationTargetSection om) (x : M) :
    targetSection (o := o) (hQ := hQ) (b := b) om hs β x =
      ((β x).1, s.selfDualPartForm o hQ b x (β x).2) := by
  simp [targetSection]

private theorem targetSection_mem_differentialOperators_zero :
    targetSection (o := o) (hQ := hQ) (b := b) om hs ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯
      (DeformationTargetSection om) Cₛ^∞⟮I; (EM [⋀^Fin 0]→L[ℝ] ℝ) × Λ⁺, Λ⁰ ×ᵇ Λ⁺_s⟯ 0 :=
  mem_differentialOperators_zero_iff.2 fun f β ↦ ContMDiffSection.ext fun x ↦ by
    rw [ContMDiffSection.smul_apply, targetSection_apply, targetSection_apply,
      ContMDiffSection.smul_apply]
    exact Prod.ext rfl ((s.selfDualPartForm o hQ b x).map_smul (f x) (β x).2)

variable (o hQ b om) in
/-- **The self-dual exterior derivative with the Coulomb gauge condition**: the operator
`Γ(Λ¹ T*M) → Γ(Λ⁰ T*M ⊕ Λ⁺_s)`, `θ ↦ (-2 d*θ, d⁺θ)`, with values in the self-dual two-form bundle of
a smooth `Spinᶜ` structure `s` inducing the orientation of `M`
(`TauCeti.SpinCStructure.coulombSelfDualSection_apply`). -/
def coulombSelfDualSection :
    Cₛ^∞⟮I; EM [⋀^Fin 1]→L[ℝ] ℝ, fun x : M ↦ TangentSpace I x [⋀^Fin 1]→L[ℝ] Trivial M ℝ x⟯ →ₗ[ℝ]
      Cₛ^∞⟮I; (EM [⋀^Fin 0]→L[ℝ] ℝ) × Λ⁺, Λ⁰ ×ᵇ Λ⁺_s⟯ :=
  targetSection om hs ∘ₗ abelianDeformationSection om

variable (hom : ∀ x, OrthonormalFrameLift.fiberOrientation s
    (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x = om.orientationAt x)

include hom in
/-- The components of `coulombSelfDualSection` are `-2 d*θ` and `d⁺θ`. -/
theorem coulombSelfDualSection_apply
    (θ : Cₛ^∞⟮I; EM [⋀^Fin 1]→L[ℝ] ℝ, fun x : M ↦ TangentSpace I x [⋀^Fin 1]→L[ℝ] Trivial M ℝ x⟯)
    (x : M) :
    coulombSelfDualSection o hQ b om hs θ x =
      (((-2 : ℝ) • SmoothForm.codifferential om (show 0 + 1 + 3 = 2 + 2 from rfl)
        (SmoothBundleForm.ofContMDiffSection θ)).val x, s.selfDualDerivSection o hQ b hs θ x) := by
  rw [coulombSelfDualSection, LinearMap.comp_apply, targetSection_apply,
    abelianDeformationSection_apply, deformationTargetSectionEquiv_apply]
  have h : ((abelianDeformationOperator om (SmoothBundleForm.ofContMDiffSection θ)).2 :
      SmoothForm I M ℝ 2).val x = selfDualProjCLM om x (mextDerivSection I M 1 θ x) := by
    rw [coe_abelianDeformationOperator_apply_snd, SmoothForm.coe_selfDualPart,
      RoughForm.selfDualPart_eq_selfDualProjCLM]
    simp [mextDerivₗ_apply]
  refine Prod.ext (by rw [abelianDeformationOperator_apply_fst])
    ((congrArg (s.selfDualPartForm o hQ b x) h).trans ?_)
  rw [selfDualDerivSection_apply, selfDualPartSection_apply,
    ← twoFormBundleEquivAlternatingForm_selfDualPartForm (hom x),
    selfDualPartForm_twoFormBundleEquivAlternatingForm_selfDualTwoFormBundleInclusion]

/-- `coulombSelfDualSection` is a differential operator of order at most one. -/
theorem coulombSelfDualSection_mem_differentialOperators_one :
    coulombSelfDualSection o hQ b om hs ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯
      Cₛ^∞⟮I; EM [⋀^Fin 1]→L[ℝ] ℝ, fun x : M ↦ TangentSpace I x [⋀^Fin 1]→L[ℝ] Trivial M ℝ x⟯
      Cₛ^∞⟮I; (EM [⋀^Fin 0]→L[ℝ] ℝ) × Λ⁺, Λ⁰ ×ᵇ Λ⁺_s⟯ 1 := by
  rw [coulombSelfDualSection]
  simpa only [zero_add] using comp_mem_differentialOperators
    (targetSection_mem_differentialOperators_zero (o := o) (hQ := hQ) (b := b) hs)
    (abelianDeformationSection_mem_differentialOperators_one om)

include hom in
/-- **The operator `θ ↦ (-2 d*θ, d⁺θ)` is elliptic**: it is the abelian deformation operator
followed by an operator of order zero acting on each fibre through a bijection. -/
theorem isSectionElliptic_coulombSelfDualSection [T2Space M] :
    IsSectionElliptic ⟨coulombSelfDualSection o hQ b om hs,
      coulombSelfDualSection_mem_differentialOperators_one hs⟩ := by
  have h₀ : IsSectionElliptic ⟨targetSection om hs,
      targetSection_mem_differentialOperators_zero (o := o) (hQ := hQ) (b := b) hs⟩ :=
    isSectionElliptic_iff.2 fun x ↦ isSectionEllipticAt_of_apply_eq
      ((LinearEquiv.refl ℝ _).prodCongr (selfDualFormEquiv (hQ := hQ) (hom x))).bijective fun β ↦ by
        rw [targetSection_apply]
        rfl
  exact h₀.comp (isSectionElliptic_abelianDeformationSection om)

end TauCeti.SpinCStructure

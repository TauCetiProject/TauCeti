/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.ASDDeformation.Section
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.DifferentialForm.SelfDual
public import TauCeti.Geometry.Manifold.DeRham.Harmonic

/-!
# The self-dual exterior derivative of a `Spinᶜ` structure with the Coulomb gauge condition

Let `s` be a smooth `Spinᶜ` structure on the tangent bundle of an oriented Riemannian four-manifold
`M`, inducing the orientation. The self-dual two-forms on `M` have two models: the self-dual
subspaces of the spaces of alternating forms on the tangent spaces
(`TauCeti.selfDualSubspace`), in which the abelian deformation operator
`θ ↦ (-2 d*θ, d⁺θ)` is defined, and the bundle `Λ⁺_s` associated with `s`
(`TauCeti.SpinCStructure.selfDualTwoFormBundle`), in which the curvature equation `F_A⁺ = q(ψ) + η`
is stated. These are identified by `TauCeti.SpinCStructure.selfDualFormEquiv`, and this file
transports the deformation operator to the second model. The result is a first-order elliptic
operator

`Γ(Λ¹ T*M) → Γ(Λ⁰ T*M ⊕ Λ⁺_s)`, `θ ↦ (-2 d*θ, d⁺θ)`,

the linear part of the curvature equation together with the Coulomb gauge condition `d*θ = 0`.

## Main definitions

* `TauCeti.SpinCStructure.coulombSelfDualDerivSection`: the operator `θ ↦ (-2 d*θ, d⁺θ)`.

## Main results

* `TauCeti.SpinCStructure.coulombSelfDualDerivSection_apply`: the components of the operator.
* `TauCeti.SpinCStructure.isSectionElliptic_coulombSelfDualDerivSection`: it is elliptic.
* `TauCeti.SpinCStructure.coulombSelfDualDerivSection_eq_zero_iff`: on a closed manifold its kernel
  consists of the harmonic one-forms.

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
(`TauCeti.SpinCStructure.coulombSelfDualDerivSection_apply`). -/
def coulombSelfDualDerivSection :
    Cₛ^∞⟮I; EM [⋀^Fin 1]→L[ℝ] ℝ, fun x : M ↦ TangentSpace I x [⋀^Fin 1]→L[ℝ] Trivial M ℝ x⟯ →ₗ[ℝ]
      Cₛ^∞⟮I; (EM [⋀^Fin 0]→L[ℝ] ℝ) × Λ⁺, Λ⁰ ×ᵇ Λ⁺_s⟯ :=
  targetSection om hs ∘ₗ abelianDeformationSection om

variable (hom : ∀ x, OrthonormalFrameLift.fiberOrientation s
    (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x = om.orientationAt x)

include hom in
/-- The components of `coulombSelfDualDerivSection` are `-2 d*θ` and `d⁺θ`. -/
theorem coulombSelfDualDerivSection_apply
    (θ : Cₛ^∞⟮I; EM [⋀^Fin 1]→L[ℝ] ℝ, fun x : M ↦ TangentSpace I x [⋀^Fin 1]→L[ℝ] Trivial M ℝ x⟯)
    (x : M) :
    coulombSelfDualDerivSection o hQ b om hs θ x =
      (((-2 : ℝ) • SmoothForm.codifferential om (show 0 + 1 + 3 = 2 + 2 from rfl)
        (SmoothBundleForm.ofContMDiffSection θ)).val x, s.selfDualDerivSection o hQ b hs θ x) := by
  rw [coulombSelfDualDerivSection, LinearMap.comp_apply, targetSection_apply,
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

/-- `coulombSelfDualDerivSection` is a differential operator of order at most one. -/
theorem coulombSelfDualDerivSection_mem_differentialOperators_one :
    coulombSelfDualDerivSection o hQ b om hs ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯
      Cₛ^∞⟮I; EM [⋀^Fin 1]→L[ℝ] ℝ, fun x : M ↦ TangentSpace I x [⋀^Fin 1]→L[ℝ] Trivial M ℝ x⟯
      Cₛ^∞⟮I; (EM [⋀^Fin 0]→L[ℝ] ℝ) × Λ⁺, Λ⁰ ×ᵇ Λ⁺_s⟯ 1 := by
  rw [coulombSelfDualDerivSection]
  simpa only [zero_add] using comp_mem_differentialOperators
    (targetSection_mem_differentialOperators_zero (o := o) (hQ := hQ) (b := b) hs)
    (abelianDeformationSection_mem_differentialOperators_one om)

include hom in
/-- **The operator `θ ↦ (-2 d*θ, d⁺θ)` is elliptic**: it is the abelian deformation operator
followed by an operator of order zero acting on each fibre through a bijection. -/
theorem isSectionElliptic_coulombSelfDualDerivSection [T2Space M] :
    IsSectionElliptic ⟨coulombSelfDualDerivSection o hQ b om hs,
      coulombSelfDualDerivSection_mem_differentialOperators_one hs⟩ := by
  have h₀ : IsSectionElliptic ⟨targetSection om hs,
      targetSection_mem_differentialOperators_zero (o := o) (hQ := hQ) (b := b) hs⟩ :=
    isSectionElliptic_iff.2 fun x ↦ isSectionEllipticAt_of_apply_eq
      ((LinearEquiv.refl ℝ _).prodCongr (selfDualFormEquiv (hQ := hQ) (hom x))).bijective fun β ↦ by
        rw [targetSection_apply, LinearEquiv.prodCongr_apply, LinearEquiv.refl_apply,
          selfDualFormEquiv_apply]
  exact h₀.comp (isSectionElliptic_abelianDeformationSection om)

include hom in
/-- On a closed manifold the kernel of `θ ↦ (-2 d*θ, d⁺θ)` consists of the closed and coclosed
one-forms, the harmonic ones. -/
theorem coulombSelfDualDerivSection_eq_zero_iff [T2Space M] [CompactSpace M]
    [BoundarylessManifold I M]
    {θ : Cₛ^∞⟮I; EM [⋀^Fin 1]→L[ℝ] ℝ,
      fun x : M ↦ TangentSpace I x [⋀^Fin 1]→L[ℝ] Trivial M ℝ x⟯} :
    coulombSelfDualDerivSection o hQ b om hs θ = 0 ↔
      SmoothBundleForm.ofContMDiffSection θ ∈
        harmonicForms om (show 0 + 1 + 3 = 2 + 2 from rfl) := by
  rw [mem_harmonicForms_add_one_iff, ← abelianDeformationOperator_eq_zero_iff,
    ← (deformationTargetSectionEquiv om).map_eq_zero_iff, ← abelianDeformationSection_apply,
    coulombSelfDualDerivSection, LinearMap.comp_apply]
  refine ⟨fun h ↦ ContMDiffSection.ext fun x ↦ ?_, fun h ↦ by rw [h, map_zero]⟩
  have hx := DFunLike.congr_fun h x
  rw [targetSection_apply, ContMDiffSection.coe_zero, Pi.zero_apply] at hx
  rw [ContMDiffSection.coe_zero, Pi.zero_apply]
  refine Prod.ext (congrArg Prod.fst hx :) ((selfDualFormEquiv (hQ := hQ) (hom x)).injective ?_)
  rw [selfDualFormEquiv_apply, Prod.snd_zero, map_zero]
  exact congrArg Prod.snd hx

end TauCeti.SpinCStructure

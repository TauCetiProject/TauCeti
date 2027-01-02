/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.DifferentialForm.AbelianDeformation
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Spinor.Dirac.DifferentialOperator
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Spinor.Dirac.Linearization.Basic
public import TauCeti.Geometry.Manifold.DifferentialOperator.DirectSum
import TauCeti.Analysis.PDE.SeibergWitten.Bundle.SmoothHalfSpinor.Basic
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Basic
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Trivial
import TauCeti.Geometry.Manifold.VectorBundle.Section.Module
import TauCeti.Geometry.Manifold.VectorBundle.Section.Trivial
import TauCeti.MeasureTheory.Integral.ContinuousMap

/-!
# Ellipticity of the gauge-fixed linearized Seiberg–Witten equations

Let `B` be a Riemannian four-manifold with a smooth `Spinᶜ` structure `s`, let `A` be a connection
on its determinant circle bundle and `ψ` a smooth positive spinor. The gauge-fixed linearization of
the Seiberg–Witten equations at `(A, ψ)` (`TauCeti.SpinCStructure.gaugeFixedLinearization`) is

`ℒ(θ, φ) = (2 div θ♯ + Re⟪i ψ, φ⟫, d⁺θ - q'(ψ, φ), D_A⁺ φ + (i / 2) c(θ♯) ψ)`.

This file makes it an operator between smooth sections of vector bundles,

`ℒ : Γ(Λ¹ T*B ⊕ W⁺) → Γ((ℝ ⊕ Λ⁺_s) ⊕ W⁻)`

(`TauCeti.SpinCStructure.gaugeFixedLinearizationSection`), and proves that it is an elliptic
differential operator of order one. It is the sum of the diagonal operator `T ⊕ D_A⁺`, for the
abelian deformation operator `T θ = (2 div θ♯, d⁺θ)` and the Dirac operator, and of the operator

`(θ, φ) ↦ (Re⟪i ψ, φ⟫, -q'(ψ, φ), (i / 2) c(θ♯) ψ)`

(`TauCeti.SpinCStructure.gaugeFixedPotentialSection`), which has order zero. The diagonal part is
elliptic since `T` and `D_A⁺` are, and terms of order zero do not change the principal symbol. For
the same reason, and since the Dirac operators of two connections differ in order zero, the
linearizations at two configurations `(A, ψ)` differ by an operator of order zero. At `ψ = 0` the
zeroth-order part vanishes, so `ℒ` is the diagonal operator `T ⊕ D_A⁺`
(`TauCeti.SpinCStructure.gaugeFixedLinearizationSection_zero`). On a closed manifold it is then not
onto, since its first component `2 div θ♯` has integral zero.

The sections of `Λ⁺_s` are compared with two-vectors on `B` by
`TauCeti.SpinCStructure.selfDualTwoVector`; through it, the operator on sections is the pointwise
expression `gaugeFixedLinearization`
(`TauCeti.SpinCStructure.gaugeFixedLinearizationSection_apply_eq_gaugeFixedLinearization`).

## Main definitions

* `TauCeti.SpinCStructure.gaugeFixedTargetBundle`: the bundle `(ℝ ⊕ Λ⁺_s) ⊕ W⁻`.
* `TauCeti.SpinCStructure.gaugeFixedPotentialSection`: the zeroth-order part of `ℒ`.
* `TauCeti.SpinCStructure.gaugeFixedLinearizationSection`: the operator `ℒ` on smooth sections.

## Main results

* `TauCeti.SpinCStructure.gaugeFixedLinearizationSection_mem_differentialOperators_one`: `ℒ` has
  order one.
* `TauCeti.SpinCStructure.gaugeFixedLinearizationSection_sub_mem_differentialOperators_zero`:
  changing `A` and `ψ` changes `ℒ` in order zero.
* `TauCeti.SpinCStructure.gaugeFixedLinearizationSection_zero`: at `ψ = 0`, `ℒ` is `T ⊕ D_A⁺`.
* `TauCeti.SpinCStructure.isSectionElliptic_gaugeFixedLinearizationSection`: `ℒ` is elliptic.
* `TauCeti.SpinCStructure.gaugeFixedLinearizationSection_apply`: the value of `ℒ` at a point.
* `TauCeti.SpinCStructure.gaugeFixedLinearizationSection_apply_eq_gaugeFixedLinearization`: the
  comparison with the pointwise expression.
* `TauCeti.SpinCStructure.not_surjective_gaugeFixedLinearizationSection_zero`: on a closed manifold
  `ℒ` is not onto at `ψ = 0`.
* `TauCeti.SpinCStructure.gaugeFixedPotentialSection_add`,
  `TauCeti.SpinCStructure.gaugeFixedPotentialSection_smul`: the zeroth-order part is linear in `ψ`.

## References

* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, Chapter 4.
-/

public section

noncomputable section

open Bundle Manifold Module CliffordAlgebra CliffordAlgebra.spinCGroup
  TauCeti.CliffordAlgebra TauCeti.PrincipalBundle TauCeti.OrthonormalFrameBundle
open CovariantDerivative (leviCivitaConnection isMetricCompatible_leviCivitaConnection)
open TauCeti.ManifoldTotalSpace (fiberwiseMap)
open scoped ContDiff Manifold InnerProductSpace

namespace TauCeti.SpinCStructure

/-- The proof that the standard form on `ℝ⁴` is nonzero, on which `Spinᶜ(4)` depends. -/
local notation "hpos" => QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm 4 0)
local notation "SpinC" => spinCGroup (realCliffordForm 4 0) hpos

local notation "EuclideanOrthogonal" =>
  unitary (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))

local notation "IO" => Unitary.model (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))

local notation "IC" => ModelWithCorners.prod 𝓘(ℝ, realSpinLieModel 4) (𝓡 1)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 4)]
  {Q : QuadraticForm ℝ V} {o : Orientation ℝ V (Fin 4)} {hQ : ∀ v, Q v = -‖v‖ ^ 2}
  {b : OrthonormalBasis (Fin 4) ℝ V}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  {hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)}

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B] [T2Space B]
  [RiemannianBundle (fun x : B ↦ TangentSpace IB x)]
  [IsContMDiffRiemannianBundle IB ∞ EB (fun x : B ↦ TangentSpace IB x)]
  [ContinuousFiberNorm EB (fun x : B ↦ TangentSpace IB x)]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ EB)]
  (s : SpinCStructure EB (fun x : B ↦ TangentSpace IB x) 4)
  [ContMDiffFiberBundle ∞ SpinC s.P IB IC]
  (hs : ContMDiff (IB.prod IC) (IB.prod IO) ∞
    (fiberwiseMap (F := SpinC) (F' := EuclideanOrthogonal) s.frameFiber))
  {A' : SmoothForm (IB.prod (𝓡 1))
    (ManifoldTotalSpace Circle (spinCDetCircleBundle 4 hpos s.P)) (EuclideanSpace ℝ (Fin 1)) 1}

/-- The dimension `Fact` makes the model four-space finite-dimensional. -/
local instance finiteDimensional_linearizationEllipticModel : FiniteDimensional ℝ V :=
  .of_fact_finrank_eq_succ 3

-- The tangent spaces have the dimension of the model space.
local instance instFactFinrankTangentSpaceLinearizationElliptic (x : B) :
    Fact (finrank ℝ (TangentSpace IB x) = 4) :=
  ⟨(finrank_tangentSpace x).trans
    ((Fact.out : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ EB).symm.trans
      finrank_euclideanSpace_fin)⟩

-- The Levi-Civita connection is defined for a continuous metric, which the smooth one is.
local instance instIsContinuousRiemannianBundleTangentSpaceLinearizationElliptic :
    IsContinuousRiemannianBundle EB (fun x : B ↦ TangentSpace IB x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := IB) (n := ∞) (F := EB) (V := fun x : B ↦ TangentSpace IB x)

local notation "S⁺" => o.HalfSpinModel hQ b ρ hρ 1
local notation "S⁻" => o.HalfSpinModel hQ b ρ hρ (-1)
local notation "Λ⁺" => TwoFormModel.selfDual o hQ b

/-- The smooth positive spinors. -/
local notation "Γ(W⁺)" => Cₛ^∞⟮IB; S⁺, SpinCStructure.halfSpinorBundle o hQ b ρ hρ 1 s⟯

/-- The smooth variations `(θ, φ)`, as sections of `Λ¹ T*B ⊕ W⁺`. -/
local notation "Γ(Λ¹⊕W⁺)" => Cₛ^∞⟮IB; (EB [⋀^Fin 1]→L[ℝ] ℝ) × S⁺,
  (fun x : B ↦ TangentSpace IB x [⋀^Fin 1]→L[ℝ] Trivial B ℝ x) ×ᵇ
    SpinCStructure.halfSpinorBundle o hQ b ρ hρ 1 s⟯

variable (o hQ b ρ hρ) in
/-- The bundle `(ℝ ⊕ Λ⁺_s) ⊕ W⁻` in which the gauge-fixed linearization takes values. -/
abbrev gaugeFixedTargetBundle (s : SpinCStructure EB (fun x : B ↦ TangentSpace IB x) 4) (x : B) :
    Type _ :=
  (Trivial B ℝ x × s.selfDualTwoFormBundle o hQ b x) × s.halfSpinorBundle o hQ b ρ hρ (-1) x

/-- The smooth sections of `(ℝ ⊕ Λ⁺_s) ⊕ W⁻`. -/
local notation "Γ(ℝ⊕Λ⁺⊕W⁻)" => Cₛ^∞⟮IB; (ℝ × Λ⁺) × S⁻,
  SpinCStructure.gaugeFixedTargetBundle o hQ b ρ hρ s⟯

/-- The one-form of a variation, as a section of `Λ¹ T*B`. -/
local notation "θₛ[" σ "]" => ContMDiffSection.fstLinearMap ℝ IB (EB [⋀^Fin 1]→L[ℝ] ℝ) S⁺ ∞
  (fun x : B ↦ TangentSpace IB x [⋀^Fin 1]→L[ℝ] Trivial B ℝ x)
  (SpinCStructure.halfSpinorBundle o hQ b ρ hρ 1 s) σ

/-- The spinor of a variation, as a section of `W⁺`. -/
local notation "φₛ[" σ "]" => ContMDiffSection.sndLinearMap ℝ IB (EB [⋀^Fin 1]→L[ℝ] ℝ) S⁺ ∞
  (fun x : B ↦ TangentSpace IB x [⋀^Fin 1]→L[ℝ] Trivial B ℝ x)
  (SpinCStructure.halfSpinorBundle o hQ b ρ hρ 1 s) σ

/-- The one-form of a variation. -/
local notation "θ[" σ "]" => SmoothBundleForm.ofContMDiffSection θₛ[σ]

/-! ### Variations -/

omit [FiniteDimensional ℝ EB] [T2Space B]
  [IsContMDiffRiemannianBundle IB ∞ EB (fun x : B ↦ TangentSpace IB x)]
  [ContinuousFiberNorm EB (fun x : B ↦ TangentSpace IB x)]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ EB)]
  [ContMDiffFiberBundle ∞ SpinC s.P IB IC] in
/-- A smooth variation is zero exactly when its one-form and its spinor are. -/
theorem variation_eq_zero_iff {σ : Γ(Λ¹⊕W⁺)} :
    σ = 0 ↔ θ[σ] = 0 ∧ (fun x ↦ (σ x).2) = 0 := by
  rw [← SmoothBundleForm.toContMDiffSectionEquiv_symm_apply, LinearEquiv.map_eq_zero_iff]
  refine ⟨fun h ↦ ?_, fun ⟨hθ, hφ⟩ ↦ ContMDiffSection.prod_ext (𝕜' := ℝ) ?_ ?_⟩
  · subst h
    exact ⟨map_zero _, rfl⟩
  · rw [hθ, map_zero]
  · refine ContMDiffSection.ext fun x ↦ ?_
    rw [ContMDiffSection.sndLinearMap_apply, map_zero]
    exact congrFun hφ x

omit [FiniteDimensional ℝ EB] [T2Space B]
  [IsContMDiffRiemannianBundle IB ∞ EB (fun x : B ↦ TangentSpace IB x)]
  [ContinuousFiberNorm EB (fun x : B ↦ TangentSpace IB x)]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ EB)]
  [ContMDiffFiberBundle ∞ SpinC s.P IB IC] in
/-- Every smooth one-form and smooth positive spinor are the components of a smooth variation. -/
theorem exists_variation_eq (θ : SmoothForm IB B ℝ 1) (φ : Γ(W⁺)) :
    ∃ σ : Γ(Λ¹⊕W⁺), θ[σ] = θ ∧ (fun x ↦ (σ x).2) = φ := by
  obtain ⟨σ, hσ⟩ := (ContMDiffSection.prodLinearEquiv ℝ IB _ _ ∞ _ _).surjective
    (SmoothBundleForm.toContMDiffSection θ, φ)
  rw [ContMDiffSection.prodLinearEquiv_apply, Prod.mk.injEq] at hσ
  refine ⟨σ, ?_, funext fun x ↦ ?_⟩
  · rw [hσ.1, SmoothBundleForm.ofContMDiffSection_toContMDiffSection]
  · rw [← hσ.2, ContMDiffSection.sndLinearMap_apply]

/-! ### A metric on the target bundle -/

omit [IsContMDiffRiemannianBundle IB ∞ EB (fun x : B ↦ TangentSpace IB x)]
  [ContinuousFiberNorm EB (fun x : B ↦ TangentSpace IB x)]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ EB)] in
/-- **A smooth metric on `(ℝ ⊕ Λ⁺_s) ⊕ W⁻`**: the pairing of `u` with `w` is
`w₁ u₁ + ⟪w₂, u₂⟫ + Re⟪w₃, u₃⟫`. -/
theorem exists_contMDiffRiemannianMetric_gaugeFixedTargetBundle :
    ∃ g : ContMDiffRiemannianMetric IB ∞ ((ℝ × Λ⁺) × S⁻) (s.gaugeFixedTargetBundle o hQ b ρ hρ),
      ∀ x (u w : s.gaugeFixedTargetBundle o hQ b ρ hρ x),
        g.inner x u w = w.1.1 * u.1.1 + ⟪w.1.2, u.1.2⟫_ℝ + (⟪w.2, u.2⟫_ℂ).re := by
  let : InnerProductSpace ℝ S⁻ := InnerProductSpace.complexToReal
  refine ⟨((Bundle.Trivial.contMDiffRiemannianMetric IB ∞ B ℝ).prod
    (ContMDiffRiemannianMetric.ofInnerProductSpace IB ∞ Λ⁺ (s.selfDualTwoFormBundle o hQ b))).prod
      (ContMDiffRiemannianMetric.ofInnerProductSpace IB ∞ S⁻
        (s.halfSpinorBundle o hQ b ρ hρ (-1))), fun x u w ↦ ?_⟩
  rw [ContMDiffRiemannianMetric.prod_inner, ContMDiffRiemannianMetric.prod_inner,
    Bundle.Trivial.contMDiffRiemannianMetric_inner_apply,
    ContMDiffRiemannianMetric.ofInnerProductSpace_inner,
    ContMDiffRiemannianMetric.ofInnerProductSpace_inner]
  exact congrArg₂ (· + ·)
    (congrArg₂ (· + ·) ((Real.inner_apply _ _).trans (mul_comm _ _)) (real_inner_comm _ _))
    ((inner_real_eq_re_inner ℂ _ _).trans (inner_re_symm (𝕜 := ℂ) _ _))

/-! ### The zeroth-order part -/

/-- The smooth one-forms, as sections of `Λ¹ T*B`. -/
local notation "Γ(Λ¹)" => Cₛ^∞⟮IB; EB [⋀^Fin 1]→L[ℝ] ℝ,
  fun x : B ↦ TangentSpace IB x [⋀^Fin 1]→L[ℝ] Trivial B ℝ x⟯

/-- The operator `φ ↦ Re⟪i ψ, φ⟫` for a smooth spinor `ψ`. -/
private def reInnerSection (ψ : Γ(W⁺)) : Γ(W⁺) →ₗ[C^∞⟮IB, B; ℝ⟯] Cₛ^∞⟮IB; ℝ, Trivial B ℝ⟯ :=
  letI : InnerProductSpace ℝ S⁺ := InnerProductSpace.complexToReal
  ContMDiffSection.trivialEquiv.symm.toLinearMap ∘ₗ ContMDiffSection.innerSection
    (⟨fun x ↦ Complex.I • ψ x, contMDiff_I_smul_halfSpinorBundle s ψ.contMDiff⟩ : Γ(W⁺))

omit [FiniteDimensional ℝ EB] [T2Space B]
  [IsContMDiffRiemannianBundle IB ∞ EB (fun x : B ↦ TangentSpace IB x)]
  [ContinuousFiberNorm EB (fun x : B ↦ TangentSpace IB x)]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ EB)]
  [ContMDiffFiberBundle ∞ SpinC s.P IB IC] in
private theorem reInnerSection_apply (ψ φ : Γ(W⁺)) (x : B) :
    s.reInnerSection ψ φ x = (⟪Complex.I • ψ x, φ x⟫_ℂ).re := by
  let : InnerProductSpace ℝ S⁺ := InnerProductSpace.complexToReal
  rw [reInnerSection, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    ContMDiffSection.trivialEquiv_symm_apply, ContMDiffSection.innerSection_apply,
    ContMDiffSection.coeFn_mk, real_inner_comm]
  exact inner_real_eq_re_inner ℂ _ _

/-- The operator `φ ↦ q'(ψ, φ)` for a smooth spinor `ψ`. -/
private def polarSection (ψ : Γ(W⁺)) :
    Γ(W⁺) →ₗ[C^∞⟮IB, B; ℝ⟯] Cₛ^∞⟮IB; Λ⁺, s.selfDualTwoFormBundle o hQ b⟯ :=
  ((AssociatedBundle.bilinearSection ∞ IB s.P
    (Orientation.HalfSpinModel.quadraticTwoFormSelfDualPolarL o hQ b ρ hρ)
      Orientation.HalfSpinModel.quadraticTwoFormSelfDualPolarL_smul_smul).clmApply
        ψ).clmApplyLinearMap

/-- The operator `θ ↦ (i / 2) c(θ♯) ψ` for a smooth spinor `ψ`. -/
private def halfCliffordSection (ψ : Γ(W⁺)) :
    Γ(Λ¹) →ₗ[C^∞⟮IB, B; ℝ⟯]
      Cₛ^∞⟮IB; S⁻, SpinCStructure.halfSpinorBundle o hQ b ρ hρ (-1) s⟯ :=
  have (x : B) : IsNormableSpace ℝ (TangentSpace IB x [⋀^Fin 1]→L[ℝ] Trivial B ℝ x) :=
    isNormableSpace_of_finiteDimensional
  ContMDiffSection.clmApplyLinearMap
    ⟨fun x ↦ (s.halfCliffordOneFormSection o hQ b ρ hρ hs rfl x).flip (ψ x),
      (s.halfCliffordOneFormSection o hQ b ρ hρ hs rfl).contMDiff.clm_bundle_flip.clm_bundle_apply
        ψ.contMDiff⟩

/-- **The zeroth-order part of the gauge-fixed linearization** at the spinor `ψ`: the operator
`(θ, φ) ↦ (Re⟪i ψ, φ⟫, -q'(ψ, φ), (i / 2) c(θ♯) ψ)`. -/
def gaugeFixedPotentialSection (ψ : Γ(W⁺)) : Γ(Λ¹⊕W⁺) →ₗ[ℝ] Γ(ℝ⊕Λ⁺⊕W⁻) :=
  ContMDiffSection.blockLinearMap 0
    (ContMDiffSection.inlLinearMap ℝ IB ℝ Λ⁺ ∞ (Trivial B ℝ) (s.selfDualTwoFormBundle o hQ b) ∘ₗ
        (s.reInnerSection ψ).restrictScalars ℝ -
      ContMDiffSection.inrLinearMap ℝ IB ℝ Λ⁺ ∞ (Trivial B ℝ) (s.selfDualTwoFormBundle o hQ b) ∘ₗ
        (s.polarSection ψ).restrictScalars ℝ)
    ((s.halfCliffordSection hs ψ).restrictScalars ℝ) 0

/-- The value of the zeroth-order part at a point. -/
@[simp]
theorem gaugeFixedPotentialSection_apply (ψ : Γ(W⁺)) (σ : Γ(Λ¹⊕W⁺)) (x : B) :
    s.gaugeFixedPotentialSection hs ψ σ x =
      (((⟪Complex.I • ψ x, (σ x).2⟫_ℂ).re,
        -s.quadraticTwoFormSelfDualPolar o hQ b ρ hρ x (ψ x) (σ x).2),
        s.halfCliffordOneFormSection o hQ b ρ hρ hs rfl x (σ x).1 (ψ x)) := by
  refine (ContMDiffSection.blockLinearMap_apply ..).trans ?_
  simp [reInnerSection_apply, polarSection, halfCliffordSection]

/-- The zeroth-order part is additive in the spinor. -/
@[simp]
theorem gaugeFixedPotentialSection_add (ψ ψ' : Γ(W⁺)) :
    s.gaugeFixedPotentialSection hs (ψ + ψ') =
      s.gaugeFixedPotentialSection hs ψ + s.gaugeFixedPotentialSection hs ψ' := by
  refine LinearMap.ext fun σ ↦ ContMDiffSection.ext fun x ↦ ?_
  simp only [gaugeFixedPotentialSection_apply, ContMDiffSection.coe_add, LinearMap.add_apply,
    Pi.add_apply, _root_.map_add, _root_.add_apply, smul_add, inner_add_left, Complex.add_re,
    neg_add, Prod.mk_add_mk]

/-- The zeroth-order part commutes with real scalar multiplication of the spinor. -/
@[simp]
theorem gaugeFixedPotentialSection_smul (c : ℝ) (ψ : Γ(W⁺)) :
    s.gaugeFixedPotentialSection hs (c • ψ) = c • s.gaugeFixedPotentialSection hs ψ := by
  refine LinearMap.ext fun σ ↦ ContMDiffSection.ext fun x ↦ ?_
  have h : (⟪Complex.I • c • ψ x, (σ x).2⟫_ℂ).re = c * (⟪Complex.I • ψ x, (σ x).2⟫_ℂ).re := by
    rw [smul_comm Complex.I c, inner_smul_left_eq_star_smul, conj_trivial, Complex.smul_re,
      smul_eq_mul]
  simp only [gaugeFixedPotentialSection_apply, ContMDiffSection.coe_smul, LinearMap.smul_apply,
    Pi.smul_apply, _root_.map_smul, _root_.smul_apply, h, Prod.smul_mk, smul_eq_mul]
  -- `simp` does not find the instances for `smul_neg` on the fibre of `Λ⁺_s`.
  exact congrArg (fun a ↦ ((_, a), _)) (smul_neg c _).symm

/-- The zeroth-order part is linear over the smooth functions. -/
theorem gaugeFixedPotentialSection_mem_differentialOperators_zero (ψ : Γ(W⁺)) :
    s.gaugeFixedPotentialSection hs ψ ∈
      differentialOperators ℝ C^∞⟮IB, B; ℝ⟯ Γ(Λ¹⊕W⁺) Γ(ℝ⊕Λ⁺⊕W⁻) 0 :=
  blockLinearMap_mem_differentialOperators_iff.2 ⟨zero_mem _, sub_mem
    (comp_mem_differentialOperators (m := 0) (k := 0)
      ContMDiffSection.inlLinearMap_mem_differentialOperators_zero
      (s.reInnerSection ψ).restrictScalars_mem_differentialOperators_zero)
    (comp_mem_differentialOperators (m := 0) (k := 0)
      ContMDiffSection.inrLinearMap_mem_differentialOperators_zero
      (s.polarSection ψ).restrictScalars_mem_differentialOperators_zero),
    (s.halfCliffordSection hs ψ).restrictScalars_mem_differentialOperators_zero, zero_mem _⟩

/-- The zeroth-order part vanishes at the zero spinor. -/
@[simp]
theorem gaugeFixedPotentialSection_zero : s.gaugeFixedPotentialSection hs (0 : Γ(W⁺)) = 0 := by
  ext σ x : 2
  -- With the generic `map_zero`, instance search for the fibrewise operator spaces times out, so
  -- the maps vanishing at zero are named.
  simp only [gaugeFixedPotentialSection_apply, LinearMap.zero_apply, ContMDiffSection.coe_zero,
    Pi.zero_apply, (s.quadraticTwoFormSelfDualPolar o hQ b ρ hρ x).map_zero,
    (s.halfCliffordOneFormSection o hQ b ρ hρ hs rfl x (σ x).1).map_zero, zero_apply, neg_zero,
    smul_zero, inner_zero_left, Complex.zero_re, Prod.mk_zero_zero]

/-! ### The operator -/

section SigmaCompact

variable [SigmaCompactSpace B]

/-- **The gauge-fixed linearization of the Seiberg–Witten equations on smooth sections**, at a
connection `A` on the determinant circle bundle and a smooth positive spinor `ψ`: the operator
`(θ, φ) ↦ (2 div θ♯ + Re⟪i ψ, φ⟫, d⁺θ - q'(ψ, φ), D_A⁺ φ + (i / 2) c(θ♯) ψ)` from the smooth
sections of `Λ¹ T*B ⊕ W⁺` to those of `(ℝ ⊕ Λ⁺_s) ⊕ W⁻`. Its values are those of
`TauCeti.SpinCStructure.gaugeFixedLinearization` by
`gaugeFixedLinearizationSection_apply_eq_gaugeFixedLinearization`. -/
def gaugeFixedLinearizationSection (hA' : IsConnectionForm A') (ψ : Γ(W⁺)) :
    Γ(Λ¹⊕W⁺) →ₗ[ℝ] Γ(ℝ⊕Λ⁺⊕W⁻) :=
  ContMDiffSection.blockLinearMap (s.abelianDeformationSection o hQ b hs) 0 0
      (s.halfSpinorDiracSection o hQ b ρ hρ hs (leviCivitaConnection IB B) rfl
        (isMetricCompatible_leviCivitaConnection IB) hA') +
    s.gaugeFixedPotentialSection hs ψ

/-- The operator on sections is the direct sum of the abelian deformation operator and the Dirac
operator plus the zeroth-order part. -/
theorem gaugeFixedLinearizationSection_def (hA' : IsConnectionForm A') (ψ : Γ(W⁺)) :
    s.gaugeFixedLinearizationSection hs hA' ψ =
      ContMDiffSection.blockLinearMap (s.abelianDeformationSection o hQ b hs) 0 0
          (s.halfSpinorDiracSection o hQ b ρ hρ hs (leviCivitaConnection IB B) rfl
            (isMetricCompatible_leviCivitaConnection IB) hA') +
        s.gaugeFixedPotentialSection hs ψ :=
  (rfl)

/-- **At the zero spinor the gauge-fixed linearization is the direct sum** of the abelian
deformation operator and the Dirac operator. -/
theorem gaugeFixedLinearizationSection_zero (hA' : IsConnectionForm A') :
    s.gaugeFixedLinearizationSection hs hA' (0 : Γ(W⁺)) =
      ContMDiffSection.blockLinearMap (s.abelianDeformationSection o hQ b hs) 0 0
        (s.halfSpinorDiracSection o hQ b ρ hρ hs (leviCivitaConnection IB B) rfl
          (isMetricCompatible_leviCivitaConnection IB) hA') := by
  rw [gaugeFixedLinearizationSection_def, gaugeFixedPotentialSection_zero]
  -- `rw [add_zero]` times out unifying the additive structure of the operator space with the
  -- one in the goal, which `simp only` matches directly.
  simp only [add_zero]

/-- **The gauge-fixed linearization has order one.** -/
theorem gaugeFixedLinearizationSection_mem_differentialOperators_one (hA' : IsConnectionForm A')
    (ψ : Γ(W⁺)) :
    s.gaugeFixedLinearizationSection hs hA' ψ ∈
      differentialOperators ℝ C^∞⟮IB, B; ℝ⟯ Γ(Λ¹⊕W⁺) Γ(ℝ⊕Λ⁺⊕W⁻) 1 :=
  add_mem (blockLinearMap_mem_differentialOperators_iff.2
    ⟨s.abelianDeformationSection_mem_differentialOperators_one hs, zero_mem _, zero_mem _,
      s.halfSpinorDiracSection_mem_differentialOperators_one hs _ rfl _ hA'⟩)
    (differentialOperators_mono zero_le_one
      (s.gaugeFixedPotentialSection_mem_differentialOperators_zero hs ψ))

/-- **Changing the connection and the spinor changes the linearization by a term of order zero.** -/
theorem gaugeFixedLinearizationSection_sub_mem_differentialOperators_zero
    (hA' : IsConnectionForm A') {A'' : SmoothForm (IB.prod (𝓡 1))
      (ManifoldTotalSpace Circle (spinCDetCircleBundle 4 hpos s.P)) (EuclideanSpace ℝ (Fin 1)) 1}
    (hA'' : IsConnectionForm A'') (ψ ψ' : Γ(W⁺)) :
    s.gaugeFixedLinearizationSection hs hA'' ψ' - s.gaugeFixedLinearizationSection hs hA' ψ ∈
      differentialOperators ℝ C^∞⟮IB, B; ℝ⟯ Γ(Λ¹⊕W⁺) Γ(ℝ⊕Λ⁺⊕W⁻) 0 := by
  have hblock (D D' : Γ(W⁺) →ₗ[ℝ]
      Cₛ^∞⟮IB; S⁻, SpinCStructure.halfSpinorBundle o hQ b ρ hρ (-1) s⟯) :
      ContMDiffSection.blockLinearMap (s.abelianDeformationSection o hQ b hs) 0 0 D' -
        ContMDiffSection.blockLinearMap (s.abelianDeformationSection o hQ b hs) 0 0 D =
      ContMDiffSection.blockLinearMap 0 0 0 (D' - D) := by
    simp [sub_eq_iff_eq_add', ← ContMDiffSection.blockLinearMap_add]
  rw [gaugeFixedLinearizationSection_def, gaugeFixedLinearizationSection_def, add_sub_add_comm,
    hblock]
  refine add_mem (blockLinearMap_mem_differentialOperators_iff.2 ⟨zero_mem _, zero_mem _,
    zero_mem _, s.halfSpinorDiracSection_sub_mem_differentialOperators_zero hs _ rfl _ hA' _ _
      hA''⟩) ?_
  exact sub_mem (s.gaugeFixedPotentialSection_mem_differentialOperators_zero hs ψ')
    (s.gaugeFixedPotentialSection_mem_differentialOperators_zero hs ψ)

/-- **The gauge-fixed linearization is elliptic** at every connection `A` and every smooth positive
spinor `ψ`. -/
theorem isSectionElliptic_gaugeFixedLinearizationSection (hA' : IsConnectionForm A') (ψ : Γ(W⁺)) :
    IsSectionElliptic ⟨s.gaugeFixedLinearizationSection hs hA' ψ,
      s.gaugeFixedLinearizationSection_mem_differentialOperators_one hs hA' ψ⟩ :=
  ((isSectionElliptic_blockLinearMap_zero₁₂_zero₂₁_iff
    (s.abelianDeformationSection_mem_differentialOperators_one hs)
    (s.halfSpinorDiracSection_mem_differentialOperators_one hs _ rfl _ hA')).2
      ⟨s.isSectionElliptic_abelianDeformationSection hs,
        s.isSectionElliptic_halfSpinorDiracSection hs _ rfl _ hA'⟩).add
    (Q := ⟨s.gaugeFixedPotentialSection hs ψ, differentialOperators_mono zero_le_one
      (s.gaugeFixedPotentialSection_mem_differentialOperators_zero hs ψ)⟩)
    (s.gaugeFixedPotentialSection_mem_differentialOperators_zero hs ψ)

/-- **The value of the gauge-fixed linearization at a point.** For a smooth section `σ = (θ, φ)` of
`Λ¹ T*B ⊕ W⁺`, `ℒ σ` at `x` is `(2 div θ♯ + Re⟪i ψ, φ⟫, d⁺θ - q'(ψ, φ), D_A⁺ φ + (i / 2) c(θ♯) ψ)`
at `x`. -/
@[simp]
theorem gaugeFixedLinearizationSection_apply (hA' : IsConnectionForm A') (ψ : Γ(W⁺))
    (σ : Γ(Λ¹⊕W⁺)) (x : B) :
    s.gaugeFixedLinearizationSection hs hA' ψ σ x =
      ((2 * TauCeti.Manifold.divergence IB (RoughForm.metricDual fun y ↦ (σ y).1) x +
          (⟪Complex.I • ψ x, (σ x).2⟫_ℂ).re,
        s.selfDualDerivSection o hQ b hs θₛ[σ] x -
          s.quadraticTwoFormSelfDualPolar o hQ b ρ hρ x (ψ x) (σ x).2),
        s.halfSpinorDiracSection o hQ b ρ hρ hs (leviCivitaConnection IB B) rfl
            (isMetricCompatible_leviCivitaConnection IB) hA' φₛ[σ] x +
          s.halfCliffordOneFormSection o hQ b ρ hρ hs rfl x (σ x).1 (ψ x)) := by
  rw [gaugeFixedLinearizationSection_def, LinearMap.add_apply, ContMDiffSection.coe_add,
    Pi.add_apply, ContMDiffSection.blockLinearMap_apply, gaugeFixedPotentialSection_apply,
    abelianDeformationSection_apply]
  simp only [LinearMap.zero_apply, ContMDiffSection.coe_zero, Pi.zero_apply, add_zero, zero_add,
    Prod.mk_add_mk, ContMDiffSection.fstLinearMap_apply, sub_eq_add_neg]

/-- **The operator on sections is the gauge-fixed linearization pointwise.** For a smooth section
`σ = (θ, φ)` of `Λ¹ T*B ⊕ W⁺`, the components of `ℒ σ` at `x`, with the vector of `Λ⁺_s` read as a
two-vector, are those of `TauCeti.SpinCStructure.gaugeFixedLinearization` at `(θ, φ)`. -/
theorem gaugeFixedLinearizationSection_apply_eq_gaugeFixedLinearization
    (hA' : IsConnectionForm A') (ψ : Γ(W⁺)) (σ : Γ(Λ¹⊕W⁺)) (x : B) :
    ((s.gaugeFixedLinearizationSection hs hA' ψ σ x).1.1,
      s.selfDualTwoVector o hQ b x (s.gaugeFixedLinearizationSection hs hA' ψ σ x).1.2,
      (s.gaugeFixedLinearizationSection hs hA' ψ σ x).2) =
      s.gaugeFixedLinearization hs A' ψ (θ[σ], fun y ↦ (σ y).2) x := by
  rw [gaugeFixedLinearizationSection_apply]
  have hθ : ⇑(ContMDiffSection.fstLinearMap ℝ IB (EB [⋀^Fin 1]→L[ℝ] ℝ) S⁺ ∞
      (fun x : B ↦ TangentSpace IB x [⋀^Fin 1]→L[ℝ] Trivial B ℝ x)
      (s.halfSpinorBundle o hQ b ρ hρ 1) σ) = fun y ↦ (σ y).1 :=
    funext fun _ ↦ ContMDiffSection.fstLinearMap_apply ..
  have hθ' : RoughForm.metricDual (fun y ↦ (σ y).1) x = Riemannian.Tensor.rieszDual (I := IB) x
      ((ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace IB x) ℝ (0 : Fin 1)).symm
        (σ x).1) := by
    rw [RoughForm.metricDual_def, ContinuousAlternatingMap.ofSubsingletonLIE_symm_apply]
  have hφ : ⇑(ContMDiffSection.sndLinearMap ℝ IB (EB [⋀^Fin 1]→L[ℝ] ℝ) S⁺ ∞
      (fun x : B ↦ TangentSpace IB x [⋀^Fin 1]→L[ℝ] Trivial B ℝ x)
      (s.halfSpinorBundle o hQ b ρ hρ 1) σ) = fun y ↦ (σ y).2 :=
    funext fun _ ↦ ContMDiffSection.sndLinearMap_apply ..
  simp only [map_sub, selfDualDerivSection_apply, selfDualPartSection_apply,
    selfDualTwoVector_selfDualPartForm, selfDualTwoVector_quadraticTwoFormSelfDualPolar,
    halfSpinorDiracSection_apply, halfCliffordOneFormSection_apply, gaugeFixedLinearization_apply,
    curvatureRow_apply, SeibergWitten.gaugeAdjoint_apply, diracRow_apply,
    ← ofContMDiffSection_mextDerivSection, ← hθ', hθ, hφ, SmoothBundleForm.coe_ofContMDiffSection]

end SigmaCompact

/-! ### Failure of surjectivity at the zero spinor -/

/-- **At the zero spinor the gauge-fixed linearization is not onto** on a nonempty closed manifold:
the first component of `ℒ(θ, φ)` is `2 div θ♯`, whose integral vanishes, so it is never the constant
function one. -/
theorem not_surjective_gaugeFixedLinearizationSection_zero [IB.Boundaryless] [CompactSpace B]
    [Nonempty B] (hA' : IsConnectionForm A') :
    ¬ Function.Surjective (s.gaugeFixedLinearizationSection hs hA' (0 : Γ(W⁺))) := by
  intro h
  borelize B
  let u : Cₛ^∞⟮IB; ℝ, Trivial B ℝ⟯ :=
    ⟨fun _ ↦ 1, Bundle.Trivial.contMDiff_mk_iff.2 ⟨contMDiff_id, contMDiff_const⟩⟩
  obtain ⟨σ, hσ⟩ := h (ContMDiffSection.inlLinearMap ℝ IB (ℝ × Λ⁺) S⁻ ∞
    (Trivial B ℝ ×ᵇ s.selfDualTwoFormBundle o hQ b) (s.halfSpinorBundle o hQ b ρ hρ (-1))
    (ContMDiffSection.inlLinearMap ℝ IB ℝ Λ⁺ ∞ (Trivial B ℝ) (s.selfDualTwoFormBundle o hQ b) u))
  have hdiv (x : B) : TauCeti.Manifold.divergence IB (RoughForm.metricDual θ[σ].val) x = 2⁻¹ := by
    have hθ : θ[σ].val = fun y ↦ (σ y).1 := funext fun y ↦ by
      rw [SmoothBundleForm.coe_ofContMDiffSection, ContMDiffSection.fstLinearMap_apply]
    have h := congrArg (fun v : Γ(ℝ⊕Λ⁺⊕W⁻) ↦ (v x).1.1) hσ
    simp only [gaugeFixedLinearizationSection_apply, ContMDiffSection.inlLinearMap_apply,
      ContMDiffSection.coe_zero, Pi.zero_apply, smul_zero, inner_zero_left, Complex.zero_re,
      add_zero, ← hθ] at h
    change _ = (1 : ℝ) at h
    linarith
  have hint := TauCeti.Manifold.integral_divergence_eq_zero (I := IB)
    ((SmoothForm.contMDiff_metricDual θ[σ]).of_le (by simp)) (.of_compactSpace _)
  simp only [hdiv] at hint
  have := isOpenPosMeasure_riemannianVolume (I := IB) (M := B)
  have h₀ := (continuous_const (y := (2⁻¹ : ℝ))).eq_zero_of_integral_eq_zero_of_nonneg
    (fun _ ↦ by simp) hint
  simpa using congrFun h₀ (Classical.arbitrary B)

end TauCeti.SpinCStructure

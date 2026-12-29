/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.DifferentialForm.AbelianDeformation.ComplexDeformation
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Spinor.Dirac.Linearization.ComplexLinear
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Spinor.Dirac.Linearization.Elliptic
public import TauCeti.Geometry.Manifold.DifferentialOperator.AlmostComplex

/-!
# The path to a complex-linear operator, on smooth sections

Let `B` be a Riemannian four-manifold with a compatible almost complex structure `j`, `s` a `Spinᶜ`
structure on `TB` inducing the orientation, `A` a connection on its determinant circle bundle and
`ψ` a smooth positive spinor. The path

`L_t(θ, φ) = (T_t θ, 0) + ((1 + t) Re⟪i ψ, φ⟫, -q'(ψ, φ), D_A⁺ φ + (i / 2) c(θ♯) ψ)`

from the gauge-fixed linearization `ℒ = L_0` of the Seiberg–Witten equations to the operator `L_1`,
which is complex linear when `c(j v) ψ = i c(v) ψ`, is defined pointwise in
`TauCeti.SpinCStructure.gaugeFixedLinearizationHomotopy`. This file realizes it by operators
`Γ(Λ¹ T*B ⊕ W⁺) → Γ((ℝ ⊕ Λ⁺_s) ⊕ W⁻)` on smooth sections
(`TauCeti.SpinCStructure.gaugeFixedLinearizationHomotopySection`). The path is affine in `t`, each
`L_t` is a differential operator of order one with `L_t - ℒ` of order zero, and so each `L_t` is
elliptic. In particular the symbol does not change along the path.

The complex structures of the end point are those of
`TauCeti.SpinCStructure.gaugeFixedSourceComplexStructure`, `(θ, φ) ↦ (j₁ θ, i φ)`, and
`TauCeti.SpinCStructure.gaugeFixedTargetComplexStructure`, `(f, η, χ) ↦ (J_S(f, η), i χ)`. Both are
bundle maps, so differential operators of order zero.

## Main definitions

* `TauCeti.SpinCStructure.gaugeFixedLinearizationHomotopySection`: the operators `L_t`.
* `TauCeti.SpinCStructure.gaugeFixedSourceComplexStructure`,
  `TauCeti.SpinCStructure.gaugeFixedTargetComplexStructure`: the almost complex structures on the
  variations and on the target.

## Main results

* `TauCeti.SpinCStructure.gaugeFixedLinearizationHomotopySection_eq_add_smul`: the path is the
  segment from `ℒ` to `L_1`.
* `TauCeti.SpinCStructure.gaugeFixedLinearizationHomotopySection_zero_spinor`: at `ψ = 0`, `L_t` is
  the direct sum of `T_t` and the Dirac operator.
* `TauCeti.SpinCStructure.gaugeFixedLinearizationHomotopySection_sub_mem_differentialOperators_zero`
  and `TauCeti.SpinCStructure.isSectionElliptic_gaugeFixedLinearizationHomotopySection`: the order
  of `L_t - ℒ` and the ellipticity of `L_t`.
* `TauCeti.SpinCStructure.isComplexLinearMap_gaugeFixedLinearizationHomotopySection_one`: `L_1` is
  complex linear when `c(j v) ψ = i c(v) ψ`.
* `TauCeti.SpinCStructure.`
  `exists_forall_injective_gaugeFixedLinearizationHomotopySection_sqrt_smul`: at `√r u` with `u`
  without zeros and `r` large, every `L_t` is injective.

## References

* C. H. Taubes, *The Seiberg–Witten invariants and symplectic forms*, Math. Res. Lett. 1 (1994),
  809–822.
* C. H. Taubes, *SW ⇒ Gr: From the Seiberg–Witten equations to pseudo-holomorphic curves*, J. Amer.
  Math. Soc. 9 (1996), 845–918, §1–2.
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
  {oX : Manifold.Orientation IB B (Fin (2 + 2))} {j : SmoothAlmostComplexStructure IB B}
  (hjo : j.IsCompatibleOrientation oX)
  (hoX : ∀ x, OrthonormalFrameLift.fiberOrientation s
    (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x = oX.orientationAt x)

attribute [local instance] finiteDimensional_abelianDeformationSectionModel

attribute [local instance] instFactFinrankTangentSpaceAbelianDeformation

-- The Levi-Civita connection is defined for a continuous metric, which the smooth one is.
attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

local notation "S⁺" => o.HalfSpinModel hQ b ρ hρ 1
local notation "S⁻" => o.HalfSpinModel hQ b ρ hρ (-1)
local notation "Λ⁺" => TwoFormModel.selfDual o hQ b

/-- The smooth positive spinors. -/
local notation "Γ(W⁺)" => Cₛ^∞⟮IB; S⁺, SpinCStructure.halfSpinorBundle o hQ b ρ hρ 1 s⟯

/-- The smooth variations `(θ, φ)`, as sections of `Λ¹ T*B ⊕ W⁺`. -/
local notation "Γ(Λ¹⊕W⁺)" => Cₛ^∞⟮IB; (EB [⋀^Fin 1]→L[ℝ] ℝ) × S⁺,
  (fun x : B ↦ TangentSpace IB x [⋀^Fin 1]→L[ℝ] Trivial B ℝ x) ×ᵇ
    SpinCStructure.halfSpinorBundle o hQ b ρ hρ 1 s⟯

/-- The smooth sections of `(ℝ ⊕ Λ⁺_s) ⊕ W⁻`. -/
local notation "Γ(ℝ⊕Λ⁺⊕W⁻)" => Cₛ^∞⟮IB; (ℝ × Λ⁺) × S⁻,
  SpinCStructure.gaugeFixedTargetBundle o hQ b ρ hρ s⟯

/-- The one-form of a variation, as a section of `Λ¹ T*B`. -/
local notation "θₛ[" σ "]" => ContMDiffSection.fstLinearMap ℝ IB (EB [⋀^Fin 1]→L[ℝ] ℝ) S⁺ ∞
  (fun x : B ↦ TangentSpace IB x [⋀^Fin 1]→L[ℝ] Trivial B ℝ x)
  (SpinCStructure.halfSpinorBundle o hQ b ρ hρ 1 s) σ

/-- The one-form of a variation. -/
local notation "θ[" σ "]" => SmoothBundleForm.ofContMDiffSection θₛ[σ]

/-! ### The almost complex structures -/

variable (o hQ b ρ hρ j) in
/-- **The almost complex structure on the variations**: `(θ, φ) ↦ (j₁ θ, i φ)` on the smooth
sections of `Λ¹ T*B ⊕ W⁺`, where `j₁ θ = -θ ∘ j`. -/
def gaugeFixedSourceComplexStructure : AlmostComplexStructure Γ(Λ¹⊕W⁺) :=
  j.covectorSectionComplexStructure.sectionProd (.ofComplexModule Γ(W⁺))

omit [FiniteDimensional ℝ EB] [T2Space B]
  [IsContMDiffRiemannianBundle IB ∞ EB (fun x : B ↦ TangentSpace IB x)]
  [ContinuousFiberNorm EB (fun x : B ↦ TangentSpace IB x)]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ EB)]
  [ContMDiffFiberBundle ∞ SpinC s.P IB IC] in
/-- The almost complex structure on the variations at a point. -/
@[simp]
theorem gaugeFixedSourceComplexStructure_apply_apply (σ : Γ(Λ¹⊕W⁺)) (x : B) :
    s.gaugeFixedSourceComplexStructure o hQ b ρ hρ j σ x =
      (j.covectorSectionComplexStructure θₛ[σ] x, Complex.I • (σ x).2) := by
  simp [gaugeFixedSourceComplexStructure]

omit [FiniteDimensional ℝ EB] [T2Space B]
  [IsContMDiffRiemannianBundle IB ∞ EB (fun x : B ↦ TangentSpace IB x)]
  [ContinuousFiberNorm EB (fun x : B ↦ TangentSpace IB x)]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ EB)]
  [ContMDiffFiberBundle ∞ SpinC s.P IB IC] in
/-- The almost complex structure on the variations is a bundle map. -/
theorem gaugeFixedSourceComplexStructure_mem_differentialOperators_zero :
    (s.gaugeFixedSourceComplexStructure o hQ b ρ hρ j).toLinearMap ∈
      differentialOperators ℝ C^∞⟮IB, B; ℝ⟯ Γ(Λ¹⊕W⁺) Γ(Λ¹⊕W⁺) 0 :=
  AlmostComplexStructure.sectionProd_mem_differentialOperators_zero
    j.covectorSectionComplexStructure_mem_differentialOperators_zero
    AlmostComplexStructure.ofComplexModule_mem_differentialOperators_zero

variable (o hQ b ρ hρ) in
/-- **The almost complex structure on the target**: `(f, η, χ) ↦ (J_S(f, η), i χ)` on the smooth
sections of `(ℝ ⊕ Λ⁺_s) ⊕ W⁻`, where `J_S` is
`TauCeti.SpinCStructure.deformationTargetSectionComplexStructure`. -/
def gaugeFixedTargetComplexStructure : AlmostComplexStructure Γ(ℝ⊕Λ⁺⊕W⁻) :=
  (s.deformationTargetSectionComplexStructure o hQ b hs hjo hoX).sectionProd
    (.ofComplexModule Cₛ^∞⟮IB; S⁻, s.halfSpinorBundle o hQ b ρ hρ (-1)⟯)

/-- The almost complex structure on the target at a point. -/
@[simp]
theorem gaugeFixedTargetComplexStructure_apply_apply (τ : Γ(ℝ⊕Λ⁺⊕W⁻)) (x : B) :
    s.gaugeFixedTargetComplexStructure o hQ b ρ hρ hs hjo hoX τ x =
      (s.deformationTargetSectionComplexStructure o hQ b hs hjo hoX
        (ContMDiffSection.fstLinearMap ℝ IB (ℝ × Λ⁺) S⁻ ∞
          (Trivial B ℝ ×ᵇ s.selfDualTwoFormBundle o hQ b)
          (s.halfSpinorBundle o hQ b ρ hρ (-1)) τ) x, Complex.I • (τ x).2) := by
  simp [gaugeFixedTargetComplexStructure]

/-- The almost complex structure on the target is a bundle map. -/
theorem gaugeFixedTargetComplexStructure_mem_differentialOperators_zero :
    (s.gaugeFixedTargetComplexStructure o hQ b ρ hρ hs hjo hoX).toLinearMap ∈
      differentialOperators ℝ C^∞⟮IB, B; ℝ⟯ Γ(ℝ⊕Λ⁺⊕W⁻) Γ(ℝ⊕Λ⁺⊕W⁻) 0 :=
  AlmostComplexStructure.sectionProd_mem_differentialOperators_zero
    (s.deformationTargetSectionComplexStructure_mem_differentialOperators_zero hs hjo hoX)
    AlmostComplexStructure.ofComplexModule_mem_differentialOperators_zero

/-! ### The path of operators -/

/-- The operator `(θ, φ) ↦ ((Re⟪i ψ, φ⟫, 0), 0)`: the first component of the zeroth-order part of
the gauge-fixed linearization. -/
private def gaugeFunctionSection (ψ : Γ(W⁺)) : Γ(Λ¹⊕W⁺) →ₗ[ℝ] Γ(ℝ⊕Λ⁺⊕W⁻) :=
  ContMDiffSection.inlLinearMap ℝ IB (ℝ × Λ⁺) S⁻ ∞
      (Trivial B ℝ ×ᵇ s.selfDualTwoFormBundle o hQ b) (s.halfSpinorBundle o hQ b ρ hρ (-1)) ∘ₗ
    ContMDiffSection.inlLinearMap ℝ IB ℝ Λ⁺ ∞ (Trivial B ℝ) (s.selfDualTwoFormBundle o hQ b) ∘ₗ
    ContMDiffSection.fstLinearMap ℝ IB ℝ Λ⁺ ∞ (Trivial B ℝ) (s.selfDualTwoFormBundle o hQ b) ∘ₗ
    ContMDiffSection.fstLinearMap ℝ IB (ℝ × Λ⁺) S⁻ ∞
      (Trivial B ℝ ×ᵇ s.selfDualTwoFormBundle o hQ b) (s.halfSpinorBundle o hQ b ρ hρ (-1)) ∘ₗ
    s.gaugeFixedPotentialSection hs ψ

/-- The value of the operator `(θ, φ) ↦ ((Re⟪i ψ, φ⟫, 0), 0)` at a point. -/
private theorem gaugeFunctionSection_apply (ψ : Γ(W⁺)) (σ : Γ(Λ¹⊕W⁺)) (x : B) :
    s.gaugeFunctionSection hs ψ σ x = (((⟪Complex.I • ψ x, (σ x).2⟫_ℂ).re, 0), 0) := by
  simp [gaugeFunctionSection]

/-- The operator `(θ, φ) ↦ ((Re⟪i ψ, φ⟫, 0), 0)` vanishes at the zero spinor. -/
private theorem gaugeFunctionSection_zero : s.gaugeFunctionSection hs (0 : Γ(W⁺)) = 0 := by
  simp only [gaugeFunctionSection, gaugeFixedPotentialSection_zero, LinearMap.comp_zero]

/-- The operator `(θ, φ) ↦ ((Re⟪i ψ, φ⟫, 0), 0)` has order zero. -/
private theorem gaugeFunctionSection_mem_differentialOperators_zero (ψ : Γ(W⁺)) :
    s.gaugeFunctionSection hs ψ ∈
      differentialOperators ℝ C^∞⟮IB, B; ℝ⟯ Γ(Λ¹⊕W⁺) Γ(ℝ⊕Λ⁺⊕W⁻) 0 :=
  comp_mem_differentialOperators (m := 0) (k := 0)
    ContMDiffSection.inlLinearMap_mem_differentialOperators_zero <|
    comp_mem_differentialOperators (m := 0) (k := 0)
      ContMDiffSection.inlLinearMap_mem_differentialOperators_zero <|
    comp_mem_differentialOperators (m := 0) (k := 0)
      ContMDiffSection.fstLinearMap_mem_differentialOperators_zero <|
    comp_mem_differentialOperators (m := 0) (k := 0)
      ContMDiffSection.fstLinearMap_mem_differentialOperators_zero
      (s.gaugeFixedPotentialSection_mem_differentialOperators_zero hs ψ)

variable [SigmaCompactSpace B]

/-- The scalar action on the operators of the path, given by name because instance search for it
times out. -/
local instance instSMulGaugeFixedLinearizationHomotopySection :
    SMul ℝ (Γ(Λ¹⊕W⁺) →ₗ[ℝ] Γ(ℝ⊕Λ⁺⊕W⁻)) :=
  LinearMap.instSMul

/-- **The path from the gauge-fixed linearization to a complex-linear operator, on smooth
sections**: at a connection `A` and a smooth positive spinor `ψ`, the operator

`L_t(θ, φ) = (T_t θ, 0) + ((1 + t) Re⟪i ψ, φ⟫, -q'(ψ, φ), D_A⁺ φ + (i / 2) c(θ♯) ψ)`.

Its values are those of `TauCeti.SpinCStructure.gaugeFixedLinearizationHomotopy` by
`gaugeFixedLinearizationHomotopySection_apply_eq_gaugeFixedLinearizationHomotopy`. -/
def gaugeFixedLinearizationHomotopySection (hA' : IsConnectionForm A') (t : ℝ) (ψ : Γ(W⁺)) :
    Γ(Λ¹⊕W⁺) →ₗ[ℝ] Γ(ℝ⊕Λ⁺⊕W⁻) :=
  s.gaugeFixedLinearizationSection hs hA' ψ +
    (ContMDiffSection.blockLinearMap (s.abelianDeformationHomotopySection o hQ b hs hjo hoX t -
        s.abelianDeformationSection o hQ b hs) 0 0 0 +
      t • s.gaugeFunctionSection hs ψ)

/-- The defining formula of `L_t`: the gauge-fixed linearization `ℒ`, plus `T_t - T` on the
one-form, plus `t` times the function `Re⟪i ψ, φ⟫`, taken from the zeroth-order part of `ℒ`. -/
private theorem gaugeFixedLinearizationHomotopySection_def (hA' : IsConnectionForm A') (t : ℝ)
    (ψ : Γ(W⁺)) :
    s.gaugeFixedLinearizationHomotopySection hs hjo hoX hA' t ψ =
      s.gaugeFixedLinearizationSection hs hA' ψ +
        (ContMDiffSection.blockLinearMap (s.abelianDeformationHomotopySection o hQ b hs hjo hoX t -
            s.abelianDeformationSection o hQ b hs) 0 0 0 +
          t • s.gaugeFunctionSection hs ψ) :=
  (rfl)

/-- **At the zero spinor the path is the direct sum** of the homotopy `T_t` of the abelian
deformation operator and the Dirac operator: `L_t(θ, φ) = (T_t θ, D_A⁺ φ)`. -/
theorem gaugeFixedLinearizationHomotopySection_zero_spinor (hA' : IsConnectionForm A') (t : ℝ) :
    s.gaugeFixedLinearizationHomotopySection hs hjo hoX hA' t (0 : Γ(W⁺)) =
      ContMDiffSection.blockLinearMap (s.abelianDeformationHomotopySection o hQ b hs hjo hoX t) 0 0
        (s.halfSpinorDiracSection o hQ b ρ hρ hs (leviCivitaConnection IB B) rfl
          (isMetricCompatible_leviCivitaConnection IB) hA') := by
  rw [gaugeFixedLinearizationHomotopySection_def, gaugeFixedLinearizationSection_zero,
    gaugeFunctionSection_zero]
  simp only [smul_zero, add_zero, ← ContMDiffSection.blockLinearMap_add, add_sub_cancel]

/-- **`L_t - ℒ` has order zero.** -/
theorem gaugeFixedLinearizationHomotopySection_sub_mem_differentialOperators_zero
    (hA' : IsConnectionForm A') (t : ℝ) (ψ : Γ(W⁺)) :
    s.gaugeFixedLinearizationHomotopySection hs hjo hoX hA' t ψ -
        s.gaugeFixedLinearizationSection hs hA' ψ ∈
      differentialOperators ℝ C^∞⟮IB, B; ℝ⟯ Γ(Λ¹⊕W⁺) Γ(ℝ⊕Λ⁺⊕W⁻) 0 := by
  rw [gaugeFixedLinearizationHomotopySection_def]
  simp only [add_sub_cancel_left]
  exact add_mem (blockLinearMap_mem_differentialOperators_iff.2
    ⟨s.abelianDeformationHomotopySection_sub_mem_differentialOperators_zero hs hjo hoX t,
      zero_mem _, zero_mem _, zero_mem _⟩)
    (Submodule.smul_mem _ t (s.gaugeFunctionSection_mem_differentialOperators_zero hs ψ))

/-- The gauge-fixed linearization at `(A, ψ)` differs in order zero from the operator `L_t` of the
path at any other `(A₀, ψ₀)`. -/
theorem gaugeFixedLinearizationSection_sub_homotopySection_mem_differentialOperators_zero
    (hA' : IsConnectionForm A')
    {A₀ : SmoothForm (IB.prod (𝓡 1))
      (ManifoldTotalSpace Circle (spinCDetCircleBundle 4 hpos s.P)) (EuclideanSpace ℝ (Fin 1)) 1}
    (hA₀ : IsConnectionForm A₀) (ψ ψ₀ : Γ(W⁺)) (t : ℝ) :
    s.gaugeFixedLinearizationSection hs hA' ψ -
        s.gaugeFixedLinearizationHomotopySection hs hjo hoX hA₀ t ψ₀ ∈
      differentialOperators ℝ C^∞⟮IB, B; ℝ⟯ Γ(Λ¹⊕W⁺) Γ(ℝ⊕Λ⁺⊕W⁻) 0 := by
  have h := sub_mem
    (s.gaugeFixedLinearizationSection_sub_mem_differentialOperators_zero hs hA₀ hA' ψ₀ ψ)
    (s.gaugeFixedLinearizationHomotopySection_sub_mem_differentialOperators_zero hs hjo hoX hA₀ t
      ψ₀)
  rwa [sub_sub_sub_cancel_right] at h

/-- **`L_t` has order one.** -/
theorem gaugeFixedLinearizationHomotopySection_mem_differentialOperators_one
    (hA' : IsConnectionForm A') (t : ℝ) (ψ : Γ(W⁺)) :
    s.gaugeFixedLinearizationHomotopySection hs hjo hoX hA' t ψ ∈
      differentialOperators ℝ C^∞⟮IB, B; ℝ⟯ Γ(Λ¹⊕W⁺) Γ(ℝ⊕Λ⁺⊕W⁻) 1 :=
  (Submodule.sub_mem_iff_left _
    (s.gaugeFixedLinearizationSection_mem_differentialOperators_one hs hA' ψ)).1
      (differentialOperators_mono zero_le_one
        (s.gaugeFixedLinearizationHomotopySection_sub_mem_differentialOperators_zero hs hjo hoX hA'
          t ψ))

/-- **The path is affine**: `L_t = ℒ + t (L_1 - ℒ)`. -/
theorem gaugeFixedLinearizationHomotopySection_eq_add_smul (hA' : IsConnectionForm A') (t : ℝ)
    (ψ : Γ(W⁺)) :
    s.gaugeFixedLinearizationHomotopySection hs hjo hoX hA' t ψ =
      s.gaugeFixedLinearizationSection hs hA' ψ +
        t • (s.gaugeFixedLinearizationHomotopySection hs hjo hoX hA' 1 ψ -
          s.gaugeFixedLinearizationSection hs hA' ψ) := by
  have h : s.abelianDeformationHomotopySection o hQ b hs hjo hoX t -
      s.abelianDeformationSection o hQ b hs =
        t • (s.abelianDeformationHomotopySection o hQ b hs hjo hoX 1 -
          s.abelianDeformationSection o hQ b hs) := by
    rw [abelianDeformationHomotopySection_eq_add_smul, add_sub_cancel_left]
  rw [gaugeFixedLinearizationHomotopySection_def, gaugeFixedLinearizationHomotopySection_def, h]
  simp only [add_sub_cancel_left, add_right_inj]
  refine LinearMap.ext fun σ ↦ ContMDiffSection.ext fun x ↦ ?_
  simp [gaugeFunctionSection_apply]

/-- **The path starts at the gauge-fixed linearization.** -/
@[simp]
theorem gaugeFixedLinearizationHomotopySection_zero (hA' : IsConnectionForm A') (ψ : Γ(W⁺)) :
    s.gaugeFixedLinearizationHomotopySection hs hjo hoX hA' 0 ψ =
      s.gaugeFixedLinearizationSection hs hA' ψ := by
  rw [gaugeFixedLinearizationHomotopySection_eq_add_smul]
  simp only [zero_smul, add_zero]

/-- **The path read backwards** is the segment from `L_1` to `ℒ`:
`L_1 + τ (ℒ - L_1) = L_(1 - τ)`. -/
theorem gaugeFixedLinearizationHomotopySection_one_add_smul (hA' : IsConnectionForm A') (τ : ℝ)
    (ψ : Γ(W⁺)) :
    s.gaugeFixedLinearizationHomotopySection hs hjo hoX hA' 1 ψ +
        τ • (s.gaugeFixedLinearizationSection hs hA' ψ -
          s.gaugeFixedLinearizationHomotopySection hs hjo hoX hA' 1 ψ) =
      s.gaugeFixedLinearizationHomotopySection hs hjo hoX hA' (1 - τ) ψ := by
  rw [s.gaugeFixedLinearizationHomotopySection_eq_add_smul hs hjo hoX hA' (1 - τ) ψ]
  module

/-- **Every operator of the path is elliptic.** -/
theorem isSectionElliptic_gaugeFixedLinearizationHomotopySection (hA' : IsConnectionForm A')
    (t : ℝ) (ψ : Γ(W⁺)) :
    IsSectionElliptic ⟨s.gaugeFixedLinearizationHomotopySection hs hjo hoX hA' t ψ,
      s.gaugeFixedLinearizationHomotopySection_mem_differentialOperators_one hs hjo hoX hA' t
        ψ⟩ := by
  have hsub := s.gaugeFixedLinearizationHomotopySection_sub_mem_differentialOperators_zero hs hjo
    hoX hA' t ψ
  have h := (s.isSectionElliptic_gaugeFixedLinearizationSection hs hA' ψ).add
    (Q := ⟨_, differentialOperators_mono zero_le_one hsub⟩) hsub
  have heq : (⟨s.gaugeFixedLinearizationSection hs hA' ψ,
        s.gaugeFixedLinearizationSection_mem_differentialOperators_one hs hA' ψ⟩ :
          differentialOperators ℝ C^∞⟮IB, B; ℝ⟯ Γ(Λ¹⊕W⁺) Γ(ℝ⊕Λ⁺⊕W⁻) 1) +
        ⟨_, differentialOperators_mono zero_le_one hsub⟩ =
      ⟨s.gaugeFixedLinearizationHomotopySection hs hjo hoX hA' t ψ,
        s.gaugeFixedLinearizationHomotopySection_mem_differentialOperators_one hs hjo hoX hA' t
          ψ⟩ :=
    Subtype.ext (add_sub_cancel _ _)
  exact heq ▸ h

/-- **The value of `L_t` at a point**, as a perturbation of the gauge-fixed linearization: for a
smooth section `σ = (θ, φ)` of `Λ¹ T*B ⊕ W⁺`, `L_t σ` is `ℒ σ` plus
`(T_t θ - T θ + (t Re⟪i ψ, φ⟫, 0), 0)`. -/
theorem gaugeFixedLinearizationHomotopySection_apply (hA' : IsConnectionForm A') (t : ℝ)
    (ψ : Γ(W⁺)) (σ : Γ(Λ¹⊕W⁺)) (x : B) :
    s.gaugeFixedLinearizationHomotopySection hs hjo hoX hA' t ψ σ x =
      s.gaugeFixedLinearizationSection hs hA' ψ σ x +
        (s.abelianDeformationHomotopySection o hQ b hs hjo hoX t θₛ[σ] x -
            s.abelianDeformationSection o hQ b hs θₛ[σ] x +
          (t * (⟪Complex.I • ψ x, (σ x).2⟫_ℂ).re, 0), 0) := by
  rw [gaugeFixedLinearizationHomotopySection_def]
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.zero_apply,
    ContMDiffSection.coe_add, ContMDiffSection.coe_sub, ContMDiffSection.coe_smul,
    ContMDiffSection.coe_zero, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply,
    ContMDiffSection.blockLinearMap_apply, gaugeFunctionSection_apply, Prod.smul_mk, smul_eq_mul,
    smul_zero, Prod.mk_add_mk, add_zero]
  rw [show t • (0 : s.selfDualTwoFormBundle o hQ b x) = 0 from smul_zero t]

/-- **The operator on sections is the pointwise one.** For a smooth section `σ = (θ, φ)` of
`Λ¹ T*B ⊕ W⁺`, the components of `L_t σ` at `x`, with the vector of `Λ⁺_s` read as a two-vector, are
those of `TauCeti.SpinCStructure.gaugeFixedLinearizationHomotopy` at `(θ, φ)`. -/
theorem gaugeFixedLinearizationHomotopySection_apply_eq_gaugeFixedLinearizationHomotopy
    (hA' : IsConnectionForm A') (t : ℝ) (ψ : Γ(W⁺)) (σ : Γ(Λ¹⊕W⁺)) (x : B) :
    ((s.gaugeFixedLinearizationHomotopySection hs hjo hoX hA' t ψ σ x).1.1,
      s.selfDualTwoVector o hQ b x
        (s.gaugeFixedLinearizationHomotopySection hs hjo hoX hA' t ψ σ x).1.2,
      (s.gaugeFixedLinearizationHomotopySection hs hjo hoX hA' t ψ σ x).2) =
      s.gaugeFixedLinearizationHomotopy hs A' hjo t ψ (θ[σ], fun y ↦ (σ y).2) x := by
  -- The formula is known for `ℒ`, the operator at `t = 0`; both sides change by the same term.
  have h := s.gaugeFixedLinearizationSection_apply_eq_gaugeFixedLinearization hs hA' ψ σ x
  rw [← s.gaugeFixedLinearizationHomotopy_zero hs hjo hoX,
    gaugeFixedLinearizationHomotopy_apply] at h
  dsimp only at h
  rw [← s.deformationTargetTwoVector_abelianDeformationHomotopySection_apply
      (hQ := hQ) (b := b) hs hjo hoX,
    abelianDeformationHomotopySection_zero, deformationTargetTwoVector_apply, Prod.mk.injEq,
    Prod.mk.injEq] at h
  obtain ⟨h₁, h₂, h₃⟩ := h
  rw [gaugeFixedLinearizationHomotopy_apply]
  dsimp only
  rw [← s.deformationTargetTwoVector_abelianDeformationHomotopySection_apply
      (hQ := hQ) (b := b) hs hjo hoX,
    deformationTargetTwoVector_apply, gaugeFixedLinearizationHomotopySection_apply]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [Prod.fst_add, Prod.fst_sub, h₁]
    ring
  · simp only [Prod.fst_add, Prod.snd_add, Prod.snd_sub, map_add, map_sub, h₂, add_zero]
    exact sub_add_sub_cancel' _ _ _
  · simp only [Prod.snd_add, add_zero, h₃]

/-- **The path ends at a complex-linear operator**, when `c(j v) ψ = i c(v) ψ` for every tangent
vector `v`, as for a real multiple of the canonical spinor of `j` or for `ψ = 0`. -/
theorem isComplexLinearMap_gaugeFixedLinearizationHomotopySection_one (hA' : IsConnectionForm A')
    {ψ : Γ(W⁺)}
    (hψ : ∀ x v, s.cliffordMul o hQ b ρ hρ (ε := (1 : ℂ)) (ε' := -1) rfl x (j x v) (ψ x) =
      Complex.I • s.cliffordMul o hQ b ρ hρ (ε := (1 : ℂ)) (ε' := -1) rfl x v (ψ x)) :
    IsComplexLinearMap (s.gaugeFixedSourceComplexStructure o hQ b ρ hρ j)
      (s.gaugeFixedTargetComplexStructure o hQ b ρ hρ hs hjo hoX)
      (s.gaugeFixedLinearizationHomotopySection hs hjo hoX hA' 1 ψ) := by
  refine (isComplexLinearMap_iff_apply _ _ _).2 fun σ ↦ ContMDiffSection.ext fun x ↦ ?_
  have h := s.gaugeFixedLinearizationHomotopySection_apply_eq_gaugeFixedLinearizationHomotopy hs hjo
    hoX hA' 1 ψ
  have h₁ := h (s.gaugeFixedSourceComplexStructure o hQ b ρ hρ j σ) x
  have hθ : θ[s.gaugeFixedSourceComplexStructure o hQ b ρ hρ j σ] =
      j.covectorComplexStructure θ[σ] := by
    have hfst : θₛ[s.gaugeFixedSourceComplexStructure o hQ b ρ hρ j σ] =
        j.covectorSectionComplexStructure θₛ[σ] := ContMDiffSection.ext fun y ↦ by
      rw [ContMDiffSection.fstLinearMap_apply, gaugeFixedSourceComplexStructure_apply_apply]
    rw [hfst, SmoothAlmostComplexStructure.covectorSectionComplexStructure_apply,
      SmoothBundleForm.toContMDiffSectionEquiv_apply,
      SmoothBundleForm.ofContMDiffSection_toContMDiffSection,
      SmoothBundleForm.toContMDiffSectionEquiv_symm_apply]
  have hφ : (fun y ↦ (s.gaugeFixedSourceComplexStructure o hQ b ρ hρ j σ y).2) =
      fun y ↦ Complex.I • (σ y).2 := by
    funext y
    rw [gaugeFixedSourceComplexStructure_apply_apply]
  rw [hθ, hφ, s.gaugeFixedLinearizationHomotopy_one_covectorComplexStructure_I_smul hs hjo _ (hψ x)
    (((Bundle.Prod.contMDiff_snd.comp σ.contMDiff).contMDiffAt).mdifferentiableAt (by simp)),
    ← h σ x] at h₁
  have hJ := s.deformationTargetTwoVector_deformationTargetSectionComplexStructure_apply hs hjo hoX
    (ContMDiffSection.fstLinearMap ℝ IB (ℝ × Λ⁺) S⁻ ∞
      (Trivial B ℝ ×ᵇ s.selfDualTwoFormBundle o hQ b) (s.halfSpinorBundle o hQ b ρ hρ (-1))
      (s.gaugeFixedLinearizationHomotopySection hs hjo hoX hA' 1 ψ σ)) x
  rw [ContMDiffSection.fstLinearMap_apply, deformationTargetTwoVector_apply,
    deformationTargetTwoVector_apply] at hJ
  rw [gaugeFixedTargetComplexStructure_apply_apply]
  dsimp only at h₁
  rw [← hJ, Prod.mk.injEq, Prod.mk.injEq] at h₁
  exact Prod.ext (Prod.ext h₁.1 ((s.selfDualTwoVector o hQ b x).injective h₁.2.1)) h₁.2.2

/-- **Injectivity along the path, uniformly in `t`.** Let `u` be a smooth positive spinor without
zeros on a closed almost Hermitian four-manifold. For every sufficiently large `r`, all the
operators `L_t`, `0 ≤ t ≤ 1`, at `(A, √r u)` are injective on smooth sections. -/
theorem exists_forall_injective_gaugeFixedLinearizationHomotopySection_sqrt_smul
    [IB.Boundaryless] [CompactSpace B] (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2)
    (hA' : IsConnectionForm A') {u : Γ(W⁺)} (hu₀ : ∀ x, u x ≠ 0) :
    ∃ R, ∀ r ≥ R, ∀ t ∈ Set.Icc (0 : ℝ) 1, Function.Injective
      (s.gaugeFixedLinearizationHomotopySection hs hjo hoX hA' t (√r • u)) := by
  obtain ⟨R, hR⟩ :=
    s.exists_forall_eq_zero_of_gaugeFixedLinearizationHomotopy_sqrt_smul_eq_zero hs hjo hoX h₂ hA'
      u.contMDiff hu₀
  refine ⟨R, fun r hr t ht ↦ (injective_iff_map_eq_zero _).2 fun σ hσ ↦
    s.variation_eq_zero_iff.2 ?_⟩
  exact hR r hr t ht θ[σ] (fun x ↦ (σ x).2)
    (Bundle.Prod.contMDiff_snd.comp σ.contMDiff) fun x ↦ by
      have h := s.gaugeFixedLinearizationHomotopySection_apply_eq_gaugeFixedLinearizationHomotopy
        hs hjo hoX hA' t (√r • u) σ x
      rw [hσ, ContMDiffSection.coe_zero, Pi.zero_apply] at h
      exact h.symm.trans (Prod.ext rfl (Prod.ext (map_zero (s.selfDualTwoVector o hQ b x)) rfl))

end TauCeti.SpinCStructure

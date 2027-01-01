/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.DifferentialForm.AbelianDeformation.ComplexLinear
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Spinor.Dirac.Linearization.ComplexLinear
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Spinor.Dirac.Linearization.Elliptic
public import TauCeti.Geometry.Manifold.VectorBundle.Section.AlmostComplex

/-!
# Taubes's path from the linearized Seiberg–Witten equations to a complex-linear operator

Let `B` be an almost Hermitian four-manifold with almost complex structure `j`, let `s` be a smooth
`Spinᶜ` structure inducing the orientation of `j`, let `A` be a connection on its determinant circle
bundle and `ψ` a smooth positive spinor. The gauge-fixed linearization of the Seiberg–Witten
equations at `(A, ψ)` is the elliptic operator

`ℒ(θ, φ) = (2 div θ♯ + Re⟪i ψ, φ⟫, d⁺θ - q'(ψ, φ), D_A⁺ φ + (i / 2) c(θ♯) ψ)`

from the sections of `Λ¹ T*B ⊕ W⁺` to those of `(ℝ ⊕ Λ⁺_s) ⊕ W⁻`
(`TauCeti.SpinCStructure.gaugeFixedLinearizationSection`). Following Taubes, `ℒ` is joined to a
complex-linear operator by the path

`L_t(θ, φ) = (T_t θ, D_A⁺ φ) + ((1 + t) Re⟪i ψ, φ⟫, -q'(ψ, φ), (i / 2) c(θ♯) ψ)`, `0 ≤ t ≤ 1`,

where `T_t` is the homotopy from `T θ = (2 div θ♯, d⁺θ)` to its complex-linear counterpart. The
pointwise expression for `L_t` is `TauCeti.SpinCStructure.gaugeFixedLinearizationHomotopy`. This
file realizes the path as a family of differential operators between smooth sections of vector
bundles:

* `L_t` is affine in `t`, and elliptic of order one;
* the operators `L_t` at `ψ'` and `ℒ` at `ψ` differ in order zero, for all `t`, `ψ` and `ψ'`;
* if `c(j v) ψ = i c(v) ψ` for all tangent vectors `v`, then `L_1` intertwines the complex
  structures `(θ, φ) ↦ (j₁ θ, i φ)` and `(f, η, χ) ↦ (J_S(f, η), i χ)`, which are bundle maps.

## Main definitions

* `TauCeti.SpinCStructure.gaugeFixedLinearizationHomotopySection`: the path `L_t` on sections.
* `TauCeti.SpinCStructure.variationComplexStructure`,
  `TauCeti.SpinCStructure.gaugeFixedTargetComplexStructure`: the complex structures on the sections
  of `Λ¹ T*B ⊕ W⁺` and of `(ℝ ⊕ Λ⁺_s) ⊕ W⁻`.

## Main results

* `TauCeti.SpinCStructure.`
  `gaugeFixedLinearizationHomotopySection_apply_eq_gaugeFixedLinearizationHomotopy`: the comparison
  with the pointwise expression.
* `TauCeti.SpinCStructure.isSectionElliptic_gaugeFixedLinearizationHomotopySection`: `L_t` is
  elliptic.
* `TauCeti.SpinCStructure.isComplexLinearMap_gaugeFixedLinearizationHomotopySection_one`: the path
  ends at a complex-linear operator.
* `TauCeti.SpinCStructure.gaugeFixedLinearizationHomotopySection_zero_spinor`: at `ψ = 0`, `L_t` is
  the direct sum of `T_t` and the Dirac operator.
* `TauCeti.SpinCStructure.`
  `exists_forall_injective_gaugeFixedLinearizationHomotopySection_sqrt_smul`: at `√r u`, with `u`
  without zeros and `r` large, every `L_t`, `0 ≤ t ≤ 1`, is injective.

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
open TauCeti.SeibergWitten (deformationTargetEval abelianDeformationHomotopy
  rescaledDeformationComplexStructure)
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

/-- The dimension `Fact` makes the model four-space finite-dimensional. -/
local instance finiteDimensional_linearizationHomotopySectionModel : FiniteDimensional ℝ V :=
  .of_fact_finrank_eq_succ 3

local notation "S⁺" => o.HalfSpinModel hQ b ρ hρ 1
local notation "S⁻" => o.HalfSpinModel hQ b ρ hρ (-1)
local notation "Λ⁺" => TwoFormModel.selfDual o hQ b

/-! ### The path on smooth sections -/

section Path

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

-- The tangent spaces have the dimension of the model space.
local instance instFactFinrankTangentSpaceLinearizationHomotopySection (x : B) :
    Fact (finrank ℝ (TangentSpace IB x) = 4) :=
  ⟨(finrank_tangentSpace x).trans
    ((Fact.out : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ EB).symm.trans
      finrank_euclideanSpace_fin)⟩

-- The Levi-Civita connection is defined for a continuous metric, which the smooth one is.
local instance instIsContinuousRiemannianBundleTangentSpaceLinearizationHomotopySection :
    IsContinuousRiemannianBundle EB (fun x : B ↦ TangentSpace IB x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := IB) (n := ∞) (F := EB) (V := fun x : B ↦ TangentSpace IB x)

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

/-- The spinor of a variation, as a section of `W⁺`. -/
local notation "φₛ[" σ "]" => ContMDiffSection.sndLinearMap ℝ IB (EB [⋀^Fin 1]→L[ℝ] ℝ) S⁺ ∞
  (fun x : B ↦ TangentSpace IB x [⋀^Fin 1]→L[ℝ] Trivial B ℝ x)
  (SpinCStructure.halfSpinorBundle o hQ b ρ hρ 1 s) σ

/-- The one-form of a variation. -/
local notation "θ[" σ "]" => SmoothBundleForm.ofContMDiffSection θₛ[σ]

variable (o hQ b ρ hρ) in
omit [ContMDiffFiberBundle ∞ SpinC s.P IB IC] in
/-- The multiple `(f, η, χ) ↦ (t f, 0, 0)` of the projection to the scalar component of the target.
-/
private def scalarProjection (t : ℝ) : Γ(ℝ⊕Λ⁺⊕W⁻) →ₗ[ℝ] Γ(ℝ⊕Λ⁺⊕W⁻) :=
  ContMDiffSection.blockLinearMap (ContMDiffSection.blockLinearMap (t • .id) 0 0 0) 0 0 0

omit [FiniteDimensional ℝ EB] [T2Space B] [ContMDiffFiberBundle ∞ SpinC s.P IB IC]
  [IsContMDiffRiemannianBundle IB ∞ EB (fun x : B ↦ TangentSpace IB x)]
  [ContinuousFiberNorm EB (fun x : B ↦ TangentSpace IB x)]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ EB)] in
private theorem scalarProjection_apply (t : ℝ) (w : Γ(ℝ⊕Λ⁺⊕W⁻)) (x : B) :
    s.scalarProjection o hQ b ρ hρ t w x = ((t * (w x).1.1, 0), 0) := by
  refine (ContMDiffSection.blockLinearMap_apply ..).trans ?_
  refine Prod.ext ?_ (by simp)
  simp

omit [FiniteDimensional ℝ EB] [T2Space B] [ContMDiffFiberBundle ∞ SpinC s.P IB IC]
  [IsContMDiffRiemannianBundle IB ∞ EB (fun x : B ↦ TangentSpace IB x)]
  [ContinuousFiberNorm EB (fun x : B ↦ TangentSpace IB x)]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ EB)] in
private theorem scalarProjection_mem_differentialOperators_zero (t : ℝ) :
    s.scalarProjection o hQ b ρ hρ t ∈
      differentialOperators ℝ C^∞⟮IB, B; ℝ⟯ Γ(ℝ⊕Λ⁺⊕W⁻) Γ(ℝ⊕Λ⁺⊕W⁻) 0 :=
  blockLinearMap_mem_differentialOperators_iff.2 ⟨blockLinearMap_mem_differentialOperators_iff.2
    ⟨Submodule.smul_mem _ t (mem_differentialOperators_zero_iff.2 fun _ _ ↦ rfl), zero_mem _,
      zero_mem _, zero_mem _⟩,
    zero_mem _, zero_mem _, zero_mem _⟩

variable [SigmaCompactSpace B] {oB : Manifold.Orientation IB B (Fin (2 + 2))}
  {j : SmoothAlmostComplexStructure IB B}
  (hso : ∀ x, OrthonormalFrameLift.fiberOrientation s
    (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x = oB.orientationAt x)
  (hjo : j.IsCompatibleOrientation oB) (hA' : IsConnectionForm A')

/-- **Taubes's path from the gauge-fixed linearization to a complex-linear operator, on smooth
sections**: at a connection `A` and a smooth positive spinor `ψ`,

`L_t(θ, φ) = (T_t θ, D_A⁺ φ) + ((1 + t) Re⟪i ψ, φ⟫, -q'(ψ, φ), (i / 2) c(θ♯) ψ)`,

where `T_t` is the homotopy from `T θ = (2 div θ♯, d⁺θ)` to its complex-linear counterpart
(`TauCeti.SpinCStructure.abelianDeformationHomotopySection`). Its values are those of
`TauCeti.SpinCStructure.gaugeFixedLinearizationHomotopy` by
`gaugeFixedLinearizationHomotopySection_apply_eq_gaugeFixedLinearizationHomotopy`. -/
def gaugeFixedLinearizationHomotopySection (t : ℝ) (ψ : Γ(W⁺)) :
    Γ(Λ¹⊕W⁺) →ₗ[ℝ] Γ(ℝ⊕Λ⁺⊕W⁻) :=
  ContMDiffSection.blockLinearMap (s.abelianDeformationHomotopySection o hQ b hs hso hjo t) 0 0
      (s.halfSpinorDiracSection o hQ b ρ hρ hs (leviCivitaConnection IB B) rfl
        (isMetricCompatible_leviCivitaConnection IB) hA') +
    (s.gaugeFixedPotentialSection hs ψ +
      s.scalarProjection o hQ b ρ hρ t ∘ₗ s.gaugeFixedPotentialSection hs ψ)

/-- The path is the direct sum of the homotopy `T_t` and the Dirac operator, plus the zeroth-order
part of the linearization, plus `t` times the scalar component of the latter. -/
private theorem gaugeFixedLinearizationHomotopySection_def (t : ℝ) (ψ : Γ(W⁺)) :
    s.gaugeFixedLinearizationHomotopySection hs hso hjo hA' t ψ =
      ContMDiffSection.blockLinearMap (s.abelianDeformationHomotopySection o hQ b hs hso hjo t) 0 0
          (s.halfSpinorDiracSection o hQ b ρ hρ hs (leviCivitaConnection IB B) rfl
            (isMetricCompatible_leviCivitaConnection IB) hA') +
        (s.gaugeFixedPotentialSection hs ψ +
          s.scalarProjection o hQ b ρ hρ t ∘ₗ s.gaugeFixedPotentialSection hs ψ) :=
  (rfl)

/-- **The value of `L_t` at a point.** For a smooth section `σ = (θ, φ)` of `Λ¹ T*B ⊕ W⁺`,
`L_t σ` at `x` is `(T_t θ, D_A⁺ φ) + ((1 + t) Re⟪i ψ, φ⟫, -q'(ψ, φ), (i / 2) c(θ♯) ψ)` at `x`. -/
theorem gaugeFixedLinearizationHomotopySection_apply (t : ℝ) (ψ : Γ(W⁺)) (σ : Γ(Λ¹⊕W⁺)) (x : B) :
    s.gaugeFixedLinearizationHomotopySection hs hso hjo hA' t ψ σ x =
      (((s.abelianDeformationHomotopySection o hQ b hs hso hjo t θₛ[σ] x).1 +
          (1 + t) * (⟪Complex.I • ψ x, (σ x).2⟫_ℂ).re,
        (s.abelianDeformationHomotopySection o hQ b hs hso hjo t θₛ[σ] x).2 -
          s.quadraticTwoFormSelfDualPolar o hQ b ρ hρ x (ψ x) (σ x).2),
        s.halfSpinorDiracSection o hQ b ρ hρ hs (leviCivitaConnection IB B) rfl
            (isMetricCompatible_leviCivitaConnection IB) hA' φₛ[σ] x +
          s.halfCliffordOneFormSection o hQ b ρ hρ hs rfl x (σ x).1 (ψ x)) := by
  rw [gaugeFixedLinearizationHomotopySection_def]
  simp only [LinearMap.add_apply, LinearMap.comp_apply, ContMDiffSection.coe_add, Pi.add_apply,
    scalarProjection_apply, gaugeFixedPotentialSection_apply]
  rw [ContMDiffSection.blockLinearMap_apply]
  simp only [LinearMap.zero_apply, ContMDiffSection.coe_zero, Pi.zero_apply, add_zero, zero_add]
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · simp only [Prod.fst_add]
    ring
  · simp only [Prod.fst_add, Prod.snd_add, add_zero, sub_eq_add_neg]
  · simp only [Prod.snd_add, add_zero]

/-- **At the zero spinor the path is the direct sum** of the homotopy `T_t` of the abelian
deformation operator and the Dirac operator: `L_t(θ, φ) = (T_t θ, D_A⁺ φ)`. -/
theorem gaugeFixedLinearizationHomotopySection_zero_spinor (t : ℝ) :
    s.gaugeFixedLinearizationHomotopySection hs hso hjo hA' t (0 : Γ(W⁺)) =
      ContMDiffSection.blockLinearMap (s.abelianDeformationHomotopySection o hQ b hs hso hjo t) 0 0
        (s.halfSpinorDiracSection o hQ b ρ hρ hs (leviCivitaConnection IB B) rfl
          (isMetricCompatible_leviCivitaConnection IB) hA') := by
  rw [gaugeFixedLinearizationHomotopySection_def, gaugeFixedPotentialSection_zero]
  simp only [LinearMap.comp_zero, add_zero]

/-- **The path on sections starts at the gauge-fixed linearization.** -/
@[simp]
theorem gaugeFixedLinearizationHomotopySection_zero (ψ : Γ(W⁺)) :
    s.gaugeFixedLinearizationHomotopySection hs hso hjo hA' 0 ψ =
      s.gaugeFixedLinearizationSection hs hA' ψ := by
  have h : s.gaugeFixedPotentialSection hs ψ +
      s.scalarProjection o hQ b ρ hρ 0 ∘ₗ s.gaugeFixedPotentialSection hs ψ =
        s.gaugeFixedPotentialSection hs ψ := by
    refine LinearMap.ext fun σ ↦ ContMDiffSection.ext fun x ↦ ?_
    rw [LinearMap.add_apply, LinearMap.comp_apply, ContMDiffSection.coe_add, Pi.add_apply,
      scalarProjection_apply, zero_mul]
    exact add_zero _
  rw [gaugeFixedLinearizationHomotopySection_def, h, abelianDeformationHomotopySection_zero]
  exact (s.gaugeFixedLinearizationSection_def hs hA' ψ).symm

/-- **The path on sections is `TauCeti.SpinCStructure.gaugeFixedLinearizationHomotopy` pointwise.**
For a smooth section `σ = (θ, φ)` of `Λ¹ T*B ⊕ W⁺`, the components of `L_t σ` at `x`, with the
vector of `Λ⁺_s` read as a two-vector, are those of the pointwise expression at `(θ, φ)`. -/
theorem gaugeFixedLinearizationHomotopySection_apply_eq_gaugeFixedLinearizationHomotopy (t : ℝ)
    (ψ : Γ(W⁺)) (σ : Γ(Λ¹⊕W⁺)) (x : B) :
    ((s.gaugeFixedLinearizationHomotopySection hs hso hjo hA' t ψ σ x).1.1,
      s.selfDualTwoVector o hQ b x
        (s.gaugeFixedLinearizationHomotopySection hs hso hjo hA' t ψ σ x).1.2,
      (s.gaugeFixedLinearizationHomotopySection hs hso hjo hA' t ψ σ x).2) =
      s.gaugeFixedLinearizationHomotopy hs A' hjo t ψ (θ[σ], fun y ↦ (σ y).2) x := by
  -- The spinor row does not depend on `t`, so it is the one of the linearization.
  have h₀ := s.gaugeFixedLinearizationSection_apply_eq_gaugeFixedLinearization hs hA' ψ σ x
  rw [gaugeFixedLinearizationSection_apply, gaugeFixedLinearization_apply] at h₀
  have hT := s.abelianDeformationHomotopySection_apply_eq_deformationTargetEval (hQ := hQ) hs hso
    hjo t θₛ[σ] x
  rw [gaugeFixedLinearizationHomotopySection_apply, gaugeFixedLinearizationHomotopy_apply, ← hT]
  refine Prod.ext rfl (Prod.ext ?_ (congrArg (fun p ↦ p.2.2) h₀))
  simp only [map_sub, selfDualTwoVector_quadraticTwoFormSelfDualPolar]

/-! ### The order of the operators -/

/-- **The path is affine in `t`**: `L_t = L_0 + t (L_1 - L_0)`, where `L_0` is the gauge-fixed
linearization. -/
theorem gaugeFixedLinearizationHomotopySection_eq_add_smul_sub (t : ℝ) (ψ : Γ(W⁺)) :
    s.gaugeFixedLinearizationHomotopySection hs hso hjo hA' t ψ =
      s.gaugeFixedLinearizationSection hs hA' ψ +
        t • (s.gaugeFixedLinearizationHomotopySection hs hso hjo hA' 1 ψ -
          s.gaugeFixedLinearizationSection hs hA' ψ) := by
  refine LinearMap.ext fun σ ↦ ContMDiffSection.ext fun x ↦ ?_
  have hT := congrArg (fun T ↦ T θₛ[σ] x)
    (s.abelianDeformationHomotopySection_eq_add_smul_sub (hQ := hQ) hs hso hjo t)
  rw [← s.gaugeFixedLinearizationHomotopySection_zero hs hso hjo hA' ψ]
  rw [← s.abelianDeformationHomotopySection_zero hs hso hjo] at hT
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply,
    ContMDiffSection.coe_add, ContMDiffSection.coe_smul, ContMDiffSection.coe_sub, Pi.add_apply,
    Pi.smul_apply, Pi.sub_apply] at hT ⊢
  simp only [gaugeFixedLinearizationHomotopySection_apply]
  rw [hT]
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · simp only [Prod.fst_add, Prod.fst_sub, Prod.smul_fst, smul_eq_mul]
    ring
  · simp only [Prod.fst_add, Prod.fst_sub, Prod.snd_add, Prod.snd_sub, Prod.smul_fst,
      Prod.smul_snd]
    module
  · simp only [Prod.snd_add, Prod.snd_sub, Prod.smul_snd]
    module

/-- **The path read backwards** is the segment from `L_1` to the gauge-fixed linearization `L_0`:
`L_1 + τ (L_0 - L_1) = L_(1 - τ)`. -/
theorem gaugeFixedLinearizationHomotopySection_one_add_smul (τ : ℝ) (ψ : Γ(W⁺)) :
    s.gaugeFixedLinearizationHomotopySection hs hso hjo hA' 1 ψ +
        τ • (s.gaugeFixedLinearizationSection hs hA' ψ -
          s.gaugeFixedLinearizationHomotopySection hs hso hjo hA' 1 ψ) =
      s.gaugeFixedLinearizationHomotopySection hs hso hjo hA' (1 - τ) ψ := by
  rw [s.gaugeFixedLinearizationHomotopySection_eq_add_smul_sub hs hso hjo hA' (1 - τ)]
  refine LinearMap.ext fun σ ↦ ?_
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply]
  module

/-- **The operators of the path differ from the gauge-fixed linearizations in order zero**, for all
pairs of spinors. -/
theorem gaugeFixedLinearizationHomotopySection_sub_mem_differentialOperators_zero (t : ℝ)
    (ψ ψ' : Γ(W⁺)) :
    s.gaugeFixedLinearizationHomotopySection hs hso hjo hA' t ψ' -
        s.gaugeFixedLinearizationSection hs hA' ψ ∈
      differentialOperators ℝ C^∞⟮IB, B; ℝ⟯ Γ(Λ¹⊕W⁺) Γ(ℝ⊕Λ⁺⊕W⁻) 0 := by
  have hK (φ : Γ(W⁺)) := s.gaugeFixedPotentialSection_mem_differentialOperators_zero (hQ := hQ)
    (hρ := hρ) hs φ
  have h := add_mem (blockLinearMap_mem_differentialOperators_iff.2
    ⟨s.abelianDeformationHomotopySection_sub_mem_differentialOperators_zero (hQ := hQ) hs hso hjo t,
      zero_mem _, zero_mem _, zero_mem (differentialOperators ℝ C^∞⟮IB, B; ℝ⟯ Γ(W⁺)
        Cₛ^∞⟮IB; S⁻, SpinCStructure.halfSpinorBundle o hQ b ρ hρ (-1) s⟯ 0)⟩)
    (sub_mem (add_mem (hK ψ') (comp_mem_differentialOperators (m := 0) (k := 0)
      (s.scalarProjection_mem_differentialOperators_zero t) (hK ψ'))) (hK ψ))
  convert h using 1
  refine LinearMap.ext fun σ ↦ ContMDiffSection.ext fun x ↦ ?_
  simp only [gaugeFixedLinearizationHomotopySection_def, gaugeFixedLinearizationSection_def,
    LinearMap.add_apply, LinearMap.sub_apply, ContMDiffSection.coe_add, ContMDiffSection.coe_sub,
    Pi.add_apply, Pi.sub_apply]
  simp only [ContMDiffSection.blockLinearMap_apply, LinearMap.sub_apply, LinearMap.zero_apply,
    ContMDiffSection.coe_sub, ContMDiffSection.coe_zero, Pi.sub_apply, Pi.zero_apply, add_zero,
    zero_add]
  rw [add_sub_add_comm]
  refine congrArg (· + _) (Prod.ext rfl ?_)
  simp

/-- The gauge-fixed linearization at `(A, ψ)` differs in order zero from the operator `L_t` of the
path at any other `(A₀, ψ₀)`. -/
theorem gaugeFixedLinearizationSection_sub_homotopySection_mem_differentialOperators_zero
    {A₀ : SmoothForm (IB.prod (𝓡 1))
      (ManifoldTotalSpace Circle (spinCDetCircleBundle 4 hpos s.P)) (EuclideanSpace ℝ (Fin 1)) 1}
    (hA₀ : IsConnectionForm A₀) (ψ ψ₀ : Γ(W⁺)) (t : ℝ) :
    s.gaugeFixedLinearizationSection hs hA' ψ -
        s.gaugeFixedLinearizationHomotopySection hs hso hjo hA₀ t ψ₀ ∈
      differentialOperators ℝ C^∞⟮IB, B; ℝ⟯ Γ(Λ¹⊕W⁺) Γ(ℝ⊕Λ⁺⊕W⁻) 0 := by
  have h := sub_mem
    (s.gaugeFixedLinearizationSection_sub_mem_differentialOperators_zero hs hA₀ hA' ψ₀ ψ)
    (s.gaugeFixedLinearizationHomotopySection_sub_mem_differentialOperators_zero hs hso hjo hA₀ t
      ψ₀ ψ₀)
  rwa [sub_sub_sub_cancel_right] at h

/-- `L_t` has order one. -/
theorem gaugeFixedLinearizationHomotopySection_mem_differentialOperators_one (t : ℝ)
    (ψ : Γ(W⁺)) :
    s.gaugeFixedLinearizationHomotopySection hs hso hjo hA' t ψ ∈
      differentialOperators ℝ C^∞⟮IB, B; ℝ⟯ Γ(Λ¹⊕W⁺) Γ(ℝ⊕Λ⁺⊕W⁻) 1 :=
  add_sub_cancel (s.gaugeFixedLinearizationSection hs hA' ψ)
      (s.gaugeFixedLinearizationHomotopySection hs hso hjo hA' t ψ) ▸
    add_mem (s.gaugeFixedLinearizationSection_mem_differentialOperators_one hs hA' ψ)
      (differentialOperators_mono zero_le_one
        (s.gaugeFixedLinearizationHomotopySection_sub_mem_differentialOperators_zero hs hso hjo hA'
          t ψ ψ))

/-- **`L_t` is elliptic** at every smooth positive spinor. -/
theorem isSectionElliptic_gaugeFixedLinearizationHomotopySection (t : ℝ) (ψ : Γ(W⁺)) :
    IsSectionElliptic ⟨s.gaugeFixedLinearizationHomotopySection hs hso hjo hA' t ψ,
      s.gaugeFixedLinearizationHomotopySection_mem_differentialOperators_one hs hso hjo hA' t
        ψ⟩ := by
  have h₀ := s.gaugeFixedLinearizationHomotopySection_sub_mem_differentialOperators_zero hs hso hjo
    hA' t ψ ψ
  have h := (s.isSectionElliptic_gaugeFixedLinearizationSection hs hA' ψ).add
    (Q := ⟨_, differentialOperators_mono zero_le_one h₀⟩) h₀
  convert h using 1
  exact Subtype.ext (add_sub_cancel _ _).symm

/-! ### The complex-linear endpoint -/

variable (ρ hρ) in
/-- **The complex structure `(θ, φ) ↦ (j₁ θ, i φ)` of the variations**, the smooth sections of
`Λ¹ T*B ⊕ W⁺`, where `j₁` is the complex structure of `j` on one-forms. -/
def variationComplexStructure (j : SmoothAlmostComplexStructure IB B) :
    AlmostComplexStructure Γ(Λ¹⊕W⁺) :=
  ContMDiffSection.prodAlmostComplexStructure j.covectorSectionComplexStructure
    (.ofComplexModule Γ(W⁺))

/-- **The complex structure `(f, η, χ) ↦ (J_S(f, η), i χ)` of the target**, the smooth sections of
`(ℝ ⊕ Λ⁺_s) ⊕ W⁻`, where `J_S` is
`TauCeti.SpinCStructure.abelianDeformationTargetComplexStructure`. -/
def gaugeFixedTargetComplexStructure : AlmostComplexStructure Γ(ℝ⊕Λ⁺⊕W⁻) :=
  ContMDiffSection.prodAlmostComplexStructure
    (s.abelianDeformationTargetComplexStructure o hQ b hs hso hjo)
    (.ofComplexModule Cₛ^∞⟮IB; S⁻, SpinCStructure.halfSpinorBundle o hQ b ρ hρ (-1) s⟯)

omit [FiniteDimensional ℝ EB] [T2Space B] [SigmaCompactSpace B]
  [IsContMDiffRiemannianBundle IB ∞ EB (fun x : B ↦ TangentSpace IB x)]
  [ContinuousFiberNorm EB (fun x : B ↦ TangentSpace IB x)]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ EB)]
  [ContMDiffFiberBundle ∞ SpinC s.P IB IC] in
/-- The complex structure of the variations is the direct sum of `j₁` and of multiplication by
`i`. -/
theorem variationComplexStructure_def (j : SmoothAlmostComplexStructure IB B) :
    s.variationComplexStructure (o := o) (hQ := hQ) (b := b) ρ hρ j =
      ContMDiffSection.prodAlmostComplexStructure j.covectorSectionComplexStructure
        (.ofComplexModule Γ(W⁺)) :=
  (rfl)

omit [SigmaCompactSpace B] in
/-- The complex structure of the target is the direct sum of `J_S` and of multiplication by `i`. -/
theorem gaugeFixedTargetComplexStructure_def :
    s.gaugeFixedTargetComplexStructure (ρ := ρ) (hρ := hρ) hs hso hjo =
      ContMDiffSection.prodAlmostComplexStructure
        (s.abelianDeformationTargetComplexStructure o hQ b hs hso hjo)
        (.ofComplexModule Cₛ^∞⟮IB; S⁻, SpinCStructure.halfSpinorBundle o hQ b ρ hρ (-1) s⟯) :=
  (rfl)

omit [FiniteDimensional ℝ EB] [T2Space B] [SigmaCompactSpace B]
  [IsContMDiffRiemannianBundle IB ∞ EB (fun x : B ↦ TangentSpace IB x)]
  [ContinuousFiberNorm EB (fun x : B ↦ TangentSpace IB x)]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ EB)]
  [ContMDiffFiberBundle ∞ SpinC s.P IB IC] in
/-- The value of `(θ, φ) ↦ (j₁ θ, i φ)` at a point. -/
@[simp]
theorem variationComplexStructure_apply_apply (σ : Γ(Λ¹⊕W⁺)) (x : B) :
    s.variationComplexStructure ρ hρ j σ x =
      (j.covectorSectionComplexStructure θₛ[σ] x, Complex.I • (σ x).2) := by
  refine (ContMDiffSection.prodAlmostComplexStructure_apply_apply ..).trans (Prod.ext rfl ?_)
  simp [ContMDiffSection.sndLinearMap_apply]

omit [SigmaCompactSpace B] in
/-- The value of `(f, η, χ) ↦ (J_S(f, η), i χ)` at a point. -/
@[simp]
theorem gaugeFixedTargetComplexStructure_apply_apply (w : Γ(ℝ⊕Λ⁺⊕W⁻)) (x : B) :
    s.gaugeFixedTargetComplexStructure (ρ := ρ) (hρ := hρ) hs hso hjo w x =
      (s.abelianDeformationTargetComplexStructure o hQ b hs hso hjo
        (ContMDiffSection.fstLinearMap ℝ IB (ℝ × Λ⁺) S⁻ ∞
          (Trivial B ℝ ×ᵇ s.selfDualTwoFormBundle o hQ b)
          (SpinCStructure.halfSpinorBundle o hQ b ρ hρ (-1) s) w) x, Complex.I • (w x).2) := by
  refine (ContMDiffSection.prodAlmostComplexStructure_apply_apply ..).trans (Prod.ext rfl ?_)
  simp [ContMDiffSection.sndLinearMap_apply]

omit [FiniteDimensional ℝ EB] [T2Space B] [SigmaCompactSpace B]
  [IsContMDiffRiemannianBundle IB ∞ EB (fun x : B ↦ TangentSpace IB x)]
  [ContinuousFiberNorm EB (fun x : B ↦ TangentSpace IB x)]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ EB)]
  [ContMDiffFiberBundle ∞ SpinC s.P IB IC] in
/-- The complex structure of the variations is a bundle map. -/
theorem variationComplexStructure_mem_differentialOperators_zero :
    (s.variationComplexStructure (o := o) (hQ := hQ) (b := b) ρ hρ j).toLinearMap ∈
      differentialOperators ℝ C^∞⟮IB, B; ℝ⟯ Γ(Λ¹⊕W⁺) Γ(Λ¹⊕W⁺) 0 :=
  ContMDiffSection.prodAlmostComplexStructure_mem_differentialOperators_zero _ _
    j.covectorSectionComplexStructure_mem_differentialOperators_zero
    ContMDiffSection.ofComplexModule_mem_differentialOperators_zero

omit [SigmaCompactSpace B] in
/-- The complex structure of the target is a bundle map. -/
theorem gaugeFixedTargetComplexStructure_mem_differentialOperators_zero :
    (s.gaugeFixedTargetComplexStructure (ρ := ρ) (hρ := hρ) hs hso hjo).toLinearMap ∈
      differentialOperators ℝ C^∞⟮IB, B; ℝ⟯ Γ(ℝ⊕Λ⁺⊕W⁻) Γ(ℝ⊕Λ⁺⊕W⁻) 0 :=
  ContMDiffSection.prodAlmostComplexStructure_mem_differentialOperators_zero _ _
    (s.abelianDeformationTargetComplexStructure_mem_differentialOperators_zero hs hso hjo)
    ContMDiffSection.ofComplexModule_mem_differentialOperators_zero

/-- **The path ends at a complex-linear operator.** If `c(j v) ψ = i c(v) ψ` for all tangent vectors
`v`, as for the real multiples of the canonical spinor of `j` and for `ψ = 0`, then
`L_1(j₁ θ, i φ) = (J_S(f, η), i χ)` for `((f, η), χ) = L_1(θ, φ)`. -/
theorem isComplexLinearMap_gaugeFixedLinearizationHomotopySection_one {ψ : Γ(W⁺)}
    (hψ : ∀ x v, s.cliffordMul o hQ b ρ hρ (ε := (1 : ℂ)) (ε' := -1) rfl x (j x v) (ψ x) =
      Complex.I • s.cliffordMul o hQ b ρ hρ (ε := (1 : ℂ)) (ε' := -1) rfl x v (ψ x)) :
    IsComplexLinearMap (s.variationComplexStructure ρ hρ j)
      (s.gaugeFixedTargetComplexStructure hs hso hjo)
      (s.gaugeFixedLinearizationHomotopySection hs hso hjo hA' 1 ψ) := by
  refine (isComplexLinearMap_iff_apply _ _ _).2 fun σ ↦ ContMDiffSection.ext fun x ↦ ?_
  -- The components of `(j₁ θ, i φ)`.
  have hθₛ : θₛ[s.variationComplexStructure ρ hρ j σ] =
      j.covectorSectionComplexStructure θₛ[σ] :=
    ContMDiffSection.ext fun y ↦ by
      rw [ContMDiffSection.fstLinearMap_apply, variationComplexStructure_apply_apply]
  have hφ : (fun y ↦ (s.variationComplexStructure ρ hρ j σ y).2) =
      fun y ↦ Complex.I • (σ y).2 :=
    funext fun y ↦ by rw [variationComplexStructure_apply_apply]
  have hσ : MDifferentiableAt IB (IB.prod 𝓘(ℝ, S⁺))
      (fun y ↦ TotalSpace.mk' S⁺ y (σ y).2) x := by
    simpa only [ContMDiffSection.sndLinearMap_apply] using
      (φₛ[σ].contMDiff.mdifferentiable (by simp)) x
  have h := s.gaugeFixedLinearizationHomotopySection_apply_eq_gaugeFixedLinearizationHomotopy hs hso
    hjo hA' 1 ψ (s.variationComplexStructure ρ hρ j σ) x
  rw [hθₛ, j.ofContMDiffSection_covectorSectionComplexStructure, hφ,
    s.gaugeFixedLinearizationHomotopy_one_covectorComplexStructure_I_smul hs hjo θ[σ]
    (hψ x) hσ,
    ← s.gaugeFixedLinearizationHomotopySection_apply_eq_gaugeFixedLinearizationHomotopy hs hso hjo
      hA' 1 ψ σ x] at h
  dsimp only at h
  have hJ :=
    s.abelianDeformationTargetComplexStructure_apply_eq_rescaledDeformationComplexStructure hs hso
      hjo (ContMDiffSection.fstLinearMap ℝ IB (ℝ × Λ⁺) S⁻ ∞
        (Trivial B ℝ ×ᵇ s.selfDualTwoFormBundle o hQ b)
        (SpinCStructure.halfSpinorBundle o hQ b ρ hρ (-1) s)
        (s.gaugeFixedLinearizationHomotopySection hs hso hjo hA' 1 ψ σ)) x
  rw [ContMDiffSection.fstLinearMap_apply] at hJ
  rw [← hJ, Prod.mk.injEq, Prod.mk.injEq] at h
  rw [gaugeFixedTargetComplexStructure_apply_apply]
  exact Prod.ext (Prod.ext h.1 ((s.selfDualTwoVector o hQ b x).injective h.2.1)) h.2.2

/-! ### Injectivity at a large spinor -/

/-- **Injectivity along the path on smooth sections, uniformly in `t`.** Let `u` be a
nowhere-vanishing smooth positive spinor on a closed almost Hermitian four-manifold. For every
sufficiently large `r` and every `t ∈ [0, 1]` the operator `L_t` at `(A, √r u)` is injective on
smooth sections. -/
theorem exists_forall_injective_gaugeFixedLinearizationHomotopySection_sqrt_smul
    [IB.Boundaryless] [CompactSpace B] (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2) (u : Γ(W⁺))
    (hu₀ : ∀ x, u x ≠ 0) :
    ∃ R, ∀ r ≥ R, ∀ t ∈ Set.Icc (0 : ℝ) 1, Function.Injective
      (s.gaugeFixedLinearizationHomotopySection hs hso hjo hA' t (√r • u)) := by
  obtain ⟨R, hR⟩ := s.exists_forall_eq_zero_of_gaugeFixedLinearizationHomotopy_sqrt_smul_eq_zero
    hs hjo hso h₂ hA' u.contMDiff hu₀
  refine ⟨R, fun r hr t ht ↦ (injective_iff_map_eq_zero _).2 fun σ hσ ↦
    s.variation_eq_zero_iff.2 ?_⟩
  exact hR r hr t ht θ[σ] (fun y ↦ (σ y).2)
    (Bundle.Prod.contMDiff_snd.comp σ.contMDiff) fun x ↦ by
      rw [← ContMDiffSection.coe_smul,
        ← s.gaugeFixedLinearizationHomotopySection_apply_eq_gaugeFixedLinearizationHomotopy hs hso
          hjo hA' t (√r • u) σ x, hσ, ContMDiffSection.coe_zero, Pi.zero_apply]
      simp only [Prod.fst_zero, Prod.snd_zero, map_zero, Prod.mk_zero_zero]

end Path

end TauCeti.SpinCStructure

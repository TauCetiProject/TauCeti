/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.SmoothCanonicalSpinor
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Spinor.Dirac.Linearization.ComplexLinear
import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Clifford.Isomorphism
import TauCeti.Analysis.PDE.SeibergWitten.Bundle.NegativeHalfSpinor

/-!
# The linearization at Taubes's canonical solution is joined to a complex-linear operator

Let `(B, g, j)` be a closed almost Hermitian four-manifold with its canonical `Spinᶜ` structure
`s_j`, and let `u₀` be the canonical spinor
(`TauCeti.OrthonormalFrameBundle.canonicalSpinor`). When the Kähler form is closed, `(A₀, √r u₀)` is
Taubes's canonical solution of the Seiberg–Witten equations with his perturbation, where `A₀` is his
canonical connection. This file specializes the path `L_t`, `0 ≤ t ≤ 1`, of
`TauCeti.SpinCStructure.gaugeFixedLinearizationHomotopy` to `s_j` and `√r u₀`. The path starts at
the gauge-fixed linearization at `(A, √r u₀)`, and

* it ends at a complex-linear operator, because `c(j v) u₀ = i c(v) u₀`
  (`TauCeti.OrthonormalFrameBundle.`
  `gaugeFixedLinearizationHomotopy_one_sqrt_smul_canonicalSpinor_covectorComplexStructure_I_smul`);
* for every sufficiently large `r`, uniformly in `t`, no operator on it has a nonzero smooth
  variation in its kernel (`TauCeti.OrthonormalFrameBundle.`
  `exists_forall_eq_zero_of_gaugeFixedLinearizationHomotopy_sqrt_smul_canonicalSpinor_eq_zero`).

This is the geometric input for the sign `+1` with which the canonical solution counts: the
determinant line of the linearization is oriented by the complex orientation at the end of the path.
The orientation of the determinant line is not constructed here. The statements hold for every
connection `A` on the determinant circle bundle and do not use that the Kähler form is closed.

The path is defined for an orientation of `B` with which `j` is compatible. The orientation induced
by `s_j` is one, when the model frame is positive (`TauCeti.OrthonormalFrameBundle.`
`isCompatibleOrientation_of_fiberOrientation_canonicalSpinCStructure`).

## References

* C. H. Taubes, *The Seiberg–Witten invariants and symplectic forms*, Math. Res. Lett. 1 (1994),
  809–822.
* C. H. Taubes, *SW ⇒ Gr: From the Seiberg–Witten equations to pseudo-holomorphic curves*, J. Amer.
  Math. Soc. 9 (1996), 845–918, §1–2.
-/

public section

noncomputable section

open Bundle Manifold Module CliffordAlgebra CliffordAlgebra.spinCGroup TauCeti
  TauCeti.CliffordAlgebra TauCeti.PrincipalBundle TauCeti.OrthonormalFrameBundle
open TauCeti.ManifoldTotalSpace (fiberwiseMap)
open scoped ContDiff Manifold InnerProductSpace RealInnerProductSpace

local notation "hpos" => QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm 4 0)
local notation "SpinC" => spinCGroup (realCliffordForm 4 0) hpos

local notation "EuclideanOrthogonal" =>
  unitary (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))

local notation "IO" => Unitary.model (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))

local notation "IC" => ModelWithCorners.prod 𝓘(ℝ, realSpinLieModel 4) (𝓡 1)

namespace TauCeti.OrthonormalFrameBundle

open TauCeti.SeibergWitten Orientation.HalfSpinModel

variable {EB HB : Type} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  [RiemannianBundle (fun x : B ↦ TangentSpace IB x)]
  [IsContMDiffRiemannianBundle IB ∞ EB (fun x : B ↦ TangentSpace IB x)]
  [ContinuousFiberNorm EB (fun x : B ↦ TangentSpace IB x)]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ EB)]
  {j : SmoothAlmostComplexStructure IB B}
  (hj : ∀ x (v w : TangentSpace IB x), ⟪j x v, j x w⟫ = ⟪v, w⟫)
  {J₀ : unitary (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))}
  (hJ₀ : ∀ v, (J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))
    ((J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) v) = -v)
  (hF : finrank ℝ EB = 4) (e : OrthonormalBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4)))
  (h₀ : (J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) (e 0) = e 1)
  (h₂ : (J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) (e 2) = e 3)
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 4)]
  {Q : QuadraticForm ℝ V} (o : Orientation ℝ V (Fin 4)) (hQ : ∀ v, Q v = -‖v‖ ^ 2)
  (b : OrthonormalBasis (Fin 4) ℝ V)
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  (ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W)
  (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v))

/-- The dimension `Fact` makes the oriented four-space finite-dimensional. -/
local instance finiteDimensionalCanonicalComplexLinearModel : FiniteDimensional ℝ V :=
  .of_fact_finrank_eq_succ 3

-- The tangent spaces have the dimension of the model space.
local instance factFinrankTangentSpaceCanonicalComplexLinear (x : B) :
    Fact (finrank ℝ (TangentSpace IB x) = 4) :=
  ⟨(Fact.out : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ EB).symm.trans
    finrank_euclideanSpace_fin⟩

/-- The canonical `Spinᶜ` structure of `(B, j)`, abbreviated in this file. -/
local notation "𝔰" => (canonicalSpinCStructure (F := EB) (E := fun x : B ↦ TangentSpace IB x)
  (SmoothAlmostComplexStructure.continuous_totalSpaceMk_tangentLinearIsometryEquiv _ hj)
  (SmoothAlmostComplexStructure.tangentLinearIsometryEquiv_apply_apply _ hj) hJ₀ hF e h₀ h₂ :
    SpinCStructure EB (fun x : B ↦ TangentSpace IB x) 4)

/-- The orientation of `T_x B` induced by the canonical `Spinᶜ` structure. -/
local notation "o[" x "]" => OrthonormalFrameLift.fiberOrientation (𝔰 : SpinCStructure _ _ 4)
  (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x

variable {oX : Manifold.Orientation IB B (Fin (2 + 2))}
  [ContMDiffFiberBundle ∞ SpinC
    (canonicalSpinCStructure (j.continuous_totalSpaceMk_tangentLinearIsometryEquiv hj)
      (j.tangentLinearIsometryEquiv_apply_apply hj) hJ₀ hF e h₀ h₂).P IB IC]
  {A' : SmoothForm (IB.prod (𝓡 1))
    (ManifoldTotalSpace Circle (spinCDetCircleBundle 4 hpos
      (canonicalSpinCStructure (j.continuous_totalSpaceMk_tangentLinearIsometryEquiv hj)
      (j.tangentLinearIsometryEquiv_apply_apply hj) hJ₀ hF e h₀ h₂).P))
    (EuclideanSpace ℝ (Fin 1)) 1}

variable {JV : AlmostComplexStructure V}
  (hJV : ∀ w, JV (b.repr.symm w) =
    b.repr.symm ((J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) w))

omit [IsContMDiffRiemannianBundle IB ∞ EB (fun x : B ↦ TangentSpace IB x)]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ EB)] [Fact (finrank ℝ V = 4)]
  [ContMDiffFiberBundle ∞ SpinC
    (canonicalSpinCStructure (j.continuous_totalSpaceMk_tangentLinearIsometryEquiv hj)
      (j.tangentLinearIsometryEquiv_apply_apply hj) hJ₀ hF e h₀ h₂).P IB IC] in
include hJV in
/-- **The canonical `Spinᶜ` structure induces the orientation of `j`**: if the frame `e` of the
model is positive for `o`, then `j` is compatible with every orientation of `B` that is induced by
the canonical `Spinᶜ` structure. -/
theorem isCompatibleOrientation_of_fiberOrientation_canonicalSpinCStructure
    (he : (e.map b.repr.symm).toBasis.orientation = o)
    (hoX : ∀ x, o[x] = oX.orientationAt x) : j.IsCompatibleOrientation oX := by
  refine (j.isCompatibleOrientation_iff oX).2 fun x ↦ ?_
  have p : (unitaryFrameLift (j.continuous_totalSpaceMk_tangentLinearIsometryEquiv hj)
    (j.tangentLinearIsometryEquiv_apply_apply hj) hJ₀ hF).P x := Classical.arbitrary _
  let q := canonicalSpinCStructureInl (j.continuous_totalSpaceMk_tangentLinearIsometryEquiv hj)
    (j.tangentLinearIsometryEquiv_apply_apply hj) hJ₀ hF e h₀ h₂ p
  let κ := (𝔰).vectorFrame b q
  have hκ (v w : EuclideanSpace ℝ (Fin 4))
      (hvw : (J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) v = w) :
      j x (κ.symm (b.repr.symm v)) = κ.symm (b.repr.symm w) := by
    refine κ.injective ?_
    rw [LinearIsometryEquiv.apply_symm_apply, ← hvw, ← hJV,
      ← κ.apply_symm_apply (b.repr.symm v), LinearIsometryEquiv.symm_apply_apply]
    refine Eq.trans (congrArg κ ?_)
      (vectorFrame_canonicalSpinCStructureInl_apply_apply _ _ hJ₀ hF e h₀ h₂ b hJV p _)
    simp
  refine ⟨(e.map b.repr.symm).map κ.symm, ?_, ?_, ?_⟩
  · rw [← hoX x, SpinCStructure.fiberOrientation_map_repr _ q, OrthonormalBasis.toBasis_map,
      Module.Basis.orientation_map, he]
  · simpa using hκ _ _ h₀
  · simpa using hκ _ _ h₂

variable [T2Space B] [SigmaCompactSpace B]
  (hs : ContMDiff (IB.prod IC) (IB.prod IO) ∞
    (fiberwiseMap (F := SpinC) (F' := EuclideanOrthogonal)
      (canonicalSpinCStructure (j.continuous_totalSpaceMk_tangentLinearIsometryEquiv hj)
        (j.tangentLinearIsometryEquiv_apply_apply hj) hJ₀ hF e h₀ h₂).frameFiber))
  (hjo : j.IsCompatibleOrientation oX) {u : o.HalfSpinModel hQ b ρ hρ 1}
  (hu : cliffordProjection o ρ JV.kahlerForm (toPositiveHalfSpinors o hQ b ρ hρ u) =
    toPositiveHalfSpinors o hQ b ρ hρ u)

/-- The canonical spinor `u₀`. -/
local notation "u₀" => canonicalSpinor
  (SmoothAlmostComplexStructure.continuous_totalSpaceMk_tangentLinearIsometryEquiv _ hj)
  (SmoothAlmostComplexStructure.tangentLinearIsometryEquiv_apply_apply _ hj) hJ₀ hF e h₀ h₂ o hQ b ρ
    hρ u

include hJV hu in
/-- **At Taubes's canonical solution the path ends at a complex-linear operator.** For the canonical
spinor `u₀` of a model spinor on the canonical line, `L_1(j₁ θ, i φ) = (J_S(f, η), i χ)` at
`(A, √r u₀)`, for `(f, η, χ) = L_1(θ, φ)`. Here `j₁` is the complex structure of `j` on one-forms
and `J_S` the one on `ℝ ⊕ Λ⁺` (`TauCeti.SeibergWitten.rescaledDeformationComplexStructure`). -/
theorem
    gaugeFixedLinearizationHomotopy_one_sqrt_smul_canonicalSpinor_covectorComplexStructure_I_smul
    (r : ℝ) (θ : SmoothForm IB B ℝ 1)
    {φ : ∀ y, (𝔰).halfSpinorBundle o hQ b ρ hρ 1 y} {x : B}
    (hφ : MDifferentiableAt IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ 1))
      (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ 1) y (φ y)) x) :
    (𝔰).gaugeFixedLinearizationHomotopy hs A' hjo 1 (√r • u₀)
        (j.covectorComplexStructure θ, fun y ↦ Complex.I • φ y) x =
      (let L := (𝔰).gaugeFixedLinearizationHomotopy hs A' hjo 1 (√r • u₀) (θ, φ) x
       let F := rescaledDeformationComplexStructure (j.almostComplexStructureAt x) (L.1, L.2.1)
       (F.1, F.2, Complex.I • L.2.2)) := by
  refine (𝔰).gaugeFixedLinearizationHomotopy_one_covectorComplexStructure_I_smul hs hjo θ
    (fun v ↦ ?_) hφ
  have h := cliffordMul_apply_apply_canonicalSpinor
    (j.continuous_totalSpaceMk_tangentLinearIsometryEquiv hj)
    (j.tangentLinearIsometryEquiv_apply_apply hj) hJ₀ hF e h₀ h₂ o hQ b ρ hρ hJV hu v
  rw [SmoothAlmostComplexStructure.tangentLinearIsometryEquiv_apply] at h
  rw [Pi.smul_apply, LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower, h, smul_comm]

include hJV hu in
/-- **The path at Taubes's canonical solution is injective for large `r`, uniformly in `t`.** On the
canonical `Spinᶜ` structure of a closed almost Hermitian four-manifold let `u₀` be the canonical
spinor of a nonzero model spinor `u` on the canonical line, and let `A` be a connection on the
determinant circle bundle, for instance Taubes's `A₀`. For every sufficiently large `r` and every
`t ∈ [0, 1]`, a smooth variation `(θ, φ)` with `L_t(θ, φ) = 0` at `(A, √r u₀)` is zero. The
threshold for `r` does not depend on `t`. At `t = 0` the operator is the gauge-fixed linearization
(`TauCeti.SpinCStructure.gaugeFixedLinearizationHomotopy_zero`). -/
theorem exists_forall_eq_zero_of_gaugeFixedLinearizationHomotopy_sqrt_smul_canonicalSpinor_eq_zero
    [IB.Boundaryless] [CompactSpace B] (hoX : ∀ x, o[x] = oX.orientationAt x)
    (hW : finrank ℂ (positiveHalfSpinors o ρ) = 2) (hu₀ : u ≠ 0) (hA' : IsConnectionForm A') :
    ∃ R, ∀ r ≥ R, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ (θ : SmoothForm IB B ℝ 1)
      (φ : ∀ y, (𝔰).halfSpinorBundle o hQ b ρ hρ 1 y),
      ContMDiff IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ 1)) ∞
        (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ 1) y (φ y)) →
      (∀ x, (𝔰).gaugeFixedLinearizationHomotopy hs A' hjo t (√r • u₀) (θ, φ) x = 0) →
        θ = 0 ∧ φ = 0 :=
  (𝔰).exists_forall_eq_zero_of_gaugeFixedLinearizationHomotopy_sqrt_smul_eq_zero hs hjo hoX hW hA'
    (contMDiff_canonicalSpinor (j.continuous_totalSpaceMk_tangentLinearIsometryEquiv hj)
      (j.tangentLinearIsometryEquiv_apply_apply hj) hJ₀ hF e h₀ h₂ o hQ b ρ hρ hJV hu)
    (canonicalSpinor_ne_zero (j.continuous_totalSpaceMk_tangentLinearIsometryEquiv hj)
      (j.tangentLinearIsometryEquiv_apply_apply hj) hJ₀ hF e h₀ h₂ o hQ b ρ hρ hu₀)

end TauCeti.OrthonormalFrameBundle

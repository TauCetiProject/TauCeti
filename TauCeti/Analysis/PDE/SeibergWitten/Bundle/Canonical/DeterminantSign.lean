/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.SmoothCanonicalSpinor
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Spinor.Dirac.Linearization.Orientation
import TauCeti.Analysis.PDE.SeibergWitten.Bundle.NegativeHalfSpinor

/-!
# Taubes's canonical solution has sign `+1`

Let `(X, g, j)` be a closed almost Hermitian four-manifold with its canonical `Spinᶜ` structure
`s_j`, and let `u₀` be the canonical spinor
(`TauCeti.OrthonormalFrameBundle.canonicalSpinor`) of a model spinor `u` on the canonical line. When
`‖u‖ = 1` and the Kähler form is closed, `(A₀, √r u₀)` is Taubes's canonical solution of the
Seiberg–Witten equations with his perturbation, where `A₀` is his canonical connection. For large
`r` it is a nondegenerate solution of the equations with their gauge fixing, so it is counted with a
sign: that of the gauge-fixed linearization `ℒ` at `(A₀, √r u₀)` for an orientation of the
determinant line of `ℒ`.

This file proves that the sign is `+1` for the orientation given by `j`
(`TauCeti.SpinCStructure.gaugeFixedLinearizationDetLineOrientation`), in which `ℒ` is compared with
the complex-linear operators that differ from it in order zero. The canonical spinor satisfies
`c(j v) u₀ = i c(v) u₀` and has no zeros, so this is
`TauCeti.SpinCStructure.`
`exists_forall_detLineSign_gaugeFixedLinearizationDetLineOrientation_sqrt_smul_eq_one` applied to
`u₀`. The statement is more general than its application to Taubes's solution: it holds for every
nonzero model spinor `u` on the canonical line, without the normalization `‖u‖ = 1`, and for every
connection `A` on the determinant circle bundle, and it does not use that the Kähler form is closed.
When the model frame is positive, `j` is compatible with the orientation induced by `s_j`
(`TauCeti.OrthonormalFrameBundle.`
`isCompatibleOrientation_of_fiberOrientation_canonicalSpinCStructure`).

## Main results

* `TauCeti.OrthonormalFrameBundle.exists_forall_detLineSign_sqrt_smul_canonicalSpinor_eq_one`: the
  gauge-fixed linearization at `(A, √r u₀)` has sign `1` for large `r`.

## Smoothness assumptions

The theorem assumes that the principal bundle of `s_j` and its frame map `hs` are smooth. Taubes's
1994 paper does not make these assumptions, and the library does not yet prove them, although `j` is
smooth here. The module docstring of `TauCeti.Analysis.PDE.SeibergWitten.Bundle.Canonical.Dirac`
explains why.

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
open scoped ContDiff Manifold InnerProductSpace

local notation "hpos" => QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm 4 0)
local notation "SpinC" => spinCGroup (realCliffordForm 4 0) hpos

local notation "EuclideanOrthogonal" =>
  unitary (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))

local notation "IO" => Unitary.model (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))

local notation "IC" => ModelWithCorners.prod 𝓘(ℝ, realSpinLieModel 4) (𝓡 1)

namespace TauCeti.OrthonormalFrameBundle

open TauCeti.SeibergWitten Orientation.HalfSpinModel

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (CoordinateSpace n) X]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ X] [T2Space X] [CompactSpace X]
  [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : X ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [ContinuousFiberNorm (CoordinateSpace n) (fun x : X ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ (CoordinateSpace n))]
  {j : SmoothAlmostComplexStructure 𝓘(ℝ, CoordinateSpace n) X}
  {oX : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) X (Fin (2 + 2))}
  (hjo : j.IsCompatibleOrientation oX)
  {J₀ : unitary (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))}
  (hJ₀ : ∀ v, (J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))
    ((J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) v) = -v)
  (e : OrthonormalBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4)))
  (h₀ : (J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) (e 0) = e 1)
  (h₂ : (J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) (e 2) = e 3)
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 4)]
  {Q : QuadraticForm ℝ V} (o : Orientation ℝ V (Fin 4)) (hQ : ∀ v, Q v = -‖v‖ ^ 2)
  (b : OrthonormalBasis (Fin 4) ℝ V)
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  (ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W)
  (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v))

attribute [local instance] SpinCStructure.finiteDimensional_abelianDeformationSectionModel

/-- The dimension of the model space, from the dimension `Fact`. -/
local notation "hF[" n "]" => Eq.trans
  (Eq.symm (Fact.out : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ (CoordinateSpace n)))
  finrank_euclideanSpace_fin

/-- An almost complex structure compatible with the metric and the orientation is orthogonal. -/
local notation "hj[" hjo "]" =>
  SmoothAlmostComplexStructure.IsCompatibleOrientation.inner_apply_apply hjo

attribute [local instance] SpinCStructure.instFactFinrankTangentSpaceAbelianDeformation

/-- The canonical `Spinᶜ` structure of `(X, j)`, abbreviated in this file. -/
local notation "𝔰" => (canonicalSpinCStructure (F := CoordinateSpace n)
  (E := fun x : X ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)
  (SmoothAlmostComplexStructure.continuous_totalSpaceMk_tangentLinearIsometryEquiv _ hj[hjo])
  (SmoothAlmostComplexStructure.tangentLinearIsometryEquiv_apply_apply _ hj[hjo])
    hJ₀ hF[n] e h₀ h₂ :
    SpinCStructure (CoordinateSpace n) (fun x : X ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) 4)

variable [ContMDiffFiberBundle ∞ SpinC
    (canonicalSpinCStructure (j.continuous_totalSpaceMk_tangentLinearIsometryEquiv hj[hjo])
      (j.tangentLinearIsometryEquiv_apply_apply hj[hjo]) hJ₀ hF[n] e h₀ h₂).P
    𝓘(ℝ, CoordinateSpace n) IC]
  (hs : ContMDiff (𝓘(ℝ, CoordinateSpace n).prod IC) (𝓘(ℝ, CoordinateSpace n).prod IO) ∞
    (fiberwiseMap (F := SpinC) (F' := EuclideanOrthogonal)
      (canonicalSpinCStructure (j.continuous_totalSpaceMk_tangentLinearIsometryEquiv hj[hjo])
      (j.tangentLinearIsometryEquiv_apply_apply hj[hjo]) hJ₀ hF[n] e h₀ h₂).frameFiber))
  {A' : SmoothForm (𝓘(ℝ, CoordinateSpace n).prod (𝓡 1))
    (ManifoldTotalSpace Circle (spinCDetCircleBundle 4 hpos
      (canonicalSpinCStructure (j.continuous_totalSpaceMk_tangentLinearIsometryEquiv hj[hjo])
      (j.tangentLinearIsometryEquiv_apply_apply hj[hjo]) hJ₀ hF[n] e h₀ h₂).P))
    (EuclideanSpace ℝ (Fin 1)) 1}
  {JV : AlmostComplexStructure V}
  (hJV : ∀ w, JV (b.repr.symm w) =
    b.repr.symm ((J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) w))
  (hoX : ∀ x, OrthonormalFrameLift.fiberOrientation
    ((canonicalSpinCStructure (j.continuous_totalSpaceMk_tangentLinearIsometryEquiv hj[hjo])
      (j.tangentLinearIsometryEquiv_apply_apply hj[hjo]) hJ₀ hF[n] e h₀ h₂) :
        SpinCStructure _ _ 4) (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x =
      oX.orientationAt x)
  {u : o.HalfSpinModel hQ b ρ hρ 1}
  (hu : cliffordProjection o ρ JV.kahlerForm (toPositiveHalfSpinors o hQ b ρ hρ u) =
    toPositiveHalfSpinors o hQ b ρ hρ u)

/-- The canonical spinor `u₀`, as a smooth section of `W⁺`. -/
local notation "u₀" => canonicalSpinorSection
  (SmoothAlmostComplexStructure.continuous_totalSpaceMk_tangentLinearIsometryEquiv _ hj[hjo])
  (SmoothAlmostComplexStructure.tangentLinearIsometryEquiv_apply_apply _ hj[hjo])
    hJ₀ hF[n] e h₀ h₂ o hQ b ρ hρ hJV hu 𝓘(ℝ, CoordinateSpace n) ∞

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  (P : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n)
    ((CoordinateSpace n [⋀^Fin 1]→L[ℝ] ℝ) × o.HalfSpinModel hQ b ρ hρ 1 →L[ℝ] ℝ)
    fun x ↦ ((TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin 1]→L[ℝ] Trivial X ℝ x) ×
      (canonicalSpinCStructure (j.continuous_totalSpaceMk_tangentLinearIsometryEquiv hj[hjo])
      (j.tangentLinearIsometryEquiv_apply_apply hj[hjo]) hJ₀ hF[n] e h₀ h₂).halfSpinorBundle
        o hQ b ρ hρ 1 x) →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) X x)
  (P' : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n)
    ((ℝ × SpinCStructure.TwoFormModel.selfDual o hQ b) × o.HalfSpinModel hQ b ρ hρ (-1) →L[ℝ] ℝ)
    fun x ↦ (canonicalSpinCStructure (j.continuous_totalSpaceMk_tangentLinearIsometryEquiv hj[hjo])
      (j.tangentLinearIsometryEquiv_apply_apply hj[hjo]) hJ₀ hF[n] e h₀ h₂).gaugeFixedTargetBundle
        o hQ b ρ hρ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) X x)

/-- **Taubes's canonical solution has sign `+1` for large `r`.** On the canonical `Spinᶜ` structure
of a closed almost Hermitian four-manifold let `u₀` be the canonical spinor of a nonzero model
spinor `u` on the canonical line, and let `A` be a connection on the determinant circle bundle.
Taubes's canonical solution is the case where the Kähler form is closed, `‖u‖ = 1` and `A` is his
canonical connection `A₀`; none of the three is needed for the sign. There is a threshold `R` such
that for every `r ≥ R` and every real `t` the gauge-fixed linearization
`H^(t + 1)(Λ¹ T*X ⊕ W⁺) → H^t((ℝ ⊕ Λ⁺) ⊕ W⁻)` at `(A, √r u₀)` has sign `1` for the orientation of
its determinant line given by the almost complex structure.

The principal bundle of the canonical `Spinᶜ` structure and its frame map `hs` are assumed smooth,
which the library does not yet prove; see the module docstring. -/
theorem exists_forall_detLineSign_sqrt_smul_canonicalSpinor_eq_one
    (hW : finrank ℂ (positiveHalfSpinors o ρ) = 2) (hu₀ : u ≠ 0) (hA' : IsConnectionForm A') :
    ∃ R, ∀ r ≥ R, ∀ {t k : ℝ} (hk : t + (1 : ℕ) = k),
      ((𝔰).gaugeFixedLinearizationDetLineOrientation hs hjo hoX P P' hA' (√r • u₀) hk
        ).detLineSign = 1 := by
  refine (𝔰).exists_forall_detLineSign_gaugeFixedLinearizationDetLineOrientation_sqrt_smul_eq_one
    hs hjo hoX P P' hW hA' (u := u₀) (fun x v ↦ ?_)
    (canonicalSpinorSection_apply_ne_zero _ _ hJ₀ hF[n] e h₀ h₂ o hQ b ρ hρ hJV hu hu₀)
  have h := cliffordMul_apply_apply_canonicalSpinor
    (j.continuous_totalSpaceMk_tangentLinearIsometryEquiv hj[hjo])
    (j.tangentLinearIsometryEquiv_apply_apply hj[hjo]) hJ₀ hF[n] e h₀ h₂ o hQ b ρ hρ hJV hu v
    (x := x)
  rwa [SmoothAlmostComplexStructure.tangentLinearIsometryEquiv_apply,
    ← coe_canonicalSpinorSection (hJV := hJV) (hu := hu) (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ∞)]
      at h

end TauCeti.OrthonormalFrameBundle

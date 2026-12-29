/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.SmoothCanonicalSpinor
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Spinor.Dirac.Linearization.CanonicalOrientation
import TauCeti.Analysis.PDE.SeibergWitten.Bundle.NegativeHalfSpinor

/-!
# Taubes's canonical solution has sign `+1` in the canonical orientation

Let `(X, g, j)` be a closed almost Hermitian four-manifold with its canonical `Spinᶜ` structure
`s_j`, and let `u₀` be the canonical spinor
(`TauCeti.OrthonormalFrameBundle.canonicalSpinorSection`). When the Kähler form is closed,
`(A₀, √r u₀)` is Taubes's canonical solution of the Seiberg–Witten equations with his perturbation,
where `A₀` is his canonical connection.

The determinant line of the gauge-fixed linearization of the equations carries the canonical
orientation `TauCeti.SpinCStructure.gaugeFixedLinearizationCanonicalOrientation`, which comes from
the complex-linear operator `T_1 ⊕ D_A⁺`. This file proves that for every sufficiently large `r` the
linearization at `(A, √r u₀)` is invertible and its sign in the canonical orientation is `1`. This
is the statement for nowhere-vanishing spinors `u` with `c(j v) u = i c(v) u`, applied to `u₀`.

The statement holds for every connection `A` on the determinant circle bundle and does not use that
the Kähler form is closed.

## Main results

* `TauCeti.OrthonormalFrameBundle.`
  `exists_forall_detLineSign_gaugeFixedLinearizationCanonicalOrientation_canonicalSpinor_eq_one`:
  the sign at `(A, √r u₀)` is `1` for large `r`.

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
open scoped ContDiff Manifold InnerProductSpace RealInnerProductSpace

local notation "hpos" => QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm 4 0)
local notation "SpinC" => spinCGroup (realCliffordForm 4 0) hpos

local notation "EuclideanOrthogonal" =>
  unitary (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))

local notation "IO" => Unitary.model (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))

local notation "IC" => ModelWithCorners.prod 𝓘(ℝ, realSpinLieModel 4) (𝓡 1)

namespace TauCeti.OrthonormalFrameBundle

open TauCeti.SeibergWitten Orientation.HalfSpinModel

/-- The proof that `ℝⁿ` has dimension four, from the dimension `Fact`. -/
local notation "hF[" n "]" => Eq.trans
  (Eq.symm (Fact.out : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ (CoordinateSpace n)))
  finrank_euclideanSpace_fin

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (CoordinateSpace n) X]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ X] [T2Space X] [CompactSpace X]
  [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : X ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [ContinuousFiberNorm (CoordinateSpace n)
    (fun x : X ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ (CoordinateSpace n))]
  {j : SmoothAlmostComplexStructure 𝓘(ℝ, CoordinateSpace n) X}
  (hj : ∀ x (v w : TangentSpace 𝓘(ℝ, CoordinateSpace n) x), ⟪j x v, j x w⟫ = ⟪v, w⟫)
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

/-- The dimension `Fact` makes the oriented four-space finite-dimensional. -/
local instance finiteDimensionalCanonicalSignModel : FiniteDimensional ℝ V :=
  .of_fact_finrank_eq_succ 3

-- The tangent spaces have the dimension of the model space.
local instance instFactFinrankTangentSpaceCanonicalSign (x : X) :
    Fact (finrank ℝ (TangentSpace 𝓘(ℝ, CoordinateSpace n) x) = 4) :=
  ⟨(finrank_tangentSpace x).trans hF[n]⟩

variable {oX : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) X (Fin (2 + 2))}
  [ContMDiffFiberBundle ∞ SpinC
    (canonicalSpinCStructure (j.continuous_totalSpaceMk_tangentLinearIsometryEquiv hj)
      (j.tangentLinearIsometryEquiv_apply_apply hj) hJ₀ hF[n] e h₀ h₂).P
    𝓘(ℝ, CoordinateSpace n) IC]
  (hs : ContMDiff (𝓘(ℝ, CoordinateSpace n).prod IC) (𝓘(ℝ, CoordinateSpace n).prod IO) ∞
    (fiberwiseMap (F := SpinC) (F' := EuclideanOrthogonal)
      (canonicalSpinCStructure (j.continuous_totalSpaceMk_tangentLinearIsometryEquiv hj)
        (j.tangentLinearIsometryEquiv_apply_apply hj) hJ₀ hF[n] e h₀ h₂).frameFiber))
  {A' : SmoothForm (𝓘(ℝ, CoordinateSpace n).prod (𝓡 1))
    (ManifoldTotalSpace Circle (spinCDetCircleBundle 4 hpos
      (canonicalSpinCStructure (j.continuous_totalSpaceMk_tangentLinearIsometryEquiv hj)
        (j.tangentLinearIsometryEquiv_apply_apply hj) hJ₀ hF[n] e h₀ h₂).P))
    (EuclideanSpace ℝ (Fin 1)) 1}
  {JV : AlmostComplexStructure V}
  (hJV : ∀ w, JV (b.repr.symm w) =
    b.repr.symm ((J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) w))
  {u : o.HalfSpinModel hQ b ρ hρ 1}
  (hu : cliffordProjection o ρ JV.kahlerForm (toPositiveHalfSpinors o hQ b ρ hρ u) =
    toPositiveHalfSpinors o hQ b ρ hρ u)
  {ι κ : Type*} [Fintype ι] [Fintype κ]
  (P : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n)
    ((CoordinateSpace n [⋀^Fin 1]→L[ℝ] ℝ) × o.HalfSpinModel hQ b ρ hρ 1 →L[ℝ] ℝ)
    fun x ↦ ((TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin 1]→L[ℝ] Trivial X ℝ x) ×
      (canonicalSpinCStructure (j.continuous_totalSpaceMk_tangentLinearIsometryEquiv hj)
        (j.tangentLinearIsometryEquiv_apply_apply hj) hJ₀ hF[n] e h₀ h₂).halfSpinorBundle
          o hQ b ρ hρ 1 x) →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) X x)
  (P' : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n)
    ((ℝ × SpinCStructure.TwoFormModel.selfDual o hQ b) × o.HalfSpinModel hQ b ρ hρ (-1) →L[ℝ] ℝ)
    fun x ↦ (canonicalSpinCStructure (j.continuous_totalSpaceMk_tangentLinearIsometryEquiv hj)
      (j.tangentLinearIsometryEquiv_apply_apply hj) hJ₀ hF[n] e h₀ h₂).gaugeFixedTargetBundle
        o hQ b ρ hρ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) X x)

/-- The canonical `Spinᶜ` structure of `(X, j)`, abbreviated in this file. -/
local notation "𝔰" => canonicalSpinCStructure
  (SmoothAlmostComplexStructure.continuous_totalSpaceMk_tangentLinearIsometryEquiv _ hj)
  (SmoothAlmostComplexStructure.tangentLinearIsometryEquiv_apply_apply _ hj) hJ₀ hF[n] e h₀ h₂

/-- The canonical spinor `u₀`, as a smooth section of `W⁺`. -/
local notation "u₀" => canonicalSpinorSection
  (SmoothAlmostComplexStructure.continuous_totalSpaceMk_tangentLinearIsometryEquiv _ hj)
  (SmoothAlmostComplexStructure.tangentLinearIsometryEquiv_apply_apply _ hj) hJ₀ hF[n] e h₀ h₂ o hQ
  b ρ hρ hJV hu 𝓘(ℝ, CoordinateSpace n) ∞

/-- **Taubes's canonical solution has sign `+1` for large `r`.** On the canonical `Spinᶜ` structure
of a closed almost Hermitian four-manifold let `u₀` be the canonical spinor of a nonzero model
spinor `u` on the canonical line, and let `A` be a connection on the determinant circle bundle, for
instance Taubes's `A₀`. There is a threshold `R` such that for every `r ≥ R` and every real `t` the
gauge-fixed linearization `H^(t + 1)(Λ¹ T*X ⊕ W⁺) → H^t(ℝ ⊕ Λ⁺ ⊕ W⁻)` at `(A, √r u₀)` is invertible,
and the canonical orientation of its determinant line, given by the complex-linear operator
`T_1 ⊕ D_A⁺`, has sign `1`. -/
theorem
    exists_forall_detLineSign_gaugeFixedLinearizationCanonicalOrientation_canonicalSpinor_eq_one
    (hoX : ∀ x, OrthonormalFrameLift.fiberOrientation (𝔰 : SpinCStructure _ _ 4)
      (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x = oX.orientationAt x)
    (hjo : j.IsCompatibleOrientation oX) (hW : finrank ℂ (positiveHalfSpinors o ρ) = 2)
    (hu₀ : u ≠ 0) (hA' : IsConnectionForm A') :
    ∃ R, ∀ r ≥ R, ∀ {t k : ℝ} (hk : t + (1 : ℕ) = k),
      ((𝔰).gaugeFixedLinearizationCanonicalOrientation hs hoX hjo hA' P P' (√r • u₀)
        hk).detLineSign = 1 := by
  refine (𝔰).exists_forall_detLineSign_gaugeFixedLinearizationCanonicalOrientation_sqrt_smul_eq_one
    hs hoX hjo hA' P P' hW u₀
    (canonicalSpinorSection_apply_ne_zero _ _ hJ₀ hF[n] e h₀ h₂ o hQ b ρ hρ hJV hu hu₀)
    fun x v ↦ ?_
  have h := cliffordMul_apply_apply_canonicalSpinor
    (j.continuous_totalSpaceMk_tangentLinearIsometryEquiv hj)
    (j.tangentLinearIsometryEquiv_apply_apply hj) hJ₀ hF[n] e h₀ h₂ o hQ b ρ hρ hJV hu v
  rw [SmoothAlmostComplexStructure.tangentLinearIsometryEquiv_apply] at h
  rw [coe_canonicalSpinorSection]
  exact h

end TauCeti.OrthonormalFrameBundle

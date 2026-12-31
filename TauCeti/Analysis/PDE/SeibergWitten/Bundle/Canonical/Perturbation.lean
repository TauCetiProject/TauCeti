/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Canonical.Solution
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Configuration.Basic
import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Clifford.Projection
import TauCeti.Analysis.PDE.SeibergWitten.Bundle.DifferentialForm.TwoVector

/-!
# Taubes's perturbation as a two-form

Let `(B, g, j)` be a Riemannian four-manifold with an orthogonal almost complex structure and Kähler
form `ω`, let `s_ω` be its canonical `Spinᶜ` structure, and let `A'` be a connection on the
determinant circle bundle of `s_ω`. Taubes's perturbation `η_r = F_{A'}⁺ - (r / 4) ω`
(`TauCeti.OrthonormalFrameBundle.canonicalPerturbation`) is a field of self-dual two-vectors, while
the solutions of the Seiberg–Witten equations
(`TauCeti.SpinCStructure.MonopoleConfiguration.IsSolution`), their moduli and their counts are
defined for a perturbation which is a two-form. This file shows that for the two-form
`F_{A'} - (r / 4) ω` they are the solutions of Taubes's equations

`F_A⁺ = q(ψ) + η_r`, `D_A⁺ ψ = 0`.

This holds on every `Spinᶜ` structure which induces the orientation of `s_ω`, in particular on
`s_ω` and on its twists `s_ω ⊗ E` by Hermitian lines.

## Main results

* `TauCeti.OrthonormalFrameBundle.isSolution_circleCurvature_sub_smul_kahlerTwoForm_iff`: the
  comparison of the two forms of the equations.

## References

* C. H. Taubes, *SW ⇒ Gr: From the Seiberg–Witten equations to pseudo-holomorphic curves*, J. Amer.
  Math. Soc. 9 (1996), 845–918, §1(c)–(d).
-/

public section

noncomputable section

open Bundle Manifold Module CliffordAlgebra CliffordAlgebra.spinCGroup TauCeti
  TauCeti.CliffordAlgebra TauCeti.PrincipalBundle TauCeti.OrthonormalFrameBundle
open CovariantDerivative (leviCivitaConnection isMetricCompatible_leviCivitaConnection)
open scoped ContDiff Manifold InnerProductSpace RealInnerProductSpace

local notation "hpos" => QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm 4 0)

namespace TauCeti.OrthonormalFrameBundle

open TauCeti.SeibergWitten Orientation.HalfSpinModel

variable {EB : Type} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} [IB.Boundaryless]
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B] [T2Space B]
  [SigmaCompactSpace B]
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
local instance finiteDimensionalCanonicalPerturbationModel : FiniteDimensional ℝ V :=
  .of_fact_finrank_eq_succ 3

-- The tangent spaces have the dimension of the model space.
local instance instFactFinrankTangentSpaceCanonicalPerturbation (x : B) :
    Fact (finrank ℝ (TangentSpace IB x) = 4) :=
  ⟨(Fact.out : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ EB).symm.trans
    finrank_euclideanSpace_fin⟩

variable {A' : SmoothForm (IB.prod (𝓡 1))
    (ManifoldTotalSpace Circle (spinCDetCircleBundle 4 hpos
      (canonicalSpinCStructure (j.continuous_totalSpaceMk_tangentLinearIsometryEquiv hj)
        (j.tangentLinearIsometryEquiv_apply_apply hj) hJ₀ hF e h₀ h₂).P))
    (EuclideanSpace ℝ (Fin 1)) 1}
  {JV : AlmostComplexStructure V}
  (hJV : ∀ w, JV (b.repr.symm w) =
    b.repr.symm ((J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) w))

/-- The canonical `Spinᶜ` structure of `(B, j)`, abbreviated in this file. -/
local notation "𝔰" => canonicalSpinCStructure
  (SmoothAlmostComplexStructure.continuous_totalSpaceMk_tangentLinearIsometryEquiv _ hj)
  (SmoothAlmostComplexStructure.tangentLinearIsometryEquiv_apply_apply _ hj) hJ₀ hF e h₀ h₂

/-- The real inner product `Re ⟪·, ·⟫` of the model half-spinors, through which the half-spinor
fibres carry their real inner products. -/
local instance instInnerProductSpaceRealHalfSpinModelCanonicalPerturbation {ε : ℂ} :
    InnerProductSpace ℝ (o.HalfSpinModel hQ b ρ hρ ε) := InnerProductSpace.complexToReal

-- The Levi-Civita connection is defined for a continuous metric, which the smooth one is.
local instance instIsContinuousRiemannianBundleTangentSpaceCanonicalPerturbation :
    IsContinuousRiemannianBundle EB (fun x : B ↦ TangentSpace IB x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := IB) (n := ∞) (F := EB) (V := fun x : B ↦ TangentSpace IB x)

-- Metric compatibility of a connection is stated for a `C¹` metric, which the smooth one is.
local instance instIsContMDiffRiemannianBundleOneTangentSpaceCanonicalPerturbation :
    IsContMDiffRiemannianBundle IB 1 EB (fun x : B ↦ TangentSpace IB x) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by exact_mod_cast le_top)

/-- The Hodge star of two-vectors of the tangent space at `x`, for the orientation induced by the
canonical `Spinᶜ` structure. -/
local notation "⋆[" x "]" =>
  Orientation.hodgeStar (OrthonormalFrameLift.fiberOrientation (𝔰 : SpinCStructure _ _ 4)
    (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x)
    (Eq.symm (Fact.out : finrank ℝ (TangentSpace IB x) = 4) :
      2 + 2 = finrank ℝ (TangentSpace IB x))

/-- The curvature two-form `F` of the determinant connection at `x`, `F_A = i F`, as a
two-vector. -/
local notation "F♯[" hA' ", " x "]" => LinearEquiv.symm
  (alternatingFormEquiv (TangentSpace IB x) 2)
  (Subtype.val (IsConnectionForm.circleCurvature hA') x)

/-- The group `Spinᶜ(4)`. -/
local notation "SpinC" => spinCGroup (realCliffordForm 4 0) hpos

local notation "EuclideanOrthogonal" =>
  unitary (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))

local notation "IO" => Unitary.model (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))

local notation "IC" => ModelWithCorners.prod 𝓘(ℝ, realSpinLieModel 4) (𝓡 1)

variable {s : SpinCStructure EB (fun x : B ↦ TangentSpace IB x) 4}
  [ContMDiffFiberBundle ∞ SpinC s.P IB IC]
  {hs : ContMDiff (IB.prod IC) (IB.prod IO) ∞
    (ManifoldTotalSpace.fiberwiseMap (F := SpinC) (F' := EuclideanOrthogonal) s.frameFiber)}

include hJV in
/-- **Taubes's form of the Seiberg–Witten equations.** Let `s` be a `Spinᶜ` structure inducing the
same orientation as the canonical `Spinᶜ` structure `s_ω` of `(B, g, j)`, and `A'` a connection on
the determinant circle bundle of `s_ω`. A configuration `(A, ψ)` of `s` solves the Seiberg–Witten
equations with perturbation the two-form `F_{A'} - (r / 4) ω` exactly when it solves
`F_A⁺ = q(ψ) + η_r` and `D_A⁺ ψ = 0` for Taubes's perturbation `η_r = F_{A'}⁺ - (r / 4) ω`, read as
equations between two-vectors and spinors.

For `s = s_ω` the argument follows the lemma of the same name in Tau Ceti PR 23997,
https://git.taucetiproject.org/TauCetiProject/TauCeti/pulls/23997. -/
theorem isSolution_circleCurvature_sub_smul_kahlerTwoForm_iff
    (he : (e.map b.repr.symm).toBasis.orientation = o)
    (hso : ∀ x, OrthonormalFrameLift.fiberOrientation s
      (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x =
        OrthonormalFrameLift.fiberOrientation (𝔰 : SpinCStructure _ _ 4)
          (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x)
    (hA' : IsConnectionForm A') (r : ℝ)
    {c : s.MonopoleConfiguration o hQ b ρ hρ IB} :
    c.IsSolution hs (isMetricCompatible_leviCivitaConnection IB)
        (hA'.circleCurvature - (r / 4) • j.kahlerTwoForm hj) ↔
      (∀ x, (2 : ℝ)⁻¹ • (F♯[c.connection.isConnectionForm, x] +
          ⋆[x] F♯[c.connection.isConnectionForm, x]) =
        s.quadraticTwoForm o hQ b ρ hρ x (c.spinor x) +
          canonicalPerturbation hj hJ₀ hF e h₀ h₂ o b hA' r x) ∧
      ∀ x, s.halfSpinorDiracOperator o hQ b ρ hρ hs c.connection.val
        (leviCivitaConnection IB B) rfl
          (isMetricCompatible_leviCivitaConnection IB) c.spinor x = 0 := by
  rw [SpinCStructure.MonopoleConfiguration.isSolution_iff]
  refine and_congr_left' (forall_congr' fun x ↦ ?_)
  have hω : ⋆[x] (j.almostComplexStructureAt x).kahlerForm =
      (j.almostComplexStructureAt x).kahlerForm :=
    hodgeStar_kahlerForm _ _ hJ₀ hF e h₀ h₂ o b hJV
      (hodgeStar_kahlerForm_model e h₀ h₂ o b hJV he) fun v ↦ by simp
  -- Compare the self-dual two-forms through their two-vectors.
  rw [← (s.selfDualTwoVector o hQ b x).injective.eq_iff,
    SpinCStructure.selfDualTwoVector_selfDualPartForm, SpinCStructure.selfDualTwoVector_apply,
    SpinCStructure.selfDualTwoFormBundleInclusion_quadraticTwoFormSelfDual,
    LinearEquiv.symm_apply_apply, canonicalPerturbation_def, hso]
  simp only [Submodule.coe_sub, Pi.sub_apply, Submodule.coe_smul, Pi.smul_apply, map_sub,
    _root_.map_smul, j.alternatingFormEquiv_symm_kahlerTwoForm hj, hω]
  constructor <;> intro h <;> linear_combination (norm := module) h

end TauCeti.OrthonormalFrameBundle

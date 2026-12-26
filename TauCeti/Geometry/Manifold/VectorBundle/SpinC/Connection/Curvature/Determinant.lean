/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.SpinC.Connection.Curvature
public import TauCeti.Geometry.Manifold.VectorBundle.SpinC.Connection.Curvature.HalfSpinor
public import TauCeti.Geometry.Manifold.VectorBundle.SpinC.HalfSpinor
import TauCeti.Geometry.Lie.FundamentalVectorField.Character
import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.HermitianLine

/-!
# The curvature of the determinant line of a `Spinᶜ` structure

Let `s` be a smooth `Spinᶜ` structure on a Riemannian vector bundle `E → B`, `A` a connection form
on the orthonormal frame bundle of `E`, `A'` one on the determinant circle bundle of `s`, and `F`
the real curvature two-form of `A'`, `F_{A'} = i F`
(`TauCeti.PrincipalBundle.IsConnectionForm.circleCurvature`). This file shows that the connection
which `A` and `A'` induce on the determinant line `L = P ×_{det} ℂ` has curvature
`R(a, b) l = i F(a, b) l`
(`TauCeti.SpinCStructure.curvatureTensor_determinantLine_eq_circleCurvature_smul`).

On a Riemannian four-manifold with a parallel vector field `T` this gives the curvature of the
half-spinor bundles along `T` in terms of the determinant connection alone,
`R(T, v) ψ = (F(T, v) / 2) i ψ`
(`TauCeti.SpinCStructure.curvatureTensor_halfSpinorBundle_eq_circleCurvature_smul_of_cov_eq_zero`).

## Main results

* `TauCeti.SpinCStructure.curvatureTensor_determinantLine_eq_circleCurvature_smul`: the curvature of
  the determinant line.
* `TauCeti.SpinCStructure.curvatureTensor_halfSpinorBundle_eq_circleCurvature_smul_of_cov_eq_zero`:
  the curvature of half-spinors along a parallel field.

## References

* H. B. Lawson and M.-L. Michelsohn, *Spin Geometry*, Princeton University Press, 1989,
  Appendix D.
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §3.1.
-/

public section

noncomputable section

open Bundle Manifold Module CliffordAlgebra CliffordAlgebra.spinCGroup
  TauCeti.CliffordAlgebra TauCeti.PrincipalBundle TauCeti.OrthonormalFrameBundle
open CovariantDerivative (leviCivitaConnection isMetricCompatible_leviCivitaConnection)
open TauCeti.ManifoldTotalSpace (fiberwiseMap)
open scoped ContDiff Manifold InnerProductSpace

local notation "EuclideanOrthogonal(" n ")" =>
  unitary (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))

local notation "IO(" n ")" =>
  Unitary.model (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))

local notation "OrthogonalLieAlgebra(" n ")" => GroupLieAlgebra IO(n) EuclideanOrthogonal(n)

local notation "IC(" n ")" => ModelWithCorners.prod 𝓘(ℝ, realSpinLieModel n) (𝓡 1)

namespace TauCeti.SpinCStructure

section DeterminantLine

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} [IB.Boundaryless]
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [T2Space B]
  {F : Type*} {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ b, NormedAddCommGroup (E b)] [∀ b, InnerProductSpace ℝ (E b)]
  {n : ℕ} [NeZero n]

/-- The proof that the standard form on `ℝⁿ`, `n ≥ 1`, is nonzero, on which `Spinᶜ(n)` depends. -/
local notation "hQ" => QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0)

variable [IsManifold IB ∞ B] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [FiberBundle F E] [VectorBundle ℝ F E] [ContMDiffVectorBundle ∞ F E IB]
  [IsContMDiffRiemannianBundle IB ∞ F E] [ContinuousFiberNorm F E]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin n)) = finrank ℝ F)]
  (s : SpinCStructure F E n)
  [ContMDiffFiberBundle ∞ (spinCGroup (realCliffordForm n 0)
    (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0))) s.P IB IC(n)]
  (hs : ContMDiff (IB.prod IC(n)) (IB.prod IO(n)) ∞
    (fiberwiseMap (F := spinCGroup (realCliffordForm n 0)
      (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0)))
      (F' := EuclideanOrthogonal(n)) s.frameFiber))
  {A : SmoothForm (IB.prod IO(n))
    (ManifoldTotalSpace EuclideanOrthogonal(n)
      (OrthonormalFrameBundle.Fiber ℝ F E (EuclideanSpace ℝ (Fin n)))) OrthogonalLieAlgebra(n) 1}
  {A' : SmoothForm (IB.prod (𝓡 1))
    (ManifoldTotalSpace Circle (spinCDetCircleBundle n
      (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0)) s.P))
    (EuclideanSpace ℝ (Fin 1)) 1}

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField in
/-- **The curvature of the determinant line.** The curvature of the connection that a metric
connection `A` and a determinant connection `A'` induce on the determinant line of a `Spinᶜ`
structure is `R(a, b) l = i F(a, b) l`, where `F_{A'} = i F` is the curvature of `A'`. -/
theorem curvatureTensor_determinantLine_eq_circleCurvature_smul (hA : IsConnectionForm A)
    (hA' : IsConnectionForm A') (x : B) (a b : TangentSpace IB x) (l : s.determinantLine x) :
    haveI := AssociatedBundle.contMDiffCovariantDerivative_covariantDerivative
      (F := DeterminantModel n) (s.isConnectionForm_connectionForm hs A A' hA hA') ⊤
    (AssociatedBundle.covariantDerivative (F := DeterminantModel n)
        (s.connectionForm hs A A')).curvatureTensor x a b l =
      ((hA'.circleCurvature.val x ![a, b] : ℂ) * Complex.I) • l := by
  have hβ := GroupLieAlgebra.bracketCLM_apply IC(n) (spinCGroup (realCliffordForm n 0) hQ)
  have hJ₀ (g : spinCGroup (realCliffordForm n 0) hQ) (w : DeterminantModel n) :
      ContinuousLinearMap.lsmul ℝ ℂ Complex.I (g • w) =
        g • ContinuousLinearMap.lsmul ℝ ℂ Complex.I w := (smul_comm g Complex.I w).symm
  -- `Spinᶜ(n)` acts on the determinant model through the determinant character.
  have h := AssociatedBundle.curvatureTensor_covariantDerivative_eq_smul hJ₀ hβ
    (s.isConnectionForm_connectionForm hs A A' hA hA')
    ((detContinuousMonoidHom (realCliffordForm n 0)
      hQ).groupLieAlgebraWeight_adjointContinuousLinearMap (IG := IC(n)))
    (fun ξ w ↦ (detContinuousMonoidHom (realCliffordForm n 0)
      hQ).fundamentalLinearMap_apply_eq_groupLieAlgebraWeight_smul
        (fun g u ↦ (DeterminantModel.smul_eq_det_smul g u).trans
          (by rw [detContinuousMonoidHom_apply])) ξ w) x a b l
  rw [h, s.curvaturePairing_connectionForm_det hs hβ hA hA']
  obtain ⟨q, w, rfl⟩ := AssociatedBundle.exists_mk l
  rw [AssociatedBundle.continuousLinearMap_mk, ContinuousLinearMap.lsmul_apply,
    AssociatedBundle.mk_smul_scalar, mul_smul, Complex.coe_smul]
  rfl

end DeterminantLine

section HalfSpinor

/-- The proof that the standard form on `ℝ⁴` is nonzero, on which `Spinᶜ(4)` depends. -/
local notation "hpos" => QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm 4 0)
local notation "SpinC" => spinCGroup (realCliffordForm 4 0) hpos

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 4)]
  {Q : QuadraticForm ℝ V} {o : Orientation ℝ V (Fin 4)} {hQ : ∀ v, Q v = -‖v‖ ^ 2}
  {b : OrthonormalBasis (Fin 4) ℝ V}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  {hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)}

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} [IB.Boundaryless]
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  [T2Space B] [SigmaCompactSpace B] [RiemannianBundle (fun x : B ↦ TangentSpace IB x)]
  [IsContMDiffRiemannianBundle IB ∞ EB (fun x : B ↦ TangentSpace IB x)]
  [ContinuousFiberNorm EB (fun x : B ↦ TangentSpace IB x)]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ EB)]
  (s : SpinCStructure EB (fun x : B ↦ TangentSpace IB x) 4)
  [ContMDiffFiberBundle ∞ SpinC s.P IB IC(4)]
  (hs : ContMDiff (IB.prod IC(4)) (IB.prod IO(4)) ∞
    (fiberwiseMap (F := SpinC) (F' := EuclideanOrthogonal(4)) s.frameFiber))
  {A' : SmoothForm (IB.prod (𝓡 1))
    (ManifoldTotalSpace Circle (spinCDetCircleBundle 4 hpos s.P)) (EuclideanSpace ℝ (Fin 1)) 1}

-- The Levi-Civita connection is defined for a continuous metric, which the smooth one is.
attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

/-- **The curvature of half-spinors along a parallel vector field, in terms of the determinant
connection.** Let `s` be a smooth `Spinᶜ` structure on a Riemannian four-manifold, `A'` a connection
form on its determinant circle bundle with curvature `F_{A'} = i F`, and `T` a vector field, smooth
and parallel on an open neighbourhood of `x`. Then the curvature of the connection on the
half-spinor bundle `W^ε` over the Levi-Civita connection satisfies `R(T, v) ψ = (F(T, v) / 2) i ψ`
at `x`. -/
theorem curvatureTensor_halfSpinorBundle_eq_circleCurvature_smul_of_cov_eq_zero
    (hA' : IsConnectionForm A') {ε : ℂ} {U : Set B} (hU : IsOpen U) {x : B} (hx : x ∈ U)
    {T : Π y : B, TangentSpace IB y} (hT : CMDiff[U] ∞ (T% T))
    (hpar : ∀ y ∈ U, leviCivitaConnection IB B T y = 0) (v : TangentSpace IB x)
    (ψ : s.halfSpinorBundle o hQ b ρ hρ ε x) :
    haveI := AssociatedBundle.contMDiffCovariantDerivative_covariantDerivative
      (F := o.HalfSpinModel hQ b ρ hρ ε) (s.isConnectionForm_connectionForm hs _ A'
        ((leviCivitaConnection IB B).isConnectionForm_orthonormalFrameConnectionForm
          (isMetricCompatible_leviCivitaConnection IB)) hA') ⊤
    (AssociatedBundle.covariantDerivative (F := o.HalfSpinModel hQ b ρ hρ ε) (s.connectionForm hs
      ((leviCivitaConnection IB B).orthonormalFrameConnectionForm (EuclideanSpace ℝ (Fin 4))
        (isMetricCompatible_leviCivitaConnection IB)) A')).curvatureTensor x (T x) v ψ =
      (hA'.circleCurvature.val x ![T x, v] / 2) • (Complex.I • ψ) :=
  s.curvatureTensor_halfSpinorBundle_eq_smul_of_cov_eq_zero hs A' hA' hU hx hT hpar
    (s.curvatureTensor_determinantLine_eq_circleCurvature_smul hs
      ((leviCivitaConnection IB B).isConnectionForm_orthonormalFrameConnectionForm
        (isMetricCompatible_leviCivitaConnection IB)) hA' x) v ψ

end HalfSpinor

end TauCeti.SpinCStructure

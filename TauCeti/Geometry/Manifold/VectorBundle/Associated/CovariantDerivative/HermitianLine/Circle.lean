/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Curvature.Central.Circle
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.HermitianLine
public import TauCeti.Topology.Algebra.Module.ComplexSmulI
import TauCeti.Analysis.Complex.Inner

/-!
# The Hermitian line of a circle bundle with connection

Let `P → B` be a smooth principal `U(1)`-bundle with a connection form `A`, of curvature
`F_A = i F`. The line `P ×_{U(1)} ℂ`, with multiplication by `i` and the covariant derivative
induced by `A`, is a Hermitian line
(`TauCeti.AssociatedBundle.isHermitianLine_covariantDerivative_circle`), and its real curvature form
is `F` (`TauCeti.AssociatedBundle.lineCurvatureForm_covariantDerivative_circle`). These are the
cases of `TauCeti.AssociatedBundle.isHermitianLine_covariantDerivative` and
`TauCeti.AssociatedBundle.lineCurvatureForm_covariantDerivative` for the circle acting on `ℂ` by
multiplication, with the complex structure written as `Complex.smulIEquiv` and the curvature as
`TauCeti.PrincipalBundle.IsConnectionForm.circleCurvature`.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963,
  Chapter II, §5 (the curvature of induced connections).
-/

public section

noncomputable section

open Bundle Module
open scoped ContDiff InnerProductSpace Manifold

namespace TauCeti.AssociatedBundle

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {B : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} [IB.Boundaryless]
  [TopologicalSpace B] [ChartedSpace HB B] [T2Space B] [IsManifold IB ∞ B]
  {P : B → Type*} [TopologicalSpace (TotalSpace Circle P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle Circle P] [∀ b, MulAction Circleᵐᵒᵖ (P b)] [PrincipalBundle Circle P]
  [ContMDiffFiberBundle ∞ Circle P IB (𝓡 1)]
  [ContMDiffVectorBundle ∞ ℂ (AssociatedBundle Circle P ℂ) IB]
  {A : SmoothForm (IB.prod (𝓡 1)) (ManifoldTotalSpace Circle P) (EuclideanSpace ℝ (Fin 1)) 1}

/-- Multiplication by `i` on the line `P ×_{U(1)} ℂ`, abbreviated in this file. -/
local notation "𝐢" => fun x ↦
  ContinuousLinearEquiv.toContinuousLinearMap (Complex.smulIEquiv (AssociatedBundle Circle P ℂ x))

omit [IB.Boundaryless] [T2Space B] in
/-- Multiplication by `i` on `P ×_{U(1)} ℂ` descends from multiplication by `i` on `ℂ`. -/
private theorem continuousLinearMap_lsmul_I_eq :
    continuousLinearMap (P := P) (ContinuousLinearMap.lsmul ℝ ℂ Complex.I)
      (lsmul_apply_smul (G := Circle) ℝ Complex.I) = 𝐢 := by
  funext x
  ext w
  simp [continuousLinearMap_lsmul]

omit [IB.Boundaryless] in
/-- **The line of a circle bundle with connection is a Hermitian line**: for a connection form `A`
on `P`, the covariant derivative induced on `P ×_{U(1)} ℂ` is metric and multiplication by `i` is
skew-adjoint and parallel. -/
theorem isHermitianLine_covariantDerivative_circle (hA : PrincipalBundle.IsConnectionForm A) :
    (covariantDerivative (F := ℂ) A).IsHermitianLine 𝐢 := by
  rw [← continuousLinearMap_lsmul_I_eq]
  refine isHermitianLine_covariantDerivative (lsmul_apply_smul ℝ Complex.I)
    Complex.finrank_real_complex (fun a b ↦ ?_) (fun a ↦ ?_) hA
  · simpa only [ContinuousLinearMap.lsmul_apply, smul_eq_mul] using
      Complex.real_inner_I_mul_left a b
  · simpa only [ContinuousLinearMap.lsmul_apply, smul_eq_mul] using Complex.I_mul_I_mul a

/-- **The curvature form of the line of a circle bundle is the curvature of the connection**: if
`F_A = i F`, then the covariant derivative induced by `A` on `P ×_{U(1)} ℂ` has curvature
`R(a, b) = F(a, b) i`. -/
theorem lineCurvatureForm_covariantDerivative_circle (hA : PrincipalBundle.IsConnectionForm A) :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := ℂ) hA ⊤
    (covariantDerivative (F := ℂ) A).lineCurvatureForm 𝐢 = hA.circleCurvature.val := by
  rw [hA.circleCurvature_def, ← continuousLinearMap_lsmul_I_eq]
  refine lineCurvatureForm_covariantDerivative (lsmul_apply_smul ℝ Complex.I)
    Complex.finrank_real_complex (fun a b ↦ ?_) (fun a ↦ ?_) _ hA (fun ξ v ↦ ?_)
  · simpa only [ContinuousLinearMap.lsmul_apply, smul_eq_mul] using
      Complex.real_inner_I_mul_left a b
  · simpa only [ContinuousLinearMap.lsmul_apply, smul_eq_mul] using Complex.I_mul_I_mul a
  · -- `ξ_ℂ = Im (ι_* ξ) i` for the inclusion `ι : U(1) → ℂ`.
    rw [fundamentalLinearMap_circle_apply (ξ := (ξ : GroupLieAlgebra (𝓡 1) Circle))]
    exact (congrArg (· • v) (mvfderiv_coe_circle_eq_smul_I _)).trans ((smul_assoc _ _ _).trans
      (congrArg (· • (Complex.I • v))
        (ContinuousMonoidHom.groupLieAlgebraWeight_id_apply _).symm))

end TauCeti.AssociatedBundle

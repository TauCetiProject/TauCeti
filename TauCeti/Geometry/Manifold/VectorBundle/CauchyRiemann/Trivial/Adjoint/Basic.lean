/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Adjoint.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Trivial.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Adjoint.Difference
import TauCeti.Geometry.Manifold.VectorBundle.Trivial

/-!
# The formal adjoint of the Cauchy–Riemann operator on functions

For the flat connection on a trivial bundle, the formal adjoint of `∂bar` is the formal adjoint
of the connection on `(0,1)`-forms. Its formula has no correction from a difference of connections.
-/

public section

open Bundle CovariantDerivative
open scoped ContDiff Manifold

namespace TauCeti.SmoothAlmostComplexStructure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The Cauchy–Riemann operator on functions is the `(0,1)`-part of the flat connection, so
its zeroth-order difference from that operator vanishes. -/
theorem dbarFunction_difference_trivial_eq_zero {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] [FiniteDimensional ℝ F]
    (j : SmoothAlmostComplexStructure I M) (x : M) :
    (j.isRealCauchyRiemannOperator_dbarFunction (F := F)).difference
      (IsCovariantDerivativeOn.isRealCauchyRiemannOperator_zeroOnePart j
        (trivial (I := I) (M := M) F).isCovariantDerivativeOnUniv) x = 0 := by
  let cov := trivial (I := I) (M := M) F
  let hD := j.isRealCauchyRiemannOperator_dbarFunction (F := F)
  let hCov := cov.isCovariantDerivativeOnUniv.isRealCauchyRiemannOperator_zeroOnePart j
  ext v w
  have hσ : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun y : M ↦ TotalSpace.mk' F (E := Trivial M F) y v) x :=
    Trivial.mdifferentiableAt_section_iff.2 mdifferentiableAt_const
  rw [hD.difference_apply hCov hσ, j.dbarFunction_eq_zeroOnePart_trivial]
  simp [cov]

section FormalAdjoint

variable [FiniteDimensional ℝ E]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℝ F]

-- The real inner product on `F` is the one induced by its Hermitian inner product.
attribute [local instance] InnerProductSpace.complexToReal

/-- With the flat connection on a trivial bundle with Hermitian fibre `F`, the formal adjoint of
`∂bar` equals the negative metric trace of the induced covariant derivative of the one-form. -/
theorem formalAdjoint_dbarFunction (j : SmoothAlmostComplexStructure I M)
    (η : Π x : M, TangentSpace I x →L[ℝ] F) (x : M) :
    (j.isRealCauchyRiemannOperator_dbarFunction (F := F)).formalAdjoint
        (V := Trivial M F) (trivial F) η x =
      (trivial F).formalAdjoint (leviCivitaConnection I M) η x :=
  have hD := j.isRealCauchyRiemannOperator_dbarFunction (F := F)
  hD.formalAdjoint_eq_covariantDerivative_formalAdjoint_of_difference_eq_zero _ η x
    (j.dbarFunction_difference_trivial_eq_zero (F := F) x)

end FormalAdjoint

end TauCeti.SmoothAlmostComplexStructure

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Adjoint
public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Trivial.Basic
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

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- With the flat connection on a trivial bundle, the formal adjoint of `∂bar` equals the
negative metric trace of the induced covariant derivative of the one-form. -/
theorem formalAdjoint_dbarFunction (j : SmoothAlmostComplexStructure I M)
    (η : Π x : M, TangentSpace I x →L[ℝ] ℂ) (x : M) :
    (j.isRealCauchyRiemannOperator_dbarFunction (F := ℂ)).formalAdjoint
        (V := Trivial M ℂ) (trivial ℂ) η x =
      (trivial ℂ).formalAdjoint (leviCivitaConnection I M) η x := by
  let cov := trivial (I := I) (M := M) ℂ
  let hD := j.isRealCauchyRiemannOperator_dbarFunction (F := ℂ)
  let hCov := cov.isCovariantDerivativeOnUniv.isRealCauchyRiemannOperator_zeroOnePart j
  have hDifference : hD.difference hCov x = 0 := by
    ext v w
    have hσ : MDifferentiableAt I (I.prod 𝓘(ℝ, ℂ))
        (fun y : M ↦ TotalSpace.mk' ℂ (E := Trivial M ℂ) y v) x :=
      Trivial.mdifferentiableAt_section_iff.2 mdifferentiableAt_const
    rw [hD.difference_apply hCov hσ, j.dbarFunction_eq_zeroOnePart_trivial]
    simp [cov]
  refine ext_inner_right ℝ fun v ↦ ?_
  change inner ℝ (hD.formalAdjoint cov η x) v = _
  rw [hD.inner_formalAdjoint cov η x v]
  change _ + (η x).hilbertSchmidtInner (hD.difference hCov x v) = _
  rw [hDifference, zero_apply, ContinuousLinearMap.hilbertSchmidtInner_zero_right, add_zero]

end TauCeti.SmoothAlmostComplexStructure

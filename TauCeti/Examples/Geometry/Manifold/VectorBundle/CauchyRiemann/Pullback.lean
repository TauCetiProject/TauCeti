/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Pullback
public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Trivial.Basic

/-!
# Transport from the real plane to the complex line

The map sending a complex number to its pair of real coordinates is a pseudoholomorphic
diffeomorphism for the standard almost complex structures. Pullback takes the scalar
Cauchy–Riemann operator on the plane to a smooth complex linear Cauchy–Riemann operator
on the pullback of the trivial complex line. The pullback of the imaginary coordinate
covector evaluates to one on the tangent direction `i`.
-/

public section

noncomputable section

open Bundle Set TauCeti
open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace TauCeti.Examples.CauchyRiemannPullback

/-- The smooth identification of the complex line with its underlying real plane. -/
private abbrev complexToPlane := Complex.equivRealProdCLM.toDiffeomorph

private abbrev planeJ := SmoothAlmostComplexStructure.product ℝ
private abbrev complexJ := SmoothAlmostComplexStructure.ofComplexManifold ℂ ℂ
private abbrev line := Bundle.Trivial (ℝ × ℝ) ℂ
private abbrev pulledLine := ((complexToPlane : ℂ → ℝ × ℝ) *ᵖ line)

private theorem complexToPlane_pseudoholomorphic :
    IsPseudoholomorphic complexJ planeJ complexToPlane :=
  isPseudoholomorphic_equivRealProdCLM

/-- The constant form on the plane reading the second real coordinate as a complex number. -/
def secondCoordinate (y : ℝ × ℝ) :
    TangentSpace 𝓘(ℝ, ℝ × ℝ) y →L[ℝ] Bundle.Trivial (ℝ × ℝ) ℂ y :=
  Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)

example (x : ℂ) :
    formPullback 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) complexToPlane secondCoordinate x Complex.I = (1 : ℂ) := by
  have hderiv : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) complexToPlane x =
      (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ) :=
    ((Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ).hasMFDerivAt (x := x)).mfderiv
  have hi : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) complexToPlane x Complex.I = (0, 1) :=
    congrArg (fun A : ℂ →L[ℝ] ℝ × ℝ ↦ A Complex.I) hderiv
  refine (formPullback_apply secondCoordinate x Complex.I).trans ?_
  rw [hi]
  -- `secondCoordinate` reads the second real coordinate of the plane tangent vector.
  exact (by simp : (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)) ((0 : ℝ), (1 : ℝ)) = 1)

example :
    IsRealCauchyRiemannOperator (V := pulledLine) ℂ complexJ
        (complexToPlane.operatorPullback planeJ.dbarFunction) ∧
      IsComplexLinearOperator (V := pulledLine) ℂ
        (complexToPlane.operatorPullback planeJ.dbarFunction) ∧
      Nonempty (ContMDiffCovariantDerivativeOn (V := pulledLine) ℂ ∞
        (complexToPlane.operatorPullback planeJ.dbarFunction) univ) :=
  ⟨complexToPlane.isRealCauchyRiemannOperator_operatorPullback
      complexToPlane_pseudoholomorphic planeJ.isRealCauchyRiemannOperator_dbarFunction,
    complexToPlane.isComplexLinearOperator_operatorPullback
      planeJ.isComplexLinearOperator_dbarFunction,
    ⟨preimage_univ (f := complexToPlane) ▸
      complexToPlane.contMDiffCovariantDerivativeOn_operatorPullback (by simp) isOpen_univ
        (planeJ.contMDiffCovariantDerivativeOn_dbarFunction le_rfl)⟩⟩

end TauCeti.Examples.CauchyRiemannPullback

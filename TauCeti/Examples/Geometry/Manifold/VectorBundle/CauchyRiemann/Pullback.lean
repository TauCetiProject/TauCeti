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

noncomputable section

open Bundle Set TauCeti
open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace TauCeti.Examples.CauchyRiemannPullback

/-- The smooth identification of the complex line with its underlying real plane. -/
public def complexToPlane :
    ℂ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℝ × ℝ)⟯ (ℝ × ℝ) where
  toEquiv := Complex.equivRealProdCLM.toEquiv
  contMDiff_toFun := (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ).contMDiff
  contMDiff_invFun := (Complex.equivRealProdCLM.symm : (ℝ × ℝ) →L[ℝ] ℂ).contMDiff

private abbrev planeJ := SmoothAlmostComplexStructure.product ℝ
private abbrev complexJ := SmoothAlmostComplexStructure.ofComplexManifold ℂ ℂ
private abbrev line := Bundle.Trivial (ℝ × ℝ) ℂ
private abbrev pulledLine := ((complexToPlane : ℂ → ℝ × ℝ) *ᵖ line)

private theorem complexToPlane_pseudoholomorphic :
    IsPseudoholomorphic complexJ planeJ complexToPlane :=
  isPseudoholomorphic_equivRealProdCLM

private def secondCoordinate (y : ℝ × ℝ) : TangentSpace 𝓘(ℝ, ℝ × ℝ) y →L[ℝ] line y :=
  Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)

example (x : ℂ) :
    complexToPlane.formPullback secondCoordinate x Complex.I = (1 : ℂ) := by
  have hderiv : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) complexToPlane x =
      (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ) :=
    ((Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ).hasMFDerivAt (x := x)).mfderiv
  have hi : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) complexToPlane x Complex.I = (0, 1) :=
    congrArg (fun A : ℂ →L[ℝ] ℝ × ℝ ↦ A Complex.I) hderiv
  refine (complexToPlane.formPullback_apply secondCoordinate x Complex.I).trans ?_
  refine (congrArg (secondCoordinate (complexToPlane x)) hi).trans ?_
  have hread : (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)) (0, 1) = 1 := by
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
      Complex.ofRealCLM_apply, Complex.ofReal_one]
  exact hread

example :
    IsRealCauchyRiemannOperator (V := pulledLine) ℂ complexJ
        (complexToPlane.pullbackCauchyRiemannOperator planeJ.dbarFunction) ∧
      IsComplexLinearOperator (V := pulledLine) ℂ
        (complexToPlane.pullbackCauchyRiemannOperator planeJ.dbarFunction) ∧
      Nonempty (ContMDiffCovariantDerivativeOn (V := pulledLine) ℂ ∞
        (complexToPlane.pullbackCauchyRiemannOperator planeJ.dbarFunction) univ) :=
  ⟨complexToPlane.isRealCauchyRiemannOperator_pullbackCauchyRiemannOperator
      complexToPlane_pseudoholomorphic planeJ.isRealCauchyRiemannOperator_dbarFunction,
    complexToPlane.isComplexLinearOperator_pullbackCauchyRiemannOperator
      planeJ.isComplexLinearOperator_dbarFunction,
    ⟨complexToPlane.contMDiffCovariantDerivativeOn_pullbackCauchyRiemannOperator (by simp)
      (planeJ.contMDiffCovariantDerivativeOn_dbarFunction le_rfl)⟩⟩

end TauCeti.Examples.CauchyRiemannPullback

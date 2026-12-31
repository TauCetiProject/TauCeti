/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveMap.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ZeroLocus
import TauCeti.RingTheory.GradedAlgebra.HomogeneousLocalization.Quotient

/-!
# Equations of projective maps factoring through a homogeneous quotient

If a projective map defined by generating sections factors through a homogeneous quotient,
every polynomial in the ideal vanishes on the section ratios in each frame.
Pullback of degree-zero fractions detects these equations even on nonreduced test schemes.
-/

public section

open CategoryTheory AlgebraicGeometry

universe u v

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

attribute [local instance] MvPolynomial.gradedAlgebra

variable {X : Scheme.{max u v}} {I : Type v} {R : Type (max u v)} [CommRing R]

/-- If the projective map of generating sections factors through `Proj` of a homogeneous
quotient, each member of the ideal evaluates to zero on every frame chart. -/
theorem coordinateRingHom_eq_zero_of_comp_projι_eq (L : InvertibleSheaf X)
    (s : I → Γ(L.obj, ⊤)) (c : R →+* Γ(X, ⊤))
    (hcover : ⨆ i, L.obj.nonvanishingLocus (s i) = ⊤)
    {J : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule I R)}
    {f : X ⟶ Proj J.quotientGrading}
    (hf : f ≫ J.projι = L.projectiveMap s c hcover)
    {p : MvPolynomial I R} (hpJ : p ∈ J.toIdeal) (i : I) :
    L.coordinateRingHom s c i p = 0 := by
  let U := L.obj.nonvanishingLocus (s i)
  let V := Proj.basicOpen (MvPolynomial.homogeneousSubmodule I R) (MvPolynomial.X i)
  let a := MvPolynomial.aeval (TauCeti.MvPolynomial.awayXRatio (R := R) i) p
  rw [J.projι_def] at hf
  have hV := Proj.map_preimage_basicOpen J.quotientGradingMk
    (HomogeneousIdeal.irrelevant_le_map_of_surjective _ J.quotientGradingMk_surjective)
    (MvPolynomial.X i)
  have hU : U ≤ f ⁻¹ᵁ
      Proj.basicOpen J.quotientGrading (J.quotientGradingMk (MvPolynomial.X i)) := by
    rw [← hV, ← Scheme.Hom.comp_preimage, hf]
    exact (L.projectiveMap_preimage_basicOpen s c hcover i).ge
  have hcomp := Scheme.Hom.appLE_comp_appLE f _ V _ U hV.ge hU
  rw [Scheme.Hom.congr_appLE _ hf _ _ _ (L.projectiveMap_preimage_basicOpen s c hcover i).ge]
    at hcomp
  -- On the frame chart the denominator evaluates to one.
  apply (ConcreteCategory.bijective_of_isIso U.topIso.hom).injective
  rw [map_zero, ← DFunLike.congr_fun (RingHom.lift_comp_aeval_awayXRatio _
    i (L.coordinateRingHom_X_self s c i)) p, RingHom.comp_apply]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [← L.projectiveMap_appLE_awayToSection s c hcover i a, ← hcomp, CommRingCat.comp_apply]
  rw [← CommRingCat.comp_apply (Proj.awayToSection _ _),
    Proj.awayToSection_comp_appLE _ _ (MvPolynomial.X_mem_homogeneousSubmodule i)]
  rw [CommRingCat.comp_apply, CommRingCat.ofHom_apply,
    J.map_quotientGradingMk_aeval_awayXRatio_eq_zero hpJ i, map_zero, map_zero]

end TauCeti.AlgebraicGeometry.InvertibleSheaf

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.LinearSystem
public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveMap.Pencil

/-!
# Pencils through an effective Cartier divisor

If `H¹(X, 𝒪_X) = 0` and an effective Cartier divisor `D` has trivial normal bundle,
there is a morphism to the projective line over the base with scheme-theoretic fibre
`D` over `[0:1]`.
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry TopologicalSpace

universe u v

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

open _root_.AlgebraicGeometry.Scheme.Modules _root_.TauCeti.AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (L : InvertibleSheaf X)

variable {I : X.IdealSheafData}

attribute [local instance] MvPolynomial.gradedAlgebra

/-- A trivial normal bundle and vanishing first structure-sheaf cohomology yield
a morphism to the relative projective line pulling the first coordinate hyperplane
back to the prescribed divisor scheme-theoretically. -/
theorem exists_projectiveMap_of_mk_pullback_eq_one
    (hI : I.IsEffectiveCartier)
    (hL : LineBundleClass.mk hI.toInvertibleSheaf = (LineBundleClass.mk L)⁻¹)
    (hvan : Subsingleton (Cohomology (𝟙_ X.Modules) 1))
    (h : LineBundleClass.mk ((pullback I.subschemeι).obj L) = 1)
    {R : Type u} [CommRing R] (f : X ⟶ Spec (.of R)) :
    ∃ (s : ULift.{u} (Fin 2) → Γ(L.obj, ⊤))
      (hc : ⨆ j, L.obj.nonvanishingLocus (s j) = ⊤),
      L.projectiveMap s ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop).hom hc ≫
        Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin 2)) R) = f ∧
      (Proj.coordinatePoint (R := R) (ULift.up 1 : ULift.{u} (Fin 2))).ker.comap
        (L.projectiveMap s ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop).hom hc) = I := by
  obtain ⟨u, z, hu, hz⟩ :=
    (L.mk_pullback_eq_one_iff_exists_zeroIdealSheaf_eq_and_sup_eq_top hI hL hvan).mp h
  exact L.exists_projectiveMap_of_sup_nonvanishingLocus_eq_top hu hz f

end TauCeti.AlgebraicGeometry.InvertibleSheaf

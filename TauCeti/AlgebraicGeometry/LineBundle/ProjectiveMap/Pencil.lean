/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.CoordinatePoint

/-!
# Pencils of sections of a line bundle

A base-point-free pair of sections defines a morphism to the projective line.
Its scheme-theoretic fibre over the second coordinate section of the base
is the zero scheme of the first member of the pair.
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

attribute [local instance] MvPolynomial.gradedAlgebra

variable {X : Scheme.{u}} (L : InvertibleSheaf X)

variable {u z : Γ(L.obj, ⊤)} (hz : L.obj.nonvanishingLocus u ⊔ L.obj.nonvanishingLocus z = ⊤)

include hz in
/-- The nonvanishing loci of the two sections defining the pencil cover the scheme. -/
theorem iSup_nonvanishingLocus_pair_eq_top :
    ⨆ j : ULift.{u} (Fin 2), L.obj.nonvanishingLocus (![u, z] j.down) = ⊤ := by
  let s : ULift.{u} (Fin 2) → Γ(L.obj, ⊤) := fun j ↦ ![u, z] j.down
  refine top_unique (hz.ge.trans (sup_le ?_ ?_))
  · simpa [s] using le_iSup (fun j ↦ L.obj.nonvanishingLocus (s j)) (ULift.up 0)
  · simpa [s] using le_iSup (fun j ↦ L.obj.nonvanishingLocus (s j)) (ULift.up 1)

variable {R : Type u} [CommRing R] (f : X ⟶ Spec (.of R))

/-- The pencil determined by two generating sections is a morphism over the base. -/
@[reassoc]
theorem projectiveMap_pair_toSpecCoeff :
    L.projectiveMap (fun j : ULift.{u} (Fin 2) ↦ ![u, z] j.down)
      ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop).hom (L.iSup_nonvanishingLocus_pair_eq_top hz) ≫
        Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin 2)) R) = f :=
  L.projectiveMap_appTop_toSpecCoeff _ _ f

/-- The fibre of the pencil over `[0:1]` is the zero scheme of the first section. -/
theorem comap_ker_coordinatePoint_one_projectiveMap_pair :
    (Proj.coordinatePoint (R := R) (ULift.up 1 : ULift.{u} (Fin 2))).ker.comap
      (L.projectiveMap (fun j : ULift.{u} (Fin 2) ↦ ![u, z] j.down)
        ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop).hom (L.iSup_nonvanishingLocus_pair_eq_top hz)) =
          L.zeroIdealSheaf u := by
  rw [Proj.ker_coordinatePoint_one, comap_zeroIdealSheaf_projectiveMap_coordinate]
  simp

end TauCeti.AlgebraicGeometry.InvertibleSheaf

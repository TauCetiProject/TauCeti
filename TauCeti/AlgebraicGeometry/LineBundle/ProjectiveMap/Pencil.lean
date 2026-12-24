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

/-- The pencil `[u:z]` has the zero scheme of `u` as its fibre over `[0:1]`. -/
theorem exists_projectiveMap_of_sup_eq_top (u z : Γ(L.obj, ⊤))
    (hz : L.obj.nonvanishingLocus u ⊔ L.obj.nonvanishingLocus z = ⊤)
    {R : Type u} [CommRing R] (f : X ⟶ Spec (.of R)) :
    let s : ULift.{u} (Fin 2) → Γ(L.obj, ⊤) := fun j ↦ ![u, z] j.down
    ∃ hc : ⨆ j, L.obj.nonvanishingLocus (s j) = ⊤,
      L.projectiveMap s ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop).hom hc ≫
        Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin 2)) R) = f ∧
      (Proj.coordinatePoint (R := R) (ULift.up 1 : ULift.{u} (Fin 2))).ker.comap
        (L.projectiveMap s ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop).hom hc) =
          L.zeroIdealSheaf u := by
  intro s
  have hc : ⨆ j, L.obj.nonvanishingLocus (s j) = ⊤ := by
    refine top_unique (hz.ge.trans (sup_le ?_ ?_))
    · simpa [s] using le_iSup (fun j ↦ L.obj.nonvanishingLocus (s j)) (ULift.up 0)
    · simpa [s] using le_iSup (fun j ↦ L.obj.nonvanishingLocus (s j)) (ULift.up 1)
  refine ⟨hc, L.projectiveMap_appTop_toSpecCoeff s hc f, ?_⟩
  rw [Proj.ker_coordinatePoint_one, comap_zeroIdealSheaf_projectiveMap_coordinate]
  simp [s]

end TauCeti.AlgebraicGeometry.InvertibleSheaf

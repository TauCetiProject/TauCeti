/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
import TauCeti.Order.CompleteLattice.Basic

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.Coordinate.Point

/-!
# Pencils of sections of a line bundle

A base-point-free pair of sections defines a morphism to the projective line.
Its scheme-theoretic fibre over the coordinate point `[0:1]` (cut out by the first
coordinate) is the zero scheme of the first member of the pair.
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
  rw [iSup_ulift, TauCeti.iSup_fin_succ, iSup_unique]
  simpa using hz

variable {R : Type u} [CommRing R]

/-- The fibre of the pencil over `[0:1]` is the zero scheme of the first section. -/
@[simp] theorem comap_ker_coordinatePoint_one_projectiveMap_pair
    (s : ULift.{u} (Fin 2) → Γ(L.obj, ⊤)) (c : R →+* Γ(X, ⊤))
    (hc : ⨆ j, L.obj.nonvanishingLocus (s j) = ⊤) :
    (Proj.coordinatePoint (R := R) (ULift.up 1 : ULift.{u} (Fin 2))).ker.comap
      (L.projectiveMap s c hc) = L.zeroIdealSheaf (s ⟨0⟩) := by
  rw [Proj.ker_coordinatePoint_one, comap_zeroIdealSheaf_projectiveMap_coordinate]

/-- A base-point-free pair gives a pencil over the base whose fibre at `[0:1]` is the
zero scheme of its first section. -/
theorem exists_projectiveMap_of_sup_nonvanishingLocus_eq_top
    {I : X.IdealSheafData} (hu : L.zeroIdealSheaf u = I)
    (h : L.obj.nonvanishingLocus u ⊔ L.obj.nonvanishingLocus z = ⊤)
    (f : X ⟶ Spec (.of R)) :
    ∃ (s : ULift.{u} (Fin 2) → Γ(L.obj, ⊤))
      (hc : ⨆ j, L.obj.nonvanishingLocus (s j) = ⊤),
      L.projectiveMap s ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop).hom hc ≫
        Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin 2)) R) = f ∧
      (Proj.coordinatePoint (R := R) (ULift.up 1 : ULift.{u} (Fin 2))).ker.comap
        (L.projectiveMap s ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop).hom hc) = I := by
  refine ⟨fun j ↦ ![u, z] j.down, L.iSup_nonvanishingLocus_pair_eq_top h,
    L.projectiveMap_appTop_toSpecCoeff _ _ f, ?_⟩
  rw [L.comap_ker_coordinatePoint_one_projectiveMap_pair, Matrix.cons_val_zero, hu]

end TauCeti.AlgebraicGeometry.InvertibleSheaf

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import TauCeti.AlgebraicGeometry.DeformationToNormalCone.Basic
import TauCeti.AlgebraicGeometry.AffineSpace.Flat
import TauCeti.RingTheory.ReesAlgebra.Extended.Flat

/-!
# Flatness of the deformation space of a closed subscheme over the affine line

Let `I` be an ideal sheaf on a scheme `Y` over a field `k`. This file shows that the deformation
space of `I` is flat over the affine line over `k`, by the morphism whose coordinate is the
parameter `t⁻¹`.

## Main declarations

* `AlgebraicGeometry.Scheme.IdealSheafData.flat_deformationSpaceToAffineLine_map`: flatness over the
  affine line over `k`.

## References

* W. Fulton, *Intersection Theory*, 2nd ed., Chapter 5.
-/

public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

noncomputable section

/-- **Flatness of the deformation space.** For a scheme `Y` over a field `k`, the deformation space
of an ideal sheaf on `Y` is flat over the affine line over `k`. -/
theorem flat_deformationSpaceToAffineLine_map {Y : Scheme.{u}} (I : Y.IdealSheafData) {k : Type u}
    [Field k] (f : Y ⟶ Spec (.of k)) :
    Flat (I.deformationSpaceToAffineLine ≫ AffineSpace.map (ULift.{u} Unit) f) := by
  -- Given by hand, since instance search finds this instance but fails to unify it with the goal.
  have : IsZariskiLocalAtSource @Flat.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.Flat)
  refine (IsZariskiLocalAtSource.iff_of_openCover (P := @Flat) I.deformationSpaceCover).mpr
    fun (U : Y.AffineZariskiSite) ↦ ?_
  let A := (I.idealOn U).extendedReesAlgebra
  -- The structure of an algebra over `k` on the functions on `U`.
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (U.property.fromSpec ≫ f)
  let : Algebra k Γ(Y, U.toOpens) := φ.hom.toAlgebra
  have h : I.deformationSpaceChart U ≫
      I.deformationSpaceToAffineLine ≫ AffineSpace.map (ULift.{u} Unit) f =
        AffineSpace.homOfAlgebra k fun _ : ULift.{u} Unit ↦
          (Ideal.extendedReesAlgebra.tInv (I.idealOn U) : A) := by
    have hk : algebraMap k A = (algebraMap Γ(Y, U.toOpens) A).comp φ.hom :=
      IsScalarTower.algebraMap_eq k Γ(Y, U.toOpens) A
    rw [AffineSpace.homOfAlgebra_eq_homOfVector]
    refine AffineSpace.hom_ext ?_ fun i ↦ ?_
    · rw [AffineSpace.homOfVector_over, Category.assoc, Category.assoc, AffineSpace.map_over,
        deformationSpaceToAffineLine_over_assoc, deformationSpaceChart_toBase_assoc, ← hφ,
        ← Spec.map_comp, hk, CommRingCat.ofHom_comp, CommRingCat.ofHom_hom]
    · rw [AffineSpace.homOfVector_appTop_coord, Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop,
        ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, AffineSpace.map_appTop_coord,
        deformationSpaceToAffineLine_appTop_coord, deformationSpaceChart_appTop_parameter,
        Function.comp_apply]
  -- Stated for the chart, since the source of the member of the cover is the spectrum of the
  -- extended Rees algebra only after unfolding `deformationSpaceCover`, which `rw [h]` does not do.
  suffices hU : Flat (I.deformationSpaceChart U ≫
      I.deformationSpaceToAffineLine ≫ AffineSpace.map (ULift.{u} Unit) f) by
    rw [deformationSpaceCover_f]
    exact hU
  rw [h, AffineSpace.flat_homOfAlgebra_const_iff]
  convert Ideal.extendedReesAlgebra.flat_aevalTInv_comp_mapRingHom (I.idealOn U) k using 1
  refine Polynomial.ringHom_ext (fun r ↦ ?_) ?_
  · simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_C, RingHom.comp_apply,
      Polynomial.coe_mapRingHom, Polynomial.map_C]
    exact ((Ideal.extendedReesAlgebra.aevalTInv (I.idealOn U)).commutes _).symm
  · simp

end

end AlgebraicGeometry.Scheme.IdealSheafData

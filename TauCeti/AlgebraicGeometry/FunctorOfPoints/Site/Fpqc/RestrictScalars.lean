/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.CoverLifting
public import TauCeti.Algebra.Category.CommAlgCat.RestrictScalars
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Site.Fpqc.Basic
import TauCeti.Algebra.Category.CommAlgCat.ConnectedColimits

/-!
# Restriction of scalars and the fpqc topology on affine test objects

Let `f : k → K` be a homomorphism of commutative rings. Restriction of scalars makes every
commutative `K`-algebra a commutative `k`-algebra. On affine schemes this is the functor from
affine schemes over `Spec K` to affine schemes over `Spec k` that composes the structure morphism
with `Spec K ⟶ Spec k`. An fpqc cover does not depend on the base, so this functor is continuous
and cocontinuous for the fpqc topologies `TauCeti.CommAlgCat.fpqcTopology`. In particular, an fpqc
sheaf on commutative `k`-algebras restricts to an fpqc sheaf on commutative `K`-algebras, and this
restriction commutes with fpqc sheafification.

## Main results

* `TauCeti.CommAlgCat.isContinuous_restrictScalars_op`: restriction of scalars is continuous.
* `TauCeti.CommAlgCat.isCocontinuous_restrictScalars_op`: restriction of scalars is cocontinuous.
-/

public section

open CategoryTheory Limits Opposite

universe u

namespace TauCeti.CommAlgCat

variable {k K : Type u} [CommRing k] [CommRing K] (f : k →+* K)

/-- Restriction of scalars sends fpqc covering families to fpqc covering families. -/
theorem fpqcPrecoverage_le_comap_restrictScalars_op :
    fpqcPrecoverage K ≤ (fpqcPrecoverage k).comap (_root_.CommAlgCat.restrictScalars.{u} f).op := by
  intro X S hS
  obtain ⟨hflat, n, B, g, hg, hff⟩ := mem_fpqcPrecoverage_iff.mp hS
  refine mem_fpqcPrecoverage_iff.mpr ⟨?_, n,
    fun j ↦ (_root_.CommAlgCat.restrictScalars f).obj (B j),
    fun j ↦ (_root_.CommAlgCat.restrictScalars f).map (g j), fun j ↦ ⟨hg j⟩, hff⟩
  rintro _ _ ⟨hh⟩
  exact hflat hh

/-- Restriction of scalars along `f : k → K` is continuous for the fpqc topologies: an fpqc sheaf
on commutative `k`-algebras restricts to an fpqc sheaf on commutative `K`-algebras. -/
instance isContinuous_restrictScalars_op :
    (_root_.CommAlgCat.restrictScalars.{u} f).op.IsContinuous
      (fpqcTopology K) (fpqcTopology k) := by
  have : PreservesLimitsOfShape WalkingCospan (_root_.CommAlgCat.restrictScalars.{u} f).op :=
    preservesLimitsOfShape_op _ _
  rw [fpqcTopology_def, fpqcTopology_def]
  exact Functor.isContinuous_toGrothendieck_of_pullbacksPreservedBy _ _ _
    (fpqcPrecoverage_le_comap_restrictScalars_op f)

/-- Restriction of scalars along `f : k → K` is cocontinuous for the fpqc topologies: an fpqc cover
of a `K`-algebra by `k`-algebras is a cover by `K`-algebras. -/
instance isCocontinuous_restrictScalars_op :
    (_root_.CommAlgCat.restrictScalars.{u} f).op.IsCocontinuous
      (fpqcTopology K) (fpqcTopology k) where
  cover_lift {X S} hS := by
    obtain ⟨A⟩ := X
    obtain ⟨n, B, g, hff, hS⟩ := mem_fpqcTopology_iff.mp hS
    -- Each member `g j : A ⟶ B j` of the cover makes `B j` a `K`-algebra through `A`.
    let φ (j : Fin n) : K →+* B j := (g j).hom.toRingHom.comp (algebraMap K A)
    let B' (j : Fin n) : CommAlgCat.{u} K := letI := (φ j).toAlgebra; .of K (B j)
    let g' (j : Fin n) : A ⟶ B' j :=
      letI := (φ j).toAlgebra
      _root_.CommAlgCat.ofHom { (g j).hom.toRingHom with commutes' := fun _ ↦ rfl }
    refine mem_fpqcTopology_iff.mpr ⟨n, B', g', hff, fun j ↦ ?_⟩
    have hφ : (φ j).comp f = algebraMap k (B j) := (g j).hom.comp_algebraMap
    have h : (_root_.CommAlgCat.restrictScalars f).map (g' j) =
        g j ≫ (_root_.CommAlgCat.isoRestrictScalarsObjOfHom f (B j) (φ j) hφ).hom :=
      ConcreteCategory.hom_ext _ _ fun a ↦
        (_root_.CommAlgCat.isoRestrictScalarsObjOfHom_hom_hom_apply f (B j) (φ j) hφ
          ((g j).hom a)).symm
    have h' : S ((_root_.CommAlgCat.restrictScalars f).map (g' j)).op := by
      rw [h, op_comp]
      exact S.downward_closed (hS j) _
    exact h'

end TauCeti.CommAlgCat

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.GroupLaw
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.CyclicSubgroup.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.Hom.Pointed
import TauCeti.AlgebraicGeometry.GroupScheme.ClosedSubgroup.BaseChange
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import TauCeti.AlgebraicGeometry.IdealSheaf.Section
import TauCeti.AlgebraicGeometry.IdealSheaf.SubschemeMap

/-!
# The kernel of a pointed morphism of elliptic curves

Let `φ : E ⟶ E'` be a morphism of elliptic curves over a scheme `S` which carries the zero section
to the zero section. By Katz–Mazur 2.5.1 it is a homomorphism. This file studies its kernel as a
closed subscheme of `E`: the inverse image `E'.zero.ker.comap φ` of the zero section of `E'`.

## Main results

* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.exists_grpObj_isMonHom_comap_ker_zero`: the kernel is
  a subgroup scheme of `E`.
* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.comap_ker_zero_subschemeι_comp_structureMap_mem`: the
  kernel has over `S` every property of morphisms stable under base change which `φ` has.
* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.comap_comap_ker_zero_of_isPullback`: the kernel
  commutes with base change.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Mathematics Studies
  108, Princeton University Press, 1985, Theorem 2.5.1.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry MonObj
open Scheme.IdealSheafData

universe u

namespace TauCeti.AlgebraicGeometry.EllipticCurveGeom

variable {S : Scheme.{u}} {E E' : EllipticCurveGeom S} {φ : E.carrier ⟶ E'.carrier}
  (hφ : φ ≫ E'.structureMap = E.structureMap)

include hφ

/-- **The kernel of a pointed morphism of elliptic curves is a subgroup scheme.** -/
theorem exists_grpObj_isMonHom_comap_ker_zero (h0 : E.zero ≫ φ = E'.zero) :
    ∃ _ : GrpObj (Over.mk ((E'.zero.ker.comap φ).subschemeι ≫ E.structureMap)),
      IsMonHom (Over.homMk (E'.zero.ker.comap φ).subschemeι :
        Over.mk ((E'.zero.ker.comap φ).subschemeι ≫ E.structureMap) ⟶
          Over.mk E.structureMap) := by
  -- it is the inverse image of the zero section, a subgroup scheme, under a homomorphism
  refine GroupScheme.exists_grpObj_isMonHom_comap (f := 𝟙 S) (G := Over.mk E'.structureMap)
    (G' := Over.mk E.structureMap) (hφ.trans (Category.comp_id _).symm) ?_ E'.zero.ker
    (isCyclicSubgroup_one_iff.mpr rfl).exists_grpObj_isMonHom
  simpa only [mul_left, Over.mk_hom] using addition_comp_of_mapsZero hφ h0

/-- The structure morphism of the kernel of a morphism `φ : E ⟶ E'` over `S` has every property of
morphisms stable under base change which `φ` has: it is the base change of `φ` along the zero
section of `E'`. -/
theorem comap_ker_zero_subschemeι_comp_structureMap_mem {W : MorphismProperty Scheme.{u}}
    [W.IsStableUnderBaseChange] (hW : W φ) :
    W ((E'.zero.ker.comap φ).subschemeι ≫ E.structureMap) := by
  have := E'.zero.isIso_ker_subschemeι_comp E'.zero_comp
  have hι : (E'.zero.ker.comap φ).subschemeι ≫ E.structureMap =
      subschemeMap _ _ _ (E'.zero.ker.le_map_comap φ) ≫ E'.zero.ker.subschemeι ≫
        E'.structureMap := by
    rw [subschemeMap_subschemeι_assoc, hφ]
  rw [hι]
  exact (W.cancel_right_of_respectsIso _ _).mpr
    (W.of_isPullback (E'.zero.ker.isPullback_comap_subschemeι φ) hW)

omit hφ in
/-- **The kernel of a morphism of elliptic curves commutes with base change.** Let `g₁ : E₁ ⟶ E` and
`g : E₁' ⟶ E'` be morphisms of elliptic curves over `f : T ⟶ S`, the second forming a pullback
square and carrying the zero section to the zero section, and let `φ₁ : E₁ ⟶ E₁'` lie over
`φ : E ⟶ E'`. Then the inverse image of the kernel of `φ` in `E₁` is the kernel of `φ₁`. -/
theorem comap_comap_ker_zero_of_isPullback {T : Scheme.{u}} {E₁ E₁' : EllipticCurveGeom T}
    {φ₁ : E₁.carrier ⟶ E₁'.carrier} {g₁ : E₁.carrier ⟶ E.carrier} {g : E₁'.carrier ⟶ E'.carrier}
    {f : T ⟶ S} (hg : IsPullback g E₁'.structureMap E'.structureMap f)
    (h0 : E₁'.zero ≫ g = f ≫ E'.zero) (h : g₁ ≫ φ = φ₁ ≫ g) :
    (E'.zero.ker.comap φ).comap g₁ = E₁'.zero.ker.comap φ₁ := by
  rw [hg.ker_eq_comap_of_comp_eq_id E'.zero_comp E₁'.zero_comp h0, ← comap_comp, ← comap_comp, h]

end TauCeti.AlgebraicGeometry.EllipticCurveGeom

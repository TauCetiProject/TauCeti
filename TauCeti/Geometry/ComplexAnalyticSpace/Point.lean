/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.ComplexAnalyticSpace.Basic
public import Mathlib.Algebra.Field.ULift

import TauCeti.AlgebraicGeometry.StructureSheaf.Stalk.Basic

/-!
# The points of a complex analytic space as morphisms from `Spec ℂ`

`Spec ℂ` is a complex analytic space: it is the local model of the zero ideal on `ℂ⁰`. This file
shows that the points of a complex analytic space `X` are the morphisms from `Spec ℂ` to `X`, a
morphism corresponding to its image. This holds for nonreduced `X` too, since a morphism from
`Spec ℂ` does not see nilpotents.

A morphism is determined by its image for any locally ringed space over `Spec ℂ`
(`AlgebraicGeometry.LocallyRingedSpace.over_hom_ext_of_base_eq`). That every point is an image uses
the local models: a zero `z` of the ideal `J` gives the constant analytic map from `ℂ⁰` with value
`z`, which pulls `J` back to zero.

As elsewhere, `ℂ` is replaced by its lift to the universe of the spaces.

## Main definitions

* `TauCeti.ComplexAnalyticSpace.point`: `Spec ℂ` as a complex analytic space.
* `TauCeti.ComplexAnalyticSpace.pointIso`: the isomorphism of this analytic space with the scheme
  `Spec ℂ`, as locally ringed spaces over `Spec ℂ`.
* `TauCeti.ComplexAnalyticSpace.pointHomEquiv`: the bijection between the morphisms from `Spec ℂ`
  to `X` and the points of `X`.

## Main results

* `TauCeti.ComplexAnalyticSpace.bijective_comp_pointIso_hom`: `Spec ℂ` is its own analytification.
* `TauCeti.ComplexAnalyticSpace.pointHomEquiv_symm_map`: the bijection is natural in `X`.
-/

public noncomputable section

universe u

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry
open scoped Manifold ContDiff

namespace TauCeti

open AlgebraicGeometry.LocallyRingedSpace AlgebraicGeometry.LocallyRingedSpace.Hom

/-! ### `Spec ℂ` as a complex analytic space -/

/-- The local model of the zero ideal on `ℂ⁰`. -/
private abbrev pointModel : Over (Spec (CommRingCat.of (ULift.{u} ℂ))).toLocallyRingedSpace :=
  closedAnalyticSubspace.toOver.{u} (⊥ : Ideal ((holomorphicStructureSheaf 𝓘(ℂ, Fin 0 → ℂ)
    (⊤ : Opens (Fin 0 → ℂ))).presheaf.obj (op ⊤)))

/-- The only point of `ℂ⁰`, as a point of the local model. -/
private def pointModelPoint : pointModel.{u}.left :=
  ULift.up ⟨⟨0, trivial⟩, by simp⟩

private instance : Unique pointModel.{u}.left where
  default := pointModelPoint
  uniq _ := ULift.ext (Subtype.ext (Subtype.ext (Subsingleton.elim _ _)))

private theorem constantGerm_pointModel_bijective (z : pointModel.{u}.left) :
    Function.Bijective (constantGerm pointModel.{u}.hom z) := by
  refine ⟨(constantGerm pointModel.{u}.hom z).injective, fun t ↦ ?_⟩
  obtain ⟨z⟩ := z
  let e := closedAnalyticSubspace.toOverStalkEquiv.{u} _ z
  obtain ⟨g, hg⟩ := Ideal.Quotient.mk_surjective (e t)
  obtain ⟨U, hz, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq _ g
  refine ⟨ULift.up (s ⟨z.val, hz⟩), e.injective ?_⟩
  refine (closedAnalyticSubspace.toOverStalkEquiv_constantGerm z _).trans (Eq.trans ?_ hg)
  refine congrArg _ (TopCat.Presheaf.germ_ext _ U hz (homOfLE le_top) (𝟙 U) ?_)
  refine holomorphicStructureSheaf.ext fun x ↦ ?_
  rw [Subsingleton.elim x ⟨z.val, hz⟩]
  exact (holomorphicStructureSheaf.map_apply _ _ _).trans
    ((holomorphicStructureSheaf.algebraMap_apply _ _ _).trans
      (holomorphicStructureSheaf.map_apply (𝟙 _) s ⟨z.val, hz⟩).symm)

private instance isIso_pointModel_hom : IsIso pointModel.{u}.hom := by
  have : Unique (Spec (CommRingCat.of (ULift.{u} ℂ))).toLocallyRingedSpace :=
    inferInstanceAs (Unique (PrimeSpectrum (ULift.{u} ℂ)))
  let e : pointModel.{u}.left ≃ₜ (Spec (CommRingCat.of (ULift.{u} ℂ))).toLocallyRingedSpace :=
    Homeomorph.homeomorphOfUnique _ _
  have (z : pointModel.{u}.left) : IsIso (pointModel.{u}.hom.stalkMap z) := by
    have h := constantGerm_pointModel_bijective z
    rw [coe_constantGerm] at h
    exact (ConcreteCategory.isIso_iff_bijective _).mpr ((Function.Bijective.of_comp_iff _
      (TauCeti.AlgebraicGeometry.StructureSheaf.toStalk_bijective _)).mp h)
  have hbase : (pointModel.{u}.hom.base : _ → _) = e :=
    funext fun _ ↦ Subsingleton.elim _ _
  have := LocallyRingedSpace.IsOpenImmersion.of_stalk_iso pointModel.{u}.hom
    (by rw [hbase]; exact e.isOpenEmbedding)
  have : Epi pointModel.{u}.hom.base := by
    rw [TopCat.epi_iff_surjective, hbase]
    exact e.surjective
  exact LocallyRingedSpace.IsOpenImmersion.to_iso _

/-- The local model of the zero ideal on `ℂ⁰` is `Spec ℂ`. -/
private def pointModelIso : pointModel.{u} ≅
    Over.mk (𝟙 (Spec (CommRingCat.of (ULift.{u} ℂ))).toLocallyRingedSpace) :=
  Over.isoMk (asIso pointModel.{u}.hom)

private theorem pointModelIso_hom_left : pointModelIso.{u}.hom.left = pointModel.{u}.hom :=
  Over.isoMk_hom_left _ _

/-- `Spec ℂ` satisfies the local-model condition: it is the local model of the zero ideal on
`ℂ⁰`. -/
theorem isComplexAnalyticSpace_id : IsComplexAnalyticSpace.{u}
    (Over.mk (𝟙 (Spec (CommRingCat.of (ULift.{u} ℂ))).toLocallyRingedSpace)) :=
  (isComplexAnalyticSpace_iff_exists_isOpenImmersion _).mpr fun _ ↦
    ⟨0, ⊤, ⊥, Submodule.fg_bot, pointModelIso.hom, by
      rw [pointModelIso_hom_left]
      exact (inferInstance : LocallyRingedSpace.IsOpenImmersion pointModel.{u}.hom),
      pointModelPoint, Subsingleton.elim (α := PrimeSpectrum (ULift.{u} ℂ)) _ _⟩

namespace ComplexAnalyticSpace

/-- **`Spec ℂ` as a complex analytic space.** It is the local model of the zero ideal on `ℂ⁰`. -/
@[expose] def point : ComplexAnalyticSpace.{u} :=
  ⟨Over.mk (𝟙 (Spec (CommRingCat.of (ULift.{u} ℂ))).toLocallyRingedSpace),
    isComplexAnalyticSpace_id⟩

/-- The structure morphism of the analytic space `Spec ℂ` is that of the scheme `Spec ℂ` over
itself. -/
theorem point_obj_hom :
    point.{u}.obj.hom = Scheme.Hom.toLRSHom (𝟙 (Spec (CommRingCat.of (ULift.{u} ℂ)))) :=
  -- The identity morphism of a scheme is by definition that of its locally ringed space.
  (rfl)

/-- The analytic space `Spec ℂ` is the scheme `Spec ℂ`, as a locally ringed space over itself. -/
def pointIso : (point.{u}).obj ≅
    Over.mk (Scheme.Hom.toLRSHom (𝟙 (Spec (CommRingCat.of (ULift.{u} ℂ))))) :=
  Over.isoMk (Iso.refl _) ((Category.id_comp _).trans point_obj_hom.symm)

/-- The underlying morphism of `pointIso.hom` is the identity of `Spec ℂ`. -/
@[simp]
theorem pointIso_hom_left : pointIso.{u}.hom.left = 𝟙 _ :=
  (Over.isoMk_hom_left _ _).trans (Iso.refl_hom _)

/-- The underlying morphism of `pointIso.inv` is the identity of `Spec ℂ`. -/
@[simp]
theorem pointIso_inv_left : pointIso.{u}.inv.left = 𝟙 _ :=
  (Over.isoMk_inv_left _ _).trans (Iso.refl_inv _)

/-- **`Spec ℂ` is its own analytification**: as an analytic space, it has the universal property of
the analytification of the scheme `Spec ℂ`. -/
theorem bijective_comp_pointIso_hom (A : ComplexAnalyticSpace.{u}) :
    Function.Bijective fun l : A ⟶ point ↦ l.hom ≫ pointIso.hom :=
  ⟨fun _ _ h ↦ ObjectProperty.hom_ext _ ((cancel_mono pointIso.hom).mp h),
    fun l ↦ ⟨ObjectProperty.homMk (l ≫ pointIso.inv), by simp⟩⟩

variable (X : ComplexAnalyticSpace.{u})

/-- Every point of a complex analytic space is the image of a morphism from `Spec ℂ`. -/
theorem exists_point_hom_base_eq (x : X.obj.left) :
    ∃ p : point ⟶ X, p.hom.left.base (IsLocalRing.closedPoint (ULift.{u} ℂ)) = x := by
  obtain ⟨n, U, J, -, c, -, ⟨z⟩, rfl⟩ :=
    (isComplexAnalyticSpace_iff_exists_isOpenImmersion X.obj).mp X.property x
  have hJ : J.map (holomorphicStructureSheaf.precompTop 𝓘(ℂ, Fin 0 → ℂ) (⊤ : Opens (Fin 0 → ℂ))
      (fun _ ↦ z.val) (contMDiff_const (I' := 𝓘(ℂ, Fin n → ℂ)))) ≤ ⊥ := by
    refine Ideal.map_le_iff_le_comap.mpr fun g hg ↦ ?_
    refine holomorphicStructureSheaf.ext fun w ↦ ?_
    exact (holomorphicStructureSheaf.precompTop_apply _ _ _ _ _ _).trans
      ((closedAnalyticSubspace.mem_zeroLocus_iff.mp z.property g hg).trans
        (holomorphicStructureSheaf.zero_apply _).symm)
  let m := closedAnalyticSubspace.mapOver.{u} _ hJ
  refine ⟨ObjectProperty.homMk (pointModelIso.inv ≫ m ≫ c), ?_⟩
  have hy : pointModelIso.{u}.inv.left.base (IsLocalRing.closedPoint (ULift.{u} ℂ)) =
      pointModelPoint :=
    Subsingleton.elim (α := pointModel.{u}.left) _ _
  have hm : m.left.base pointModelPoint = ULift.up z := by
    rw [closedAnalyticSubspace.mapOver_left]
    exact (LocallyRingedSpace.uliftMap_base_apply _ _).trans
      (ULift.ext (Subtype.ext (closedAnalyticSubspace.map_base_apply _ _ _)))
  have hcomp : (pointModelIso.{u}.inv ≫ m ≫ c).left.base =
      pointModelIso.{u}.inv.left.base ≫ m.left.base ≫ c.left.base := by
    rw [Over.comp_left, Over.comp_left, LocallyRingedSpace.comp_base, LocallyRingedSpace.comp_base]
  rw [ObjectProperty.homMk_hom]
  refine (ConcreteCategory.congr_hom hcomp _).trans ((TopCat.comp_app _ _ _).trans ?_)
  exact (congrArg (m.left.base ≫ c.left.base) hy).trans
    ((TopCat.comp_app _ _ _).trans (congrArg c.left.base hm))

/-- **The points of a complex analytic space are its complex points.** The morphisms from
`Spec ℂ` to `X` correspond to the points of `X`, a morphism corresponding to its image. -/
def pointHomEquiv : (point ⟶ X) ≃ X.obj.left :=
  Equiv.ofBijective (fun p ↦ p.hom.left.base (IsLocalRing.closedPoint (ULift.{u} ℂ)))
    ⟨fun p q h ↦ ObjectProperty.hom_ext _ (over_hom_ext_of_base_eq (by
        ext y
        obtain rfl : y = IsLocalRing.closedPoint (ULift.{u} ℂ) :=
          Subsingleton.elim (α := PrimeSpectrum (ULift.{u} ℂ)) _ _
        exact h)),
      X.exists_point_hom_base_eq⟩

variable {X}

/-- The point of a morphism from `Spec ℂ` is its image. -/
@[simp]
theorem pointHomEquiv_apply (p : point ⟶ X) :
    X.pointHomEquiv p = p.hom.left.base (IsLocalRing.closedPoint (ULift.{u} ℂ)) :=
  (rfl)

/-- The morphism from `Spec ℂ` attached to `x` has image `x`. -/
@[simp]
theorem pointHomEquiv_symm_base (x : X.obj.left) :
    (X.pointHomEquiv.symm x).hom.left.base (IsLocalRing.closedPoint (ULift.{u} ℂ)) = x :=
  X.pointHomEquiv.apply_symm_apply x

/-- The morphism from `Spec ℂ` attached to the image of `x` under `f` is the one attached to `x`,
followed by `f`. -/
@[simp]
theorem pointHomEquiv_symm_map {Y : ComplexAnalyticSpace.{u}} (f : X ⟶ Y) (x : X.obj.left) :
    Y.pointHomEquiv.symm (f.hom.left.base x) = X.pointHomEquiv.symm x ≫ f := by
  rw [Equiv.symm_apply_eq, pointHomEquiv_apply, ObjectProperty.FullSubcategory.comp_hom,
    Over.comp_left, LocallyRingedSpace.comp_base]
  exact ((TopCat.comp_app _ _ _).trans
    (congrArg f.hom.left.base (pointHomEquiv_symm_base x))).symm

end ComplexAnalyticSpace

end TauCeti

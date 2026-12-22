/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.ComplexAnalyticSpace.Basic
public import TauCeti.Geometry.RingedSpace.LocallyRingedSpace.ConstantGerm
public import Mathlib.Algebra.Field.ULift

import TauCeti.Geometry.RingedSpace.LocallyRingedSpace.GammaSpecAdjunction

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
* `TauCeti.ComplexAnalyticSpace.pointHomEquiv`: the bijection between the morphisms from `Spec ℂ`
  to `X` and the points of `X`.

## Main results

* `TauCeti.closedAnalyticSubspace.isUnit_sub_constantGerm_iff`: in a local model, the class of a
  holomorphic germ differs from the constant `c` by a unit exactly when its value is not `c`.
* `TauCeti.ComplexAnalyticSpace.pointHomEquiv_symm_map`: the bijection is natural in `X`.
-/

public noncomputable section

universe u

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry
open scoped Manifold ContDiff

namespace TauCeti

open AlgebraicGeometry.LocallyRingedSpace

namespace closedAnalyticSubspace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℂ E H}
  {X : Type} [TopologicalSpace X] [ChartedSpace H X]
  {J : Ideal ((holomorphicStructureSheaf I X).presheaf.obj (op ⊤))}

/-- In a local model, the germ of the constant function `c` is the class of the germ of the
constant holomorphic function `c`. -/
@[simp]
theorem toOverStalkEquiv_constantGerm (z : zeroLocus J) (c : ULift.{u} ℂ) :
    toOverStalkEquiv J z (constantGerm (toOver.{u} J) (ULift.up z) c) =
      Ideal.Quotient.mk _ ((holomorphicStructureSheaf I X).presheaf.germ ⊤ z.val (Opens.mem_top _)
        (algebraMap ℂ ((holomorphicStructureSheaf I X).presheaf.obj (op ⊤)) c.down)) := by
  let A := closedAnalyticSubspace J
  let f : CommRingCat.of (ULift.{u} ℂ) ⟶ LocallyRingedSpace.Γ.obj (op A.ulift.{u}) :=
    CommRingCat.ofHom (constRingHom J).ulift ≫ A.uliftΓIso.{u}.inv
  have h₁ : constantGerm (toOver.{u} J) (ULift.up z) c =
      A.ulift.{u}.presheaf.Γgerm (ULift.up z) (ULift.up (constRingHom J c.down)) := by
    refine (constantGerm_apply _ _ _).trans ?_
    refine (LocallyRingedSpace.stalkMap_toStalk_apply (toOver.{u} J).hom _ c).trans ?_
    refine congrArg _ ((ConcreteCategory.congr_hom (A.ulift.{u}.Γ_map_toΓSpec_comp f) c).trans ?_)
    exact (CommRingCat.comp_apply _ _ _).trans (A.uliftΓIso_inv_apply _)
  refine (congrArg _ h₁).trans ((toOverStalkEquiv_germ (Opens.mem_top _) _).trans ?_)
  rw [constRingHom_apply]
  exact (TopCat.Presheaf.quotientIdealSheaf.sectionsEquiv_restrictRingHom_apply
      (F := (holomorphicStructureSheaf I X).presheaf) (J := J) (Z := zeroLocus J) ⊤ _
      ⟨z, Opens.mem_top _⟩)

/-- In a local model, the class of a holomorphic germ differs from the constant `c` by a unit
exactly when the value of the germ is not `c`. -/
theorem isUnit_sub_constantGerm_iff {z : zeroLocus J}
    {t : (toOver.{u} J).left.presheaf.stalk (ULift.up z)}
    {g : (holomorphicStructureSheaf I X).presheaf.stalk z.val}
    (ht : toOverStalkEquiv J z t = Ideal.Quotient.mk _ g) (c : ULift.{u} ℂ) :
    IsUnit (t - constantGerm (toOver.{u} J) (ULift.up z) c) ↔
      holomorphicStructureSheaf.eval I X z.val g ≠ c.down := by
  rw [← isUnit_map_iff (toOverStalkEquiv J z), map_sub, ht, toOverStalkEquiv_constantGerm,
    ← map_sub, isUnit_quotient_mk_stalkIdeal_iff, map_sub, sub_ne_zero,
    holomorphicStructureSheaf.eval_germ]
  exact Iff.of_eq (congrArg (_ ≠ ·) (holomorphicStructureSheaf.algebraMap_apply _ _ _))

end closedAnalyticSubspace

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
    Function.Bijective (constantGerm pointModel.{u} z) := by
  refine ⟨(constantGerm pointModel.{u} z).injective, fun t ↦ ?_⟩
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
    refine (ConcreteCategory.isIso_iff_bijective _).mpr
      ((Function.Bijective.of_comp_iff _ (toStalk_bijective_of_field _)).mp ?_)
    have h := constantGerm_pointModel_bijective z
    rw [funext (constantGerm_apply pointModel.{u} z)] at h
    exact h
  have hbase : (pointModel.{u}.hom.base : _ → _) = e :=
    funext fun _ ↦ Subsingleton.elim _ _
  have := LocallyRingedSpace.IsOpenImmersion.of_stalk_iso pointModel.{u}.hom
    (hbase ▸ e.isOpenEmbedding)
  have : Epi pointModel.{u}.hom.base := by
    rw [TopCat.epi_iff_surjective, hbase]
    exact e.surjective
  exact LocallyRingedSpace.IsOpenImmersion.to_iso _

/-- The local model of the zero ideal on `ℂ⁰` is `Spec ℂ`. -/
private def pointModelIso : pointModel.{u} ≅
    Over.mk (𝟙 (Spec (CommRingCat.of (ULift.{u} ℂ))).toLocallyRingedSpace) :=
  Over.isoMk (asIso pointModel.{u}.hom)

/-- `Spec ℂ` satisfies the local-model condition: it is the local model of the zero ideal on
`ℂ⁰`. -/
theorem isComplexAnalyticSpace_id : IsComplexAnalyticSpace.{u}
    (Over.mk (𝟙 (Spec (CommRingCat.of (ULift.{u} ℂ))).toLocallyRingedSpace)) :=
  (isComplexAnalyticSpace_iff_exists_isOpenImmersion _).mpr fun _ ↦
    ⟨0, ⊤, ⊥, Submodule.fg_bot, pointModelIso.hom,
      inferInstanceAs (LocallyRingedSpace.IsOpenImmersion pointModel.{u}.hom),
      pointModelPoint, Subsingleton.elim (α := PrimeSpectrum (ULift.{u} ℂ)) _ _⟩

namespace ComplexAnalyticSpace

/-- **`Spec ℂ` as a complex analytic space.** It is the local model of the zero ideal on `ℂ⁰`. -/
@[expose] def point : ComplexAnalyticSpace.{u} :=
  ⟨Over.mk (𝟙 (Spec (CommRingCat.of (ULift.{u} ℂ))).toLocallyRingedSpace),
    isComplexAnalyticSpace_id⟩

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
  exact congrArg c.left.base ((congrArg m.left.base hy).trans hm)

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
theorem pointHomEquiv_symm_map {Y : ComplexAnalyticSpace.{u}} (f : X ⟶ Y) (x : X.obj.left) :
    Y.pointHomEquiv.symm (f.hom.left.base x) = X.pointHomEquiv.symm x ≫ f := by
  rw [Equiv.symm_apply_eq]
  exact (congrArg f.hom.left.base (pointHomEquiv_symm_base x)).symm

end ComplexAnalyticSpace

end TauCeti

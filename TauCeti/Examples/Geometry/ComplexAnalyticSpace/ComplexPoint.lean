/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.ComplexAnalyticSpace.ComplexPoint
public import Mathlib.FieldTheory.RatFunc.Basic

/-!
# Examples of complex points of analytic spaces over a scheme

* `Spec ℂ` is its own analytification, and it has one complex point.
* `Spec ℂ(t)` has no complex point, so the only complex analytic space with a morphism to it over
  `Spec ℂ` is the empty one. Its only point is closed. So the description of the image of the
  analytification as the set of closed points
  (`TauCeti.ComplexAnalyticSpace.range_base_eq_closedPoints`) needs the scheme to be locally of
  finite type.
-/

public section

open CategoryTheory AlgebraicGeometry
open scoped TauCeti.PointTopology TauCeti.SchemePointTopology

universe u

namespace TauCeti.ComplexAnalyticSpace

/-- The analytic space `Spec ℂ` is the scheme `Spec ℂ`, as a locally ringed space over itself. -/
noncomputable def pointIso : (point.{u}).obj ≅
    Over.mk (Scheme.Hom.toLRSHom (𝟙 (Spec (CommRingCat.of (ULift.{u} ℂ))))) :=
  Over.isoMk (Iso.refl _) ((Category.id_comp _).trans point_obj_hom.symm)

/-- `Spec ℂ`, as an analytic space, has the universal property of the analytification of the scheme
`Spec ℂ`. -/
theorem bijective_comp_pointIso_hom (A : ComplexAnalyticSpace.{u}) :
    Function.Bijective fun l : A ⟶ point ↦ l.hom ≫ pointIso.hom :=
  ⟨fun _ _ h ↦ ObjectProperty.hom_ext _ ((cancel_mono pointIso.hom).mp h),
    fun l ↦ ⟨ObjectProperty.homMk (l ≫ pointIso.inv), by simp⟩⟩

/-- The analytic space `Spec ℂ` is homeomorphic to the space of complex points of the scheme
`Spec ℂ`. -/
noncomputable example : (point.{u}).obj.left ≃ₜ
    SchemePointTopology.Points (R := ULift.{u} ℂ) (𝟙 (Spec (CommRingCat.of (ULift.{u} ℂ)))) :=
  complexPointHomeomorph _ bijective_comp_pointIso_hom

/-- `Spec ℂ(t)` has no complex point: a `ℂ`-algebra map `ℂ(t) → ℂ` sending `t` to `a` would send
the unit `t - a` to `0`. -/
theorem isEmpty_points_ratFunc : IsEmpty (SchemePointTopology.Points (R := ULift.{u} ℂ)
    (Spec.algebraMap (ULift.{u} ℂ) (RatFunc (ULift.{u} ℂ)))) := by
  refine ⟨fun x ↦ ?_⟩
  let φ : RatFunc (ULift.{u} ℂ) →ₐ[ULift.{u} ℂ] ULift.{u} ℂ := Spec.homEquivAlgHom x
  let ψ : Polynomial (ULift.{u} ℂ) →ₐ[ULift.{u} ℂ] ULift.{u} ℂ :=
    φ.comp (IsScalarTower.toAlgHom _ _ _)
  have hψ : Function.Injective ψ :=
    φ.toRingHom.injective.comp (RatFunc.algebraMap_injective _)
  refine Polynomial.X_ne_C (ψ Polynomial.X) (hψ ?_)
  exact (ψ.commutes (ψ Polynomial.X)).symm

/-- A complex analytic space with a morphism to `Spec ℂ(t)` over `Spec ℂ` is empty. -/
example {A : ComplexAnalyticSpace.{u}} (φ : A.obj ⟶ Over.mk
    (Spec.algebraMap (ULift.{u} ℂ) (RatFunc (ULift.{u} ℂ))).toLRSHom) : IsEmpty A.obj.left :=
  ⟨fun a ↦ isEmpty_points_ratFunc.false (complexPoint φ a)⟩

/-- The only point of `Spec ℂ(t)` is closed. -/
example : closedPoints (PrimeSpectrum (RatFunc (ULift.{u} ℂ))) = Set.univ :=
  Set.eq_univ_of_forall fun _ ↦ Set.subsingleton_of_subsingleton.isClosed

end TauCeti.ComplexAnalyticSpace

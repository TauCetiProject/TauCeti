/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Morphisms.FlatDescent
import TauCeti.AlgebraicGeometry.Morphisms.Affine.Basic
import TauCeti.CategoryTheory.MorphismProperty.Limits

/-!
# Residue-field points and the fibres over them

For a point `s` of a scheme `S` the morphism `Spec κ(s) ⟶ S` is affine
(`AlgebraicGeometry.isAffineHom_of_subsingleton`), so by base change the fibre inclusion `X_s ⟶ X`
of any `f : X ⟶ S` is affine.

A point `u : Spec K ⟶ S` with values in a field factors through `Spec κ(s)`, for `s` its image, and
the base change of `f` along `u` is the base change of the scheme-theoretic fibre `X_s` along the
extension `K / κ(s)`. This compares statements on the fibres at field-valued points, geometric
points for instance, with statements on the scheme-theoretic fibres: a property stable under base
change holds for all fibres exactly when it holds for the base changes along all field-valued
points. Since `Spec K ⟶ Spec κ(s)` is
faithfully flat, two morphisms over `S` that agree after base change along `u` already agree after
base change to `κ(s)`.

## Main results

* `AlgebraicGeometry.Scheme.Hom.isAffineHom_fiberι`: the fibre inclusion `X_s ⟶ X` is affine.
* `AlgebraicGeometry.Scheme.Hom.forall_fiberToSpecResidueField_mem_iff`: a base-change-stable
  property holds for all fibres exactly when it holds for all base changes to field-valued points.
* `CategoryTheory.IsPullback.exists_isPullback_fiberToSpecResidueField`: a base change to a
  field-valued point is a base change of the fibre over the image point.
* `AlgebraicGeometry.Scheme.pullback_fromSpecResidueField_map_eq_of_pullback_map_eq`: morphisms
  over `S` that agree after base change to a field-valued point agree after base change to the
  residue field at its image.
-/

public section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme

/-- The inclusion `X_s ⟶ X` of a scheme-theoretic fibre is affine. -/
instance Hom.isAffineHom_fiberι {X S : Scheme.{u}} (f : X ⟶ S) (s : S) :
    IsAffineHom (f.fiberι s) :=
  isAffineHom_isStableUnderBaseChange.of_isPullback
    (IsPullback.of_hasPullback f (S.fromSpecResidueField s)).flip inferInstance

/-- **Fibres and field-valued points.** A property stable under base change holds for all fibres
`f⁻¹(s) ⟶ Spec κ(s)` of a morphism `f : X ⟶ S` if and only if it holds for the base change of `f`
along every point of `S` with values in a field. -/
theorem Hom.forall_fiberToSpecResidueField_mem_iff (P : MorphismProperty Scheme.{u})
    [P.IsStableUnderBaseChange] {X S : Scheme.{u}} (f : X ⟶ S) :
    (∀ s : S, P (f.fiberToSpecResidueField s)) ↔
      ∀ (K : Type u) [Field K] (x : Spec (.of K) ⟶ S), P (pullback.snd f x) := by
  -- `f.fiberToSpecResidueField s` is by definition the base change along `Spec κ(s) ⟶ S`
  refine ⟨fun h K _ x ↦ ?_, fun h s ↦ h _ (S.fromSpecResidueField s)⟩
  rw [← S.descResidueField_stalkClosedPointTo_fromSpecResidueField K x]
  exact MorphismProperty.pullback_snd_comp f _ _ (h _)

/-- Two morphisms over a scheme `S` that agree after base change to a field-valued point
`x : Spec K ⟶ S` agree after base change to the residue field at the image of `x`. -/
theorem pullback_fromSpecResidueField_map_eq_of_pullback_map_eq {S : Scheme.{u}} {K : Type u}
    [Field K] {x : Spec (.of K) ⟶ S} {X Y : Over S} {f g : X ⟶ Y}
    (h : (Over.pullback x).map f = (Over.pullback x).map g) :
    (Over.pullback (S.fromSpecResidueField (x (IsLocalRing.closedPoint K)))).map f =
      (Over.pullback (S.fromSpecResidueField (x (IsLocalRing.closedPoint K)))).map g := by
  -- `x` factors through `Spec κ(s)` by the faithfully flat `q : Spec K ⟶ Spec κ(s)`, and
  -- pullback along `q` is faithful.
  let q := Spec.map (S.descResidueField (S.stalkClosedPointTo x))
  have hq : q ≫ S.fromSpecResidueField _ = x :=
    S.descResidueField_stalkClosedPointTo_fromSpecResidueField K x
  have : Surjective q := ⟨fun _ ↦ ⟨default, Subsingleton.elim _ _⟩⟩
  apply (Over.pullback q).map_injective
  let e := Over.pullbackComp q (S.fromSpecResidueField (x (IsLocalRing.closedPoint K)))
  have h' : (Over.pullback (q ≫ S.fromSpecResidueField _)).map f =
      (Over.pullback (q ≫ S.fromSpecResidueField _)).map g := by
    rwa [hq]
  apply (cancel_epi (e.hom.app X)).mp
  exact (e.hom.naturality f).symm.trans
    ((congrArg (· ≫ e.hom.app Y) h').trans (e.hom.naturality g))

end AlgebraicGeometry.Scheme

/-- **The fibre at a field-valued point is a base change of the scheme-theoretic fibre.** Let `Y` be
the base change of `f : X ⟶ S` along a point `u : Spec K ⟶ S` with values in a field, and let `s` be
the image of `u`. Then the projection `Y ⟶ X` factors through the fibre `X_s`, and `Y` is the base
change of `X_s` along the extension `K / κ(s)` given by `u`. -/
theorem CategoryTheory.IsPullback.exists_isPullback_fiberToSpecResidueField {X Y S : Scheme.{u}}
    {K : Type u} [Field K] {g : Y ⟶ X} {y : Y ⟶ Spec (.of K)} {f : X ⟶ S} {u : Spec (.of K) ⟶ S}
    (H : IsPullback g y f u) :
    ∃ l : Y ⟶ f.fiber (u (IsLocalRing.closedPoint K)), l ≫ f.fiberι _ = g ∧
      IsPullback l y (f.fiberToSpecResidueField _)
        (Spec.map (S.descResidueField (Scheme.stalkClosedPointTo u))) := by
  let s := u (IsLocalRing.closedPoint K)
  have hu : Spec.map (S.descResidueField (Scheme.stalkClosedPointTo u)) ≫
      S.fromSpecResidueField s = u :=
    Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField K S u
  have Hs : IsPullback (f.fiberι s) (f.fiberToSpecResidueField s) f (S.fromSpecResidueField s) :=
    .of_hasPullback f (S.fromSpecResidueField s)
  rw [← hu] at H
  exact ⟨Hs.lift g (y ≫ Spec.map (S.descResidueField (Scheme.stalkClosedPointTo u)))
    (by rw [H.w, Category.assoc]), Hs.lift_fst _ _ _, H.of_right' Hs⟩

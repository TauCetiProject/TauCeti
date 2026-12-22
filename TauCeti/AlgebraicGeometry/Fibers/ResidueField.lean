/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.Affine

/-!
# Residue-field points and the fibres over them

For a point `s` of a scheme `S`, the morphism `Spec κ(s) ⟶ S` has a source with one point, so the
inverse image of an open is empty or everything and the morphism is affine, although `S` need not
have affine diagonal. By base change the fibre inclusion `X_s ⟶ X` of any `f : X ⟶ S` is affine.

A point `u : Spec K ⟶ S` with values in a field factors through `Spec κ(s)`, for `s` its image, and
the base change of `f` along `u` is the base change of the scheme-theoretic fibre `X_s` along the
extension `K / κ(s)`. This compares statements on the fibres at field-valued points, geometric
points for instance, with statements on the scheme-theoretic fibres.

## Main results

* `AlgebraicGeometry.Scheme.isAffineHom_fromSpecResidueField` and
  `AlgebraicGeometry.Scheme.Hom.isAffineHom_fiberι`: `Spec κ(s) ⟶ S` and `X_s ⟶ X` are affine.
* `CategoryTheory.IsPullback.exists_isPullback_fiberToSpecResidueField`: a base change to a
  field-valued point is a base change of the fibre over the image point.
-/

public section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme

/-- The morphism `Spec κ(s) ⟶ S` from the residue field of a point is affine: its source has one
point, so the inverse image of an open is empty or everything. -/
instance isAffineHom_fromSpecResidueField {S : Scheme.{u}} (s : S) :
    IsAffineHom (S.fromSpecResidueField s) :=
  ⟨fun _ _ ↦ .of_subsingleton Set.subsingleton_of_subsingleton⟩

/-- The inclusion `X_s ⟶ X` of a scheme-theoretic fibre is affine. -/
instance Hom.isAffineHom_fiberι {X S : Scheme.{u}} (f : X ⟶ S) (s : S) :
    IsAffineHom (f.fiberι s) :=
  isAffineHom_isStableUnderBaseChange.of_isPullback
    (IsPullback.of_hasPullback f (S.fromSpecResidueField s)).flip inferInstance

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

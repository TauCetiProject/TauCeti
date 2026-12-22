/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.Equivalence
public import Mathlib.CategoryTheory.Sites.LocallyBijective
public import Mathlib.CategoryTheory.Sites.Over

/-!
# Sheafification on iterated slice sites

For an object `V` of `Over U`, the iterated slice site `((J.over U).over V)` is equivalent to the
slice site `J.over V.left` through `Over.iteratedSliceEquiv V`, which Mathlib shows to be a dense
subsite. Existence of weak sheafification and the identification of the morphisms inverted by
sheafification with the locally bijective ones therefore pass from `J.over V.left` to
`(J.over U).over V`:

* `CategoryTheory.GrothendieckTopology.hasWeakSheafify_over_over`,
* `CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_over_over`.

So hypotheses on all slice sites `J.over V` imply the corresponding ones on the slices of a slice
site, as needed to apply constructions on an arbitrary site to `(Over U, J.over U)`.
-/

public section

open CategoryTheory

universe w v₁ u₁ v u

namespace CategoryTheory.GrothendieckTopology

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) {U : C} (V : Over U)
  (A : Type u₁) [Category.{v₁} A]

/-- Pushforward of sheaves along the inverse of the iterated slice equivalence is an equivalence
from sheaves on the iterated slice site `(J.over U).over V` to sheaves on the slice site
`J.over V.left`. -/
instance isEquivalence_sheafPushforwardContinuous_iteratedSliceEquiv_inverse :
    (V.iteratedSliceEquiv.inverse.sheafPushforwardContinuous A (J.over V.left)
      ((J.over U).over V)).IsEquivalence :=
  -- Both this functor and the forward functor of `Equivalence.sheafCongr` lift precomposition with
  -- `V.iteratedSliceEquiv.inverse.op` to sheaves, so the identity on each presheaf compares them.
  let e : (Equivalence.sheafCongr ((J.over U).over V) (J.over V.left)
      V.iteratedSliceEquiv A).functor ≅
      V.iteratedSliceEquiv.inverse.sheafPushforwardContinuous A (J.over V.left)
        ((J.over U).over V) :=
    NatIso.ofComponents (fun F ↦ ObjectProperty.isoMk _
      (Iso.refl (V.iteratedSliceEquiv.inverse.op ⋙ F.obj))) fun _ ↦
      ObjectProperty.hom_ext _ ((Category.comp_id _).trans (Category.id_comp _).symm)
  Functor.isEquivalence_of_iso e

/-- Weak sheafification on the slice site `J.over V.left` gives weak sheafification on the
iterated slice site `(J.over U).over V`, through the iterated slice equivalence. -/
instance hasWeakSheafify_over_over [HasWeakSheafify (J.over V.left) A] :
    HasWeakSheafify ((J.over U).over V) A :=
  Functor.IsDenseSubsite.hasWeakSheafify_of_isEquivalence (J.over V.left) ((J.over U).over V)
    V.iteratedSliceEquiv.inverse A

/-- If sheafification on the slice site `J.over V.left` inverts exactly the locally bijective
morphisms, then so does sheafification on the iterated slice site `(J.over U).over V`. -/
instance wEqualsLocallyBijective_over_over {FA : A → A → Type*} {CA : A → Type w}
    [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)] [ConcreteCategory A FA]
    [(J.over V.left).WEqualsLocallyBijective A] :
    ((J.over U).over V).WEqualsLocallyBijective A :=
  WEqualsLocallyBijective.transport ((J.over U).over V) (J.over V.left)
    V.iteratedSliceEquiv.inverse (Functor.IsDenseSubsite.coverPreserving _ _ _)

end CategoryTheory.GrothendieckTopology

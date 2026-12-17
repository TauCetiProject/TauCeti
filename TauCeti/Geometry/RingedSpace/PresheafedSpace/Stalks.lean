/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.RingedSpace.Stalks
public import Mathlib.Topology.Sheaves.LocallySurjective

/-!
# Surjectivity of stalk maps of presheafed spaces

The stalk map of a morphism `f : X ⟶ Y` of presheafed spaces at `x` is the stalk at `f x` of the
sheaf map `f.c : 𝒪_Y ⟶ f_* 𝒪_X`, followed by the comparison `(f_* 𝒪_X)_{f x} ⟶ 𝒪_{X,x}`. When
`f` is inducing, this comparison is an isomorphism, so the stalk maps of `f` are surjective as soon
as `f.c` is locally surjective. This covers closed embeddings cut out by a quotient sheaf, such as
the quotient of a locally ringed space by an ideal sheaf.

## Main results

* `AlgebraicGeometry.PresheafedSpace.stalkMap_surjective_of_isInducing_of_isLocallySurjective`:
  an inducing morphism with locally surjective sheaf map is surjective on stalks.
-/

public section

open CategoryTheory

namespace AlgebraicGeometry.PresheafedSpace

universe v u

variable {C : Type u} [Category.{v} C] {FC : C → C → Type*} {CC : C → Type v}
  [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)] [ConcreteCategory C FC] [Limits.HasColimits C]
  [Limits.PreservesFilteredColimits (CategoryTheory.forget C)]

/-- A morphism of presheafed spaces which is inducing on underlying spaces and whose sheaf map is
locally surjective is surjective on stalks. -/
theorem stalkMap_surjective_of_isInducing_of_isLocallySurjective
    {X Y : PresheafedSpace C} (f : X ⟶ Y) (hf : Topology.IsInducing f.base)
    (hc : TopCat.Presheaf.IsLocallySurjective f.c) (x : X) :
    Function.Surjective (f.stalkMap x) := by
  -- the comparison of stalks along the inducing map `f.base` is an isomorphism
  have := TopCat.Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing C hf X.presheaf x
  have h := (ConcreteCategory.bijective_of_isIso
    (TopCat.Presheaf.stalkPushforward C f.base X.presheaf x)).2.comp
      ((TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks _).mp hc (f.base x))
  -- the stalk map is the stalk of `f.c` followed by the comparison of stalks
  exact fun y ↦ (h y).imp fun z hz ↦ (ConcreteCategory.comp_apply _ _ z).trans hz

end AlgebraicGeometry.PresheafedSpace

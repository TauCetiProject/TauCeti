/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.RingedSpace.OpenImmersion
public import TauCeti.Geometry.RingedSpace.PresheafedSpace.Basic
public import TauCeti.Topology.Sheaves.Functors
import Mathlib.Topology.Sheaves.SheafCondition.Sites

/-!
# Open immersions of presheafed and locally ringed spaces

Applying a functor `F : C ⥤ D` to the sections of a presheafed space (`Functor.mapPresheaf`)
preserves open immersions: the underlying continuous map is unchanged, and the components of the
new map of presheaves are the images under `F` of the old ones. For instance, forgetting the
topology on a presheaf of topological rings turns open immersions into open immersions of
presheafed spaces of rings, whose stalk maps are isomorphisms
(`AlgebraicGeometry.PresheafedSpace.IsOpenImmersion.stalk_iso`).

## Main results

* `AlgebraicGeometry.PresheafedSpace.IsOpenImmersion.mapPresheaf_map`: the image of an open
  immersion under `F.mapPresheaf` is an open immersion.
* `AlgebraicGeometry.PresheafedSpace.IsOpenImmersion.isIso_appLE`: an open immersion identifies the
  sections over an open subset of its source with those over the image.
* `AlgebraicGeometry.PresheafedSpace.isIso_stalkMap_of_isOpenImmersion_comp`: if `f ≫ g` is an
  open immersion and the stalk map of `f` at `x` is invertible, so is the stalk map of `g` at
  `f x`.
* `AlgebraicGeometry.PresheafedSpace.IsOpenImmersion.isSheaf_iff_of_range_eq`: the sources of two
  open immersions with the same range satisfy the sheaf condition together.
* `AlgebraicGeometry.PresheafedSpace.IsOpenImmersion.isOpenImmersion_lift`: lifting an open
  immersion through an open immersion gives an open immersion.
* `AlgebraicGeometry.PresheafedSpace.IsOpenImmersion.isOpenImmersion_of_isEmpty`: every morphism of
  sheafy presheafed spaces out of an empty space is an open immersion.
* `AlgebraicGeometry.LocallyRingedSpace.range_iso_inv_comp`: precomposing a morphism of locally
  ringed spaces with an isomorphism does not change its image.
* `AlgebraicGeometry.LocallyRingedSpace.IsOpenImmersion.isOpenImmersion_lift`: lifting an open
  immersion through an open immersion gives an open immersion.
* `AlgebraicGeometry.LocallyRingedSpace.IsOpenImmersion.stalkRingEquiv`: an open immersion of
  locally ringed spaces identifies the local rings of its source with those of its target.
* `AlgebraicGeometry.LocallyRingedSpace.IsOpenImmersion.isPullback`: a commutative square of
  locally ringed spaces whose side `U ⟶ X` is an open immersion and whose side `V ⟶ Y` is a
  monomorphism is a pullback square once the image of `U` contains the preimage of the image of
  `V`.
* `AlgebraicGeometry.LocallyRingedSpace.IsOpenImmersion.opensRange`: the image of an open immersion
  of locally ringed spaces, as an open subset of the target, so that constructions on open
  subspaces can be applied to it. It is the analogue of Mathlib's
  `AlgebraicGeometry.Scheme.Hom.opensRange`.
* `AlgebraicGeometry.LocallyRingedSpace.IsOpenImmersion.liftOver`: Mathlib's
  `AlgebraicGeometry.LocallyRingedSpace.IsOpenImmersion.lift` for morphisms over a base, as a
  morphism of the over category.
-/

public section

open CategoryTheory TopologicalSpace

universe u v w

namespace AlgebraicGeometry.PresheafedSpace

namespace IsOpenImmersion

variable {C : Type*} [Category* C] {D : Type*} [Category* D]

/-- **Applying a functor to the sections preserves open immersions** of presheafed spaces: the
components of the whiskered presheaf map are the images of the components of `f.c`. -/
theorem mapPresheaf_map (F : C ⥤ D) {X Y : PresheafedSpace C} (f : X ⟶ Y)
    [H : PresheafedSpace.IsOpenImmersion f] :
    PresheafedSpace.IsOpenImmersion (F.mapPresheaf.map f) where
  base_open := H.base_open
  c_iso U :=
    have := H.c_iso U
    Functor.map_isIso F (f.c.app (Opposite.op (H.base_open.functor.obj U)))

/-- **An open immersion is an isomorphism on sections** from those over an open `U` of the target to
those over an open `V` of the source, when `U` is the image of `V`. -/
theorem isIso_appLE {C : Type u} [Category.{v} C] {X Y : PresheafedSpace.{v, u, w} C} (f : X ⟶ Y)
    [H : IsOpenImmersion f] {U : Opens Y} {V : Opens X} (e : V ≤ (Opens.map f.base).obj U)
    (hU : (U : Set Y) ⊆ f.base '' V) : IsIso (f.appLE U V e) := by
  obtain rfl : U = (opensFunctor f).obj V :=
    Opens.ext (hU.antisymm (Set.image_subset_iff.2 e))
  have he : (Opens.map f.base).obj ((opensFunctor f).obj V) ≤ V :=
    (H.base_open.injective.preimage_image (V : Set X)).le
  have : IsIso (homOfLE e) := ⟨homOfLE he, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  rw [Hom.appLE_def]
  infer_instance

/-- **The sheaf condition depends only on the range of an open immersion.** If two open immersions
`f : X ⟶ Z` and `g : Y ⟶ Z` have the same range, then the presheaf of `X` is a sheaf exactly when
that of `Y` is: `isoOfRangeEq` identifies `X` with `Y`. -/
theorem isSheaf_iff_of_range_eq {X Y Z : PresheafedSpace C} (f : X ⟶ Z) [IsOpenImmersion f]
    (g : Y ⟶ Z) [IsOpenImmersion g] (e : Set.range f.base = Set.range g.base) :
    X.presheaf.IsSheaf ↔ Y.presheaf.IsSheaf :=
  (TopCat.Presheaf.isSheaf_iff_of_iso_pushforward ((forget C).mapIso (isoOfRangeEq f g e))
    (sheafIsoOfIso (isoOfRangeEq f g e))).symm

/-- The lift of an open immersion through an open immersion is an open immersion. -/
instance isOpenImmersion_lift {X Y Z : PresheafedSpace C}
    (f : X ⟶ Z) (g : Y ⟶ Z) [IsOpenImmersion f] [IsOpenImmersion g]
    (H : Set.range g.base ⊆ Set.range f.base) : IsOpenImmersion (lift f g H) := by
  have := pullback_snd_isIso_of_range_subset f g H
  dsimp only [lift]
  infer_instance

/-- **Every morphism of sheafy presheafed spaces out of an empty space is an open immersion.** -/
theorem isOpenImmersion_of_isEmpty {X Y : PresheafedSpace C} (f : Y ⟶ X) [IsEmpty Y]
    (hY : Y.presheaf.IsSheaf) (hX : X.presheaf.IsSheaf) : IsOpenImmersion f := by
  have hopen : Topology.IsOpenEmbedding f.base := Topology.IsOpenEmbedding.of_isEmpty f.base
  refine ⟨hopen, fun U ↦ ?_⟩
  have hmapU : (TopologicalSpace.Opens.map f.base).obj (hopen.functor.obj U) = ⊥ :=
    Subsingleton.elim _ ⊥
  have himgU : hopen.functor.obj U = ⊥ := by
    ext x
    exact ⟨fun ⟨y, _, _⟩ ↦ IsEmpty.false y, False.elim⟩
  have hTY := TopCat.Sheaf.isTerminalOfEqEmpty ⟨Y.presheaf, hY⟩ hmapU
  have hTX := TopCat.Sheaf.isTerminalOfEqEmpty ⟨X.presheaf, hX⟩ himgU
  exact ⟨hTX.from _, hTX.hom_ext _ _, hTY.hom_ext _ _⟩

end IsOpenImmersion

/-- **Cancelling an invertible stalk map against an open immersion.** If `f ≫ g` is an open
immersion of presheafed spaces and the stalk map of `f` at `x` is an isomorphism, then so is the
stalk map of `g` at `f x`: the stalk map of `f ≫ g` at `x`, an isomorphism, is that of `g`
followed by that of `f`. -/
theorem isIso_stalkMap_of_isOpenImmersion_comp {C : Type u} [Category.{v} C]
    [Limits.HasColimits C] {X Y Z : PresheafedSpace.{_, _, v} C} (f : X ⟶ Y) (g : Y ⟶ Z)
    [PresheafedSpace.IsOpenImmersion (f ≫ g)] (x : X) [IsIso (f.stalkMap x)] :
    IsIso (g.stalkMap (f.base x)) := by
  have := PresheafedSpace.IsOpenImmersion.stalk_iso (f ≫ g) x
  rw [PresheafedSpace.stalkMap.comp] at this
  exact (isIso_comp_right_iff _ (f.stalkMap x)).mp this

end AlgebraicGeometry.PresheafedSpace

namespace AlgebraicGeometry.LocallyRingedSpace

/-- Precomposing a morphism of locally ringed spaces with an isomorphism preserves its image. -/
theorem range_iso_inv_comp {X Y Z : LocallyRingedSpace.{u}} (e : X ≅ Y) (g : X ⟶ Z) :
    Set.range (e.inv ≫ g).base = Set.range g.base := by
  rw [comp_base, TopCat.coe_comp,
    (Function.LeftInverse.surjective (iso_hom_base_inv_base_apply e)).range_comp]

/-- The lift of an open immersion through an open immersion is an open immersion. -/
instance IsOpenImmersion.isOpenImmersion_lift {X Y Z : LocallyRingedSpace.{u}}
    (f : X ⟶ Z) (g : Y ⟶ Z) [IsOpenImmersion f] [IsOpenImmersion g]
    (H : Set.range g.base ⊆ Set.range f.base) : IsOpenImmersion (IsOpenImmersion.lift f g H) := by
  have := IsOpenImmersion.pullback_snd_isIso_of_range_subset f g H
  dsimp only [IsOpenImmersion.lift]
  infer_instance

/-- An open immersion `f : X ⟶ Y` of locally ringed spaces identifies the local ring of `Y` at
`f x` with the local ring of `X` at `x`. -/
noncomputable def IsOpenImmersion.stalkRingEquiv {X Y : LocallyRingedSpace.{u}} (f : X ⟶ Y)
    [IsOpenImmersion f] (x : X) : Y.presheaf.stalk (f.base x) ≃+* X.presheaf.stalk x :=
  (asIso (f.stalkMap x)).commRingCatIsoToRingEquiv

/-- The stalk ring equivalence of an open immersion is the stalk map of `f`. -/
@[simp]
theorem IsOpenImmersion.stalkRingEquiv_apply {X Y : LocallyRingedSpace.{u}} (f : X ⟶ Y)
    [IsOpenImmersion f] (x : X) (a : Y.presheaf.stalk (f.base x)) :
    IsOpenImmersion.stalkRingEquiv f x a = (f.stalkMap x).hom a := (rfl)

/-- **Open immersions with matching images form pullback squares.** In a commutative square of
locally ringed spaces whose side `iU : U ⟶ X` is an open immersion and whose side `iV : V ⟶ Y` is a
monomorphism, if the preimage under `f : X ⟶ Y` of the image of `iV` lies in the image of `iU`,
then `U` is the pullback of `V` along `f`. This is the analogue for locally ringed spaces of
`AlgebraicGeometry.IsOpenImmersion.isPullback`. -/
theorem IsOpenImmersion.isPullback {U V X Y : LocallyRingedSpace.{u}} (g : U ⟶ V) (iU : U ⟶ X)
    (iV : V ⟶ Y) (f : X ⟶ Y) [IsOpenImmersion iU] [Mono iV] (H : iU ≫ f = g ≫ iV)
    (H' : f.base ⁻¹' Set.range iV.base ⊆ Set.range iU.base) : IsPullback g iU iV f := by
  -- A cone `s` factors through `iU`, since `f` sends the image of `s.snd` into that of `iV`.
  have hs (s : Limits.PullbackCone iV f) : Set.range s.snd.base ⊆ Set.range iU.base := by
    rintro _ ⟨x, rfl⟩
    refine H' ⟨s.fst.base x, ?_⟩
    rw [← ConcreteCategory.comp_apply, ← comp_base, s.condition, comp_base,
      ConcreteCategory.comp_apply]
  refine ⟨⟨H.symm⟩, ⟨Limits.PullbackCone.IsLimit.mk _ (fun s ↦ lift iU s.snd (hs s))
    (fun s ↦ ?_) (fun s ↦ lift_fac _ _ _) fun s m _ hm ↦ lift_uniq _ _ _ _ hm⟩⟩
  rw [← cancel_mono iV, Category.assoc, ← H, lift_fac_assoc, s.condition]


namespace IsOpenImmersion

section OpensRange

variable {X Y : LocallyRingedSpace.{u}} (j : X ⟶ Y) [IsOpenImmersion j]

/-- The image of an open immersion of locally ringed spaces, as an open subset of the target. -/
def opensRange : TopologicalSpace.Opens Y :=
  ⟨Set.range j.base, (PresheafedSpace.IsOpenImmersion.base_open (f := j.toHom)).isOpen_range⟩

/-- The underlying set of `opensRange j` is the range of `j` on points. -/
@[simp]
theorem coe_opensRange : (opensRange j : Set Y) = Set.range j.base :=
  (rfl)

variable {j} in
/-- A point lies in `opensRange j` exactly when it is the image under `j` of a point. -/
@[simp]
theorem mem_opensRange {y : Y} : y ∈ opensRange j ↔ ∃ x, j.base x = y :=
  Iff.rfl

end OpensRange

section Over

variable {B : LocallyRingedSpace.{u}} {X Y Z : Over B} (f : X ⟶ Z)
  [IsOpenImmersion f.left] (g : Y ⟶ Z)
  (H : Set.range g.left.base ⊆ Set.range f.left.base)

/-- The factorization of a morphism `g` over `B` through an open immersion `f` over `B` whose image
contains that of `g`, as a morphism over `B`. -/
noncomputable def liftOver : Y ⟶ X :=
  Over.homMk (lift f.left g.left H) (by rw [← Over.w f, lift_fac_assoc, Over.w])

/-- The morphism of locally ringed spaces underlying `liftOver f g H` is the lift of `g` through
`f`. -/
@[simp]
theorem liftOver_left : (liftOver f g H).left = lift f.left g.left H :=
  (rfl)

/-- The lift of `g` through `f`, followed by `f`, is `g`. -/
@[reassoc (attr := simp)]
theorem liftOver_fac : liftOver f g H ≫ f = g :=
  Over.OverMorphism.ext (lift_fac f.left g.left H)

/-- A factorization of `g` through `f` over `B` is the lift. -/
theorem liftOver_uniq (l : Y ⟶ X) (hl : l ≫ f = g) : l = liftOver f g H :=
  Over.OverMorphism.ext <| lift_uniq f.left g.left H l.left <| by rw [← Over.comp_left, hl]

end Over

end IsOpenImmersion

end AlgebraicGeometry.LocallyRingedSpace

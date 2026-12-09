/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import TauCeti.AlgebraicGeometry.FormalScheme.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Pullback.Flat

/-!
# Flat morphisms of formal schemes

A morphism of formal schemes is flat when its maps on local rings are flat. This condition
is stable under composition, holds for open immersions, and can be checked on an open cover
of the source. On ordinary schemes it agrees with Mathlib's flatness predicate.

Pullback along a flat formal morphism is exact on all sheaves of modules. This applies in
particular to exact sequences of coherent modules, without requiring the modules themselves
to be flat. The pullback used here is Mathlib's sheaf-module pullback along
`TauCeti.FormalScheme.toRingCatSheafHom`, following Mathlib's
`AlgebraicGeometry.Scheme.Hom.toRingCatSheafHom`.
Exactness follows from the ringed-space stalk formula and
`TauCeti.SheafOfModules.preservesHomology_pullback_of_flat`.

## References

* A. Grothendieck and J. Dieudonné, *Éléments de géométrie algébrique I*, Ch. I, §10.
* The Stacks Project, *Sheaves of Modules*, the section on flat morphisms of ringed spaces.
-/

public section

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace

universe u v

namespace TauCeti.FormalScheme

variable {X Y Z : FormalScheme.{u}}

/-- A morphism of formal schemes is flat if its homomorphisms on local rings are flat. -/
@[mk_iff]
class Flat (f : X ⟶ Y) : Prop where
  /-- The induced homomorphism on each local ring is flat. -/
  stalkMap (f) (x : X) : (f.hom.stalkMap x).hom.Flat

namespace Flat

variable (f : X ⟶ Y)

/-- Every open immersion of formal schemes is flat. -/
instance (priority := 900) of_isOpenImmersion
    [LocallyRingedSpace.IsOpenImmersion (forgetToLocallyRingedSpace.map f)] : Flat f := by
  have : LocallyRingedSpace.IsOpenImmersion f.hom :=
    inferInstanceAs (LocallyRingedSpace.IsOpenImmersion (forgetToLocallyRingedSpace.map f))
  exact ⟨fun x ↦ .of_bijective (ConcreteCategory.bijective_of_isIso (f.hom.stalkMap x))⟩

/-- A morphism from the empty formal scheme is flat. -/
instance of_isEmpty [IsEmpty X] : Flat f :=
  ⟨fun x ↦ isEmptyElim x⟩

/-- Composites of flat morphisms of formal schemes are flat. -/
instance comp (g : Y ⟶ Z) [Flat f] [Flat g] : Flat (f ≫ g) := by
  constructor
  intro x
  have hcomp : (f ≫ g).hom = f.hom ≫ g.hom :=
    forgetToLocallyRingedSpace.map_comp f g
  rw [hcomp]
  exact (LocallyRingedSpace.stalkMap_comp f.hom g.hom x) ▸
    (stalkMap g (f.hom.base x)).comp (stalkMap f x)

/-- Composing with an open immersion of the target does not change flatness. -/
@[simp]
theorem comp_iff_of_isOpenImmersion (g : Y ⟶ Z)
    [LocallyRingedSpace.IsOpenImmersion (forgetToLocallyRingedSpace.map g)] :
    Flat (f ≫ g) ↔ Flat f := by
  have : LocallyRingedSpace.IsOpenImmersion g.hom :=
    inferInstanceAs (LocallyRingedSpace.IsOpenImmersion (forgetToLocallyRingedSpace.map g))
  refine ⟨fun h ↦ ⟨fun x ↦ ?_⟩, fun _ ↦ inferInstance⟩
  have hx := stalkMap (f ≫ g) x
  have hcomp : (f ≫ g).hom = f.hom ≫ g.hom :=
    forgetToLocallyRingedSpace.map_comp f g
  rw [hcomp] at hx
  have he := LocallyRingedSpace.stalkMap_comp f.hom g.hom x
  have hx' := he ▸ hx
  exact (RingHom.Flat.comp_iff_of_bijective_right
    (ConcreteCategory.bijective_of_isIso (g.hom.stalkMap (f.hom.base x)))).mp hx'

/-- Flatness can be checked after precomposition with any jointly surjective family of open
immersions. In particular it can be checked on affine formal charts. -/
theorem iff_of_openCover {ι : Type v} {U : ι → FormalScheme.{u}}
    (j : ∀ i, U i ⟶ X) [∀ i, LocallyRingedSpace.IsOpenImmersion
      (forgetToLocallyRingedSpace.map (j i))]
    (hj : ∀ x : X, ∃ i y, (j i).hom.base y = x) :
    Flat f ↔ ∀ i, Flat (j i ≫ f) := by
  refine ⟨fun _ _ ↦ inferInstance, fun h ↦ ⟨fun x ↦ ?_⟩⟩
  obtain ⟨i, y, rfl⟩ := hj x
  have := h i
  have : LocallyRingedSpace.IsOpenImmersion (j i).hom :=
    inferInstanceAs (LocallyRingedSpace.IsOpenImmersion (forgetToLocallyRingedSpace.map (j i)))
  have hy := stalkMap (j i ≫ f) y
  have hcomp : (j i ≫ f).hom = (j i).hom ≫ f.hom :=
    forgetToLocallyRingedSpace.map_comp (j i) f
  rw [hcomp] at hy
  have he := LocallyRingedSpace.stalkMap_comp (j i).hom f.hom y
  have hy' := he ▸ hy
  exact (RingHom.Flat.comp_iff_of_bijective_left
    (ConcreteCategory.bijective_of_isIso ((j i).hom.stalkMap y))).mp hy'

/-- Flatness is local on the source, expressed using restrictions to an open cover. -/
theorem iff_of_iSup_eq_top {ι : Type v} (U : ι → Opens X) (hU : iSup U = ⊤) :
    Flat f ↔ ∀ i, Flat (X.ofRestrict (U i) ≫ f) := by
  apply iff_of_openCover f (fun i ↦ X.ofRestrict (U i))
  intro x
  have hx : x ∈ iSup U := hU ▸ Set.mem_univ x
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
  have hrange := X.range_ofRestrict (U i)
  exact ⟨i, (Set.ext_iff.mp hrange x).mpr hi⟩

end Flat

/-- A morphism of ordinary schemes is flat as a formal morphism exactly when it is flat as a
scheme morphism. -/
@[simp]
theorem flat_ofScheme_map_iff {S T : Scheme.{u}} (f : S ⟶ T) :
    Flat (ofScheme.map f) ↔ AlgebraicGeometry.Flat f := by
  rw [flat_iff, AlgebraicGeometry.Flat.iff_flat_stalkMap]
  -- The scheme embedding retains the locally ringed space and its stalk maps.
  rfl

instance {S T : Scheme.{u}} (f : S ⟶ T) [AlgebraicGeometry.Flat f] : Flat (ofScheme.map f) :=
  (flat_ofScheme_map_iff f).mpr inferInstance

/-- The morphism of sheaves of rings underlying a morphism of formal schemes, for use with
Mathlib's pullback and pushforward of sheaves of modules. -/
def toRingCatSheafHom (f : X ⟶ Y) :
    SheafOfModules.ringCatSheaf Y.sheaf ⟶
      ((Opens.map f.hom.base).sheafPushforwardContinuous RingCat.{u} _ _).obj
        (SheafOfModules.ringCatSheaf X.sheaf) where
  hom := Functor.whiskerRight f.hom.c _

/-- Forgetting commutativity does not change the action on sections. -/
@[simp]
theorem toRingCatSheafHom_app (f : X ⟶ Y) (U : (Opens Y)ᵒᵖ) :
    (toRingCatSheafHom f).hom.app U = (forget₂ CommRingCat RingCat).map (f.hom.c.app U) :=
  (rfl)

/-- The ringed-space stalk map used by sheaf-module pullback is the formal morphism's stalk
map. -/
@[simp]
theorem ringStalkMap_toRingCatSheafHom (f : X ⟶ Y) (x : X) :
    SheafOfModules.ringStalkMap (toRingCatSheafHom f) x = f.hom.stalkMap x := by
  refine TopCat.Presheaf.stalk_hom_ext _ fun U hx ↦ ?_
  ext r
  rw [CommRingCat.comp_apply, CommRingCat.comp_apply, SheafOfModules.ringStalkMap_germ]
  exact (PresheafedSpace.stalkMap_germ_apply f.hom.toHom U x hx r).symm

/-- Pushforward of sheaves of modules along a formal morphism has a left adjoint. -/
instance isRightAdjoint_pushforward (f : X ⟶ Y) :
    (_root_.SheafOfModules.pushforward.{u} (toRingCatSheafHom f)).IsRightAdjoint := by
  have : (_root_.PresheafOfModules.pushforward.{u}
      (toRingCatSheafHom f).hom).IsRightAdjoint :=
    Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top
      (_root_.PresheafOfModules.pullbackObjIsDefined_eq_top _)
  exact (_root_.SheafOfModules.PullbackConstruction.adjunction
    (toRingCatSheafHom f)).isRightAdjoint

namespace Flat

variable (f : X ⟶ Y) [Flat f]

/-- Pullback along a flat morphism of formal schemes preserves homology of sheaves of modules.
In particular, it preserves short exact sequences of coherent modules. -/
instance preservesHomology_pullback :
    (_root_.SheafOfModules.pullback.{u} (toRingCatSheafHom f)).PreservesHomology :=
  SheafOfModules.preservesHomology_pullback_of_flat (toRingCatSheafHom f) fun x ↦ by
    simpa using stalkMap f x

/-- Pullback along a flat morphism of formal schemes preserves finite limits of sheaves of
modules. -/
instance preservesFiniteLimits_pullback :
    PreservesFiniteLimits (_root_.SheafOfModules.pullback.{u} (toRingCatSheafHom f)) :=
  SheafOfModules.preservesFiniteLimits_pullback_of_flat (toRingCatSheafHom f) fun x ↦ by
    simpa using stalkMap f x

end Flat

end TauCeti.FormalScheme

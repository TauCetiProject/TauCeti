/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Pullback.Flat
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
public import Mathlib.AlgebraicGeometry.Fiber
import TauCeti.AlgebraicGeometry.Fibers.BaseChange

/-!
# Exactness of flat pullback

Pullback of sheaves of modules along a flat morphism of schemes `f : X ⟶ Y` is exact: it preserves
monomorphisms, homology and finite limits. This holds for all sheaves of modules, not only
quasi-coherent ones, so `f^*` carries an injective resolution of a sheaf of modules to a resolution
of its pullback. No finiteness or Noetherian hypothesis is needed.

As a morphism of ringed spaces, `f` has the stalk maps `Scheme.Hom.stalkMap`
(`AlgebraicGeometry.Scheme.Hom.ringStalkMap_toRingCatSheafHom`), and these are flat
(`AlgebraicGeometry.Flat.iff_flat_stalkMap`). So the results for flat morphisms of ringed spaces
of `TauCeti.Algebra.Category.ModuleCat.Sheaf.Pullback.Flat` apply.
Consequently its right adjoint, direct image, preserves injective module sheaves.

## Main declarations

* `AlgebraicGeometry.Scheme.Modules.preservesMonomorphisms_pullback_of_flat`,
  `AlgebraicGeometry.Scheme.Modules.preservesHomology_pullback_of_flat` and
  `AlgebraicGeometry.Scheme.Modules.preservesFiniteLimits_pullback_of_flat`: the instances saying
  that pullback along a flat morphism of schemes is exact.
* `AlgebraicGeometry.Scheme.Modules.jointlyFaithful_pullback_of_isOpenCover_opensRange`: pullbacks
  along an open cover are jointly faithful.
* `CategoryTheory.IsPullback.mono_fiber_pullback`: fibrewise injectivity of a functional
  into the structure sheaf is preserved by base change.

## References

* The Stacks Project, *Sheaves of Modules*, the section on flat morphisms of ringed spaces.
-/

public section

open CategoryTheory Limits

namespace AlgebraicGeometry

universe u

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- The stalk maps of a morphism of schemes, viewed as a morphism of ringed spaces through
`Scheme.Hom.toRingCatSheafHom`, are its stalk maps `Scheme.Hom.stalkMap`. -/
@[simp]
lemma Scheme.Hom.ringStalkMap_toRingCatSheafHom (x : X) :
    TauCeti.SheafOfModules.ringStalkMap f.toRingCatSheafHom x = f.stalkMap x := by
  refine TopCat.Presheaf.stalk_hom_ext _ fun U hx ↦ ?_
  ext r
  rw [CommRingCat.comp_apply, CommRingCat.comp_apply, TauCeti.SheafOfModules.ringStalkMap_germ]
  exact (f.germ_stalkMap_apply U x hx r).symm

namespace Scheme.Modules

section Flat

variable [Flat f]

/-- The stalk maps of a flat morphism of schemes, as a morphism of ringed spaces, are flat. -/
private lemma flat_ringStalkMap (x : X) :
    (TauCeti.SheafOfModules.ringStalkMap f.toRingCatSheafHom x).hom.Flat := by
  simpa using Flat.stalkMap f x

/-- Pullback along a flat morphism of schemes preserves monomorphisms of sheaves of modules. -/
instance preservesMonomorphisms_pullback_of_flat : (pullback f).PreservesMonomorphisms :=
  TauCeti.SheafOfModules.preservesMonomorphisms_pullback_of_flat _ (flat_ringStalkMap f)

/-- Direct image along a flat morphism preserves injective module sheaves. -/
instance pushforwardPreservesInjectiveObjects : (pushforward f).PreservesInjectiveObjects :=
  Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (pullbackPushforwardAdjunction f)

/-- Pullback along a flat morphism of schemes preserves homology: it is an exact functor on
sheaves of modules. -/
instance preservesHomology_pullback_of_flat : (pullback f).PreservesHomology :=
  TauCeti.SheafOfModules.preservesHomology_pullback_of_flat _ (flat_ringStalkMap f)

/-- Pullback along a flat morphism of schemes preserves finite limits of sheaves of modules. -/
instance preservesFiniteLimits_pullback_of_flat : PreservesFiniteLimits (pullback f) :=
  TauCeti.SheafOfModules.preservesFiniteLimits_pullback_of_flat _ (flat_ringStalkMap f)

end Flat

/-- **Pullbacks along an open cover are jointly faithful**: two morphisms of modules agree as soon
as their pullbacks along a family of open immersions whose images cover the scheme agree. Pullback
along an open immersion preserves equalizers, being flat, and these pullbacks jointly reflect
isomorphisms (`isIso_iff_of_isOpenCover_opensRange`). -/
theorem jointlyFaithful_pullback_of_isOpenCover_opensRange {ι : Type*} {U : ι → Scheme.{u}}
    (g : ∀ i, U i ⟶ Y) [∀ i, IsOpenImmersion (g i)]
    (hg : TopologicalSpace.IsOpenCover fun i ↦ (g i).opensRange) :
    JointlyFaithful fun i ↦ pullback (g i) :=
  JointlyReflectIsomorphisms.jointlyFaithful
    ⟨fun φ _ ↦ (isIso_iff_of_isOpenCover_opensRange g hg φ).mpr inferInstance⟩

end Scheme.Modules

end AlgebraicGeometry

namespace CategoryTheory.IsPullback

open AlgebraicGeometry Scheme.Modules MonoidalCategory

variable {X X' S S' : Scheme.{u}} {f : X ⟶ S} {f' : X' ⟶ S'}
  {g : S' ⟶ S} {g' : X' ⟶ X}

/-- A functional that is injective on every residue-field fibre stays fibrewise injective
after base change of the family. -/
theorem mono_fiber_pullback (H : IsPullback g' f' f g)
    {M : X.Modules} (φ : M ⟶ 𝟙_ X.Modules)
    (hφ : ∀ s : S, Mono ((Scheme.Modules.pullback (f.fiberι s)).map φ ≫
      (pullbackObjUnitIso (f.fiberι s)).hom)) (s' : S') :
    Mono ((Scheme.Modules.pullback (f'.fiberι s')).map ((Scheme.Modules.pullback g').map φ ≫
      (pullbackObjUnitIso g').hom) ≫ (pullbackObjUnitIso (f'.fiberι s')).hom) := by
  let a := H.toCommSq.fiberBaseChangeMap s'
  have hflat : Flat (Spec.map (g.residueFieldMap s')) := by
    rw [Flat.SpecMap_iff, RingHom.Flat]
    infer_instance
  have : Flat a :=
    MorphismProperty.of_isPullback (H.isPullback_fiberBaseChangeMap s').flip hflat
  have := hφ (g s')
  have : Mono ((Scheme.Modules.pullback (f.fiberι (g s'))).map φ) :=
    mono_of_mono _ (pullbackObjUnitIso (f.fiberι (g s'))).hom
  have : Mono ((Scheme.Modules.pullback (f.fiberι (g s')) ⋙ Scheme.Modules.pullback a).map φ) :=
    inferInstanceAs (Mono ((Scheme.Modules.pullback a).map
      ((Scheme.Modules.pullback (f.fiberι (g s'))).map φ)))
  let e := pullbackCompIsoOfCommSq
    (CommSq.mk (H.toCommSq.fiberBaseChangeMap_comp_fiberι s'))
  have : Mono ((Scheme.Modules.pullback g' ⋙ Scheme.Modules.pullback (f'.fiberι s')).map φ) :=
    mono_of_mono_fac (e.inv.naturality φ)
  rw [Functor.map_comp, ← Functor.comp_map]
  infer_instance

end CategoryTheory.IsPullback

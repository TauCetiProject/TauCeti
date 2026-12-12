/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Pullback.Flat
public import TauCeti.AlgebraicGeometry.Modules.BaseStalk
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Flat.BaseStalk

/-!
# Exactness of flat pullback

Pullback of sheaves of modules along a flat morphism of schemes `f : X ⟶ Y` is exact: it preserves
monomorphisms, homology and finite limits. This holds for all sheaves of modules, not only
quasi-coherent ones, so `f^*` carries an injective resolution of a sheaf of modules to a resolution
of its pullback. No finiteness or Noetherian hypothesis is needed.

For pullback along an open immersion, the canonical semilinear map on stalks is
bijective. After base change to an affine open, flatness over the original base
stalk implies flatness over the coordinate ring of the affine open.

As a morphism of ringed spaces, `f` has the stalk maps `Scheme.Hom.stalkMap`
(`AlgebraicGeometry.Scheme.Hom.ringStalkMap_toRingCatSheafHom`), and these are flat
(`AlgebraicGeometry.Flat.iff_flat_stalkMap`). So the results for flat morphisms of ringed spaces
of `TauCeti.Algebra.Category.ModuleCat.Sheaf.Pullback.Flat` apply.

## Main declarations

* `AlgebraicGeometry.Scheme.Modules.preservesMonomorphisms_pullback_of_flat`,
  `AlgebraicGeometry.Scheme.Modules.preservesHomology_pullback_of_flat` and
  `AlgebraicGeometry.Scheme.Modules.preservesFiniteLimits_pullback_of_flat`: the instances saying
  that pullback along a flat morphism of schemes is exact.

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

variable [Flat f]

/-- The stalk maps of a flat morphism of schemes, as a morphism of ringed spaces, are flat. -/
private lemma flat_ringStalkMap (x : X) :
    (TauCeti.SheafOfModules.ringStalkMap f.toRingCatSheafHom x).hom.Flat := by
  simpa using Flat.stalkMap f x

/-- Pullback along a flat morphism of schemes preserves monomorphisms of sheaves of modules. -/
instance preservesMonomorphisms_pullback_of_flat : (pullback f).PreservesMonomorphisms :=
  TauCeti.SheafOfModules.preservesMonomorphisms_pullback_of_flat _ (flat_ringStalkMap f)

/-- Pullback along a flat morphism of schemes preserves homology: it is an exact functor on
sheaves of modules. -/
instance preservesHomology_pullback_of_flat : (pullback f).PreservesHomology :=
  TauCeti.SheafOfModules.preservesHomology_pullback_of_flat _ (flat_ringStalkMap f)

/-- Pullback along a flat morphism of schemes preserves finite limits of sheaves of modules. -/
instance preservesFiniteLimits_pullback_of_flat : PreservesFiniteLimits (pullback f) :=
  TauCeti.SheafOfModules.preservesFiniteLimits_pullback_of_flat _ (flat_ringStalkMap f)

section Stalks

open scoped TensorProduct in
/-- The canonical semilinear map on module stalks is bijective for an open immersion. -/
theorem bijective_toPullbackStalkSemilinear {X Y : Scheme.{u}}
    (p : Y ⟶ X) [IsOpenImmersion p] (M : X.Modules) (y : Y) :
    Function.Bijective (TauCeti.SheafOfModules.toPullbackStalkSemilinear
      p.toRingCatSheafHom M y) := by
  -- Use the scheme stalk types for the rings, and the stalk algebra of the pullback comparison.
  let : Algebra (X.presheaf.stalk (p y)) (Y.presheaf.stalk y) :=
    TauCeti.SheafOfModules.stalkAlgebra p.toRingCatSheafHom y
  have he : Function.Bijective (algebraMap (X.presheaf.stalk (p y)) (Y.presheaf.stalk y)) := by
    have h := ConcreteCategory.bijective_of_isIso (p.stalkMap y)
    simpa only [TauCeti.SheafOfModules.stalkAlgebra, RingHom.algebraMap_toAlgebra,
      Scheme.Hom.ringStalkMap_toRingCatSheafHom] using h
  let e := LinearEquiv.ofBijective (Algebra.linearMap (X.presheaf.stalk (p y))
    (Y.presheaf.stalk y)) he
  let lid := TensorProduct.lid (X.presheaf.stalk (p y)) (M.presheaf.stalk (p y))
  let e' := TensorProduct.congr e (LinearEquiv.refl _ (M.presheaf.stalk (p y)))
  let e'' := TauCeti.SheafOfModules.pullbackStalkEquiv p.toRingCatSheafHom M y
  have he_one : e 1 = 1 :=
    map_one (algebraMap (X.presheaf.stalk (p y)) (Y.presheaf.stalk y))
  have ht (m : M.presheaf.stalk (p y)) :
      TauCeti.SheafOfModules.toPullbackStalkSemilinear p.toRingCatSheafHom M y m =
        e'' (e' (lid.symm m)) := by
    refine (TauCeti.SheafOfModules.toPullbackStalkSemilinear_apply
      p.toRingCatSheafHom M y m).trans ?_
    simp only [lid, e', TensorProduct.lid_symm_apply, TensorProduct.congr_tmul,
      LinearEquiv.refl_apply, he_one]
    exact TauCeti.SheafOfModules.toPullbackStalk_apply p.toRingCatSheafHom M y m
  rw [funext ht]
  exact e''.bijective.comp (e'.bijective.comp lid.symm.bijective)

/-- Flatness over the base stalk implies flatness over the affine chart's ring after pullback
along an affine open immersion. -/
theorem flat_stalk_pullback_affine_open {X S Y : Scheme.{u}} {R : Type u} [CommRing R]
    {f : X ⟶ S} {q : Spec (.of R) ⟶ S} [IsOpenImmersion q]
    {p : Y ⟶ X} {g : Y ⟶ Spec (.of R)} (H : IsPullback p g f q)
    (M : X.Modules) (y : Y)
    (hM : letI := M.stalkModuleOver f (p y)
      Module.Flat (S.presheaf.stalk (f (p y))) (M.presheaf.stalk (p y))) :
    letI : Y.Over (Spec (.of R)) := ⟨g⟩
    Module.Flat R (((pullback p).obj M).presheaf.stalk y) := by
  let : Y.Over (Spec (.of R)) := ⟨g⟩
  let := M.stalkModuleOver f (p y)
  let E := Scheme.stalkMapIsoOfIsPullback H y (p y) rfl
  let z : PrimeSpectrum R := g y
  let η := ((Scheme.ΓSpecIso (.of R)).inv ≫
    (Spec (.of R)).presheaf.germ ⊤ z trivial).hom
  let a : R →+* S.presheaf.stalk (f (p y)) := E.inv.left.hom.comp η
  let : Algebra R (S.presheaf.stalk (f (p y))) := a.toAlgebra
  let : Module R (M.presheaf.stalk (p y)) := Module.compHom _ a
  let : IsScalarTower R (S.presheaf.stalk (f (p y))) (M.presheaf.stalk (p y)) :=
    IsScalarTower.of_compHom _ _ _
  have : Module.Flat R (S.presheaf.stalk (f (p y))) :=
    RingHom.flat_algebraMap_iff.mp <|
      (Scheme.flat_germ_of_spec z).comp
        (RingHom.Flat.of_bijective (ConcreteCategory.bijective_of_isIso E.inv.left))
  let : Module.Flat (S.presheaf.stalk (f (p y))) (M.presheaf.stalk (p y)) := hM
  have : Module.Flat R (M.presheaf.stalk (p y)) :=
    Module.Flat.trans R (S.presheaf.stalk (f (p y))) (M.presheaf.stalk (p y))
  -- The unit on stalks is semilinear over the source stalk map. The pullback square
  -- identifies its two restrictions of scalars to the affine base ring.
  let t := TauCeti.SheafOfModules.toPullbackStalkSemilinear p.toRingCatSheafHom M y
  have hmap (r : R) : p.stalkMap y ((f.stalkMap (p y)) (a r)) = Y.baseRingToStalk R y r := by
    have hp : E.hom.right = p.stalkMap y := by
      simp [E, Scheme.stalkMapIsoOfIsPullback]
    have h := ConcreteCategory.congr_hom E.hom.w (a r)
    simp only [Arrow.mk_hom, CommRingCat.comp_apply] at h
    -- Evaluate the left component of the inverse square before using commutativity.
    have hleft : E.hom.left (a r) = η r := by
      change E.hom.left (E.inv.left (η r)) = η r
      rw [← CommRingCat.comp_apply]
      exact ConcreteCategory.congr_hom (congrArg Arrow.Hom.left E.inv_hom_id) (η r)
    rw [hp, hleft] at h
    refine h.symm.trans ?_
    have hg : (Spec (.of R)).presheaf.germ ⊤ z trivial ≫ g.stalkMap y =
        g.appTop ≫ Y.presheaf.germ ⊤ y trivial :=
      g.germ_stalkMap ⊤ y (by trivial)
    simp only [η, CommRingCat.hom_comp, RingHom.comp_apply,
      Scheme.baseRingToStalk_apply, Scheme.Modules.baseRingToGlobalSections_apply]
    exact (CommRingCat.comp_apply _ _ _).symm.trans
      ((ConcreteCategory.congr_hom hg _).trans (CommRingCat.comp_apply _ _ _))
  let tR : M.presheaf.stalk (p y) →ₗ[R] ((pullback p).obj M).presheaf.stalk y :=
    { toFun := t
      map_add' := t.map_add
      map_smul' := fun r m ↦ by
        -- Unfold both base-ring actions to apply semilinearity on the stalks.
        change t (f.stalkMap (p y) (a r) • m) = Y.baseRingToStalk R y r • t m
        refine (t.map_smulₛₗ _ _).trans (congrArg (· • t m) ?_)
        exact (congrArg (fun k : (X.presheaf.stalk (p y)) ⟶ (Y.presheaf.stalk y) ↦
          k ((f.stalkMap (p y)) (a r))) (p.ringStalkMap_toRingCatSheafHom y)).trans (hmap r) }
  have : IsOpenImmersion p := MorphismProperty.of_isPullback H.flip inferInstance
  have htBij : Function.Bijective tR := bijective_toPullbackStalkSemilinear p M y
  exact Module.Flat.of_linearEquiv (LinearEquiv.ofBijective tR htBij).symm

end Stalks

end Scheme.Modules

end AlgebraicGeometry

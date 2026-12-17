/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Pullback.Flat
public import TauCeti.AlgebraicGeometry.Modules.BaseStalk
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Flat.BaseStalk
import TauCeti.AlgebraicGeometry.Pullback.OpenImmersion

/-!
# Exactness of flat pullback

Pullback of sheaves of modules along a flat morphism of schemes `f : X ⟶ Y` is exact: it preserves
monomorphisms, homology and finite limits. This holds for all sheaves of modules, not only
quasi-coherent ones, so `f^*` carries an injective resolution of a sheaf of modules to a resolution
of its pullback. No finiteness or Noetherian hypothesis is needed.

After base change to an affine open, flatness over the original base stalk implies flatness over
the coordinate ring of the affine open.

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

variable {X S Y : Scheme.{u}} {R : Type u} [CommRing R]
  {f : X ⟶ S} {q : Spec (.of R) ⟶ S} [IsOpenImmersion q]
  {p : Y ⟶ X} {g : Y ⟶ Spec (.of R)} (H : IsPullback p g f q)

/-- Pull the affine chart's germ map back through the isomorphism of base stalks. -/
private noncomputable def affinePullbackBaseRingToStalk (y : Y) :
    R →+* S.presheaf.stalk (f (p y)) :=
  (Scheme.stalkMapIsoOfIsPullback H y (p y) rfl).inv.left.hom.comp
    (((Scheme.ΓSpecIso (.of R)).inv ≫ (Spec (.of R)).presheaf.germ ⊤ (g y) trivial).hom)

/-- The affine chart's ring maps flatly to the original base stalk. -/
private lemma flat_affinePullbackBaseRingToStalk (y : Y) :
    (affinePullbackBaseRingToStalk H y).Flat := by
  let E := Scheme.stalkMapIsoOfIsPullback H y (p y) rfl
  exact (g y).flat_ΓSpecIso_inv_comp_germ.comp
    (RingHom.Flat.of_bijective (ConcreteCategory.bijective_of_isIso E.inv.left))

/-- The stalk square identifies the two scalar maps from the affine chart's ring. -/
private lemma stalkMap_affinePullbackBaseRingToStalk (y : Y) (r : R) :
    letI : Y.Over (Spec (.of R)) := ⟨g⟩
    p.stalkMap y (f.stalkMap (p y) (affinePullbackBaseRingToStalk H y r)) =
      Y.baseRingToStalk R y r := by
  let : Y.Over (Spec (.of R)) := ⟨g⟩
  let E := Scheme.stalkMapIsoOfIsPullback H y (p y) rfl
  let η := ((Scheme.ΓSpecIso (.of R)).inv ≫ (Spec (.of R)).presheaf.germ ⊤ (g y) trivial).hom
  have h := ConcreteCategory.congr_hom (Arrow.iso_w' E) (η r)
  have hp : E.hom.right = p.stalkMap y := Scheme.stalkMapIsoOfIsPullback_hom_right H y
  rw [CommRingCat.comp_apply, CommRingCat.comp_apply, hp] at h
  exact h.symm.trans
    (DFunLike.congr_fun (Scheme.baseRingToStalk_eq_stalkMap_comp_germ R Y y) r).symm

/-- Flatness over the base stalk implies flatness over the affine chart's ring after pullback
along an affine open immersion. -/
theorem flat_stalk_pullback_affine_open {X S Y : Scheme.{u}} {R : Type u} [CommRing R]
    {f : X ⟶ S} {q : Spec (.of R) ⟶ S} [hq : IsOpenImmersion q]
    {p : Y ⟶ X} {g : Y ⟶ Spec (.of R)} (M : X.Modules) (H : IsPullback p g f q) (y : Y)
    (hM : letI := M.stalkModuleOver f (p y)
      Module.Flat (S.presheaf.stalk (f (p y))) (M.presheaf.stalk (p y))) :
    letI : Y.Over (Spec (.of R)) := ⟨g⟩
    Module.Flat R (((pullback p).obj M).presheaf.stalk y) := by
  let : Y.Over (Spec (.of R)) := ⟨g⟩
  let := M.stalkModuleOver f (p y)
  -- First restrict scalars through the flat map from the affine chart's ring.
  let a := affinePullbackBaseRingToStalk H y
  let : Algebra R (S.presheaf.stalk (f (p y))) := a.toAlgebra
  let : Module R (M.presheaf.stalk (p y)) := Module.compHom _ a
  let : IsScalarTower R (S.presheaf.stalk (f (p y))) (M.presheaf.stalk (p y)) :=
    IsScalarTower.of_compHom _ _ _
  have : Module.Flat R (S.presheaf.stalk (f (p y))) :=
    RingHom.flat_algebraMap_iff.mp (flat_affinePullbackBaseRingToStalk H y)
  let : Module.Flat (S.presheaf.stalk (f (p y))) (M.presheaf.stalk (p y)) := hM
  have : Module.Flat R (M.presheaf.stalk (p y)) :=
    Module.Flat.trans R (S.presheaf.stalk (f (p y))) (M.presheaf.stalk (p y))
  -- The stalk square makes the semilinear unit linear over the affine chart's ring.
  let t := TauCeti.SheafOfModules.toPullbackStalkSemilinear p.toRingCatSheafHom M y
  have hsource (r : R) (m : M.presheaf.stalk (p y)) : r • m = a r • m :=
    MulAction.compHom_smul_def a.toMonoidHom r m
  let tR : M.presheaf.stalk (p y) →ₗ[R] ((pullback p).obj M).presheaf.stalk y :=
    { toFun := t
      map_add' := t.map_add
      map_smul' := fun r m ↦ by
        rw [hsource, MulAction.compHom_smul_def (f.stalkMap (p y)).hom.toMonoidHom (a r) m]
        have htarget := ((pullback p).obj M).base_smul_stalk_def y R r (t m)
        refine (t.map_smulₛₗ _ _).trans ((congrArg (· • t m) ?_).trans htarget.symm)
        exact (congrArg (fun k : (X.presheaf.stalk (p y)) ⟶ (Y.presheaf.stalk y) ↦
          k ((f.stalkMap (p y)) (a r))) (p.ringStalkMap_toRingCatSheafHom y)).trans
            (stalkMap_affinePullbackBaseRingToStalk H y r) }
  have : IsOpenImmersion p := MorphismProperty.of_isPullback H.flip inferInstance
  have : IsIso (TauCeti.SheafOfModules.ringStalkMap p.toRingCatSheafHom y) := by
    rw [Scheme.Hom.ringStalkMap_toRingCatSheafHom]
    infer_instance
  have htBij : Function.Bijective tR :=
    M.toPullbackStalkSemilinear_bijective p.toRingCatSheafHom y
  exact Module.Flat.of_linearEquiv (LinearEquiv.ofBijective tR htBij).symm

end Stalks

end Scheme.Modules

end AlgebraicGeometry

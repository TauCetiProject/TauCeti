/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.CategoryTheory.Monoidal.Internal.Module
public import Mathlib.CategoryTheory.Monoidal.Mod

/-!
# Module objects in `ModuleCat R`

An `R`-algebra `A` is a monoid object in the monoidal category `ModuleCat R`
(`ModuleCat.monModuleEquivalenceAlgebra`). This file identifies the module objects over this monoid
object with ordinary `A`-modules: `ModuleCat.modEquivalence A : ModuleCat A ≌ Mod (ModuleCat R) A`.
The underlying `R`-module of the module object of an `A`-module `M` is the restriction of scalars
of `M`, and its action is `a ⊗ m ↦ a • m`. This lets one apply results on module objects in
monoidal categories to modules over algebras.

## Main declarations

* `ModuleCat.toMod`: the functor from `A`-modules to module objects over `A` in `ModuleCat R`.
* `ModuleCat.ofMod`: the functor from module objects over `A` to `A`-modules.
* `ModuleCat.modEquivalence`: the equivalence that they form.

## References

* The construction follows `ModuleCat.monModuleEquivalenceAlgebra` in Mathlib.
-/

public section

universe u

open CategoryTheory MonoidalCategory MonObj
open scoped TensorProduct

namespace ModuleCat

attribute [local instance] MonModuleEquivalenceAlgebra.inverseObj

variable {R : Type u} [CommRing R] (A : AlgCat.{u} R)

/-- The action `a ⊗ m ↦ a • m` of the monoid object `A` of `ModuleCat R` on the restriction of
scalars to `R` of an `A`-module `M`. -/
@[expose, instance_reducible]
noncomputable def modObjRestrictScalars (M : ModuleCat.{u} A) :
    ModObj (ModuleCat.of R A) ((restrictScalars (algebraMap R A)).obj M) :=
  letI : Module R M := Module.compHom M (algebraMap R A)
  haveI : IsScalarTower R A M := .of_algebraMap_smul fun _ _ ↦ rfl
  { smul := ofHom (TensorProduct.lift (Algebra.lsmul R R M).toLinearMap)
    one_smul := ModuleCat.hom_ext (TensorProduct.ext' fun _ _ ↦ rfl)
    mul_smul :=
      ModuleCat.hom_ext (TensorProduct.ext_threefold fun a b x ↦ mul_smul (α := A) a b x) }

/-- An `A`-module `M` is a module object over the monoid object `A` of `ModuleCat R`: the underlying
object is the restriction of scalars of `M` to `R`, and the action is `a ⊗ m ↦ a • m`. -/
@[expose, simps obj_X map_hom]
noncomputable def toMod : ModuleCat.{u} A ⥤ Mod (ModuleCat.{u} R) (ModuleCat.of R A) where
  obj M :=
    { X := (restrictScalars (algebraMap R A)).obj M
      mod := modObjRestrictScalars A M }
  map {M N} f :=
    { hom := (restrictScalars (algebraMap R A)).map f
      isModHom :=
        letI := modObjRestrictScalars A M
        letI := modObjRestrictScalars A N
        ⟨ModuleCat.hom_ext (TensorProduct.ext' fun a x ↦ f.hom.map_smul a x)⟩ }

/-- The action of `A` on `(toMod A).obj M` is `a ⊗ m ↦ a • m`. -/
@[simp]
theorem toMod_obj_smul_hom_tmul (M : ModuleCat.{u} A) (a : A) (x : M) :
    dsimp% only [selfLeftAction_actionObj]
      γ[ModuleCat.of R A, ((toMod A).obj M).X].hom (a ⊗ₜ[R] x) = a • x :=
  (rfl)

/-- On a module object over the monoid object `A` of `ModuleCat R`, the image of `r : R` in `A` acts
as `r`. -/
private theorem smul_hom_algebraMap_tmul (N : Mod (ModuleCat.{u} R) (ModuleCat.of R A)) (r : R)
    (x : N.X) : γ[ModuleCat.of R A, N.X].hom (algebraMap R A r ⊗ₜ[R] x) = r • x :=
  -- This is the unit law of `N` on `r ⊗ₜ x`: by definition, the unit `η` of the monoid object `A`
  -- is `algebraMap R A`, and the left unitor sends `r ⊗ₜ x` to `r • x`.
  LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp
    (ModObj.one_smul_self (ModuleCat.of R A) N.X)) (r ⊗ₜ x)

/-- The `A`-module structure `a • x = γ (a ⊗ x)` on a module object over the monoid object `A` of
`ModuleCat R`. -/
@[expose, instance_reducible]
noncomputable def moduleOfMod (N : Mod (ModuleCat.{u} R) (ModuleCat.of R A)) : Module A N.X where
  smul a x := γ[ModuleCat.of R A, N.X].hom (a ⊗ₜ x)
  one_smul x := by
    have h := smul_hom_algebraMap_tmul A N 1 x
    rw [map_one, one_smul] at h
    exact h
  -- This is the associativity law of `N` on `(a ⊗ₜ b) ⊗ₜ x`: by definition, the multiplication of
  -- the monoid object `A` sends `a ⊗ₜ b` to `a * b`.
  mul_smul a b x :=
    LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp
      (ModObj.mul_smul_self (ModuleCat.of R A) N.X)) ((a ⊗ₜ b) ⊗ₜ x)
  smul_zero a :=
    (congrArg _ (TensorProduct.tmul_zero _ a)).trans (map_zero γ[ModuleCat.of R A, N.X].hom)
  smul_add a x y :=
    (congrArg _ (TensorProduct.tmul_add a x y)).trans (map_add γ[ModuleCat.of R A, N.X].hom _ _)
  add_smul a b x :=
    (congrArg _ (TensorProduct.add_tmul a b x)).trans (map_add γ[ModuleCat.of R A, N.X].hom _ _)
  zero_smul x :=
    (congrArg _ (TensorProduct.zero_tmul _ x)).trans (map_zero γ[ModuleCat.of R A, N.X].hom)

/-- A module object over the monoid object `A` of `ModuleCat R` is an `A`-module, with
`a • x = γ (a ⊗ x)`. -/
@[expose]
noncomputable def ofMod : Mod (ModuleCat.{u} R) (ModuleCat.of R A) ⥤ ModuleCat.{u} A where
  obj N :=
    letI := moduleOfMod A N
    ModuleCat.of A N.X
  map {N N'} f :=
    letI := moduleOfMod A N
    letI := moduleOfMod A N'
    ofHom
      { toFun := f.hom.hom
        map_add' := map_add f.hom.hom
        map_smul' a x := LinearMap.congr_fun
          (ModuleCat.hom_ext_iff.mp (IsModHom.smul_hom (A := ModuleCat.of R A) (f := f.hom)))
          (a ⊗ₜ x) }

/-- The underlying type of `(ofMod A).obj N` is that of `N`. -/
theorem ofMod_obj_carrier (N : Mod (ModuleCat.{u} R) (ModuleCat.of R A)) :
    ((ofMod A).obj N : Type u) = N.X :=
  (rfl)

/-- The scalar multiplication of `(ofMod A).obj N` is given by the action on `N`. -/
theorem ofMod_obj_smul (N : Mod (ModuleCat.{u} R) (ModuleCat.of R A)) (a : A)
    (x : (ofMod A).obj N) :
    a • x = γ[ModuleCat.of R A, N.X].hom (a ⊗ₜ[R] x) :=
  (rfl)

/-- `(ofMod A).map f` is `f` on underlying types. -/
@[simp]
theorem ofMod_map_hom_apply {N N' : Mod (ModuleCat.{u} R) (ModuleCat.of R A)} (f : N ⟶ N')
    (x : N.X) : ((ofMod A).map f).hom x = f.hom.hom x :=
  (rfl)

/-- Restricting the scalars of `(ofMod A).obj N` to `R` gives back the `R`-module `N.X`. -/
@[expose]
noncomputable def ofModCompRestrictScalarsIso :
    ofMod A ⋙ restrictScalars (algebraMap R A) ≅ Mod.forget (ModuleCat.of R A) :=
  NatIso.ofComponents fun N ↦
    let e : (restrictScalars (algebraMap R A)).obj ((ofMod A).obj N) ≃ₗ[R] N.X :=
      { __ := AddEquiv.refl N.X
        map_smul' r x := by exact smul_hom_algebraMap_tmul A N r x }
    e.toModuleIso

@[simp]
theorem ofModCompRestrictScalarsIso_hom_app_hom_apply
    (N : Mod (ModuleCat.{u} R) (ModuleCat.of R A)) (x : N.X) :
    dsimp% only [Functor.comp_obj] ((ofModCompRestrictScalarsIso A).hom.app N).hom x = x :=
  (rfl)

-- The body is exposed so that adjunctions and equivalences built from this one have types in terms
-- of `toMod A` and `ofMod A`.
/-- **Modules over an `R`-algebra `A` are module objects** over the monoid object `A` of
`ModuleCat R`. -/
@[expose]
noncomputable def modEquivalence :
    ModuleCat.{u} A ≌ Mod (ModuleCat.{u} R) (ModuleCat.of R A) where
  functor := toMod A
  inverse := ofMod A
  unitIso := NatIso.ofComponents fun M ↦
    let e : M ≃ₗ[A] (ofMod A).obj ((toMod A).obj M) :=
      { __ := AddEquiv.refl M
        map_smul' _ _ := rfl }
    e.toModuleIso
  counitIso := NatIso.ofComponents (fun N ↦
    { hom := .mk' ((ofModCompRestrictScalarsIso A).hom.app N)
        (ModuleCat.hom_ext (TensorProduct.ext' fun _ _ ↦ rfl))
      inv := .mk' ((ofModCompRestrictScalarsIso A).inv.app N)
        (ModuleCat.hom_ext (TensorProduct.ext' fun _ _ ↦ rfl))
      hom_inv_id := Mod.hom_ext _ _ ((ofModCompRestrictScalarsIso A).hom_inv_id_app N)
      inv_hom_id := Mod.hom_ext _ _ ((ofModCompRestrictScalarsIso A).inv_hom_id_app N) })
    fun f ↦ Mod.hom_ext _ _ ((ofModCompRestrictScalarsIso A).hom.naturality f)
  functor_unitIso_comp M := by
    ext x
    rfl

@[simp]
theorem modEquivalence_functor : (modEquivalence A).functor = toMod A :=
  (rfl)

@[simp]
theorem modEquivalence_inverse : (modEquivalence A).inverse = ofMod A :=
  (rfl)

/-- The unit of `modEquivalence A` is the identity on elements. -/
@[simp]
theorem modEquivalence_unitIso_hom_app_hom_apply (M : ModuleCat.{u} A) (x : M) :
    dsimp% only [Functor.comp_obj, Functor.id_obj]
      ((modEquivalence A).unitIso.hom.app M).hom x = x :=
  (rfl)

/-- The inverse of the unit of `modEquivalence A` is the identity on
elements. -/
@[simp]
theorem modEquivalence_unitIso_inv_app_hom_apply (M : ModuleCat.{u} A) (x : M) :
    dsimp% only [Functor.comp_obj, Functor.id_obj]
      ((modEquivalence A).unitIso.inv.app M).hom x = x :=
  (rfl)

/-- The counit of `modEquivalence A` is the identity on elements. -/
@[simp]
theorem modEquivalence_counitIso_hom_app_hom_hom_apply
    (N : Mod (ModuleCat.{u} R) (ModuleCat.of R A)) (x : N.X) :
    dsimp% only [Functor.comp_obj, Functor.id_obj]
      ((modEquivalence A).counitIso.hom.app N).hom.hom x = x :=
  (rfl)

/-- The inverse of the counit of `modEquivalence A` is the identity on
elements. -/
@[simp]
theorem modEquivalence_counitIso_inv_app_hom_hom_apply
    (N : Mod (ModuleCat.{u} R) (ModuleCat.of R A)) (x : N.X) :
    dsimp% only [Functor.comp_obj, Functor.id_obj]
      ((modEquivalence A).counitIso.inv.app N).hom.hom x = x :=
  (rfl)

end ModuleCat

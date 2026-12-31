/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import Mathlib.Algebra.Category.ModuleCat.Algebra
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Module.Shrink
public import Mathlib.RingTheory.Finiteness.Small
public import TauCeti.Algebra.Category.HopfModuleCat.Basic
import Mathlib.CategoryTheory.ObjectProperty.Equivalence
import TauCeti.Algebra.Category.ModuleCat.FullSubcategory

/-!
# Finite-dimensional modules over an algebra

`FiniteHopfModuleCat k H` is the category of left `H`-modules finite-dimensional over `k`: the
full subcategory of `HopfModuleCat k H` (native `ModuleCat H` objects) cut out by
`HopfModuleCat.isFinite`, finiteness tested after native restriction of scalars along
`algebraMap k H`. Their carriers lie in the universe of `k`, so tensor products
over `k`, the scalar field itself, and finite duals can all have the same carrier universe.

The underlying category and its faithful forgetful functors require only a `k`-algebra.
The type synonym keeps additional Hopf-module tensor structures separate from tensor products
over a commutative `H`. In particular, no monoidal structure is installed here.

The inclusion `toHopfModuleCat` into all modules is the identity on underlying modules. It is
fully faithful; `ObjectProperty.fullyFaithfulι` gives the `Functor.FullyFaithful` structure.
The comparison `toFGModuleCat` with finitely generated `H`-modules is fully faithful, and an
equivalence when `H` is finite-dimensional over `k`.

`ofShrink` places any finite-dimensional module, even one in a larger universe, in this category.
`ofShrinkEquiv` is an `H`-linear comparison with the original module; `ofShrinkLinearEquiv` is
its scalar-field-linear version. Morphisms transport by conjugation through these comparisons.

The full-subcategory construction follows Mathlib's `FGModuleCat`. The universe reduction uses
Mathlib's `Module.Finite.small` and `Shrink.linearEquiv`, as in Tau Ceti's `FDRep.ofShrink`.
-/

public noncomputable section

open CategoryTheory

namespace TauCeti

universe u v w

variable (k : Type u) [Field k] (H : Type v) [Ring H] [Algebra k H]

/-- The property of a module of being finite-dimensional over the scalar field. -/
abbrev HopfModuleCat.isFinite : ObjectProperty (HopfModuleCat k H) :=
  fun M => Module.Finite k ((HopfModuleCat.forgetToModule k H).obj M)

/-- Left modules over `H` whose restriction to `k` is finite-dimensional, with carriers in the
universe of `k`. Only the algebra structure is needed for the underlying category. -/
-- Expose the type synonym to retain the native full-subcategory projections and constructors.
-- Implicit reducibility lets tactics typecheck those projections, without allowing instance
-- search to inherit tensor products over `H`.
@[expose, implicit_reducible]
def FiniteHopfModuleCat := (HopfModuleCat.isFinite k H).FullSubcategory

namespace FiniteHopfModuleCat

instance : Category (FiniteHopfModuleCat k H) :=
  inferInstanceAs (Category (ObjectProperty.FullSubcategory _))

instance : Preadditive (FiniteHopfModuleCat k H) :=
  inferInstanceAs (Preadditive (ObjectProperty.FullSubcategory _))

instance : Linear k (FiniteHopfModuleCat k H) :=
  inferInstanceAs (Linear k (ObjectProperty.FullSubcategory _))

/-- The carrier of a finite-dimensional algebra module. -/
@[expose, reducible]
def carrier (M : FiniteHopfModuleCat k H) : Type u := M.obj

instance : CoeSort (FiniteHopfModuleCat k H) (Type u) := ⟨carrier k H⟩

attribute [coe] carrier

instance (M : FiniteHopfModuleCat k H) : AddCommGroup M :=
  inferInstanceAs (AddCommGroup M.obj)

instance (M : FiniteHopfModuleCat k H) : Module H M :=
  inferInstanceAs (Module H M.obj)

-- Prefer the scalar-field action when `H = k`, so dimension lemmas use this canonical action.
instance (priority := 1100) (M : FiniteHopfModuleCat k H) : Module k M :=
  ((ModuleCat.restrictScalars (algebraMap k H)).obj M.obj).isModule

instance (M : FiniteHopfModuleCat k H) : IsScalarTower k H M :=
  IsScalarTower.of_algebraMap_smul fun r x =>
    (ModuleCat.restrictScalars.smul_def (algebraMap k H) r x).symm

instance (M : FiniteHopfModuleCat k H) : Module.Finite k M := M.property

/-- The inclusion of the finite-dimensional modules into all modules. -/
abbrev toHopfModuleCat : FiniteHopfModuleCat k H ⥤ HopfModuleCat k H :=
  ObjectProperty.ι _

instance : (toHopfModuleCat k H).Faithful := ObjectProperty.faithful_ι _

instance : (toHopfModuleCat k H).Full := ObjectProperty.full_ι _

/-- The inclusion sends a morphism to its underlying morphism of `H`-modules. -/
@[simp]
theorem toHopfModuleCat_map {M N : FiniteHopfModuleCat k H} (f : M ⟶ N) :
    (toHopfModuleCat k H).map f = f.hom := (rfl)

instance : (toHopfModuleCat k H).Additive where

instance : (toHopfModuleCat k H).Linear k where

/-- Finiteness over the scalar field implies finite generation over the algebra. -/
theorem isFinite_le_isFG : HopfModuleCat.isFinite k H ≤ ModuleCat.isFG H := by
  intro M hM
  let X : FiniteHopfModuleCat k H := ⟨M, hM⟩
  let : Module.Finite k X := X.property
  exact (ModuleCat.isFG_iff _).mpr (Module.Finite.of_restrictScalars_finite k H X)

/-- Compare finite-dimensional modules with finitely generated algebra modules. -/
def toFGModuleCat : FiniteHopfModuleCat k H ⥤ FGModuleCat.{u} H :=
  ObjectProperty.ιOfLE (isFinite_le_isFG k H)

/-- The finite-module comparison is the inclusion induced by finite generation. -/
theorem toFGModuleCat_eq_ιOfLE :
    toFGModuleCat k H = ObjectProperty.ιOfLE (isFinite_le_isFG k H) := (rfl)

instance : (toFGModuleCat k H).Full :=
  ObjectProperty.full_ιOfLE (isFinite_le_isFG k H)

instance : (toFGModuleCat k H).Faithful :=
  ObjectProperty.faithful_ιOfLE (isFinite_le_isFG k H)

instance : (toFGModuleCat k H).Additive where

/-- Over a finite-dimensional algebra, the comparison with finitely generated modules
is an equivalence. -/
instance [Module.Finite k H] : (toFGModuleCat k H).IsEquivalence where
  essSurj := by
    rw [toFGModuleCat_eq_ιOfLE, ObjectProperty.essSurj_ιOfLE_iff]
    rintro (M : HopfModuleCat k H) hM
    let _ : Module.Finite H M := (ModuleCat.isFG_iff M).mp hM
    exact (HopfModuleCat.isFinite k H).le_isoClosure M (Module.Finite.trans H M)

/-- The comparison keeps the underlying algebra module. -/
@[simp]
theorem toFGModuleCat_obj_obj (M : FiniteHopfModuleCat k H) :
    ((toFGModuleCat k H).obj M).obj = M.obj := (rfl)

/-- The comparison sends a morphism to its underlying algebra-linear map. -/
@[simp]
theorem toFGModuleCat_map_hom {M N : FiniteHopfModuleCat k H} (f : M ⟶ N) :
    ((toFGModuleCat k H).map f).hom =
      eqToHom (toFGModuleCat_obj_obj k H M) ≫ f.hom ≫
        eqToHom (toFGModuleCat_obj_obj k H N).symm := (rfl)

/-- Forget the `H`-action: the inclusion followed by the forgetful functor of all modules,
native restriction of scalars to `k`. -/
abbrev forgetToModule : FiniteHopfModuleCat k H ⥤ ModuleCat.{u} k :=
  toHopfModuleCat k H ⋙ HopfModuleCat.forgetToModule k H

instance : (forgetToModule k H).Faithful :=
  inferInstanceAs (toHopfModuleCat k H ⋙ HopfModuleCat.forgetToModule k H).Faithful

instance : (forgetToModule k H).Additive := inferInstance

instance : (forgetToModule k H).Linear k where

/-- Forget to the native category of finite-dimensional `k`-vector spaces. -/
def forgetToFiniteModule : FiniteHopfModuleCat k H ⥤ FGModuleCat.{u} k :=
  (ModuleCat.isFG k).lift (forgetToModule k H) fun M => M.property

/-- The underlying module of the finite forgetful functor is restriction of scalars. -/
@[simp]
theorem forgetToFiniteModule_obj_obj (M : FiniteHopfModuleCat k H) :
    ((forgetToFiniteModule k H).obj M).obj = (forgetToModule k H).obj M := (rfl)

/-- The finite forgetful functor sends a morphism to its restriction of scalars. -/
@[simp]
theorem forgetToFiniteModule_map_hom {M N : FiniteHopfModuleCat k H} (f : M ⟶ N) :
    ((forgetToFiniteModule k H).map f).hom =
      eqToHom (forgetToFiniteModule_obj_obj k H M) ≫ (forgetToModule k H).map f ≫
        eqToHom (forgetToFiniteModule_obj_obj k H N).symm := (rfl)

/-- The two scalar-field forgetful functors agree after inclusion. -/
def forgetToFiniteModuleCompIso :
    forgetToFiniteModule k H ⋙ forget₂ (FGModuleCat k) (ModuleCat k) ≅ forgetToModule k H :=
  (ModuleCat.isFG k).liftCompιIso _ _

/-- The forward forgetful comparison is the identity on each underlying module. -/
@[simp]
theorem forgetToFiniteModuleCompIso_hom_app (M : FiniteHopfModuleCat k H) :
    (forgetToFiniteModuleCompIso k H).hom.app M =
      eqToHom (forgetToFiniteModule_obj_obj k H M) := (rfl)

/-- The inverse forgetful comparison is the identity on each underlying module. -/
@[simp]
theorem forgetToFiniteModuleCompIso_inv_app (M : FiniteHopfModuleCat k H) :
    (forgetToFiniteModuleCompIso k H).inv.app M =
      eqToHom (forgetToFiniteModule_obj_obj k H M).symm := (rfl)

instance : (forgetToFiniteModule k H).Faithful :=
  Functor.Faithful.of_comp_iso (forgetToFiniteModuleCompIso k H)

instance : (forgetToFiniteModule k H).Additive where

instance : (forgetToFiniteModule k H).Linear k where

/-- Intertwiner spaces between finite-dimensional modules are finite-dimensional over `k`. -/
instance (M N : FiniteHopfModuleCat k H) : Module.Finite k (M ⟶ N) := by
  let : Module.Finite k ((forgetToModule k H).obj M) := M.property
  let : Module.Finite k ((forgetToModule k H).obj N) := N.property
  let e := ModuleCat.homLinearEquiv (R := k) (S := k)
    (M := (forgetToModule k H).obj M) (N := (forgetToModule k H).obj N)
  exact FiniteDimensional.of_injective
    (e.toLinearMap ∘ₗ (forgetToModule k H).mapLinearMap k)
    (e.injective.comp (Functor.map_injective (forgetToModule k H)))

variable {k H}

/-- Bundle a native module that is finite-dimensional over the scalar field. -/
abbrev of (V : Type u) [AddCommGroup V] [Module k V] [Module H V]
    [IsScalarTower k H V] [Module.Finite k V] : FiniteHopfModuleCat k H :=
  ⟨HopfModuleCat.of V, by
    let e : ((ModuleCat.restrictScalars (algebraMap k H)).obj (ModuleCat.of H V)) ≃ₗ[k] V :=
      { AddEquiv.refl V with
        map_smul' := fun r x =>
          (ModuleCat.restrictScalars.smul_def (algebraMap k H) r x).trans
            (IsScalarTower.algebraMap_smul (M := V) H r x) }
    exact Module.Finite.equiv e.symm⟩

/-- Interpret an `H`-linear map as a morphism of finite-dimensional modules. -/
abbrev ofHom {V W : Type u} [AddCommGroup V] [Module k V] [Module H V]
    [IsScalarTower k H V] [Module.Finite k V] [AddCommGroup W] [Module k W] [Module H W]
    [IsScalarTower k H W] [Module.Finite k W] (f : V →ₗ[H] W) :
    of (k := k) (H := H) V ⟶ of (k := k) (H := H) W :=
  ObjectProperty.homMk (HopfModuleCat.ofHom f)

/-- An `H`-linear equivalence gives an isomorphism of bundled finite-dimensional modules. -/
def _root_.LinearEquiv.toFiniteHopfModuleCatIso
    {M N : FiniteHopfModuleCat k H} (e : M ≃ₗ[H] N) : M ≅ N :=
  ObjectProperty.isoMk _ (LinearEquiv.toModuleIso e)

/-- The forward map of the bundled isomorphism is the original linear equivalence. -/
@[simp]
theorem _root_.LinearEquiv.toFiniteHopfModuleCatIso_hom_hom
    {M N : FiniteHopfModuleCat k H} (e : M ≃ₗ[H] N) :
    e.toFiniteHopfModuleCatIso.hom.hom.hom = e.toLinearMap := (rfl)

/-- The inverse map of the bundled isomorphism is the inverse linear equivalence. -/
@[simp]
theorem _root_.LinearEquiv.toFiniteHopfModuleCatIso_inv_hom
    {M N : FiniteHopfModuleCat k H} (e : M ≃ₗ[H] N) :
    e.toFiniteHopfModuleCatIso.inv.hom.hom = e.symm.toLinearMap := (rfl)

/-- An isomorphism of finite-dimensional modules gives an `H`-linear equivalence of the underlying
modules. -/
def isoToLinearEquiv {M N : FiniteHopfModuleCat k H} (e : M ≅ N) : M ≃ₗ[H] N :=
  ((toHopfModuleCat k H).mapIso e).toLinearEquiv

/-- The `H`-linear equivalence of an isomorphism is its forward map. -/
@[simp]
theorem isoToLinearEquiv_apply {M N : FiniteHopfModuleCat k H} (e : M ≅ N) (x : M) :
    isoToLinearEquiv e x = e.hom.hom.hom x := (rfl)

/-- The inverse of the `H`-linear equivalence of an isomorphism is its inverse map. -/
@[simp]
theorem isoToLinearEquiv_symm_apply {M N : FiniteHopfModuleCat k H} (e : M ≅ N) (x : N) :
    (isoToLinearEquiv e).symm x = e.inv.hom.hom x := (rfl)

/-- Two objects of `FiniteHopfModuleCat k H` are isomorphic exactly when they are isomorphic as
`H`-modules. -/
theorem nonempty_iso_iff (M N : FiniteHopfModuleCat k H) :
    Nonempty (M ≅ N) ↔ Nonempty (M ≃ₗ[H] N) :=
  ModuleCat.nonempty_iso_fullSubcategory_iff (C := HopfModuleCat.isFinite k H)

/-- Morphisms of finite-dimensional modules are determined by their native linear maps. -/
@[ext]
theorem hom_ext {M N : FiniteHopfModuleCat k H} {f g : M ⟶ N}
    (h : f.hom.hom = g.hom.hom) : f = g :=
  ObjectProperty.hom_ext _ (HopfModuleCat.hom_ext h)

/-- The native linear map underlying the categorical identity is the identity. -/
@[simp]
theorem hom_hom_id (M : FiniteHopfModuleCat k H) :
    (𝟙 M : M ⟶ M).hom.hom = LinearMap.id := (rfl)

/-- Categorical composition agrees with composition of native linear maps. -/
@[simp]
theorem hom_hom_comp {M N P : FiniteHopfModuleCat k H} (f : M ⟶ N) (g : N ⟶ P) :
    (f ≫ g).hom.hom = g.hom.hom ∘ₗ f.hom.hom := (rfl)

section Shrink

variable (k H) (V : Type w) [AddCommGroup V] [Module k V] [Module H V]
  [IsScalarTower k H V] [Module.Finite k V]

/-- Bundle a finite-dimensional module in the universe of the scalar field, regardless of its
original carrier universe. The `H`-action is transported through `Shrink.linearEquiv H V`. -/
def ofShrink : FiniteHopfModuleCat k H :=
  have : Small.{u} V := Module.Finite.small k V
  have : IsScalarTower k H (Shrink.{u} V) := (equivShrink V).symm.isScalarTower k H
  have : Module.Finite k (Shrink.{u} V) := Module.Finite.equiv (Shrink.linearEquiv k V).symm
  of (k := k) (H := H) (Shrink.{u} V)

/-- Shrinking a finite-dimensional module preserves its native `H`-action. -/
def ofShrinkEquiv : ofShrink k H V ≃ₗ[H] V :=
  have : Small.{u} V := Module.Finite.small k V
  Shrink.linearEquiv H V

/-- The small model has the canonical shrunken carrier. -/
@[simp]
theorem ofShrink_carrier : (ofShrink k H V : Type u) =
    (have : Small.{u} V := Module.Finite.small k V
     Shrink.{u} V) := (rfl)

-- The carrier equality transports between the hidden model and the canonical shrink type.
/-- The shrink comparison is the inverse of the canonical shrinking equivalence. -/
@[simp]
theorem ofShrinkEquiv_apply (x : ofShrink k H V) :
    ofShrinkEquiv k H V x =
      (have : Small.{u} V := Module.Finite.small k V
       (equivShrink V).symm (cast (ofShrink_carrier k H V) x)) := (rfl)

/-- The inverse shrink comparison is the canonical shrinking equivalence on carriers. -/
@[simp]
theorem ofShrinkEquiv_symm_apply (x : V) :
    cast (ofShrink_carrier k H V) ((ofShrinkEquiv k H V).symm x) =
      (have : Small.{u} V := Module.Finite.small k V
       equivShrink V x) := (rfl)

/-- The shrink comparison is also linear over the scalar field. -/
def ofShrinkLinearEquiv : ofShrink k H V ≃ₗ[k] V :=
  (ofShrinkEquiv k H V).restrictScalars k

/-- The scalar-field comparison has the same underlying function as the `H`-linear comparison. -/
@[simp]
theorem ofShrinkLinearEquiv_apply (x : ofShrink k H V) :
    ofShrinkLinearEquiv k H V x = ofShrinkEquiv k H V x := (rfl)

/-- The inverse scalar-field comparison agrees with the inverse `H`-linear comparison. -/
@[simp]
theorem ofShrinkLinearEquiv_symm_apply (x : V) :
    (ofShrinkLinearEquiv k H V).symm x = (ofShrinkEquiv k H V).symm x := (rfl)

/-- Shrinking preserves dimension over the scalar field. -/
@[simp]
theorem finrank_ofShrink : Module.finrank k (ofShrink k H V) = Module.finrank k V :=
  (ofShrinkLinearEquiv k H V).finrank_eq

end Shrink

section ShrinkHom

variable (k H) {V : Type w} [AddCommGroup V] [Module k V] [Module H V]
  [IsScalarTower k H V] [Module.Finite k V]
  {W : Type*} [AddCommGroup W] [Module k W] [Module H W]
  [IsScalarTower k H W] [Module.Finite k W]

/-- Transport an intertwiner to the small models by conjugating through the shrink comparisons.
The original modules may have different carrier universes. -/
def shrinkHom (f : V →ₗ[H] W) : ofShrink k H V ⟶ ofShrink k H W :=
  ObjectProperty.homMk (ModuleCat.ofHom <|
    (ofShrinkEquiv k H W).symm.toLinearMap ∘ₗ f ∘ₗ (ofShrinkEquiv k H V).toLinearMap)

/-- The native linear map of a transported intertwiner is conjugation by the comparisons. -/
@[simp]
theorem shrinkHom_hom_hom (f : V →ₗ[H] W) :
    (shrinkHom k H f).hom.hom =
      (ofShrinkEquiv k H W).symm.toLinearMap ∘ₗ f ∘ₗ (ofShrinkEquiv k H V).toLinearMap := (rfl)

/-- Transport to the small models preserves identities. -/
@[simp]
theorem shrinkHom_id : shrinkHom k H (LinearMap.id (R := H) (M := V)) = 𝟙 _ := by
  ext x
  simp

variable {X : Type*} [AddCommGroup X] [Module k X] [Module H X]
  [IsScalarTower k H X] [Module.Finite k X]

/-- Transport to the small models preserves composition. -/
@[simp]
theorem shrinkHom_comp (f : V →ₗ[H] W) (g : W →ₗ[H] X) :
    shrinkHom k H (g ∘ₗ f) = shrinkHom k H f ≫ shrinkHom k H g := by
  ext x
  simp

end ShrinkHom

end FiniteHopfModuleCat

end TauCeti

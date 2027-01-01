/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.LinearAlgebra.Basis.VectorSpace
import TauCeti.LinearAlgebra.TensorProduct.Basic
import TauCeti.LinearAlgebra.TensorProduct.Retraction
public import TauCeti.Algebra.Coalgebra.Comodule.Corestrict
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Corestrict
import TauCeti.Algebra.Coalgebra.Comodule.Corestrict.Full

/-!
# Corestriction of finitely generated comodules

This file lifts corestriction along a coalgebra morphism from all right comodules to the full
subcategory of finitely generated right comodules. Since corestriction changes only the target
coalgebra of the coaction and leaves the underlying module unchanged, finite generation is
preserved automatically.

## Main definitions

* `TauCeti.FGComoduleCat.corestrict`: corestriction as a functor on finitely generated
  comodules.
* `CoalgHom.matrixCoefficient_corestrict_mem_range`: matrix coefficients of corestricted
  finite comodules lie in the range of the coalgebra map.
* `CoalgHom.exists_corestrict_iso_of_map_injective`: a finite comodule `V` whose coaction takes
  values in `V ⊗ f(C)` is a corestriction along `f` if `V ⊗ f ⊗ f` is injective.
* `CoalgHom.full_corestrict_of_leftInverse`, `CoalgHom.exists_corestrict_iso_of_leftInverse`:
  corestriction along a coalgebra map `f` with a linear retraction is full, and its image contains
  the finite comodules `V` whose coaction takes values in `V ⊗ f(C)`.
* Compatibility lemmas with `ComoduleCat.corestrict`, the inclusion into all comodules, and
  the forgetful functor to semimodules.

## References

This is the standard corestriction of comodules along a coalgebra morphism; see Sweedler,
*Hopf Algebras*, Chapter 2. The categorical lift reuses Mathlib's
`ObjectProperty.FullSubcategory` API.
-/

public section

open CategoryTheory

namespace TauCeti

universe u v w x

namespace FGComoduleCat

variable {R : Type u} [CommSemiring R]
variable {C : Type v} {D : Type w}
variable [AddCommMonoid C] [Module R C] [Coalgebra R C]
variable [AddCommMonoid D] [Module R D] [Coalgebra R D]

/-- Corestriction of finitely generated right comodules along a coalgebra morphism.

The underlying module is unchanged, so the finite-generation proof is inherited from the
source object. -/
@[expose]
def corestrict (f : C →ₗc[R] D) : FGComoduleCat.{u, v, x} R C ⥤ FGComoduleCat.{u, w, x} R D where
  __ := (ComoduleCat.isFG (R := R) (C := D)).lift
    ((incl (R := R) (C := C)) ⋙ ComoduleCat.corestrict (R := R) (C := C) (D := D) f)
    (fun M => M.property)

/-- Corestriction on finitely generated comodules is corestriction on the ambient comodule. -/
@[simp]
theorem corestrict_obj_obj (f : C →ₗc[R] D) (M : FGComoduleCat.{u, v, x} R C) :
    ((corestrict (R := R) (C := C) (D := D) f).obj M).obj =
      (ComoduleCat.corestrict (R := R) (C := C) (D := D) f).obj M.obj :=
  rfl

/-- Corestriction leaves the underlying type of a finitely generated comodule unchanged. -/
@[simp]
theorem corestrict_obj_coe (f : C →ₗc[R] D) (M : FGComoduleCat.{u, v, x} R C) :
    ((corestrict (R := R) (C := C) (D := D) f).obj M : Type x) = M :=
  rfl

/-- The coaction after corestricting a finitely generated comodule is `(id ⊗ f) ∘ ρ`. -/
@[simp]
theorem corestrict_obj_coact (f : C →ₗc[R] D) (M : FGComoduleCat.{u, v, x} R C) :
    Comodule.coact (R := R) (C := D)
        (M := (corestrict (R := R) (C := C) (D := D) f).obj M) =
      Comodule.corestrictCoact (R := R) (C := C) (D := D) (M := M) f :=
  rfl

/-- The coaction after corestricting a finitely generated comodule evaluates as
`(id ⊗ f) (ρ m)`. -/
theorem corestrict_obj_coact_apply (f : C →ₗc[R] D) (M : FGComoduleCat.{u, v, x} R C) (m : M) :
    Comodule.coact (R := R) (C := D)
        (M := (corestrict (R := R) (C := C) (D := D) f).obj M) m =
      TensorProduct.map LinearMap.id f.toLinearMap
        (Comodule.coact (R := R) (C := C) (M := M) m) :=
  rfl

/-- Corestriction on finitely generated morphisms is corestriction on ambient comodule
morphisms. -/
@[simp]
theorem corestrict_map_hom (f : C →ₗc[R] D) {M N : FGComoduleCat.{u, v, x} R C} (g : M ⟶ N) :
    ((corestrict (R := R) (C := C) (D := D) f).map g).hom =
      (ComoduleCat.corestrict (R := R) (C := C) (D := D) f).map g.hom :=
  rfl

/-- Corestriction leaves the underlying linear map of a finitely generated comodule morphism
unchanged. -/
@[simp]
theorem corestrict_map_toLinearMap (f : C →ₗc[R] D) {M N : FGComoduleCat.{u, v, x} R C}
    (g : M ⟶ N) : (((corestrict (R := R) (C := C) (D := D) f).map g).hom).toLinearMap =
      g.hom.toLinearMap :=
  rfl

/-- Corestriction is faithful since it preserves the underlying linear maps. -/
instance (f : C →ₗc[R] D) : (corestrict.{u, v, w, x} f).Faithful where
  map_injective {M N} g h e := by
    exact hom_ext_toLinearMap <| (corestrict_map_toLinearMap f g).symm.trans <|
      (congrArg (fun i ↦ i.hom.toLinearMap) e).trans (corestrict_map_toLinearMap f h)

/-- Corestriction leaves the underlying function of a finitely generated comodule morphism
unchanged. -/
theorem corestrict_map_apply (f : C →ₗc[R] D) {M N : FGComoduleCat.{u, v, x} R C}
    (g : M ⟶ N) (m : M) : (corestrict (R := R) (C := C) (D := D) f).map g m = g m :=
  rfl

/-- Corestriction of finitely generated comodules commutes with the inclusion into all
comodules on objects. -/
@[simp]
theorem incl_corestrict_obj (f : C →ₗc[R] D) (M : FGComoduleCat.{u, v, x} R C) :
    (incl (R := R) (C := D)).obj
        ((corestrict (R := R) (C := C) (D := D) f).obj M) =
      (ComoduleCat.corestrict (R := R) (C := C) (D := D) f).obj
        ((incl (R := R) (C := C)).obj M) :=
  rfl

/-- Corestriction of finitely generated comodules commutes with the inclusion into all
comodules on morphisms. -/
@[simp]
theorem incl_corestrict_map (f : C →ₗc[R] D) {M N : FGComoduleCat.{u, v, x} R C} (g : M ⟶ N) :
    (incl (R := R) (C := D)).map
        ((corestrict (R := R) (C := C) (D := D) f).map g) =
      (ComoduleCat.corestrict (R := R) (C := C) (D := D) f).map
        ((incl (R := R) (C := C)).map g) :=
  rfl

/-- Corestriction leaves the underlying semimodule object unchanged. -/
@[simp]
theorem forget₂_semimoduleCat_corestrict_obj (f : C →ₗc[R] D) (M : FGComoduleCat.{u, v, x} R C) :
    (forget₂ (FGComoduleCat.{u, w, x} R D) (SemimoduleCat.{x} R)).obj
        ((corestrict (R := R) (C := C) (D := D) f).obj M) =
      (forget₂ (FGComoduleCat.{u, v, x} R C) (SemimoduleCat.{x} R)).obj M :=
  rfl

/-- Corestriction leaves the underlying semimodule morphism unchanged. -/
theorem forget₂_semimoduleCat_corestrict_map (f : C →ₗc[R] D)
    {M N : FGComoduleCat.{u, v, x} R C} (g : M ⟶ N) :
    (forget₂ (FGComoduleCat.{u, w, x} R D) (SemimoduleCat.{x} R)).map
        ((corestrict (R := R) (C := C) (D := D) f).map g) =
      (forget₂ (FGComoduleCat.{u, v, x} R C) (SemimoduleCat.{x} R)).map g :=
  rfl

/-- Corestricting finitely generated comodules along the identity coalgebra morphism leaves the
coaction unchanged. -/
theorem corestrict_obj_coact_id (M : FGComoduleCat.{u, v, x} R C) :
    Comodule.coact (R := R) (C := C)
        (M := (corestrict (R := R) (C := C) (D := C) (CoalgHom.id R C)).obj M) =
      Comodule.coact (R := R) (C := C) (M := M) :=
  Comodule.corestrictCoact_id (R := R) (C := C) (M := M)

/-- Corestricting a finitely generated comodule along the identity gives the same comodule. This is
an equality of objects, so it is not a `simp` lemma. -/
theorem corestrict_id_obj (M : FGComoduleCat.{u, v, x} R C) :
    (corestrict (CoalgHom.id R C)).obj M = M := by
  obtain ⟨⟨X, ρ⟩, hX⟩ := M
  -- By `corestrict_obj_obj` and `ComoduleCat.corestrict_obj`, which hold by definition, the
  -- comodule on the left is `X` with the structure `Comodule.Corestrict (CoalgHom.id R C)`.
  exact ObjectProperty.FullSubcategory.ext <| congrArg (ComoduleCat.mk X) <|
    Comodule.ext (Comodule.corestrictCoact_id (R := R) (C := C) (M := X))

end FGComoduleCat

end TauCeti

open TauCeti TauCeti.FGComoduleCat

namespace CoalgHom

universe u v w x

variable {R : Type u} [CommSemiring R]
variable {C : Type v} {D : Type w} [AddCommMonoid C] [Module R C] [Coalgebra R C]
  [AddCommMonoid D] [Module R D] [Coalgebra R D]

variable {E : Type*} [AddCommMonoid E] [Module R E] [Coalgebra R E]

/-- Corestriction along a composite is naturally isomorphic to successive corestriction,
with identity linear maps as components. -/
def corestrictCompIso (f : C →ₗc[R] D) (g : D →ₗc[R] E) :
    corestrict.{u, v, _, x} (g.comp f) ≅ corestrict f ⋙ corestrict g :=
  NatIso.ofComponents (fun M ↦ isoOfLinearEquiv (LinearEquiv.refl R M) (by
    -- Both corestrictions have carrier `M` by definition.
    exact TensorProduct.map_refl_id_comp_of_eq (R₀ := R) (C₀ := E) (M := M)
      (Comodule.corestrictCoact_comp f g))) fun i ↦ by
      -- On underlying linear maps both composites are i composed with an identity.
      exact hom_ext_toLinearMap ((LinearMap.id_comp i.hom.toLinearMap).trans
        (LinearMap.comp_id i.hom.toLinearMap).symm)

/-- The comparison for a composite acts by the identity on the underlying module. -/
@[simp]
theorem corestrictCompIso_hom_app_toLinearMap (f : C →ₗc[R] D) (g : D →ₗc[R] E)
    (M : FGComoduleCat.{u, v, x} R C) :
    ((f.corestrictCompIso g).hom.app M).hom.toLinearMap = LinearMap.id :=
  (rfl)

/-- The inverse comparison for a composite acts by the identity on the underlying module. -/
@[simp]
theorem corestrictCompIso_inv_app_toLinearMap (f : C →ₗc[R] D) (g : D →ₗc[R] E)
    (M : FGComoduleCat.{u, v, x} R C) :
    ((f.corestrictCompIso g).inv.app M).hom.toLinearMap = LinearMap.id :=
  (rfl)

/-- Every matrix coefficient of a finite comodule corestricted along `f` lies in the range of
`f`. -/
theorem matrixCoefficient_corestrict_mem_range (f : C →ₗc[R] D) (Y : FGComoduleCat.{u, v, x} R C)
    (φ : (FGComoduleCat.corestrict f).obj Y →ₗ[R] R) (y : (FGComoduleCat.corestrict f).obj Y) :
    Comodule.matrixCoefficient (C := D) φ y ∈ LinearMap.range (f : C →ₗ[R] D) :=
  ComoduleCat.matrixCoefficient_corestrict_mem_range f Y.obj φ y

/-- Corestriction of finite comodules along `f` is full if corestriction of all comodules along `f`
is full. -/
instance full_corestrict (f : C →ₗc[R] D) [(ComoduleCat.corestrict.{u, v, w, x} f).Full] :
    (corestrict.{u, v, w, x} f).Full := by
  -- `corestrict f` is a lift of `incl ⋙ ComoduleCat.corestrict f` to the full subcategory.
  have : (corestrict.{u, v, w, x} f ⋙ incl).Full :=
    inferInstanceAs (incl ⋙ ComoduleCat.corestrict f).Full
  exact .of_comp_faithful (corestrict f) incl

/-- Corestriction of finite comodules along a coalgebra map with a linear retraction is full. -/
theorem full_corestrict_of_leftInverse (f : C →ₗc[R] D) {r : D →ₗ[R] C}
    (hr : Function.LeftInverse r f) : (corestrict.{u, v, w, x} f).Full :=
  have := ComoduleCat.full_corestrict_of_leftInverse.{u, v, w, x} hr
  f.full_corestrict

/-- Let `f : C → D` be a coalgebra map and `V` a finite `D`-comodule such that `V ⊗ f ⊗ f` is
injective. If the coaction of `V` takes values in `V ⊗ f(C)`, then `V` is isomorphic to the
corestriction of a finite `C`-comodule. -/
theorem exists_corestrict_iso_of_map_injective (f : C →ₗc[R] D) (V : FGComoduleCat.{u, w, x} R D)
    (hf : Function.Injective (TensorProduct.map (LinearMap.id : V →ₗ[R] V)
      (TensorProduct.map f.toLinearMap f.toLinearMap)))
    (h : ∀ v : V, Comodule.coact (R := R) (C := D) v ∈
      LinearMap.range (f.toLinearMap.lTensor V)) :
    ∃ W : FGComoduleCat.{u, v, x} R C, Nonempty ((corestrict.{u, v, w, x} f).obj W ≅ V) := by
  obtain ⟨W, ⟨e⟩⟩ := ComoduleCat.exists_corestrict_iso_of_map_injective V.obj hf h
  -- Corestriction keeps the underlying module, so `e` gives a linear equivalence from `W` to `V`.
  have hW : Module.Finite R W := .equiv (ComoduleCat.isoToLinearEquiv R D e).symm
  -- The comodule underlying `(corestrict f).obj ⟨W, hW⟩` is by definition
  -- `(ComoduleCat.corestrict f).obj W`.
  exact ⟨⟨W, hW⟩, ⟨incl.preimageIso e⟩⟩

/-- Let `f : C → D` be a coalgebra map with a linear retraction. A finite `D`-comodule `V` whose
coaction takes values in `V ⊗ f(C)` is isomorphic to the corestriction of a finite `C`-comodule. -/
theorem exists_corestrict_iso_of_leftInverse (f : C →ₗc[R] D) {r : D →ₗ[R] C}
    (hr : Function.LeftInverse r f) (V : FGComoduleCat.{u, w, x} R D)
    (h : ∀ v : V, Comodule.coact (R := R) (C := D) v ∈
      LinearMap.range (f.toLinearMap.lTensor V)) :
    ∃ W : FGComoduleCat.{u, v, x} R C, Nonempty ((corestrict.{u, v, w, x} f).obj W ≅ V) :=
  f.exists_corestrict_iso_of_map_injective V
    (TensorProduct.leftInverse_map (f := .id) (g := .id) (fun _ ↦ rfl)
      (TensorProduct.leftInverse_map hr hr)).injective h

variable {k : Type u} [Field k] {C : Type v} {D : Type w}
variable [AddCommMonoid C] [Module k C] [Coalgebra k C]
  [AddCommMonoid D] [Module k D] [Coalgebra k D]

/-- Corestriction along a coalgebra inclusion over a field is full. -/
theorem full_corestrict_of_injective (f : C →ₗc[k] D) (hf : Function.Injective f) :
    (corestrict.{u, v, w, x} f).Full := by
  -- Linear retractions of injective maps are available for additive groups.
  let := Module.addCommMonoidToAddCommGroup k (M := C)
  let := Module.addCommMonoidToAddCommGroup k (M := D)
  obtain ⟨r, hr⟩ := f.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  exact f.full_corestrict_of_leftInverse (LinearMap.congr_fun hr)

end CoalgHom

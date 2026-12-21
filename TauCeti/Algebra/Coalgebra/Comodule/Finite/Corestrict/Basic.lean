/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Corestrict
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Corestrict
import TauCeti.RingTheory.Flat.Colinear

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
    -- Both corestrictions have carrier M, so the linear comparison is the identity.
    erw [LinearEquiv.refl_toLinearMap, TensorProduct.map_id, LinearMap.id_comp, LinearMap.comp_id]
    exact Comodule.corestrictCoact_comp f g)) fun i ↦ by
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
    Comodule.matrixCoefficient (C := D) φ y ∈ LinearMap.range (f : C →ₗ[R] D) := by
  -- The coefficient over `D` is the image under `f` of the coefficient over `C`, read with the
  -- corestricted comodule structure on the carrier of `Y`.
  have key (ψ : Y →ₗ[R] R) (z : Y) :
      (letI : Comodule R D Y := Comodule.Corestrict f;
        Comodule.matrixCoefficient (C := D) ψ z) ∈ LinearMap.range (f : C →ₗ[R] D) :=
    ⟨_, (CoalgHom.matrixCoefficient_corestrict f ψ z).symm⟩
  exact key φ y

variable {k : Type u} [Field k] {C : Type v} {D : Type w}
variable [AddCommMonoid C] [Module k C] [Coalgebra k C]
  [AddCommMonoid D] [Module k D] [Coalgebra k D]

/-- Corestriction along a coalgebra inclusion over a field is full. -/
theorem full_corestrict_of_injective (f : C →ₗc[k] D) (hf : Function.Injective f) :
    (corestrict.{u, v, w, x} f).Full where
  map_surjective {M N} g := by
    let l : M →ₗ[k] N := g.hom.toLinearMap
    have hl : l.rTensor C ∘ₗ Comodule.coact (R := k) (C := C) =
        Comodule.coact (R := k) (C := C) ∘ₗ l := by
      refine ((LinearMap.lTensor_comp_comp_eq_rTensor_comp_iff (g := f.toLinearMap) hf).1 ?_).symm
      rw [← Comodule.corestrictCoact_eq_lTensor, ← Comodule.corestrictCoact_eq_lTensor]
      -- The coaction of the corestriction along `f` is `Comodule.corestrictCoact f` by definition
      -- (`Comodule.corestrict_coact`), on the same carrier.
      exact LinearMap.ext fun m ↦ (g.hom.map_coact_apply m).symm
    -- `LinearMap.rTensor_def` gives the form of `Comodule.Hom.map_coact`.
    let g' : Comodule.Hom k C M N := ⟨l, by rwa [LinearMap.rTensor_def] at hl⟩
    exact ⟨ObjectProperty.homMk g', hom_ext_toLinearMap (corestrict_map_toLinearMap f _)⟩

end CoalgHom

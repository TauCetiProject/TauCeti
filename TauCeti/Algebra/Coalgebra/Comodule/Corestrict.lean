/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.Hom.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Cat
public import TauCeti.Algebra.Coalgebra.Comodule.TensorProduct
public import TauCeti.Algebra.Coalgebra.Comodule.Trivial

/-!
# Corestriction of comodules along a coalgebra morphism

This file proves the basic functoriality of right comodules in the coalgebra. A coalgebra
morphism `f : C →ₗc[R] D` turns every right `C`-comodule into a right `D`-comodule by
postcomposing the coaction with `id ⊗ f`.

Representations of affine group schemes are comodules over their coordinate coalgebras, and changing
the coordinate coalgebra along a morphism needs this corestriction functor.

A coalgebra morphism also gives a morphism from its corestricted regular source
comodule to its regular target comodule.

For a bialgebra map over a commutative semiring, corestriction preserves trivial and
diagonal coactions. These identities give the unit and tensor comparisons for
corestriction of finitely generated comodules.

## Main definitions

* `TauCeti.Comodule.Corestrict`: the induced right `D`-comodule structure.
* `TauCeti.Comodule.corestrictHom`: a comodule morphism after corestricting both sides.
* `TauCeti.ComoduleCat.corestrict`: the corresponding functor between bundled comodule
  categories.
* `CoalgHom.toComoduleHom`: a coalgebra morphism as a morphism of regular comodules.

## Main results

* `BialgHom.trivialCoact_corestrict`: corestriction preserves the trivial coaction.
* `BialgHom.tensorCoact_corestrict`: corestriction commutes with the diagonal coaction.

## References

This is the standard corestriction of comodules along a coalgebra morphism; see for example
Sweedler, *Hopf Algebras*, Chapter 2.
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace TauCeti

universe u v w x

namespace Comodule

variable {R : Type u} [CommSemiring R]
variable {C : Type v} {D : Type w}
variable [AddCommMonoid C] [Module R C] [Coalgebra R C]
variable [AddCommMonoid D] [Module R D] [Coalgebra R D]
variable {M : Type x} [AddCommMonoid M] [Module R M] [Comodule R C M]

/-- The coaction obtained from a right `C`-comodule by corestricting along a coalgebra
morphism `f : C →ₗc[R] D`. -/
@[expose] def corestrictCoact (f : C →ₗc[R] D) : M →ₗ[R] M ⊗[R] D :=
  TensorProduct.map LinearMap.id f.toLinearMap ∘ₗ coact (R := R) (C := C) (M := M)

/-- The corestricted coaction is the original coaction postcomposed with the
left tensor of the coalgebra map. -/
theorem corestrictCoact_eq_lTensor (f : C →ₗc[R] D) :
    corestrictCoact (M := M) f =
      f.toLinearMap.lTensor M ∘ₗ coact (R := R) (C := C) (M := M) := by
  rw [LinearMap.lTensor_def]
  rfl

/-- Corestrict a right comodule along a coalgebra morphism.

If `M` is a right `C`-comodule and `f : C →ₗc[R] D`, the new right `D`-coaction is
`(id ⊗ f) ∘ ρ`. -/
@[expose, implicit_reducible]
def Corestrict (f : C →ₗc[R] D) : Comodule R D M where
  coact := corestrictCoact (R := R) (C := C) (D := D) (M := M) f
  coassoc := by
    ext m
    simp only [corestrictCoact_eq_lTensor, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [LinearMap.assoc_rTensor_lTensor_comp, coassoc_apply]
    rw [← LinearMap.lTensor_def, ← LinearMap.lTensor_comp_apply,
      f.map_comp_comul, LinearMap.lTensor_comp_apply]
  lTensor_counit_comp_coact := by
    rw [corestrictCoact_eq_lTensor, ← LinearMap.comp_assoc, ← LinearMap.lTensor_comp,
      f.counit_comp, Comodule.lTensor_counit_comp_coact]

/-- The corestricted coaction is `(id ⊗ f) ∘ ρ`. -/
@[simp]
theorem corestrict_coact (f : C →ₗc[R] D) :
    letI : Comodule R D M := Corestrict (R := R) (C := C) (D := D) (M := M) f
    coact (R := R) (C := D) (M := M) =
      corestrictCoact (R := R) (C := C) (D := D) (M := M) f :=
  rfl

/-- The corestricted coaction evaluates as `(id ⊗ f) (ρ m)`. -/
@[simp]
theorem corestrictCoact_apply (f : C →ₗc[R] D) (m : M) :
    corestrictCoact (R := R) (C := C) (D := D) (M := M) f m =
      TensorProduct.map LinearMap.id f.toLinearMap (coact (R := R) (C := C) (M := M) m) :=
  rfl

/-- The coaction of `Corestrict f` evaluates as `(id ⊗ f) (ρ m)`. -/
@[simp]
theorem corestrict_coact_apply (f : C →ₗc[R] D) (m : M) :
    letI : Comodule R D M := Corestrict (R := R) (C := C) (D := D) (M := M) f
    coact (R := R) (C := D) (M := M) m =
      TensorProduct.map LinearMap.id f.toLinearMap (coact (R := R) (C := C) (M := M) m) :=
  rfl

/-- Corestricting along the identity coalgebra morphism leaves the coaction unchanged. -/
@[simp]
theorem corestrictCoact_id :
    corestrictCoact (R := R) (C := C) (D := C) (M := M) (CoalgHom.id R C) =
      coact (R := R) (C := C) (M := M) := by
  ext m
  simp [corestrictCoact]

variable {E : Type*} [AddCommMonoid E] [Module R E] [Coalgebra R E]

/-- Corestricted coactions compose in the coalgebra morphism. -/
@[simp]
theorem corestrictCoact_comp (f : C →ₗc[R] D) (g : D →ₗc[R] E) :
    corestrictCoact (R := R) (C := C) (D := E) (M := M) (g.comp f) =
      letI : Comodule R D M := Corestrict (R := R) (C := C) (D := D) (M := M) f
      corestrictCoact (R := R) (C := D) (D := E) (M := M) g :=
  by
    ext m
    simp [corestrictCoact, TensorProduct.map_map]

variable {N : Type*} [AddCommMonoid N] [Module R N] [Comodule R C N]

/-- A morphism of `C`-comodules is also a morphism after corestricting both comodules along
the same coalgebra morphism. -/
@[expose] def corestrictHom (f : C →ₗc[R] D) (g : Hom R C M N) :
    letI : Comodule R D M := Corestrict (R := R) (C := C) (D := D) (M := M) f
    letI : Comodule R D N := Corestrict (R := R) (C := C) (D := D) (M := N) f
    Hom R D M N :=
  letI : Comodule R D M := Corestrict (R := R) (C := C) (D := D) (M := M) f
  letI : Comodule R D N := Corestrict (R := R) (C := C) (D := D) (M := N) f
  { toLinearMap := g.toLinearMap
    map_coact := by
      ext m
      dsimp [Corestrict, corestrictCoact]
      rw [← Hom.map_coact_apply (R := R) (C := C) (M := M) (N := N) g m]
      simp only [TensorProduct.map_map, LinearMap.id_comp, LinearMap.comp_id] }

/-- Corestricting a comodule morphism does not change its underlying linear map. -/
@[simp]
theorem corestrictHom_toLinearMap (f : C →ₗc[R] D) (g : Hom R C M N) :
    letI : Comodule R D M := Corestrict (R := R) (C := C) (D := D) (M := M) f
    letI : Comodule R D N := Corestrict (R := R) (C := C) (D := D) (M := N) f
    (corestrictHom (R := R) (C := C) (D := D) (M := M) (N := N) f g).toLinearMap =
      g.toLinearMap :=
  rfl

/-- Corestricting a comodule morphism does not change its underlying function. -/
@[simp]
theorem corestrictHom_apply (f : C →ₗc[R] D) (g : Hom R C M N) (m : M) :
    letI : Comodule R D M := Corestrict (R := R) (C := C) (D := D) (M := M) f
    letI : Comodule R D N := Corestrict (R := R) (C := C) (D := D) (M := N) f
    corestrictHom (R := R) (C := C) (D := D) (M := M) (N := N) f g m = g m :=
  rfl

/-- Corestriction sends identity morphisms to identity morphisms. -/
theorem corestrictHom_id (f : C →ₗc[R] D) :
    letI : Comodule R D M := Corestrict (R := R) (C := C) (D := D) (M := M) f
    corestrictHom (R := R) (C := C) (D := D) (M := M) (N := M) f (Hom.id R C M) =
      Hom.id R D M :=
  by
    let : Comodule R D M := Corestrict (R := R) (C := C) (D := D) (M := M) f
    exact Hom.ext fun _ => rfl

/-- Corestriction preserves composition of comodule morphisms. -/
@[simp]
theorem corestrictHom_comp {P : Type*} [AddCommMonoid P] [Module R P] [Comodule R C P]
    (f : C →ₗc[R] D) (g : Hom R C M N) (h : Hom R C N P) :
    letI : Comodule R D M := Corestrict (R := R) (C := C) (D := D) (M := M) f
    letI : Comodule R D N := Corestrict (R := R) (C := C) (D := D) (M := N) f
    letI : Comodule R D P := Corestrict (R := R) (C := C) (D := D) (M := P) f
    corestrictHom (R := R) (C := C) (D := D) (M := M) (N := P) f (Hom.comp h g) =
      Hom.comp
        (corestrictHom (R := R) (C := C) (D := D) (M := N) (N := P) f h)
        (corestrictHom (R := R) (C := C) (D := D) (M := M) (N := N) f g) :=
  by
    let : Comodule R D M := Corestrict (R := R) (C := C) (D := D) (M := M) f
    let : Comodule R D N := Corestrict (R := R) (C := C) (D := D) (M := N) f
    let : Comodule R D P := Corestrict (R := R) (C := C) (D := D) (M := P) f
    exact Hom.ext fun _ => rfl

end Comodule

namespace ComoduleCat

variable {R : Type u} [CommSemiring R]
variable {C : Type v} {D : Type w}
variable [AddCommMonoid C] [Module R C] [Coalgebra R C]
variable [AddCommMonoid D] [Module R D] [Coalgebra R D]

/-- Corestriction of bundled right comodules along a coalgebra morphism. -/
@[expose]
def corestrict (f : C →ₗc[R] D) : ComoduleCat.{u, v, x} R C ⥤ ComoduleCat.{u, w, x} R D where
  obj M :=
    letI : Comodule R D M := Comodule.Corestrict (R := R) (C := C) (D := D) (M := M) f
    of R D M
  map {M N} g :=
    Comodule.corestrictHom (R := R) (C := C) (D := D) (M := M) (N := N) f g
  map_id M := by
    exact Comodule.corestrictHom_id (R := R) (C := C) (D := D) (M := M) f
  map_comp g h := by
    exact Comodule.corestrictHom_comp (R := R) (C := C) (D := D) (M := _) (N := _) f g h

/-- The corestriction functor leaves the underlying type of an object unchanged. -/
@[simp]
theorem corestrict_obj (f : C →ₗc[R] D) (M : ComoduleCat.{u, v, x} R C) :
    (corestrict (R := R) (C := C) (D := D) f).obj M =
      (letI : Comodule R D M :=
        Comodule.Corestrict (R := R) (C := C) (D := D) (M := M) f
       of R D M) :=
  rfl

/-- The corestriction functor leaves the underlying linear map of a morphism unchanged. -/
@[simp]
theorem corestrict_map_toLinearMap (f : C →ₗc[R] D) {M N : ComoduleCat.{u, v, x} R C} (g : M ⟶ N) :
    ((corestrict (R := R) (C := C) (D := D) f).map g).toLinearMap = g.toLinearMap :=
  rfl

/-- The corestriction functor leaves the underlying function of a morphism unchanged. -/
theorem corestrict_map_apply (f : C →ₗc[R] D) {M N : ComoduleCat.{u, v, x} R C}
    (g : M ⟶ N) (m : M) : (corestrict (R := R) (C := C) (D := D) f).map g m = g m :=
  rfl

end ComoduleCat

end TauCeti

open TauCeti

namespace CoalgHom

universe u v w

variable {R : Type u} {C : Type v} {D : Type w}
variable [CommSemiring R]
variable [AddCommMonoid C] [Module R C] [Coalgebra R C]
variable [AddCommMonoid D] [Module R D] [Coalgebra R D]

/-- A coalgebra morphism as a morphism from its corestricted regular source comodule to
its regular target comodule. -/
def toComoduleHom (f : C →ₗc[R] D) :
    letI : Comodule R D C := Comodule.Corestrict f
    Comodule.Hom R D C D := by
  letI : Comodule R D C := Comodule.Corestrict f
  exact
    { toLinearMap := f.toLinearMap
      map_coact := by
        ext c
        simp only [LinearMap.comp_apply, Comodule.corestrict_coact_apply,
          Comodule.instSelf_coact, TensorProduct.map_map, LinearMap.comp_id,
          LinearMap.id_comp]
        exact CoalgHomClass.map_comp_comul_apply f c }

/-- The underlying linear map of the regular-comodule morphism is the coalgebra map. -/
@[simp]
theorem toComoduleHom_toLinearMap (f : C →ₗc[R] D) :
    letI : Comodule R D C := Comodule.Corestrict f
    f.toComoduleHom.toLinearMap = f.toLinearMap :=
  (rfl)

/-- The regular-comodule morphism evaluates as the coalgebra map. -/
@[simp]
theorem toComoduleHom_apply (f : C →ₗc[R] D) (c : C) :
    letI : Comodule R D C := Comodule.Corestrict f
    f.toComoduleHom c = f c :=
  (rfl)

end CoalgHom

namespace BialgHom

/-- Corestricting the trivial coaction along a bialgebra map gives the trivial coaction. -/
theorem trivialCoact_corestrict
    {R A B M : Type*} [CommSemiring R] [Semiring A] [Bialgebra R A]
    [Semiring B] [Bialgebra R B] [AddCommMonoid M] [Module R M]
    (f : A →ₐc[R] B) :
    letI : Comodule R A M := Comodule.trivial
    (letI : Comodule R B M := Comodule.Corestrict f.toCoalgHom
     Comodule.coact (C := B) (M := M)) =
      (letI : Comodule R B M := Comodule.trivial
       Comodule.coact (C := B) (M := M)) := by
  letI : Comodule R A M := Comodule.trivial
  refine LinearMap.ext fun m ↦ ?_
  simp only [Comodule.corestrict_coact_apply (M := M) f.toCoalgHom m,
    Comodule.trivial_coact_apply, TensorProduct.map_tmul, LinearMap.id_apply,
    CoalgHom.toLinearMap_eq_ofClass, CoalgHom.coe_linearMapOfClass,
    BialgHom.toCoalgHom_apply, map_one]

/-- The diagonal coaction of the corestricted comodules applies the bialgebra map to
the coefficients of the original diagonal coaction. -/
theorem tensorCoact_corestrict
    {R A B V W : Type*} [CommSemiring R] [Semiring A] [Bialgebra R A]
    [Semiring B] [Bialgebra R B]
    [AddCommMonoid V] [Module R V] [Comodule R A V]
    [AddCommMonoid W] [Module R W] [Comodule R A W] (f : A →ₐc[R] B) :
    let : Comodule R B V := Comodule.Corestrict f.toCoalgHom
    let : Comodule R B W := Comodule.Corestrict f.toCoalgHom
    Comodule.tensorCoact (R := R) (C := B) (M := V) (N := W) =
      TensorProduct.map LinearMap.id f.toCoalgHom.toLinearMap ∘ₗ
        Comodule.tensorCoact (R := R) (C := A) (M := V) (N := W) := by
  let : Comodule R B V := Comodule.Corestrict f.toCoalgHom
  let : Comodule R B W := Comodule.Corestrict f.toCoalgHom
  have hf : f.toCoalgHom.toLinearMap = f.toAlgHom.toLinearMap := by
    rw [CoalgHom.toLinearMap_eq_ofClass, BialgHom.toCoalgHom_toLinearMap]
    exact (BialgHom.toAlgHom_toLinearMap f).symm
  apply TensorProduct.ext'
  intro v w
  simp only [Comodule.tensorCoact_tmul, LinearMap.comp_apply,
    Comodule.corestrict_coact_apply (M := V) f.toCoalgHom v,
    Comodule.corestrict_coact_apply (M := W) f.toCoalgHom w, hf]
  have h := LinearMap.congr_fun
    (Comodule.lTensor_comp_tensorCombine (M := V) (N := W) f.toAlgHom).symm
    (Comodule.coact (C := A) v ⊗ₜ[R] Comodule.coact (C := A) w)
  simpa only [LinearMap.lTensor_def, LinearMap.comp_apply, TensorProduct.map_tmul] using h

end BialgHom

/-
Copyright (c) 2026 Leonardo Rastelli, Fedor K. Popov and the Tau Ceti contributors.
All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo Rastelli, Fedor K. Popov, jcguu95
-/
module

public import TauCeti.Algebra.Vertex.Module.Hom

/-!
# Linear structure on weak-module morphisms

Weak-module morphisms form a module over the underlying scalar ring, and
composition is bilinear. The mode-intertwining closure proofs follow
Leonardo Rastelli and Fedor K. Popov's `moduleHomSpace` in
`VOA/Modules/LogTensorPzHomFinite.lean`; the composition laws correspond to
`Preadditive` and `Linear` in `VOA/Modules/LogModuleCategory.lean`, both at
faedf8eb9e3fe275d3ac09e645aac694e496e965.
The existing native `Hom` carrier is retained. Additive and module laws are
transferred from its underlying linear maps using Mathlib's injective transfer.
-/

public section

namespace TauCeti.FormalVertexAxioms.WeakModule.Hom

variable {R V M N P : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup P] [Module R P] {A : FormalVertexAxioms R V}
  {B : A.WeakModule M} {C : A.WeakModule N} {D : A.WeakModule P}

open scoped VertexOperator

instance : Zero (Hom B C) where
  zero :=
    { toLinearMap := 0
      map_ncoeff_field_apply' := by
        intro a n x
        simp only [LinearMap.toFun_eq_coe, LinearMap.zero_apply, map_zero] }

/-- The zero morphism has zero underlying linear map. -/
@[simp] theorem toLinearMap_zero : (0 : Hom B C).toLinearMap = 0 := rfl

instance : Add (Hom B C) where
  add f g :=
    { toLinearMap := f.toLinearMap + g.toLinearMap
      map_ncoeff_field_apply' := by
        intro a n x
        simp only [LinearMap.toFun_eq_coe, LinearMap.add_apply, coe_toLinearMap,
          map_ncoeff_field_apply, map_add] }

/-- Addition of morphisms adds their underlying linear maps. -/
@[simp] theorem toLinearMap_add (f g : Hom B C) :
    (f + g).toLinearMap = f.toLinearMap + g.toLinearMap := rfl

instance : SMul ℕ (Hom B C) where
  smul n f :=
    { toLinearMap := n • f.toLinearMap
      map_ncoeff_field_apply' := by
        intro a m x
        simp only [LinearMap.toFun_eq_coe, LinearMap.smul_apply, coe_toLinearMap,
          map_ncoeff_field_apply, map_nsmul] }

/-- Natural multiples commute with the underlying linear-map projection. -/
@[simp] theorem toLinearMap_nsmul (n : ℕ) (f : Hom B C) :
    (n • f).toLinearMap = n • f.toLinearMap := rfl

instance : Neg (Hom B C) where
  neg f :=
    { toLinearMap := -f.toLinearMap
      map_ncoeff_field_apply' := by
        intro a n x
        simp only [LinearMap.toFun_eq_coe, LinearMap.neg_apply, coe_toLinearMap,
          map_ncoeff_field_apply, map_neg] }

/-- Negation of a morphism negates its underlying linear map. -/
@[simp] theorem toLinearMap_neg (f : Hom B C) :
    (-f).toLinearMap = -f.toLinearMap := rfl

instance : Sub (Hom B C) where
  sub f g :=
    { toLinearMap := f.toLinearMap - g.toLinearMap
      map_ncoeff_field_apply' := by
        intro a n x
        simp only [LinearMap.toFun_eq_coe, LinearMap.sub_apply, coe_toLinearMap,
          map_ncoeff_field_apply, map_sub] }

/-- Subtraction of morphisms subtracts their underlying linear maps. -/
@[simp] theorem toLinearMap_sub (f g : Hom B C) :
    (f - g).toLinearMap = f.toLinearMap - g.toLinearMap := rfl

instance : SMul ℤ (Hom B C) where
  smul n f :=
    { toLinearMap := n • f.toLinearMap
      map_ncoeff_field_apply' := by
        intro a m x
        simp only [LinearMap.toFun_eq_coe, LinearMap.smul_apply, coe_toLinearMap,
          map_ncoeff_field_apply, map_zsmul] }

/-- Integer multiples commute with the underlying linear-map projection. -/
@[simp] theorem toLinearMap_zsmul (n : ℤ) (f : Hom B C) :
    (n • f).toLinearMap = n • f.toLinearMap := rfl

instance : AddCommGroup (Hom B C) :=
  Function.Injective.addCommGroup toLinearMap toLinearMap_injective
    rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)

instance : SMul R (Hom B C) where
  smul r f :=
    { toLinearMap := r • f.toLinearMap
      map_ncoeff_field_apply' := by
        intro a n x
        simp only [LinearMap.toFun_eq_coe, LinearMap.smul_apply, coe_toLinearMap,
          map_ncoeff_field_apply, map_smul] }

/-- Scalar multiplication commutes with the underlying linear-map projection. -/
@[simp] theorem toLinearMap_smul (r : R) (f : Hom B C) :
    (r • f).toLinearMap = r • f.toLinearMap := rfl

instance : Module R (Hom B C) :=
  Function.Injective.module R
    { toFun := toLinearMap, map_zero' := toLinearMap_zero, map_add' := toLinearMap_add }
    toLinearMap_injective (fun _ _ => rfl)

/-- Composition of weak-module morphisms, bundled as a bilinear map. -/
def compₗ : Hom C D →ₗ[R] Hom B C →ₗ[R] Hom B D where
  toFun g :=
    { toFun := fun f => g.comp f
      map_add' := by
        intro f h
        apply toLinearMap_injective
        simp only [toLinearMap_comp, toLinearMap_add, LinearMap.comp_add]
      map_smul' := by
        intro r f
        apply toLinearMap_injective
        simp only [RingHom.id_apply, toLinearMap_comp, toLinearMap_smul, LinearMap.comp_smul] }
  map_add' := by
    intro g h
    apply LinearMap.ext
    intro f
    apply toLinearMap_injective
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
      toLinearMap_comp, toLinearMap_add, LinearMap.add_comp]
  map_smul' := by
    intro r g
    apply LinearMap.ext
    intro f
    apply toLinearMap_injective
    simp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, LinearMap.smul_apply,
      toLinearMap_comp, toLinearMap_smul, LinearMap.smul_comp]

/-- The bilinear composition map evaluates to the existing morphism composition. -/
@[simp] theorem compₗ_apply (g : Hom C D) (f : Hom B C) : compₗ g f = g.comp f := by rfl

end TauCeti.FormalVertexAxioms.WeakModule.Hom

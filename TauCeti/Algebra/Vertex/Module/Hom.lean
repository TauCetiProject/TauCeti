/-
Copyright (c) 2026 Fedor K. Popov and the Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fedor K. Popov, jcguu95
-/
module

public import TauCeti.Algebra.Vertex.Module.Basic

/-!
# Morphisms of weak modules

A morphism is a linear map intertwining every state mode. This follows
Fedor K. Popov and Leonardo Rastelli's Lean_VOA project, specifically
`VOA.WeakModule.Hom` in `VOA/Modules/WeakModule.lean` at
faedf8eb9e3fe275d3ac09e645aac694e496e965,
using the native fields and the destination's bundled linear-map conventions.
Identity and composition give concrete morphisms and satisfy the usual laws.
If the underlying linear map is a linear equivalence, its inverse is also a
weak-module morphism, and the two compositions are identity morphisms.

-/

public section

namespace TauCeti.FormalVertexAxioms.WeakModule

variable {R V M N P Q : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
  {A : FormalVertexAxioms R V}

open scoped VertexOperator

/-- A weak-module morphism is a linear map intertwining every mode. -/
structure Hom (B : A.WeakModule M) (C : A.WeakModule N) extends M →ₗ[R] N where
  /-- A morphism intertwines every mode of each state. -/
  map_ncoeff_field_apply' : ∀ (a : V) (n : ℤ) (x : M),
    toFun (((B.field a)[[n]]) x) = ((C.field a)[[n]]) (toFun x)

namespace Hom

variable {B : A.WeakModule M} {C : A.WeakModule N} {D : A.WeakModule P}
  {E : A.WeakModule Q}

/-- Module morphisms are determined by their underlying linear maps. -/
theorem toLinearMap_injective :
    Function.Injective (toLinearMap : Hom B C → M →ₗ[R] N) := by
  rintro ⟨f, -⟩ ⟨g, -⟩ rfl
  rfl

instance : FunLike (Hom B C) M N where
  coe f := f.toLinearMap
  coe_injective _ _ h := toLinearMap_injective (LinearMap.coe_injective h)

instance : LinearMapClass (Hom B C) R M N where
  map_add f := f.toLinearMap.map_add
  map_smulₛₗ f := f.toLinearMap.map_smul

instance : CoeOut (Hom B C) (M →ₗ[R] N) := ⟨toLinearMap⟩

/-- Coercing a morphism's underlying linear map gives the same function. -/
@[simp]
theorem coe_toLinearMap (f : Hom B C) : ⇑f.toLinearMap = f := (rfl)

/-- A morphism constructed from a linear map acts by that map. -/
@[simp]
theorem coe_mk (f : M →ₗ[R] N) (h) : ⇑(Hom.mk f h : Hom B C) = f := (rfl)

/-- Two module morphisms agreeing on every vector are equal. -/
@[ext]
theorem ext {f g : Hom B C} (h : ∀ x, f x = g x) : f = g := DFunLike.ext f g h

/-- A morphism intertwines every state mode. -/
@[simp]
theorem map_ncoeff_field_apply (f : Hom B C) (a : V) (n : ℤ) (x : M) :
    f (((B.field a)[[n]]) x) = ((C.field a)[[n]]) (f x) :=
  f.map_ncoeff_field_apply' a n x

/-- A morphism intertwines every state mode as a linear map. -/
theorem comp_ncoeff_field (f : Hom B C) (a : V) (n : ℤ) :
    (f : M →ₗ[R] N) ∘ₗ (B.field a)[[n]] = (C.field a)[[n]] ∘ₗ (f : M →ₗ[R] N) :=
  LinearMap.ext (f.map_ncoeff_field_apply a n)

/-- The identity morphism of a weak module. -/
protected def id (B : A.WeakModule M) : Hom B B where
  toLinearMap := LinearMap.id
  map_ncoeff_field_apply' _ _ _ := rfl

/-- The identity morphism has the identity underlying linear map. -/
@[simp]
theorem toLinearMap_id (B : A.WeakModule M) : (Hom.id B).toLinearMap = LinearMap.id := (rfl)

/-- The identity morphism is the identity function. -/
@[simp]
theorem coe_id (B : A.WeakModule M) : ⇑(Hom.id B) = _root_.id := (rfl)

/-- The identity morphism fixes every vector. -/
theorem id_apply (B : A.WeakModule M) (x : M) : Hom.id B x = x := by rfl

/-- Composition of weak-module morphisms. -/
def comp (g : Hom C D) (f : Hom B C) : Hom B D where
  toLinearMap := g.toLinearMap.comp f.toLinearMap
  map_ncoeff_field_apply' a n x := by
    simp only [LinearMap.toFun_eq_coe, LinearMap.coe_comp, Function.comp_apply,
      coe_toLinearMap, map_ncoeff_field_apply]

/-- The underlying linear map of composition is the composition of linear maps. -/
@[simp]
theorem toLinearMap_comp (g : Hom C D) (f : Hom B C) :
    (g.comp f).toLinearMap = g.toLinearMap.comp f.toLinearMap := (rfl)

/-- Composition of morphisms is composition of their underlying functions. -/
@[simp]
theorem coe_comp (g : Hom C D) (f : Hom B C) : ⇑(g.comp f) = g ∘ f := (rfl)

/-- Composition applies the first morphism followed by the second. -/
theorem comp_apply (g : Hom C D) (f : Hom B C) (x : M) : g.comp f x = g (f x) := by rfl

/-- Composing with the identity on the target leaves a morphism unchanged. -/
@[simp]
theorem id_comp (f : Hom B C) : (Hom.id C).comp f = f := by
  ext x
  simp only [comp_apply, id_apply]

/-- Composing with the identity on the source leaves a morphism unchanged. -/
@[simp]
theorem comp_id (f : Hom B C) : f.comp (Hom.id B) = f := by
  ext x
  simp only [comp_apply, id_apply]

/-- Composition of module morphisms is associative. -/
theorem comp_assoc (h : Hom D E) (g : Hom C D) (f : Hom B C) :
    (h.comp g).comp f = h.comp (g.comp f) := by
  ext x
  simp only [comp_apply]

/-- The inverse of a weak-module morphism whose underlying map is a linear equivalence. -/
def symmOfLinearEquiv (f : Hom B C) (e : M ≃ₗ[R] N)
    (he : e.toLinearMap = f.toLinearMap) : Hom C B where
  toLinearMap := e.symm.toLinearMap
  map_ncoeff_field_apply' a n y := by
    have h := (f.map_ncoeff_field_apply a n (e.symm y)).symm
    simp only [← coe_toLinearMap, ← he, LinearEquiv.coe_toLinearMap] at h
    apply e.injective
    simpa only [LinearMap.toFun_eq_coe, LinearEquiv.coe_toLinearMap,
      LinearEquiv.apply_symm_apply] using h

/-- The inverse morphism has the inverse underlying linear map. -/
@[simp]
theorem toLinearMap_symmOfLinearEquiv (f : Hom B C) (e : M ≃ₗ[R] N)
    (he : e.toLinearMap = f.toLinearMap) :
    (f.symmOfLinearEquiv e he).toLinearMap = e.symm.toLinearMap := (rfl)

/-- The inverse morphism acts by the inverse linear equivalence. -/
@[simp]
theorem coe_symmOfLinearEquiv (f : Hom B C) (e : M ≃ₗ[R] N)
    (he : e.toLinearMap = f.toLinearMap) : ⇑(f.symmOfLinearEquiv e he) = e.symm := (rfl)

/-- Evaluating the inverse morphism evaluates the inverse linear equivalence. -/
theorem symmOfLinearEquiv_apply (f : Hom B C) (e : M ≃ₗ[R] N)
    (he : e.toLinearMap = f.toLinearMap) (y : N) :
    f.symmOfLinearEquiv e he y = e.symm y := (rfl)

/-- The inverse morphism composed with the original morphism is the source identity. -/
@[simp]
theorem symmOfLinearEquiv_comp (f : Hom B C) (e : M ≃ₗ[R] N)
    (he : e.toLinearMap = f.toLinearMap) :
    (f.symmOfLinearEquiv e he).comp f = Hom.id B := by
  ext x
  simp only [comp_apply, symmOfLinearEquiv_apply, id_apply, ← coe_toLinearMap,
    ← he, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]

/-- Composing a morphism with its inverse gives the target identity. -/
@[simp]
theorem comp_symmOfLinearEquiv (f : Hom B C) (e : M ≃ₗ[R] N)
    (he : e.toLinearMap = f.toLinearMap) :
    f.comp (f.symmOfLinearEquiv e he) = Hom.id C := by
  ext y
  simp only [comp_apply, symmOfLinearEquiv_apply, id_apply, ← coe_toLinearMap,
    ← he, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]

end Hom
end TauCeti.FormalVertexAxioms.WeakModule

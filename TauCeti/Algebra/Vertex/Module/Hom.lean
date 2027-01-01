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
weak-module morphism, and the two compositions are identity morphisms; in particular every
bijective morphism has an inverse morphism. Morphisms between two fixed weak modules form a
module under pointwise operations, and composition is bilinear.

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

/-- The inverse of a bijective weak-module morphism. -/
noncomputable def symmOfBijective (f : Hom B C) (hf : Function.Bijective f) : Hom C B :=
  f.symmOfLinearEquiv (LinearEquiv.ofBijective f.toLinearMap hf) rfl

/-- The inverse of a bijective morphism is a left inverse. -/
@[simp]
theorem symmOfBijective_apply_apply (f : Hom B C) (hf : Function.Bijective f) (x : M) :
    f.symmOfBijective hf (f x) = x :=
  (LinearEquiv.ofBijective f.toLinearMap hf).symm_apply_apply x

/-- The inverse of a bijective morphism is a right inverse. -/
@[simp]
theorem apply_symmOfBijective_apply (f : Hom B C) (hf : Function.Bijective f) (y : N) :
    f (f.symmOfBijective hf y) = y :=
  (LinearEquiv.ofBijective f.toLinearMap hf).apply_symm_apply y

/-- The inverse of a bijective morphism composed with the morphism is the source identity. -/
@[simp]
theorem symmOfBijective_comp (f : Hom B C) (hf : Function.Bijective f) :
    (f.symmOfBijective hf).comp f = Hom.id B :=
  f.symmOfLinearEquiv_comp _ rfl

/-- A bijective morphism composed with its inverse is the target identity. -/
@[simp]
theorem comp_symmOfBijective (f : Hom B C) (hf : Function.Bijective f) :
    f.comp (f.symmOfBijective hf) = Hom.id C :=
  f.comp_symmOfLinearEquiv _ rfl

/-- The inverse of the identity morphism is the identity morphism. -/
@[simp]
theorem symmOfBijective_id (h : Function.Bijective (Hom.id B)) :
    (Hom.id B).symmOfBijective h = Hom.id B := by
  ext x
  simpa only [id_apply] using (Hom.id B).apply_symmOfBijective_apply h x

/-- The composite of the inverses of two bijective morphisms is the inverse of their
composite. -/
theorem symmOfBijective_comp_symmOfBijective (g : Hom C D) (hg : Function.Bijective g)
    (f : Hom B C) (hf : Function.Bijective f) (hgf : Function.Bijective (g.comp f)) :
    (f.symmOfBijective hf).comp (g.symmOfBijective hg) = (g.comp f).symmOfBijective hgf := by
  ext z
  exact hgf.injective (by simp [comp_apply])

/-! ### The linear structure on morphisms -/

instance : Zero (Hom B C) :=
  ⟨{ toLinearMap := 0
     map_ncoeff_field_apply' _ _ _ := by simp }⟩

instance : Add (Hom B C) :=
  ⟨fun f g ↦
    { toLinearMap := f.toLinearMap + g.toLinearMap
      map_ncoeff_field_apply' a n x := by simp }⟩

instance : Neg (Hom B C) :=
  ⟨fun f ↦
    { toLinearMap := -f.toLinearMap
      map_ncoeff_field_apply' a n x := by simp }⟩

instance : Sub (Hom B C) :=
  ⟨fun f g ↦
    { toLinearMap := f.toLinearMap - g.toLinearMap
      map_ncoeff_field_apply' a n x := by simp }⟩

instance : SMul ℕ (Hom B C) :=
  ⟨fun k f ↦
    { toLinearMap := k • f.toLinearMap
      map_ncoeff_field_apply' a n x := by simp }⟩

instance : SMul ℤ (Hom B C) :=
  ⟨fun k f ↦
    { toLinearMap := k • f.toLinearMap
      map_ncoeff_field_apply' a n x := by simp }⟩

instance : SMul R (Hom B C) :=
  ⟨fun c f ↦
    { toLinearMap := c • f.toLinearMap
      map_ncoeff_field_apply' a n x := by
        simp only [LinearMap.toFun_eq_coe, LinearMap.smul_apply, coe_toLinearMap,
          map_ncoeff_field_apply, map_smul] }⟩

/-- The zero morphism has the zero underlying linear map. -/
@[simp]
theorem toLinearMap_zero : (0 : Hom B C).toLinearMap = 0 := (rfl)

/-- The underlying linear map of a sum of morphisms is the sum of the underlying linear maps. -/
@[simp]
theorem toLinearMap_add (f g : Hom B C) :
    (f + g).toLinearMap = f.toLinearMap + g.toLinearMap := (rfl)

/-- The underlying linear map of a negated morphism is the negated linear map. -/
@[simp]
theorem toLinearMap_neg (f : Hom B C) : (-f).toLinearMap = -f.toLinearMap := (rfl)

/-- The underlying linear map of a difference of morphisms is the difference of the underlying
linear maps. -/
@[simp]
theorem toLinearMap_sub (f g : Hom B C) :
    (f - g).toLinearMap = f.toLinearMap - g.toLinearMap := (rfl)

/-- The underlying linear map of a scalar multiple of a morphism is the scalar multiple of the
underlying linear map. -/
@[simp]
theorem toLinearMap_smul (c : R) (f : Hom B C) : (c • f).toLinearMap = c • f.toLinearMap := (rfl)

/-- The zero morphism is the zero function. -/
@[simp, norm_cast]
theorem coe_zero : ⇑(0 : Hom B C) = 0 := (rfl)

/-- A sum of morphisms is the pointwise sum of functions. -/
@[simp, norm_cast]
theorem coe_add (f g : Hom B C) : ⇑(f + g) = f + g := (rfl)

/-- A negated morphism is the pointwise negated function. -/
@[simp, norm_cast]
theorem coe_neg (f : Hom B C) : ⇑(-f) = -f := (rfl)

/-- A difference of morphisms is the pointwise difference of functions. -/
@[simp, norm_cast]
theorem coe_sub (f g : Hom B C) : ⇑(f - g) = f - g := (rfl)

/-- A scalar multiple of a morphism is the pointwise scalar multiple of the function. -/
@[simp, norm_cast]
theorem coe_smul (c : R) (f : Hom B C) : ⇑(c • f) = c • ⇑f := (rfl)

/-- The zero morphism sends every vector to zero. -/
@[simp]
theorem zero_apply (x : M) : (0 : Hom B C) x = 0 := (rfl)

/-- A sum of morphisms is evaluated pointwise. -/
@[simp]
theorem add_apply (f g : Hom B C) (x : M) : (f + g) x = f x + g x := (rfl)

/-- A negated morphism is evaluated pointwise. -/
@[simp]
theorem neg_apply (f : Hom B C) (x : M) : (-f) x = -f x := (rfl)

/-- A difference of morphisms is evaluated pointwise. -/
@[simp]
theorem sub_apply (f g : Hom B C) (x : M) : (f - g) x = f x - g x := (rfl)

/-- A scalar multiple of a morphism is evaluated pointwise. -/
@[simp]
theorem smul_apply (c : R) (f : Hom B C) (x : M) : (c • f) x = c • f x := (rfl)

/-- Weak-module morphisms form an additive group under pointwise operations. -/
instance : AddCommGroup (Hom B C) :=
  toLinearMap_injective.addCommGroup _ toLinearMap_zero toLinearMap_add toLinearMap_neg
    toLinearMap_sub (fun _ _ ↦ (rfl)) fun _ _ ↦ (rfl)

/-- Weak-module morphisms form a module under pointwise scalar multiplication. -/
instance : Module R (Hom B C) :=
  toLinearMap_injective.module R ⟨⟨toLinearMap, toLinearMap_zero⟩, toLinearMap_add⟩
    toLinearMap_smul

/-- Composition is additive in the second morphism. -/
@[simp]
theorem add_comp (g g' : Hom C D) (f : Hom B C) : (g + g').comp f = g.comp f + g'.comp f :=
  (rfl)

/-- Composition is additive in the first morphism. -/
@[simp]
theorem comp_add (g : Hom C D) (f f' : Hom B C) : g.comp (f + f') = g.comp f + g.comp f' := by
  ext x
  simp [comp_apply]

/-- Composition is compatible with negation of the second morphism. -/
@[simp]
theorem neg_comp (g : Hom C D) (f : Hom B C) : (-g).comp f = -g.comp f :=
  (rfl)

/-- Composition is compatible with negation of the first morphism. -/
@[simp]
theorem comp_neg (g : Hom C D) (f : Hom B C) : g.comp (-f) = -g.comp f := by
  ext x
  simp [comp_apply]

/-- Composition is compatible with subtraction in the second morphism. -/
@[simp]
theorem sub_comp (g g' : Hom C D) (f : Hom B C) : (g - g').comp f = g.comp f - g'.comp f :=
  (rfl)

/-- Composition is compatible with subtraction in the first morphism. -/
@[simp]
theorem comp_sub (g : Hom C D) (f f' : Hom B C) : g.comp (f - f') = g.comp f - g.comp f' := by
  ext x
  simp [comp_apply]

/-- Composing the zero morphism on the left gives zero. -/
@[simp]
theorem zero_comp (f : Hom B C) : (0 : Hom C D).comp f = 0 := (rfl)

/-- Composing the zero morphism on the right gives zero. -/
@[simp]
theorem comp_zero (g : Hom C D) : g.comp (0 : Hom B C) = 0 := by
  ext x
  simp [comp_apply]

/-- Composition is compatible with scalar multiplication of the second morphism. -/
@[simp]
theorem smul_comp (c : R) (g : Hom C D) (f : Hom B C) : (c • g).comp f = c • g.comp f :=
  (rfl)

/-- Composition is compatible with scalar multiplication of the first morphism. -/
@[simp]
theorem comp_smul (c : R) (g : Hom C D) (f : Hom B C) : g.comp (c • f) = c • g.comp f := by
  ext x
  simp [comp_apply]

end Hom
end TauCeti.FormalVertexAxioms.WeakModule

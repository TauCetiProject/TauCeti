/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialObject.Augment

/-!
# Cyclic objects via operators

A `TauCeti.CyclicObject` is a `CategoryTheory.SimplicialObject` with cyclic operators satisfying
the face, degeneracy, and order relations. This is the Connes–Loday operator presentation,
using the convention `d₀ ∘ τₙ = dₙ` for `n ≥ 1`. The cyclic bar construction of an algebra
gives cyclic data of this kind for cyclic homology. The equivalence with functors `Λᵒᵖ ⥤ C` on
Connes' cyclic category `Λ` is `TauCeti.ConnesCyclicObject.cyclicObjectEquivalence`, in
`TauCeti.AlgebraicTopology.CyclicObject.Connes`.

A morphism of cyclic objects is a morphism of the underlying simplicial objects commuting with the
cyclic operators; `TauCeti.CyclicObject.forget` is the functor to simplicial objects.

`TauCeti.CyclicObject.const` is the constant cyclic object on an object of `C`.
`TauCeti.CyclicObject.map` postcomposes a cyclic object with a functor;
`TauCeti.CyclicObject.map_id` and `TauCeti.CyclicObject.map_comp` give the identity and
composition laws, and `TauCeti.CyclicObject.whiskering` is postcomposition as a functor in both the
cyclic object and the functor.
-/

public section

open CategoryTheory Opposite Simplicial

universe v v' v'' u u' u''

namespace TauCeti

/-- The operator presentation of a cyclic object: a simplicial object with a degreewise rotation
whose `(n + 1)`-st power is the identity in degree `n`, and which satisfies the cyclic face and
degeneracy identities. See Loday–Quillen, *Cyclic homology and the Lie algebra homology of
matrices*, §1. -/
structure CyclicObject (C : Type u) [Category.{v} C] where
  /-- The underlying simplicial object. -/
  toSimplicial : SimplicialObject C
  /-- The cyclic operator in degree `n`. -/
  t (n : ℕ) : End (toSimplicial _⦋n⦌)
  /-- In degree `n`, the `(n + 1)`-st power of the cyclic operator is the identity. -/
  t_pow (n : ℕ) : t n ^ (n + 1) = 1
  /-- Rotating before taking face `0` gives the last face. -/
  t_comp_δ_zero (n : ℕ) : (t (n + 1)).asHom ≫ toSimplicial.δ 0 =
    toSimplicial.δ (Fin.last (n + 1))
  /-- Taking a nonzero face after rotating lowers the face index and rotates the result. -/
  t_comp_δ_succ {n : ℕ} (i : Fin (n + 1)) :
    (t (n + 1)).asHom ≫ toSimplicial.δ i.succ =
      toSimplicial.δ i.castSucc ≫ (t n).asHom
  /-- Rotating before taking degeneracy `0` gives the last degeneracy followed by two rotations. -/
  t_comp_σ_zero (n : ℕ) : (t n).asHom ≫ toSimplicial.σ 0 =
    toSimplicial.σ (Fin.last n) ≫ (t (n + 1) ^ 2).asHom
  /-- Taking a nonzero degeneracy after rotating lowers the index and rotates the result. -/
  t_comp_σ_succ {n : ℕ} (i : Fin (n + 1)) :
    (t (n + 1)).asHom ≫ toSimplicial.σ i.succ =
      toSimplicial.σ i.castSucc ≫ (t (n + 2)).asHom

namespace CyclicObject

variable {C : Type u} [Category.{v} C]

/-- Cyclic objects are equal if their underlying simplicial objects and cyclic operators agree. -/
@[ext]
theorem ext {X Y : CyclicObject C} (h : X.toSimplicial = Y.toSimplicial)
    (ht : HEq X.t Y.t) : X = Y := by
  cases X
  cases Y
  cases h
  cases eq_of_heq ht
  rfl

/-- The constant cyclic object on `A`, with all structure maps the identity. -/
@[expose, implicit_reducible, simps]
def const (A : C) : CyclicObject C where
  toSimplicial := (SimplicialObject.const C).obj A
  t _ := 1
  t_pow _ := one_pow _
  t_comp_δ_zero _ := by simp
  t_comp_δ_succ _ := by simp
  t_comp_σ_zero _ := by simp
  t_comp_σ_succ _ := by simp

/-- A morphism of cyclic objects: a morphism of the underlying simplicial objects commuting with
the cyclic operators. -/
@[ext]
structure Hom (X Y : CyclicObject C) where
  /-- The underlying morphism of simplicial objects. -/
  toSimplicial : X.toSimplicial ⟶ Y.toSimplicial
  t_comp_app (n : ℕ) : (X.t n).asHom ≫ toSimplicial.app (op ⦋n⦌) =
    toSimplicial.app (op ⦋n⦌) ≫ (Y.t n).asHom := by cat_disch

attribute [reassoc (attr := simp)] Hom.t_comp_app

instance : Category (CyclicObject C) where
  Hom := Hom
  id X := { toSimplicial := 𝟙 X.toSimplicial }
  comp f g := { toSimplicial := f.toSimplicial ≫ g.toSimplicial }

@[ext]
lemma hom_ext {X Y : CyclicObject C} {f g : X ⟶ Y} (h : f.toSimplicial = g.toSimplicial) :
    f = g :=
  Hom.ext h

@[simp]
lemma id_toSimplicial (X : CyclicObject C) : Hom.toSimplicial (𝟙 X) = 𝟙 X.toSimplicial := rfl

@[simp, reassoc]
lemma comp_toSimplicial {X Y Z : CyclicObject C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).toSimplicial = f.toSimplicial ≫ g.toSimplicial := rfl

/-- An isomorphism of cyclic objects from an isomorphism of the underlying simplicial objects
commuting with the cyclic operators. -/
@[expose, simps]
def isoMk {X Y : CyclicObject C} (e : X.toSimplicial ≅ Y.toSimplicial)
    (h : ∀ n : ℕ, (X.t n).asHom ≫ e.hom.app (op ⦋n⦌) = e.hom.app (op ⦋n⦌) ≫ (Y.t n).asHom) :
    X ≅ Y where
  hom := { toSimplicial := e.hom, t_comp_app := h }
  inv :=
    { toSimplicial := e.inv
      t_comp_app n := by
        rw [← cancel_mono (e.hom.app (op ⦋n⦌)), Category.assoc, Category.assoc, h,
          e.inv_hom_id_app_assoc, e.inv_hom_id_app, Category.comp_id] }

variable (C) in
/-- The functor sending a cyclic object to its underlying simplicial object. -/
@[expose, simps]
def forget : CyclicObject C ⥤ SimplicialObject C where
  obj X := X.toSimplicial
  map f := f.toSimplicial

instance : (forget C).Faithful where
  map_injective h := hom_ext h

instance {X Y : CyclicObject C} (f : X ⟶ Y) [IsIso f] : IsIso f.toSimplicial :=
  (forget C).map_isIso f

/-- A morphism of cyclic objects is an isomorphism as soon as the underlying morphism of simplicial
objects is. -/
instance : (forget C).ReflectsIsomorphisms where
  reflects f hf := by
    have : IsIso f.toSimplicial := hf
    exact (isoMk (asIso f.toSimplicial) f.t_comp_app).isIso_hom

variable {D : Type u'} [Category.{v'} D]

/-- Postcompose a cyclic object with a functor, applying the functor to each cyclic operator. -/
@[expose]
def map (X : CyclicObject C) (F : C ⥤ D) : CyclicObject D where
  toSimplicial := X.toSimplicial ⋙ F
  t n := F.mapEnd (X := X.toSimplicial _⦋n⦌) (X.t n)
  t_pow n := by
    rw [← map_pow, X.t_pow, map_one]
  t_comp_δ_zero n := by
    simpa only [SimplicialObject.whiskering_obj_obj_δ, Functor.mapEnd_apply_asHom, F.map_comp]
      using congrArg (fun f => F.map f) (X.t_comp_δ_zero n)
  t_comp_δ_succ i := by
    simpa only [SimplicialObject.whiskering_obj_obj_δ, Functor.mapEnd_apply_asHom, F.map_comp]
      using congrArg (fun f => F.map f) (X.t_comp_δ_succ i)
  t_comp_σ_zero n := by
    simpa only [SimplicialObject.whiskering_obj_obj_σ, ← map_pow,
      Functor.mapEnd_apply_asHom, F.map_comp]
      using congrArg (fun f => F.map f) (X.t_comp_σ_zero n)
  t_comp_σ_succ i := by
    simpa only [SimplicialObject.whiskering_obj_obj_σ, Functor.mapEnd_apply_asHom, F.map_comp]
      using congrArg (fun f => F.map f) (X.t_comp_σ_succ i)

/-- The simplicial object underlying postcomposition is the composite functor. -/
@[simp]
lemma map_toSimplicial (X : CyclicObject C) (F : C ⥤ D) :
    (X.map F).toSimplicial = X.toSimplicial ⋙ F :=
  rfl

/-- The rotation of a postcomposed cyclic object is the functorial image of the original
rotation. -/
@[simp]
lemma map_t (X : CyclicObject C) (F : C ⥤ D) (n : ℕ) :
    (X.map F).t n = F.mapEnd (X := X.toSimplicial _⦋n⦌) (X.t n) :=
  rfl

/-- Postcomposing with the identity functor leaves a cyclic object unchanged. -/
@[simp]
lemma map_id (X : CyclicObject C) : X.map (𝟭 C) = X := by
  exact CyclicObject.ext rfl (heq_of_eq rfl)

/-- Postcomposing with a composite functor is the same as postcomposing with each in order. -/
@[simp]
lemma map_comp {E : Type u''} [Category.{v''} E] (X : CyclicObject C) (F : C ⥤ D)
    (G : D ⥤ E) : X.map (F ⋙ G) = (X.map F).map G := by
  exact CyclicObject.ext rfl (heq_of_eq rfl)

variable (C D) in
/-- Postcomposition of cyclic objects of `C` with functors `C ⥤ D`, as a functor in both
variables. -/
@[expose, simps]
def whiskering : (C ⥤ D) ⥤ CyclicObject C ⥤ CyclicObject D where
  obj F :=
    { obj X := X.map F
      map f :=
        { toSimplicial := Functor.whiskerRight f.toSimplicial F
          t_comp_app n := by
            dsimp
            rw [← F.map_comp, f.t_comp_app, F.map_comp] } }
  map α := { app X := { toSimplicial := Functor.whiskerLeft X.toSimplicial α } }

end CyclicObject
end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialObject.Basic
public import Mathlib.CategoryTheory.Conj

/-!
# Cyclic objects via operators

A `TauCeti.CyclicObject` is a `CategoryTheory.SimplicialObject` with cyclic operators satisfying
the face, degeneracy, and order relations. This is the Connes–Loday operator presentation,
using the convention `d₀ ∘ τₙ = dₙ` for `n ≥ 1`. The cyclic bar construction of an algebra
gives cyclic data of this kind for cyclic homology. We do not construct Connes’ cyclic category
`Λ` or prove the equivalence with functors `Λᵒᵖ ⥤ C`.

`TauCeti.CyclicObject.const` is the constant cyclic object on an object of `C`.
`TauCeti.CyclicObject.map` postcomposes a cyclic object with a functor;
`TauCeti.CyclicObject.map_id` and `TauCeti.CyclicObject.map_comp` give the identity and
composition laws.
-/

public section

open CategoryTheory Simplicial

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
  t_comp_δ_zero _ := by simp [SimplicialObject.δ]
  t_comp_δ_succ _ := by simp [SimplicialObject.δ]
  t_comp_σ_zero _ := by simp [SimplicialObject.σ]
  t_comp_σ_succ _ := by simp [SimplicialObject.σ]

variable {D : Type u'} [Category.{v'} D]

/-- Postcompose a cyclic object with a functor, applying the functor to each cyclic operator. -/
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
    (X.map F).toSimplicial = X.toSimplicial ⋙ F := by
  rfl

/-- The rotation of a postcomposed cyclic object is the functorial image of the original
rotation, transported along the equality of underlying simplicial objects. -/
@[simp]
lemma map_t (X : CyclicObject C) (F : C ⥤ D) (n : ℕ) :
    (X.map F).t n =
      (eqToIso (congrArg (fun S : SimplicialObject D ↦ S _⦋n⦌)
        (X.map_toSimplicial F).symm)).conj
        (F.mapEnd (X := X.toSimplicial _⦋n⦌) (X.t n)) := by
  exact (Iso.refl_conj (F.mapEnd (X := X.toSimplicial _⦋n⦌) (X.t n))).symm

/-- Postcomposing with the identity functor leaves a cyclic object unchanged. -/
@[simp]
lemma map_id (X : CyclicObject C) : X.map (𝟭 C) = X := by
  exact CyclicObject.ext rfl (heq_of_eq rfl)

/-- Postcomposing with a composite functor is the same as postcomposing with each in order. -/
@[simp]
lemma map_comp {E : Type u''} [Category.{v''} E] (X : CyclicObject C) (F : C ⥤ D)
    (G : D ⥤ E) : X.map (F ⋙ G) = (X.map F).map G := by
  exact CyclicObject.ext rfl (heq_of_eq rfl)

end CyclicObject
end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialObject.Basic
public import Mathlib.CategoryTheory.Endomorphism

/-!
# Cyclic objects via operators

A `TauCeti.CyclicObject` is a `CategoryTheory.SimplicialObject` with cyclic operators satisfying
the face, degeneracy, and order relations. `TauCeti.CyclicObject.map` postcomposes this data
with a functor.
-/

public section

open CategoryTheory Simplicial

universe v v' u u'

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

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]

/-- Postcompose a cyclic object with a functor, applying the functor to each cyclic operator. -/
@[simps toSimplicial t]
abbrev map (X : CyclicObject C) (F : C ⥤ D) : CyclicObject D where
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

end CyclicObject
end TauCeti

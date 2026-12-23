/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.CyclicObject.Connes

/-!
# Checks for the operator presentation of cyclic objects

Checks for `TauCeti.ConnesCyclicObject.cyclicObjectEquivalence`:

* the constant simplicial object at `c`, with `t_n = id`, is a cyclic object in the operator
  presentation, namely that of the constant functor `Λᵒᵖ ⥤ C` at `c`;
* the functor `Λᵒᵖ ⥤ C` attached to a cyclic object sends `τ_n` to `t_n`, `τ_m ^ k` to `t_m ^ k`,
  and a morphism of `Δ` to its action on the underlying simplicial object;
* `simp` evaluates the action of a factored morphism `τ_m ^ k ≫ φ` of `Λ`.
-/

public section

open CategoryTheory Simplicial

namespace TauCeti.Examples.CyclicObject

variable {C : Type*} [Category C]

/-- The operator presentation of the constant functor at `c` has the constant simplicial object as
underlying simplicial object. -/
example (c : C) :
    ((ConnesCyclicObject.toCyclicObject C).obj ((Functor.const _).obj c)).toSimplicial =
      (SimplicialObject.const C).obj c :=
  rfl

/-- In the operator presentation of the constant functor at `c`, the operators `t_n` are
identities. -/
example (c : C) (n : ℕ) :
    ((ConnesCyclicObject.toCyclicObject C).obj ((Functor.const _).obj c)).t n = 1 :=
  rfl

/-- The functor attached to a cyclic object sends `τ_n` to `t_n`. -/
example (X : TauCeti.CyclicObject C) (n : ℕ) :
    ((TauCeti.CyclicObject.toConnesCyclicObject C).obj X).map (CyclicCategory.τ n).op =
      (X.t n).asHom :=
  X.connesMap_τ n

/-- The functor attached to a cyclic object sends a morphism of `Δ` to its action on the underlying
simplicial object. -/
example (X : TauCeti.CyclicObject C) {m n : ℕ} (φ : ⦋m⦌ ⟶ ⦋n⦌) :
    ((TauCeti.CyclicObject.toConnesCyclicObject C).obj X).map
        (CyclicCategory.fromSimplex.map φ).op =
      X.toSimplicial.map φ.op :=
  X.connesMap_fromSimplex_map φ

/-- The functor attached to a cyclic object sends `τ_m ^ k` to `t_m ^ k`. -/
example (X : TauCeti.CyclicObject C) {m : ℕ} (k : ZMod (m + 1)) :
    ((TauCeti.CyclicObject.toConnesCyclicObject C).obj X).map (CyclicCategory.τZModPow m k).op =
      (X.t m ^ k.val).asHom :=
  X.connesMap_τZModPow k

/-- `simp` evaluates the action of a factored morphism `τ_m ^ k ≫ φ` of `Λ` on a cyclic object. -/
example (X : TauCeti.CyclicObject C) {m n : ℕ} (k : ZMod (m + 1)) (φ : ⦋m⦌ ⟶ ⦋n⦌) :
    X.connesMap (CyclicCategory.τZModPow m k ≫ CyclicCategory.ofSimplex φ) =
      X.toSimplicial.map φ.op ≫ (X.t m ^ k.val).asHom := by
  simp

end TauCeti.Examples.CyclicObject

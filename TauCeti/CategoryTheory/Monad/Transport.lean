/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monad.Basic

/-!
# Transporting a monad along an isomorphism of functors

Mathlib's `CategoryTheory.Monad.transport` moves a monad structure along an isomorphism from its
underlying functor to another functor. This file records that the given isomorphism is then an
isomorphism of monads, and dually for comonads, so that a monad can be replaced by one with a
better-behaved underlying functor.
-/

public section

universe v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] {F : C ⥤ C}

namespace Monad

variable (T : Monad C) (i : (T : C ⥤ C) ≅ F)

@[to_dual (attr := simp)]
lemma transport_toFunctor : (T.transport i).toFunctor = F := (rfl)

@[to_dual (attr := simp) transport_ε_app]
lemma transport_η_app (X : C) : (T.transport i).η.app X = T.η.app X ≫ i.hom.app X := (rfl)

@[simp]
lemma transport_μ_app (X : C) : (T.transport i).μ.app X =
    i.inv.app (F.obj X) ≫ T.map (i.inv.app X) ≫ T.μ.app X ≫ i.hom.app X := by
  simp [transport]

/-- A monad is isomorphic to its transport along an isomorphism of functors, by that
isomorphism. -/
def isoTransport : T ≅ T.transport i :=
  MonadIso.mk i (fun X => (T.transport_η_app i X).symm) fun X => by
    have h : T.map (i.hom.app X) ≫ T.map (i.inv.app X) = 𝟙 _ := by simp [← Functor.map_comp]
    have key : T.μ.app X ≫ i.hom.app X = (T.map (i.hom.app X) ≫ i.hom.app (F.obj X)) ≫
        i.inv.app (F.obj X) ≫ T.map (i.inv.app X) ≫ T.μ.app X ≫ i.hom.app X := by
      simp [reassoc_of% h]
    rw [transport_μ_app]
    -- The goal is `key` with `(T.transport i).toFunctor` in place of its value `F`. Rewriting with
    -- `transport_toFunctor` fails, since the type of `i` only matches after this unfolding.
    exact key

@[simp]
lemma isoTransport_hom_app (X : C) : (T.isoTransport i).hom.app X = i.hom.app X := (rfl)

@[simp]
lemma isoTransport_inv_app (X : C) : (T.isoTransport i).inv.app X = i.inv.app X := (rfl)

end Monad

namespace Comonad

variable (T : Comonad C) (i : (T : C ⥤ C) ≅ F)

@[simp]
lemma transport_δ_app (X : C) : (T.transport i).δ.app X =
    i.inv.app X ≫ T.δ.app X ≫ T.map (i.hom.app X) ≫ i.hom.app (F.obj X) := by
  simp [transport]

/-- A comonad is isomorphic to its transport along an isomorphism of functors, by that
isomorphism. -/
def isoTransport : T ≅ T.transport i :=
  ComonadIso.mk i (fun X => by
    rw [transport_ε_app]
    -- The goal is the cancellation law with `(T.transport i).toFunctor` in place of its value `F`.
    exact i.hom_inv_id_app_assoc X _) fun X => by
    have key : i.hom.app X ≫ i.inv.app X ≫ T.δ.app X ≫ T.map (i.hom.app X) ≫ i.hom.app (F.obj X) =
        T.δ.app X ≫ i.hom.app (T.obj X) ≫ F.map (i.hom.app X) := by simp
    rw [transport_δ_app]
    -- The goal is `key` with `(T.transport i).toFunctor` in place of its value `F`. Rewriting with
    -- `transport_toFunctor` fails, since the type of `i` only matches after this unfolding.
    exact key

@[simp]
lemma isoTransport_hom_app (X : C) : (T.isoTransport i).hom.app X = i.hom.app X := (rfl)

@[simp]
lemma isoTransport_inv_app (X : C) : (T.isoTransport i).inv.app X = i.inv.app X := (rfl)

end Comonad

attribute [to_dual existing] Monad.isoTransport

end CategoryTheory

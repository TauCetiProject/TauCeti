/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Monoidal.Action.SimpleReachability.Basic
public import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor

/-!
# Vanishing of module functors on action components

An epi-preserving left-linear functor into an abelian module category vanishes on
every object reachable from an object where it vanishes. In particular, its vanishing
on simple objects is constant on the action components of an exact module category.
This is the support propagation used with EGNO Lemma 7.6.6 in the component argument
of Proposition 7.6.7 and the dual-unit criterion of Lemma 7.12.6.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15],
  Lemma 7.6.6 and Proposition 7.6.7, printed pages 139–140; Lemma 7.12.6,
  printed pages 155–156.
-/

public section

open CategoryTheory Limits MonoidalCategory
open scoped MonoidalLeftAction

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace TauCeti.ActionReachable

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [RigidCategory C]
  [EnoughProjectives C] {M : Type u₂} [Category.{v₂} M] [Abelian M]
  [MonoidalLeftAction C M] [IsExactModule C M]
  {N : Type u₃} [Category.{v₃} N] [Abelian N] [MonoidalLeftAction C N]
  {X Y : M}
  [(MonoidalLeftAction.actionRight C Y).PreservesEpimorphisms]

/-- Vanishing at an object propagates along subquotient action reachability for an
epi-preserving left-linear functor, without requiring the objects to be simple. -/
theorem isZero_obj (h : ActionReachable C X Y) (F : M ⥤ N) [F.LeftLinear C]
    [F.PreservesEpimorphisms] (hX : IsZero (F.obj X)) : IsZero (F.obj Y) := by
  obtain ⟨A, f, hf⟩ := iff_exists_epi.mp h
  have hAX : IsZero (A ⊙ₗ F.obj X) :=
    (MonoidalLeftAction.actionLeft N A).map_isZero hX
  have hFAX : IsZero (F.obj (A ⊙ₗ X)) := hAX.of_iso (Functor.LeftLinear.μₗIso F A X).symm
  exact IsZero.of_epi (F.map f) hFAX

/-- On simple objects, vanishing of a module functor is constant on a reachability class. -/
theorem isZero_obj_iff [Simple X] [Simple Y] (h : ActionReachable C X Y)
    [(MonoidalLeftAction.actionRight C X).PreservesEpimorphisms]
    (F : M ⥤ N) [F.LeftLinear C] [F.PreservesEpimorphisms] :
    IsZero (F.obj X) ↔ IsZero (F.obj Y) :=
  ⟨h.isZero_obj F, h.symm.isZero_obj F⟩

end TauCeti.ActionReachable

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

Let `M` be an exact module category over a rigid monoidal category `C` with enough projectives,
and let `F : M ⥤ N` be an epi-preserving lax left-linear functor into a `C`-module category `N`.
If `Y` is action-reachable from `X`, the functor `actionRight C Y` preserves epimorphisms and `F`
vanishes at `X`, then `F` vanishes at `Y`. If `Y` is action-reachable from `X`, `X` is simple,
`Y` is nonzero and both `actionRight C X` and `actionRight C Y` preserve epimorphisms, then `F`
vanishes at `X` if and only if it vanishes at `Y`. In particular, the vanishing of `F` on simple objects is
constant on the action components of `M`. This is the support propagation used with EGNO
Lemma 7.6.6 in the component argument of Proposition 7.6.7 and the dual-unit criterion of
Lemma 7.12.6.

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
  {N : Type u₃} [Category.{v₃} N] [MonoidalLeftAction C N]
  {X Y : M}
  [(MonoidalLeftAction.actionRight C Y).PreservesEpimorphisms]

/-- If `Y` is reachable from `X` in an exact module and `actionRight C Y` preserves
epimorphisms, then an epi-preserving lax left-linear functor vanishing at `X` vanishes at `Y`.
The objects need not be simple. -/
theorem isZero_obj (h : ActionReachable C X Y) (F : M ⥤ N) [F.LaxLeftLinear C]
    [F.PreservesEpimorphisms] (hX : IsZero (F.obj X)) : IsZero (F.obj Y) := by
  -- The zero object `F.obj X` supplies the zero morphisms of `N` used below.
  let : HasZeroMorphisms N := hX.hasZeroMorphisms
  obtain ⟨A, f, hf⟩ := iff_exists_epi.mp h
  have hAX : IsZero (A ⊙ₗ F.obj X) :=
    (MonoidalLeftAction.actionLeft N A).map_isZero hX
  have hFAX : IsZero (F.obj (A ⊙ₗ X)) := hAX.of_iso (asIso (Functor.LaxLeftLinear.μₗ F A X)).symm
  exact IsZero.of_epi (F.map f) hFAX

/-- If `Y` is reachable from a simple object `X` in an exact module, `Y` is nonzero, and both
`actionRight C X` and `actionRight C Y` preserve epimorphisms, then an epi-preserving lax
left-linear functor vanishes at `X` if and only if it vanishes at `Y`. -/
theorem isZero_obj_iff [Simple X] (h : ActionReachable C X Y) (hY : ¬IsZero Y)
    [(MonoidalLeftAction.actionRight C X).PreservesEpimorphisms]
    (F : M ⥤ N) [F.LaxLeftLinear C] [F.PreservesEpimorphisms] :
    IsZero (F.obj X) ↔ IsZero (F.obj Y) :=
  ⟨h.isZero_obj F, (h.symm hY).isZero_obj F⟩

end TauCeti.ActionReachable

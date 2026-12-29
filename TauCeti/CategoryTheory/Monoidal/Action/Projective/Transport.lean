/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Monoidal.Action.Projective.Basic
public import TauCeti.CategoryTheory.Monoidal.Action.Restriction

/-!
# Exactness under a change of the acting monoidal category

The native exact-module predicate is invariant under restriction along an equivalence whose
forward functor is strong monoidal. The forward implication uses projectivity preservation;
the reverse implication acts on the counit isomorphism. Neither direction needs finiteness,
abelianness or a separately chosen inverse monoidal structure.

Formalization aided by Muse Spark, Codex, and Claude.
The actor criterion uses only native categories, actions and a strong monoidal forward functor.
Reference: EGNO, Definitions 7.2.1 and 7.5.1, Example 7.4.7, printed pages 134, 136 and 138.

## Boundary: two actions on the same underlying category

Let `k` have characteristic two and let `M` be the finite-dimensional representations of the
cyclic group of order two. Its regular tensor action is exact. A second action on the same `M`
is obtained by restricting along the strong monoidal endofunctor that forgets the group action
and equips the resulting vector space with the trivial action.

For the projective regular representation `P = k[C₂]`, acting on the tensor unit by this second
action gives the two-dimensional trivial representation. It is not projective: its trivial
one-dimensional summand is not projective, since the augmentation `k[C₂] → k` has no equivariant
section. The invariant vectors of `k[C₂]` are the multiples of `1 + g`, all of which have zero
augmentation in characteristic two. Thus the second action is not exact.

The underlying identity equivalence cannot have an invertible lineator between these actions:
at the regular actor and the tensor unit it would identify the regular representation with a
trivial representation. Likewise the strong monoidal endofunctor used in the second action is
not an equivalence. This documented argument illustrates why neither a plain equivalence of
module carriers nor a merely strong monoidal change of actors suffices. It is a specialization
of the restriction construction in EGNO Example 7.4.7 and the obstruction requested in
Exercise 7.5.7; it is not presented as a Lean formalization of the representation example.
-/

public section

open CategoryTheory MonoidalCategory MonoidalLeftAction

namespace TauCeti.IsExactModule

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {B : Type u₁} [Category.{v₁} B] [MonoidalCategory B]
  {C : Type u₂} [Category.{v₂} C] [MonoidalCategory C]
  {M : Type u₃} [Category.{v₃} M] [MonoidalLeftAction C M]

/-- Restriction along a monoidal equivalence preserves exactness of the action. -/
theorem restrict_of_equivalence (e : B ≌ C) [e.functor.Monoidal]
    (h : IsExactModule C M) :
    let := e.functor.restrictMonoidalLeftAction M
    IsExactModule B M := by
  let := e.functor.restrictMonoidalLeftAction M
  let := h
  refine ⟨fun P hP m ↦ ?_⟩
  have : Projective (e.functor.obj P) := (e.map_projective_iff P).2 hP
  exact projective_actionObj (e.functor.obj P) m

/-- Restricted exactness reflects to the original action via the counit of the equivalence. -/
theorem of_restrict_equivalence (e : B ≌ C) [e.functor.Monoidal]
    (h : letI := e.functor.restrictMonoidalLeftAction M; IsExactModule B M) :
    IsExactModule C M := by
  refine ⟨fun P hP m ↦ ?_⟩
  have : Projective (e.inverse.obj P) := (e.symm.map_projective_iff P).2 hP
  let := e.functor.restrictMonoidalLeftAction M
  let := h
  have hp : Projective (e.functor.obj (e.inverse.obj P) ⊙ₗ m) :=
    projective_actionObj (e.inverse.obj P) m
  exact Projective.of_iso ((actionRight C m).mapIso (e.counitIso.app P)) hp

/-- Exactness is invariant under restricting the actor along a monoidal equivalence. -/
theorem iff_restrict_equivalence (e : B ≌ C) [e.functor.Monoidal] :
    IsExactModule C M ↔
      (letI := e.functor.restrictMonoidalLeftAction M; IsExactModule B M) :=
  ⟨restrict_of_equivalence e, of_restrict_equivalence e⟩

end TauCeti.IsExactModule


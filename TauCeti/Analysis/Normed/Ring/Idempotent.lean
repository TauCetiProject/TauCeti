/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Idempotent
public import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Normed.Group.Continuity
import TauCeti.Analysis.Normed.Ring.Basic

/-!
# Continuous families of idempotents in a normed ring

In a normed ring, possibly without unit, an idempotent of norm less than `1` is `0`
(`IsIdempotentElem.norm_lt_one_iff`), so `0` is isolated among the idempotents. Hence a continuous
family of idempotents over a preconnected space is `0` as soon as one of its values is `0`
(`Continuous.eq_zero_of_isIdempotentElem`).

For rings with unit whose units form an open subspace, `Continuous.isConj_of_isIdempotentElem` says
that the values of such a family are pairwise conjugate.
-/

public section

/-- **A continuous family of idempotents that vanishes somewhere is zero.** Over a preconnected
space, a continuous family of idempotents of a normed ring, possibly without unit, is `0` if one of
its values is `0`, since the idempotents of norm less than `1` are all `0`. -/
theorem Continuous.eq_zero_of_isIdempotentElem {X A : Type*} [TopologicalSpace X]
    [PreconnectedSpace X] [NonUnitalNormedRing A] {p : X → A} (h_cont : Continuous p)
    (hp : ∀ x, IsIdempotentElem (p x)) {x₀ : X} (h₀ : p x₀ = 0) (x : X) : p x = 0 := by
  have h : IsClopen {y | p y = 0} := by
    refine ⟨isClosed_eq h_cont continuous_const, ?_⟩
    simpa only [← (hp _).norm_lt_one_iff] using isOpen_lt h_cont.norm continuous_const
  exact Set.eq_univ_iff_forall.1 (h.eq_univ ⟨x₀, h₀⟩) x

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Lifting maps of subspaces and quotients

Over a division ring, a map `B → A` between subspaces together with a map `W ⧸ B → V ⧸ A` between
the quotients is induced by a single linear map `W → V` taking `B` into `A`
(`Submodule.exists_restrict_eq_and_mapQ_eq`): extend the first map to `W`, lift the second
through `V → V ⧸ A`, and add.

If a linear map restricts to a bijection on a pair of submodules, each solution of an
equation on their quotients lifts uniquely to a solution of the original equation
(`LinearMap.bijOn_mkQ_fiber`).

## References

* Adapted from `New.Hall.exists_restrict_eq_and_mapQ_eq` of `src/Lib/LocalGL/Green/HallAlgebra.lean`
  in grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC).
-/

public section

variable {K V W : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] [AddCommGroup W]
  [Module K W]

/-- Any maps `B → A` and `W ⧸ B → V ⧸ A` are induced by one map `W → V` that takes `B` into
`A`. -/
theorem Submodule.exists_restrict_eq_and_mapQ_eq {A : Submodule K V} {B : Submodule K W}
    (α : B →ₗ[K] A) (β : W ⧸ B →ₗ[K] V ⧸ A) :
    ∃ (y : W →ₗ[K] V) (hy : B ≤ A.comap y), y.restrict hy = α ∧ B.mapQ A y hy = β := by
  -- Extend `α` to `c : W → A`, lift `β` to `r : W ⧸ B → V`, and add.
  obtain ⟨c, rfl⟩ : ∃ c : W →ₗ[K] A, c ∘ₗ B.subtype = α := α.exists_extend
  obtain ⟨r, rfl⟩ := Module.projective_lifting_property _ β A.mkQ_surjective
  refine ⟨A.subtype ∘ₗ c + r ∘ₗ B.mkQ, fun w hw ↦ ?_, ?_, ?_⟩
  · simp [(Submodule.Quotient.mk_eq_zero B).2 hw]
  · ext w
    simp [(Submodule.Quotient.mk_eq_zero B).2 w.prop]
  · ext w
    simp [(Submodule.Quotient.mk_eq_zero A).2 (c w).prop]

namespace LinearMap

variable {R M N : Type*} [Ring R] [AddCommGroup M] [AddCommGroup N]
  [Module R M] [Module R N] {S : Submodule R M} {P : Submodule R N}
  {f : M →ₗ[R] N}

/-- If the restriction to the two submodules is bijective, each solution of the
quotient equation lifts uniquely to a solution with the prescribed right hand side. -/
theorem bijOn_mkQ_fiber (h : Set.BijOn f S P) (y : N) :
    Set.BijOn S.mkQ {x | f x = y} {x |
      S.mapQ P f h.mapsTo x = P.mkQ y} := by
  refine ⟨fun x hx ↦ congrArg P.mkQ hx, ?_, ?_⟩
  · intro x hx z hz he
    have hs : x - z ∈ S := (Submodule.Quotient.eq S).mp he
    have H := h.injOn hs (S.zero_mem) (by rw [map_sub, map_zero, show f x = y from hx,
      show f z = y from hz, sub_self])
    exact sub_eq_zero.mp H
  · intro z hz
    obtain ⟨x, rfl⟩ := S.mkQ_surjective z
    have hp : f x - y ∈ P := (Submodule.Quotient.eq P).mp hz
    obtain ⟨d, hd, he⟩ := h.surjOn hp
    exact ⟨x - d, show f (x - d) = y by rw [map_sub, he, sub_sub_cancel],
      by rw [map_sub, show S.mkQ d = 0 from (Submodule.Quotient.mk_eq_zero S).mpr hd, sub_zero]⟩

end LinearMap

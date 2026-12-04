/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.Algebra.Module.Submodule.Ker

/-!
# The rank-one localization condition

`TauCeti.IsRankOneLocalization` records that a given linear map is injective and has
a finite source of `Module.finrank` one. We characterize it by `LinearMap.ker`
and show that it is invariant under transport along two `LinearEquiv`s.
-/

public section

namespace TauCeti

section Semiring

variable {R S S' P P' : Type*} [Semiring R]
  [AddCommMonoid S] [Module R S] [AddCommMonoid P] [Module R P]

/-- A linear map satisfies the rank-one localization condition if its source is a finite
module of `Module.finrank` one and the map is injective. For vector spaces, this is the
abstract condition in Skinner (2020), B(e), p. 331. -/
structure IsRankOneLocalization (loc : S →ₗ[R] P) : Prop where
  /-- The source is a finite module. -/
  finite : Module.Finite R S
  /-- The source has dimension one. -/
  finrank_eq_one : Module.finrank R S = 1
  /-- The given map is injective. -/
  injective : Function.Injective loc

/-- The rank-one localization condition is unchanged when the map is transported along
source and target linear equivalences `e` and `h`, as `h ∘ loc ∘ e.symm`. -/
theorem isRankOneLocalization_congr (loc : S →ₗ[R] P)
    [AddCommMonoid S'] [Module R S'] [AddCommMonoid P'] [Module R P']
    (e : S ≃ₗ[R] S') (h : P ≃ₗ[R] P') :
    IsRankOneLocalization loc ↔
      IsRankOneLocalization (h.toLinearMap.comp (loc.comp e.symm.toLinearMap)) := by
  have hfinite : Module.Finite R S ↔ Module.Finite R S' := Module.Finite.equiv_iff e
  have hrank : Module.finrank R S = Module.finrank R S' := e.finrank_eq
  have hinj : Function.Injective (h.toLinearMap.comp (loc.comp e.symm.toLinearMap)) ↔
      Function.Injective loc := by
    exact (h.injective.of_comp_iff _).trans (Function.Injective.of_comp_iff' _ e.symm.bijective)
  exact ⟨fun H ↦ ⟨hfinite.mp H.finite, hrank.symm.trans H.finrank_eq_one, hinj.mpr H.injective⟩,
    fun H ↦ ⟨hfinite.mpr H.finite, hrank.trans H.finrank_eq_one, hinj.mp H.injective⟩⟩

end Semiring

/-- When the source is an additive group, the rank-one localization condition is equivalent
to finiteness of the source, `Module.finrank` one, and zero kernel. -/
theorem isRankOneLocalization_iff_ker_eq_bot {R S P : Type*} [Semiring R]
    [AddCommGroup S] [Module R S] [AddCommMonoid P] [Module R P] (loc : S →ₗ[R] P) :
    IsRankOneLocalization loc ↔ Module.Finite R S ∧ Module.finrank R S = 1 ∧ loc.ker = ⊥ := by
  refine ⟨fun H ↦ ⟨H.finite, H.finrank_eq_one, LinearMap.ker_eq_bot_of_injective H.injective⟩, ?_⟩
  rintro ⟨hfinite, hrank, hker⟩
  refine ⟨hfinite, hrank, loc.toAddMonoidHom.ker_eq_bot_iff.mp ?_⟩
  refine bot_unique fun x hx ↦ AddSubgroup.mem_bot.mpr ((Submodule.mem_bot R).mp ?_)
  rw [← hker]
  exact LinearMap.mem_ker.mpr (AddMonoidHom.mem_ker.mp hx)

end TauCeti

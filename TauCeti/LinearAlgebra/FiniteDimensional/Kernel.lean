/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# A common zero of fewer linear functionals than the dimension

Let `F` be a ring with the strong rank condition, for example a division ring or a nontrivial
commutative ring. Let `V` be an `F`-module, and let `φ i : V → F` be linear functionals indexed
by a finite type `ι`. If `ι` has fewer elements than `Module.finrank F V`, then some nonzero
`v ∈ V` satisfies `φ i v = 0` for every `i`
(`TauCeti.exists_ne_zero_forall_apply_eq_zero_of_card_lt_finrank`). If the map
`v ↦ (φ i v)_i` into `ι → F` were injective, then Mathlib's
`LinearMap.finrank_le_finrank_of_injective` would give `Module.finrank F V ≤ Nat.card ι`.

Auxiliary polynomial constructions use it: the coefficients of the polynomial are the unknowns,
and each prescribed vanishing condition is one functional.
-/

public section

namespace TauCeti

/-- **Fewer linear functionals than the dimension have a common nonzero zero.** If the finite
family `φ` has fewer members than `Module.finrank F V`, then some `v ≠ 0` satisfies `φ i v = 0`
for every `i`. The ring `F` has the strong rank condition, so the map `v ↦ (φ i v)_i` into
`ι → F` cannot be injective. -/
theorem exists_ne_zero_forall_apply_eq_zero_of_card_lt_finrank {F V ι : Type*} [Ring F]
    [StrongRankCondition F] [AddCommGroup V] [Module F V] [Finite ι] (φ : ι → V →ₗ[F] F)
    (h : Nat.card ι < Module.finrank F V) : ∃ v : V, v ≠ 0 ∧ ∀ i, φ i v = 0 := by
  have := Fintype.ofFinite ι
  by_contra! hne
  -- With no common nonzero zero, the map `v ↦ (φ i v)_i` is injective.
  have hinj : Function.Injective (LinearMap.pi φ) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    by_contra hv0
    obtain ⟨i, hi⟩ := hne v hv0
    exact hi (congrFun (LinearMap.mem_ker.mp hv) i)
  have := LinearMap.finrank_le_finrank_of_injective hinj
  simp [Module.finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card] at this h
  omega

end TauCeti

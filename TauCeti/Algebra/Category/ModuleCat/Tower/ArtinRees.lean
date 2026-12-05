/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Tower.AdicSystem
import Mathlib.RingTheory.Filtration

/-!
# The Artin–Rees lemma for adic systems

Let `A` be a noetherian ring, `I`-adically precomplete for an ideal `I`, and let `u : (Mₙ) ⟶ (Nₙ)`
be a morphism of `I`-adic systems of `A`-modules with `N₀` finite. If the limit
`lim u : lim Mₙ → lim Nₙ` is injective, the levelwise kernels `ker uₙ` need not vanish: for
multiplication by `t` on the reductions of `k⟦t⟧`, the kernel at level `n` is `tⁿ k⟦t⟧ ⧸ tⁿ⁺¹ k⟦t⟧`.
They are nevertheless uniformly pro-zero: there is `c` such that every element of `ker u_{n+c}`
maps to zero in `Mₙ` (`IsAdicSystem.exists_transitionOfLE_eq_zero_of_injective_limMap`).

This is the Artin–Rees lemma for the finite module `lim Nₙ` and its submodule `lim u (lim Mₙ)`,
transported through the identifications `Mₙ = lim Mₙ ⧸ I^{n+1} lim Mₙ` of an adic system over a
precomplete ring (`IsAdicSystem.ker_limπ`). It is the algebraic input to the description of
monomorphisms of coherent modules on the formal completion of a noetherian scheme (Stacks,
Lemmas 30.23.2 and 30.23.4).

## Main results

* `TauCeti.ModuleTower.IsAdicSystem.exists_transitionOfLE_eq_zero_of_injective_limMap`: the
  levelwise kernels of a morphism of finite adic systems with injective limit are uniformly
  pro-zero.

## References

* [Stacks Project, Section 30.23](https://stacks.math.columbia.edu/tag/087W).
-/

public section

namespace TauCeti.ModuleTower.IsAdicSystem

open CategoryTheory Opposite

universe v u

variable {A : Type u} [CommRing A] {I : Ideal A} [IsNoetherianRing A] [IsPrecomplete I A]
  {F G : ModuleTower.{v} A} [Module.Finite A (G.obj (op 0))]

/-- **Artin–Rees for adic systems.** Over a noetherian `I`-adically precomplete ring, let
`u : (Mₙ) ⟶ (Nₙ)` be a morphism of `I`-adic systems with `N₀` finite whose limit is injective.
Then there is `c` such that for every `n`, an element of `M_{n+c}` killed by `u_{n+c}` maps to zero
in `Mₙ`. -/
theorem exists_transitionOfLE_eq_zero_of_injective_limMap (hF : F.IsAdicSystem I)
    (hG : G.IsAdicSystem I) (u : F ⟶ G) (hu : Function.Injective (limMap u)) :
    ∃ c, ∀ n (x : F.obj (op (n + c))), (u.app (op (n + c))).hom x = 0 →
      F.transitionOfLE (n.le_add_right c) x = 0 := by
  have := hG.finite_lim
  -- `M₀` is finite too: `lim Mₙ` embeds into the noetherian module `lim Nₙ` and surjects onto `M₀`.
  have : Module.Finite A F.lim := Module.Finite.of_injective (limMap u) hu
  have : Module.Finite A (F.obj (op 0)) :=
    Module.Finite.of_surjective (F.limπ 0) (F.limπ_surjective hF.transition_surjective 0)
  obtain ⟨c, hc⟩ := Ideal.exists_pow_inf_eq_pow_smul I (LinearMap.range (limMap u))
  refine ⟨c, fun n x hx ↦ ?_⟩
  obtain ⟨z, rfl⟩ := F.limπ_surjective hF.transition_surjective (n + c) x
  -- The image of `z` lies in `I ^ (n + c + 1) lim Nₙ ∩ lim u (lim Mₙ)`, which Artin–Rees places
  -- inside `I ^ (n + 1) lim u (lim Mₙ)`.
  have hz : limMap u z ∈
      I ^ (n + c + 1) • (⊤ : Submodule A G.lim) ⊓ LinearMap.range (limMap u) := by
    refine Submodule.mem_inf.2 ⟨?_, LinearMap.mem_range_self _ _⟩
    rw [← hG.ker_limπ, LinearMap.mem_ker, ← LinearMap.comp_apply, limπ_comp_limMap,
      LinearMap.comp_apply, hx]
  rw [hc _ (by omega), show n + c + 1 - c = n + 1 by omega] at hz
  have hz' : limMap u z ∈ (I ^ (n + 1) • (⊤ : Submodule A F.lim)).map (limMap u) := by
    rw [Submodule.map_smul'', Submodule.map_top]
    exact Submodule.smul_mono le_rfl inf_le_right hz
  obtain ⟨w, hw, hwz⟩ := hz'
  rw [hu hwz, ← hF.ker_limπ] at hw
  rw [← LinearMap.comp_apply, transitionOfLE_comp_limπ]
  exact hw

end TauCeti.ModuleTower.IsAdicSystem

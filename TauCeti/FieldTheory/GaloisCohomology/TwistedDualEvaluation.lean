/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Equiv.Basic

/-!
# Evaluation of twisted dual 1-cochains at an eigenvector

Let a group `G` act on an `R`-module `M` by `R`-linear equivalences `ρ`. Let `N` be an
`R`-module with trivial action. The group `G` acts on `Hom_R(M, N)` by
`g · f = χ(g) • (f ∘ ρ(g⁻¹))`, the contragredient action twisted by a scalar function `χ`.
Let `m` be an eigenvector with `ρ(σ) m = χ(σ) • m`. Then `σ · f` takes the same value at `m`
as `f`. Hence the value `b(σ)(m)` of a 1-cochain `b : G → Hom_R(M, N)` does not change under
a coboundary `g ↦ g · f - f`.

## Main definitions

* `TauCeti.TwistedDual.action`: the twisted contragredient action on `Hom_R(M, N)`.
* `TauCeti.TwistedDual.evalCochain`: the additive map `b ↦ b(σ)(m)` on 1-cochains.

## Main results

* `TauCeti.TwistedDual.action_apply_eq_apply_of_eigenvector`: at an eigenvector `m`,
  `σ · f` takes the value `f m`.
* `TauCeti.TwistedDual.evalCochain_eq_of_coboundary`: a coboundary does not change `b(σ)(m)`.

## References

* Y. Harpaz and O. Wittenberg, *The Massey vanishing conjecture for number fields*, §3,
  pp. 9–10.
-/

public section

namespace TauCeti.TwistedDual

variable {G R M N : Type*} [Group G] [CommSemiring R]
  [AddCommMonoid M] [Module R M] [AddCommGroup N] [Module R N]

/-- The twisted contragredient action on `Hom_R(M, N)`: `g · f = χ(g) • (f ∘ ρ(g⁻¹))`. -/
def action (ρ : G →* (M ≃ₗ[R] M)) (χ : G → R) (g : G) (f : M →ₗ[R] N) : M →ₗ[R] N :=
  χ g • f.comp (ρ g⁻¹).toLinearMap

/-- If `ρ σ m = χ σ • m`, then the twisted action `σ · f` takes the value `f m` at `m`. -/
theorem action_apply_eq_apply_of_eigenvector (ρ : G →* (M ≃ₗ[R] M)) (χ : G → R)
    (σ : G) (m : M) (hm : ρ σ m = χ σ • m) (f : M →ₗ[R] N) :
    action ρ χ σ f m = f m := by
  have h1 : χ σ • (ρ σ⁻¹) m = m := by
    calc χ σ • (ρ σ⁻¹) m = (ρ σ⁻¹) (χ σ • m) := (map_smul (ρ σ⁻¹) (χ σ) m).symm
      _ = (ρ σ⁻¹) (ρ σ m) := by rw [hm]
      _ = m := by rw [map_inv]; exact (ρ σ).symm_apply_apply m
  show χ σ • f ((ρ σ⁻¹) m) = f m
  rw [← map_smul, h1]

/-- The additive map `b ↦ b(σ)(m)` on 1-cochains `b : G → Hom_R(M, N)`. -/
def evalCochain (σ : G) (m : M) : (G → M →ₗ[R] N) →+ N where
  toFun b := b σ m
  map_zero' := rfl
  map_add' _ _ := rfl

/-- If `ρ σ m = χ σ • m` and `b' σ = b σ + (σ · f - f)`, then `b' σ m = b σ m`. -/
theorem evalCochain_eq_of_coboundary (ρ : G →* (M ≃ₗ[R] M)) (χ : G → R) (σ : G) (m : M)
    (hm : ρ σ m = χ σ • m) (b b' : G → M →ₗ[R] N) (f : M →ₗ[R] N)
    (hb : b' σ = b σ + (action ρ χ σ f - f)) :
    evalCochain σ m b' = evalCochain σ m b := by
  change b' σ m = b σ m
  rw [hb, LinearMap.add_apply, LinearMap.sub_apply,
    action_apply_eq_apply_of_eigenvector ρ χ σ m hm f, sub_self, add_zero]

end TauCeti.TwistedDual

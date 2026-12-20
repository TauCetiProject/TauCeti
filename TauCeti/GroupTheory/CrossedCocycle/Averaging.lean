/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Averaging over a finite group

Let `Γ` be a finite group and let `K` be a commutative group on which the power map `x ↦ x ^ |Γ|` is
bijective. The product over the group and then a root of order `|Γ|` show that each crossed
homomorphism `Γ → K` is principal and that each factor system `Γ × Γ → K` is trivial. These are
multiplicative forms of `H¹(Γ, K) = 0` and `H²(Γ, K) = 0`. The maps `β γ : K →* K` in the cocycle
conditions need not form an action of `Γ`, so the results apply to kernels that are commutative
inside a nonabelian group.

## Main results

* `TauCeti.exists_mul_inv_eq_of_bijective_pow_card`: crossed homomorphisms are principal.
* `TauCeti.exists_mul_mul_eq_of_bijective_pow_card`: factor systems are trivial.
-/

public section

namespace TauCeti

variable {Γ K : Type*} [Group Γ] [Finite Γ] [CommGroup K]

/-- A crossed homomorphism of a finite group is principal if the power map of the group order is
bijective on the coefficients. The maps `β γ` need not form an action. -/
theorem exists_mul_inv_eq_of_bijective_pow_card
    (hK : Function.Bijective fun x : K ↦ x ^ Nat.card Γ)
    (β : Γ → K →* K) (d : Γ → K) (hd : ∀ γ δ, d (γ * δ) = d γ * β γ (d δ)) :
    ∃ m : K, ∀ γ, m * (β γ m)⁻¹ = d γ := by
  have := Fintype.ofFinite Γ
  obtain ⟨m, hm⟩ := hK.surjective (∏ δ, d δ)
  refine ⟨m, fun γ ↦ hK.injective ?_⟩
  have h : ∏ δ, d δ = d γ ^ Nat.card Γ * β γ (∏ δ, d δ) := by
    refine (Equiv.prod_comp (Equiv.mulLeft γ) d).symm.trans ?_
    simp [hd, Finset.prod_mul_distrib, Nat.card_eq_fintype_card]
  dsimp only at hm ⊢
  rw [mul_pow, inv_pow, ← map_pow, hm, mul_inv_eq_iff_eq_mul]
  exact h

/-- A factor system of a finite group is trivial if the power map of the group order is bijective
on the coefficients. The maps `β γ` need not form an action. -/
theorem exists_mul_mul_eq_of_bijective_pow_card
    (hK : Function.Bijective fun x : K ↦ x ^ Nat.card Γ)
    (β : Γ → K →* K) (F : Γ → Γ → K)
    (hF : ∀ γ δ ε, β γ (F δ ε) * F γ (δ * ε) = F γ δ * F (γ * δ) ε) :
    ∃ t : Γ → K, ∀ γ δ, t γ * β γ (t δ) * F γ δ = t (γ * δ) := by
  have := Fintype.ofFinite Γ
  choose t ht using fun γ ↦ hK.surjective (∏ ε, F γ ε)⁻¹
  refine ⟨t, fun γ δ ↦ hK.injective ?_⟩
  have h : β γ (∏ ε, F δ ε) * ∏ ε, F γ ε = F γ δ ^ Nat.card Γ * ∏ ε, F (γ * δ) ε := by
    rw [← Equiv.prod_comp (Equiv.mulLeft δ) (F γ), map_prod, ← Finset.prod_mul_distrib]
    simp [hF, Finset.prod_mul_distrib, Nat.card_eq_fintype_card]
  dsimp only at ht ⊢
  simp only [mul_pow, ← map_pow, ht, map_inv]
  rw [eq_inv_iff_mul_eq_one, mul_assoc, ← h]
  simp [mul_assoc]

end TauCeti

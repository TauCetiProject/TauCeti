/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Data.Set.Operations

/-!
# Lifting homomorphisms through injections and surjections

A multiplicative or additive homomorphism lifts through an injective homomorphism if and only if
its values lie in the range of that homomorphism, and the lift is then unique. This gives
coefficient descent whenever the coefficient map is injective and the values of a character
already lie in its image.

Dually, a homomorphism out of a group factors through a surjective group homomorphism if and only
if it kills the kernel of that surjection, and the factorization is then unique. The target only
needs to be a monoid: a homomorphism out of a group lands in the units.

Similarly, a homomorphism `ρ₀ : N₀ →* H` from a subgroup `N₀ ≤ G` that kills `K ⊓ N₀` for a normal
subgroup `K ◁ G` meeting every coset of `N₀` extends to `G →* H`
(`MonoidHom.exists_eq_of_mul_mem`).
-/

public section

namespace MonoidHom

variable {M N P : Type*} [MulOne M] [MulOne N] [MulOne P]

/-- A homomorphism lifts uniquely through an injective homomorphism if and only if its values lie
in the range of that homomorphism. -/
@[to_additive /-- An additive homomorphism lifts uniquely through an injective additive
homomorphism if and only if its values lie in the range of that homomorphism. -/]
theorem existsUnique_comp_eq_iff_of_injective (χ : M →* P) (f : N →* P)
    (hf : Function.Injective f) :
    (∃! ψ : M →* N, f.comp ψ = χ) ↔ ∀ g, χ g ∈ Set.range f := by
  refine ⟨fun ⟨ψ, hψ, _⟩ g => ⟨ψ g, by rw [← hψ, comp_apply]⟩, fun hχ => ?_⟩
  let ψ : M → N := fun g => (hχ g).choose
  have hψ g : f (ψ g) = χ g := (hχ g).choose_spec
  let ψ' : M →* N :=
    { toFun := ψ
      map_one' := hf (by simp [hψ])
      map_mul' := fun _ _ => hf (by simp [hψ]) }
  have hψ' : f.comp ψ' = χ := MonoidHom.ext hψ
  exact ⟨ψ', hψ', fun _ h => (MonoidHom.cancel_left hf).mp (h.trans hψ'.symm)⟩

/-- A homomorphism out of a group factors uniquely through a surjective group homomorphism if and
only if it kills the kernel of that surjection. The target may be any monoid. -/
@[to_additive /-- An additive homomorphism out of an additive group factors uniquely through a
surjective additive group homomorphism if and only if it kills the kernel of that surjection. The
target may be any additive monoid. -/]
theorem existsUnique_comp_eq_iff_ker_le {G H M : Type*} [Group G] [Group H] [Monoid M]
    (χ : G →* M) (f : G →* H) (hf : Function.Surjective f) :
    (∃! ψ : H →* M, ψ.comp f = χ) ↔ f.ker ≤ χ.ker := by
  refine ⟨fun ⟨ψ, hψ, _⟩ g hg => by
    rw [mem_ker, ← hψ, comp_apply, (mem_ker).mp hg, map_one], fun hχ => ?_⟩
  -- `χ` lands in the units of `M`, where `f` lifts through any homomorphism killing its kernel.
  have hker : f.ker ≤ χ.toHomUnits.ker := fun g hg => by
    simpa [mem_ker, Units.ext_iff] using hχ hg
  have hcomp : ((Units.coeHom M).comp (f.liftOfSurjective hf ⟨χ.toHomUnits, hker⟩)).comp f = χ := by
    ext g
    simp
  exact ⟨_, hcomp, fun ψ hψ => (cancel_right hf).mp (hψ.trans hcomp.symm)⟩

/-- Let `σ` choose for each `g : G` an element `σ g` of a normal subgroup `K` with `g * σ g ∈ N₀`.
A monoid homomorphism `ρ₀ : N₀ →* H` that is trivial on `K ⊓ N₀` extends to a homomorphism
`R : G →* H` given by `R g = ρ₀ ⟨g * σ g, mul_σ_mem g⟩`. -/
theorem exists_eq_of_mul_mem {G H : Type*} [Group G] [Group H]
    {N₀ K : Subgroup G} [hK : K.Normal] (ρ₀ : N₀ →* H) {σ : G → G} (σ_mem : ∀ g, σ g ∈ K)
    (mul_σ_mem : ∀ g, g * σ g ∈ N₀) (ρ₀_kills : ∀ y : N₀, (y : G) ∈ K → ρ₀ y = 1) :
    ∃ R : G →* H, (∀ g, R g = ρ₀ ⟨g * σ g, mul_σ_mem g⟩) ∧ ∀ x : N₀, ρ₀ x = R x := by
  have ρ₀_congr {x z : N₀} (h : (z : G)⁻¹ * x ∈ K) : ρ₀ x = ρ₀ z := by
    have h1 : ρ₀ (z⁻¹ * x) = 1 := ρ₀_kills (z⁻¹ * x) h
    rw [map_mul, map_inv, inv_mul_eq_one] at h1
    exact h1.symm
  have ρ₀_mul (g g' : G) : ρ₀ ⟨g * g' * σ (g * g'), mul_σ_mem (g * g')⟩ =
      ρ₀ ⟨g * σ g, mul_σ_mem g⟩ * ρ₀ ⟨g' * σ g', mul_σ_mem g'⟩ := by
    rw [← ρ₀.map_mul]
    refine ρ₀_congr ?_
    have hconj : g'⁻¹ * (σ g)⁻¹ * g' ∈ K := by
      simpa [inv_inv] using hK.conj_mem' (σ g)⁻¹ (K.inv_mem (σ_mem g)) g'
    have heq : ((⟨g * σ g, mul_σ_mem g⟩ * ⟨g' * σ g', mul_σ_mem g'⟩ : N₀) : G)⁻¹ *
        (g * g' * σ (g * g')) = (σ g')⁻¹ * (g'⁻¹ * (σ g)⁻¹ * g') * σ (g * g') := by
      simp only [Subgroup.coe_mul, mul_inv_rev, mul_assoc, inv_mul_cancel_left]
    rw [heq]
    exact K.mul_mem (K.mul_mem (K.inv_mem (σ_mem g')) hconj) (σ_mem (g * g'))
  refine ⟨MonoidHom.mk' (fun g ↦ ρ₀ ⟨g * σ g, mul_σ_mem g⟩) ρ₀_mul, fun _ ↦ rfl, fun x ↦ ?_⟩
  exact ρ₀_congr (by simp [mul_inv_rev, mul_assoc, K.inv_mem (σ_mem x)])

end MonoidHom

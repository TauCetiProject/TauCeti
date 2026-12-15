/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.NumberTheory.GaloisRepresentation.Unramified.Character.Basic
import TauCeti.NumberTheory.LocalField.Unramified.Inertia.Cyclotomic
import Mathlib.NumberTheory.Padics.PadicNumbers
import TauCeti.NumberTheory.Padics.PadicInt.Basic
import TauCeti.NumberTheory.Padics.RingHoms

/-!
# Checks: unramified Galois characters

* `λ(1) = 1`.
* `λ(q) = χ_ℓ|_{G_K}`: for `ℓ` prime to the residue characteristic, the `ℓ`-adic cyclotomic
  character is the unramified character of `q`, the cardinality of the residue field.
* The geometric variant of `λ(q)` takes an arithmetic Frobenius lift `Φ` to `q⁻¹`: `λ(q)(Φ⁻¹)`.
* `λ(α) mod ℓ = λ(α mod ℓ)` for a unit `α` of `ℤ_ℓ`: every such unit, and every unit of `𝔽_ℓ`,
  extends to `ℤ̂` (`zHat.lift`, the unit groups being profinite), and reduction modulo `ℓ` is a
  continuous homomorphism `ℤ_ℓˣ → 𝔽_ℓˣ`, so coefficient change (`comp_unramifiedCharacter`)
  applies.
* There is no unramified `ℚ_p^×`-valued character of `G_K` sending an arithmetic Frobenius lift
  to `p`: it would factor through a continuous character of the compact group `ℤ̂` into `ℚ_pˣ`,
  which takes values of norm `1`, since the norms of the powers of a value stay bounded, and
  `‖p‖ = p⁻¹`.
-/

open TauCeti TauCeti.GaloisRep ValuativeRel

universe u

section One

variable (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- `λ(1) = 1` for coefficients in the units of `ℚ_p`. -/
example (p : ℕ) [Fact p.Prime] (h : ∃ ψ : zHat.{u} →ₜ* ℚ_[p]ˣ, ψ zHat.gen = 1) :
    unramifiedCharacter K (1 : ℚ_[p]ˣ) h = 1 :=
  unramifiedCharacter_one K h

/-- `λ(q) = χ_ℓ|_{G_K}`: the `ℓ`-adic cyclotomic character of `K`, for `ℓ` prime to the residue
characteristic, is the unramified character of the unit `q = #𝓀[K]` of `ℤ_ℓ`. -/
example (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ℓ.Coprime (ringChar (𝓀[K]))) :
    ∃ (u : ℤ_[ℓ]ˣ) (hu : ∃ ψ : zHat.{u} →ₜ* ℤ_[ℓ]ˣ, ψ zHat.gen = u),
      (u : ℤ_[ℓ]) = Nat.card (𝓀[K]) ∧
        unramifiedCharacter K u hu = continuousLocalCyclotomicCharacter ℓ K := by
  have hχ (σ) (hσ : σ ∈ inertiaSubgroup K) : continuousLocalCyclotomicCharacter ℓ K σ = 1 := by
    simpa using localCyclotomicCharacter_eq_one_of_mem_inertiaSubgroup ℓ hℓ hσ
  obtain ⟨u, hu, h⟩ := exists_eq_unramifiedCharacter_iff.2 hχ
  refine ⟨u, hu, ?_, h.symm⟩
  rw [← unramifiedCharacter_apply_arithFrobLift (K := K) u hu, ← h,
    continuousLocalCyclotomicCharacter_apply]
  exact (isArithFrobeniusLift_arithFrobLift K).coe_localCyclotomicCharacter ℓ hℓ

/-- The geometric variant of `λ(q)`: for a unit `u` of `ℤ_ℓ` equal to `q = #𝓀[K]`, the unramified
character `λ(u)` takes the inverse `Φ⁻¹` of an arithmetic Frobenius lift to `q⁻¹`. -/
example (ℓ : ℕ) [Fact ℓ.Prime] (u : ℤ_[ℓ]ˣ) (hq : (u : ℤ_[ℓ]) = Nat.card (𝓀[K]))
    {σ : Field.absoluteGaloisGroup K} (hσ : IsArithFrobeniusLift K σ) :
    ((unramifiedCharacter K u ⟨zHat.lift u, zHat.lift_gen u⟩ σ⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) *
      Nat.card (𝓀[K]) = 1 := by
  rw [unramifiedCharacter_apply_inv_of_isArithFrobeniusLift u _ hσ, ← hq, Units.inv_mul]

/-- `λ(α) mod ℓ = λ(α mod ℓ)`: reducing the values of the unramified character of a unit `α` of
`ℤ_ℓ` modulo `ℓ` gives the unramified character of `α mod ℓ`. -/
example (ℓ : ℕ) [Fact ℓ.Prime] (α : ℤ_[ℓ]ˣ) :
    let red : ℤ_[ℓ]ˣ →ₜ* (ZMod ℓ)ˣ := ⟨Units.map (PadicInt.toZMod : ℤ_[ℓ] →+* ZMod ℓ).toMonoidHom,
      Continuous.units_map _ PadicInt.continuous_toZMod⟩
    red.comp (unramifiedCharacter K α ⟨zHat.lift α, zHat.lift_gen α⟩) =
      unramifiedCharacter K (red α) ⟨zHat.lift (red α), zHat.lift_gen _⟩ :=
  comp_unramifiedCharacter _ α _

end One

section NoCharacter

variable (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {p : ℕ} [Fact p.Prime]

/-- There is no unramified `ℚ_pˣ`-valued character of `G_K` sending an arithmetic Frobenius lift
to `p`: such a character factors through a continuous character of the compact group `ℤ̂`, whose
values have norm `1`, while `‖p‖ = p⁻¹ ≠ 1`. -/
example (hp : (p : ℚ_[p]) ≠ 0) :
    ¬ ∃ χ : Field.absoluteGaloisGroup K →ₜ* ℚ_[p]ˣ, (∀ σ ∈ inertiaSubgroup K, χ σ = 1) ∧
      ∃ σ, IsArithFrobeniusLift K σ ∧ χ σ = Units.mk0 (p : ℚ_[p]) hp := by
  rintro ⟨χ, hχ, σ, hσ, hχσ⟩
  obtain ⟨ψ, rfl⟩ := exists_eq_comp_unramifiedZHatHom χ hχ
  rw [ContinuousMonoidHom.comp_toFun, unramifiedZHatHom_apply_of_isArithFrobeniusLift hσ] at hχσ
  have hcont : Continuous fun g : zHat.{u} ↦ ‖((ψ g : ℚ_[p]ˣ) : ℚ_[p])‖ :=
    continuous_norm.comp (Units.continuous_val.comp ψ.continuous)
  obtain ⟨C, hC⟩ := (isCompact_range hcont).isBounded.bddAbove
  -- The norms of the powers of `ψ g⁻¹ = p⁻¹` are unbounded.
  have h1 : 1 < ‖((ψ zHat.gen⁻¹ : ℚ_[p]ˣ) : ℚ_[p])‖ := by
    simpa [hχσ, Padic.norm_p] using (Fact.out : p.Prime).one_lt
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C h1
  refine hn.not_ge (le_trans (le_of_eq ?_) (hC ⟨zHat.gen⁻¹ ^ n, rfl⟩))
  beta_reduce
  rw [map_pow, Units.val_pow_eq_pow_val, norm_pow]

end NoCharacter

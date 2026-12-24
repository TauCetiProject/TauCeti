/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
public import Mathlib.Data.ZMod.Units
public import Mathlib.Topology.Instances.ZMod
public import TauCeti.Algebra.GroupAction.TypeTags
import TauCeti.Algebra.Algebra.Units.Action
import TauCeti.NumberTheory.Cyclotomic.FixingSubgroup
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic

/-!
# Compatibility of finite cyclotomic characters

The action on roots of unity is compatible with reduction of the exponent modulo a divisor
of the level. On a Galois group, each finite cyclotomic character is continuous for the Krull
topology. Together these facts allow the finite characters to be assembled into a continuous
character with values in the units of the profinite integers.

As the character has commutative target, conjugate automorphisms of a domain act alike on its
`n`-th roots of unity (`AlgEquiv.conj_smul_eq_smul_of_nsmul_eq_zero`).

The finite characters and their characterizing power equations are Mathlib's
`modularCyclotomicCharacter` and `IsPrimitiveRoot.autToPow`.
-/

public section

namespace modularCyclotomicCharacter

variable {L : Type*} [CommRing L] [IsDomain L] {m n : ℕ} [NeZero m] [NeZero n]

/-- Reducing a cyclotomic character modulo a divisor gives the character at that level. -/
theorem unitsMap (h : m ∣ n)
    (hm : Nat.card (rootsOfUnity m L) = m) (hn : Nat.card (rootsOfUnity n L) = n)
    (g : L ≃+* L) :
    ZMod.unitsMap h (modularCyclotomicCharacter L hn g) =
      modularCyclotomicCharacter L hm g := by
  apply Units.ext
  apply modularCyclotomicCharacter.unique L hm g
  intro t ht
  have htn : t ∈ rootsOfUnity n L := by
    rcases h with ⟨k, rfl⟩
    rw [mem_rootsOfUnity] at ht ⊢
    rw [pow_mul, ht, one_pow]
  rw [modularCyclotomicCharacter.spec L hn g htn]
  apply pow_eq_pow_of_modEq (n := m) ?_ ((mem_rootsOfUnity' _ _).mp ht)
  apply (ZMod.natCast_eq_natCast_iff _ _ m).mp
  simp only [ZMod.natCast_zmod_val, ZMod.unitsMap_val]
  exact (ZMod.cast_eq_val _).symm

/-- The finite cyclotomic character on a Galois group is continuous in the Krull topology. -/
theorem continuous {K L : Type*} [Field K] [Field L] [Algebra K L] {n : ℕ} [NeZero n]
    (hn : Nat.card (rootsOfUnity n L) = n) :
    Continuous ((modularCyclotomicCharacter L hn).comp
      (MulSemiringAction.toRingAut Gal(L/K) L)) := by
  obtain ⟨ζ, hζ⟩ := card_rootsOfUnity_eq_iff_exists_isPrimitiveRoot.mp hn
  have heq : (modularCyclotomicCharacter L hn).comp
      (MulSemiringAction.toRingAut Gal(L/K) L) = hζ.autToPow K := by
    ext g
    -- The action map `MulSemiringAction.toRingAut` on algebra automorphisms is
    -- definitionally `AlgEquiv.toRingEquiv`, the coercion used by the comparison lemma.
    exact congrArg Units.val (hζ.autToPow_eq_modularCyclotomicCharacter n K g).symm
  rw [heq]
  exact (hζ.autToPow K).continuous_of_isOpen_ker hζ.isOpen_ker_autToPow

end modularCyclotomicCharacter

/-- **Automorphisms act on roots of unity as multiples.** An automorphism `σ` of an algebra `L`
that is a domain acts on the `n`-torsion of `Lˣ`, written additively, as a natural-number multiple,
for `n ≠ 0`. -/
theorem AlgEquiv.exists_smul_eq_nsmul_of_nsmul_eq_zero {R L : Type*} [CommSemiring R] [CommRing L]
    [IsDomain L] [Algebra R L] (n : ℕ) [NeZero n] (σ : L ≃ₐ[R] L) :
    ∃ c : ℕ, ∀ u : Additive Lˣ, n • u = 0 → σ • u = c • u := by
  refine ⟨(modularCyclotomicCharacter' L n (MulSemiringAction.toRingAut (L ≃ₐ[R] L) L σ)).val.val,
    fun u hu ↦ Additive.toMul.injective (Units.ext ?_)⟩
  have hmem : u.toMul ∈ rootsOfUnity n L := by
    rw [mem_rootsOfUnity, ← toMul_nsmul, hu, toMul_zero]
  rw [AlgEquiv.coe_toMul_smul, toMul_nsmul, Units.val_pow_eq_pow_val]
  simpa using modularCyclotomicCharacter'.spec' L n (MulSemiringAction.toRingAut _ L σ) hmem

/-- **Conjugate automorphisms act alike on roots of unity.** For automorphisms `σ` and `τ` of an
algebra `L` that is a domain, `τ σ τ⁻¹` and `σ` agree on the `n`-torsion of `Lˣ`, written
additively, for `n ≠ 0`. -/
theorem AlgEquiv.conj_smul_eq_smul_of_nsmul_eq_zero {R L : Type*} [CommSemiring R] [CommRing L]
    [IsDomain L] [Algebra R L] {n : ℕ} [NeZero n] (σ τ : L ≃ₐ[R] L) {u : Additive Lˣ}
    (hu : n • u = 0) : (τ * σ * τ⁻¹) • u = σ • u := by
  have hmem : u.toMul ∈ rootsOfUnity n L := by
    rw [mem_rootsOfUnity, ← toMul_nsmul, hu, toMul_zero]
  let χ := (modularCyclotomicCharacter' L n).comp (MulSemiringAction.toRingAut (L ≃ₐ[R] L) L)
  have spec (g : L ≃ₐ[R] L) : ((g • u).toMul : L) = (u.toMul : L) ^ (χ g).val.val := by
    rw [AlgEquiv.coe_toMul_smul]
    simpa [χ] using modularCyclotomicCharacter'.spec' L n (MulSemiringAction.toRingAut _ L g) hmem
  have h_conj : χ (τ * σ * τ⁻¹) = χ σ := by
    rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm]
  exact Additive.toMul.injective (Units.ext (by rw [spec, spec, h_conj]))

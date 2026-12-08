/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Character
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Decomposition
public import TauCeti.NumberTheory.Padics.PrincipalUnits
public import TauCeti.Topology.Algebra.Group.Generation.ModKer
import Mathlib.NumberTheory.Padics.ProperSpace
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.UnitSeparation
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Frobenius.Basic
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Frobenius.Cyclotomic
import TauCeti.Topology.Algebra.Group.Generation.PadicCharacter

/-!
# Cyclotomic separation for a theta lift

In the denominator argument for a theta lift, the characters to be separated are powers of
one cyclotomic character, with exponents in a string of length at most five times the target
rank. The degree of the host field is small enough that, at large primes, the powers can
be separated by units. This is the large-prime separation in
`New.Selmer.exists_isUnit_cyclotomicChar_pow_sub_one` in
`grh/src/New/Congruences/FirstOrder/DenominatorBound.lean` of lsernau/grh-lean (`72fead1`).

At every prime the powers can be separated up to a bounded power of the prime, by one topological
generator of the Galois group modulo the kernel of the cyclotomic character: if the powers
`q ^ a - 1` of the norm `q` of a prime not above `ℓ` divide `N`, then `ℓ ^ v_ℓ(N)` is a common
multiple of the `χ_ℓ(γ) ^ a - 1`
(`exists_isGeneratorModKer_localCyclotomicCharacter_pow_sub_one_dvd`).

## Provenance

The generator statement is ported from `New.Selmer.exists_cyclotomicChar_pow_sub_one_dvd` and
`New.Selmer.exists_cyclotomicChar_pow_sub_one_dvd_pow_padicValNat` in
`src/New/Congruences/FirstOrder/DenominatorBound.lean` of the community Riemann hypothesis
repository https://github.com/leanprover-community/riemann-hypothesis at `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean). There the field is the CM field of the
theta-lift data, `N` is the product of the orders of `GL_{rt}` over the residue fields at the chosen
places, and the degree condition is `ℓ > r ^ 16`.
-/

public section

namespace TauCeti.OneSidedBound

/-- At `p > r^16`, the powers of the cyclotomic character with exponents below `5r` can be
separated by units at one Galois element. Here `r` is the target rank at scale `x`, and
`[E : ℚ] ≤ 2x^12` is the degree bound for the host field. -/
theorem exists_isUnit_localCyclotomicCharacter_pow_sub_one_of_large_prime
    (E : Type*) [Field E] [CharZero E] [FiniteDimensional ℚ E] {p x r : ℕ} [Fact p.Prime]
    (hr₂ : 2 ≤ r) (hr : x ^ 5 ≤ r) (hdeg : Module.finrank ℚ E ≤ 2 * x ^ 12) (hp : r ^ 16 < p) :
    ∃ g : Field.absoluteGaloisGroup E, ∀ a : ℕ, 0 < a → a < 5 * r →
      IsUnit ((localCyclotomicCharacter p E g : ℤ_[p]) ^ a - 1) := by
  have hx : 1 ≤ x := by
    by_contra! h
    obtain rfl : x = 0 := by omega
    simpa using Module.finrank_pos.not_ge hdeg
  have hdeg' : Module.finrank ℚ E ≤ 2 * r ^ 3 := hdeg.trans <| Nat.mul_le_mul_left 2 <| calc
    x ^ 12 ≤ x ^ 15 := pow_le_pow_right₀ hx (by decide)
    _ = (x ^ 5) ^ 3 := by rw [← pow_mul]
    _ ≤ r ^ 3 := Nat.pow_le_pow_left hr _
  have hr₅ : 10 < r ^ 5 := lt_of_lt_of_le (by decide : 10 < 2 ^ 5) (Nat.pow_le_pow_left hr₂ 5)
  apply exists_isUnit_localCyclotomicCharacter_pow_sub_one p E
  calc
    (5 * r - 1) * Module.finrank ℚ E ≤ (5 * r) * (2 * r ^ 3) :=
      Nat.mul_le_mul (Nat.sub_le ..) hdeg'
    _ = 10 * r ^ 4 := by ring
    _ < r ^ 5 * r ^ 4 := Nat.mul_lt_mul_of_pos_right hr₅ (by positivity)
    _ = r ^ 9 := by rw [← pow_add]
    _ ≤ r ^ 16 := pow_le_pow_right₀ (by omega) (by decide)
    _ ≤ p - 1 := Nat.le_sub_one_of_lt hp

open NumberField GaloisRep in
/-- **A generator of `G_F` modulo `ker χ_ℓ` separating the powers of `χ_ℓ` up to a power of `ℓ`.**
Let `F` be a number field, `ℓ` a prime, `Q` a nonzero prime of the algebraic integers of `F^alg`
with `ℓ ∉ Q`, and `N ≠ 0` with `q ^ a - 1 ∣ N` for `0 < a < t`, where `q` is the norm of
`Q ∩ 𝓞 F`. For `ℓ = 2`, let the image of `χ_2` avoid `-1` or meet `1 + 4ℤ_2` trivially. Then
there are `h ≤ v_ℓ(N)`, with `h = 0` if `(t - 1) [F : ℚ] < ℓ - 1`, and a topological generator `γ`
of `G_F` modulo `ker χ_ℓ` such that `χ_ℓ(γ) ^ a - 1 ∣ ℓ ^ h` in `ℤ_ℓ` for `0 < a < t`. -/
theorem exists_isGeneratorModKer_localCyclotomicCharacter_pow_sub_one_dvd (F : Type*) [Field F]
    [NumberField F] {ℓ N t : ℕ} [Fact ℓ.Prime]
    (hℓ₂ : ℓ = 2 → (-1 : ℤ_[ℓ]ˣ) ∉ (localCyclotomicCharacter ℓ F).range ∨
      (localCyclotomicCharacter ℓ F).range ⊓ unitsPrincipal ℓ 2 = ⊥)
    {Q : Ideal (integralClosure (𝓞 F) (AlgebraicClosure F))} [Q.IsPrime] (hQ : Q ≠ ⊥)
    (hℓQ : (ℓ : integralClosure (𝓞 F) (AlgebraicClosure F)) ∉ Q) (hN : N ≠ 0)
    (hdvd : ∀ a : ℕ, 0 < a → a < t → (Ideal.absNorm (Q.under (𝓞 F)) : ℤ) ^ a - 1 ∣ N) :
    ∃ h ≤ multiplicity ℓ N, ((t - 1) * Module.finrank ℚ F < ℓ - 1 → h = 0) ∧
      ∃ γ : Field.absoluteGaloisGroup F, (localCyclotomicCharacter ℓ F).IsGeneratorModKer γ ∧
        ∀ a : ℕ, 0 < a → a < t →
          (localCyclotomicCharacter ℓ F γ : ℤ_[ℓ]) ^ a - 1 ∣ (ℓ : ℤ_[ℓ]) ^ h := by
  obtain ⟨γ, hγ⟩ := (localCyclotomicCharacter ℓ F).exists_isGeneratorModKer
    (localCyclotomicCharacter_continuous ℓ F) hℓ₂
  -- `χ(γ) ^ a - 1` divides `χ(g) ^ a - 1` for every `g`, so one `g` per bound suffices.
  have hgen (a : ℕ) (g : Field.absoluteGaloisGroup F) :
      (localCyclotomicCharacter ℓ F γ : ℤ_[ℓ]) ^ a - 1 ∣
        (localCyclotomicCharacter ℓ F g : ℤ_[ℓ]) ^ a - 1 := by
    simpa only [Units.val_pow_eq_pow_val] using
      hγ.pow_sub_one_dvd (localCyclotomicCharacter_continuous ℓ F) a g
  by_cases hdeg : (t - 1) * Module.finrank ℚ F < ℓ - 1
  · obtain ⟨g, hg⟩ := exists_isUnit_localCyclotomicCharacter_pow_sub_one ℓ F hdeg
    refine ⟨0, Nat.zero_le _, fun _ ↦ rfl, γ, hγ, fun a ha hat ↦ (hgen a g).trans ?_⟩
    rw [pow_zero]
    exact (hg a ha hat).dvd
  -- Otherwise use a Frobenius `σ` at `Q`, whose cyclotomic character is `q`.
  obtain ⟨σ, hσ⟩ := exists_isArithFrobAtIntegralPrime_of_ne_bot Q hQ
  -- `N` is `ℓ ^ v_ℓ(N)` times a unit of `ℤ_ℓ`.
  have hNℓ : (N : ℤ_[ℓ]) ∣ (ℓ : ℤ_[ℓ]) ^ multiplicity ℓ N := by
    obtain ⟨c, hc⟩ := pow_multiplicity_dvd ℓ N
    have hcop : ℓ.Coprime c := (Nat.Prime.coprime_iff_not_dvd Fact.out).mpr fun hℓc ↦
      pow_succ_multiplicity_not_dvd hN <| calc
        ℓ ^ (multiplicity ℓ N + 1) = ℓ ^ multiplicity ℓ N * ℓ := pow_succ ℓ _
        _ ∣ ℓ ^ multiplicity ℓ N * c := mul_dvd_mul_left _ hℓc
        _ = N := hc.symm
    have hu : IsUnit (c : ℤ_[ℓ]) :=
      PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr hcop)
    have hNc : (N : ℤ_[ℓ]) = (ℓ : ℤ_[ℓ]) ^ multiplicity ℓ N * c := by exact_mod_cast hc
    rw [hNc]
    exact hu.mul_right_dvd.mpr dvd_rfl
  refine ⟨multiplicity ℓ N, le_rfl, fun h ↦ absurd h hdeg, γ, hγ, fun a ha hat ↦
    (hgen a σ).trans (Dvd.dvd.trans ?_ hNℓ)⟩
  rw [coe_localCyclotomicCharacter_eq_absNorm ℓ hσ hℓQ]
  exact_mod_cast map_dvd (Int.castRingHom ℤ_[ℓ]) (hdvd a ha hat)

end TauCeti.OneSidedBound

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
import TauCeti.NumberTheory.Padics.PadicInt.Multiplicity
import TauCeti.Topology.Algebra.Group.Generation.PadicCharacter

/-!
# Separating powers of the cyclotomic character by a generator

Let `F` be a number field and `ℓ` a prime. At an odd `ℓ` (and at `ℓ = 2` under a condition on
the image of `χ_2`), the powers of the `ℓ`-adic cyclotomic character `χ_ℓ` can be separated up to
a bounded power of `ℓ` by one topological generator `γ` of `G_F` modulo `ker χ_ℓ`: given a prime
not above `ℓ` whose norm `q` satisfies `q ^ a - 1 ∣ N` for the exponents `a` in question,
`ℓ ^ v_ℓ(N)` is a common multiple of the `χ_ℓ(γ) ^ a - 1`
(`exists_isGeneratorModKer_localCyclotomicCharacter_pow_sub_one_dvd`). When the degree of `F` is
small compared with `ℓ`, the `χ_ℓ(γ) ^ a - 1` are units.

## Provenance

The statement is ported from `New.Selmer.exists_cyclotomicChar_pow_sub_one_dvd` and
`New.Selmer.exists_cyclotomicChar_pow_sub_one_dvd_pow_padicValNat` in
`src/New/Congruences/FirstOrder/DenominatorBound.lean` of the community Riemann hypothesis
repository https://github.com/leanprover-community/riemann-hypothesis at `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean). There the field is the CM field of the
theta-lift data, `N` is the product of the orders of `GL_{rt}` over the residue fields at the chosen
places, and the degree condition is `ℓ > r ^ 16`.
-/

public section

namespace TauCeti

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
  refine ⟨multiplicity ℓ N, le_rfl, fun h ↦ absurd h hdeg, γ, hγ, fun a ha hat ↦
    (hgen a σ).trans (Dvd.dvd.trans ?_
      (PadicInt.associated_natCast_pow_multiplicity hN).dvd)⟩
  rw [coe_localCyclotomicCharacter_eq_absNorm ℓ hσ hℓQ]
  exact_mod_cast map_dvd (Int.castRingHom ℤ_[ℓ]) (hdvd a ha hat)

end TauCeti

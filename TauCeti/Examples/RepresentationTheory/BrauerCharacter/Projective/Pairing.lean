/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.BrauerCharacter.Projective.Pairing
import TauCeti.RepresentationTheory.AsModule.Projective.Character
import TauCeti.RingTheory.Henselian.Basic
import TauCeti.RingTheory.RootsOfUnity.Henselian

/-!
# Examples: the pairing of projective and Brauer characters for `C₂` at `p = 2`

Only the identity of `C₂` is `2`-regular, so in the pairing
`∑_g Φ_P(g⁻¹) φ_U(g) = |G| dim_k Hom_{k[G]}(P, U)`
(`Representation.sum_brauerCharacter_inv_mul_brauerCharacter_eq_card_mul_finrank`) the left-hand
side is `dim P * dim U`.

* For `P = U = k[C₂]`, which is not simple, the formula gives `2 * 2 = 2 * dim End(k[C₂])`, so the
  endomorphism ring has dimension `2`.
* For the trivial module in place of both `P` and `U` the left-hand side is `1` and the right-hand
  side is `2`. In characteristic `2` the trivial module is not projective, since its dimension is
  odd, so this shows that projectivity is needed.
-/

public section

open IsLocalRing Module
open scoped MonoidAlgebra

namespace TauCeti.Examples.BrauerCharacterProjectivePairing

/-- The cyclic group of order `2`. -/
local notation "C₂" => Multiplicative (ZMod 2)

private theorem orderOf_eq_two {g : C₂} (hg : g ≠ 1) : orderOf g = 2 :=
  orderOf_eq_prime ((by decide : ∀ g : C₂, g ^ 2 = 1) g) hg

/-- For `C₂` at `p = 2`, the pairing of two Brauer characters is the product of the dimensions. -/
theorem sum_brauerCharacter_inv_mul_brauerCharacter {k L V W : Type*} [Field k] [CommRing L]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V] [AddCommGroup W] [Module k W]
    [FiniteDimensional k W] (τ : rootsOfUnity 1 k ≃* rootsOfUnity 1 L) (ρ : Representation k C₂ V)
    (σ : Representation k C₂ W) :
    ∑ g, ρ.brauerCharacter 2 τ g⁻¹ * σ.brauerCharacter 2 τ g = finrank k V * finrank k W := by
  rw [Finset.sum_eq_single 1 (fun g _ hg ↦ ?_) (by simp)]
  · rw [inv_one, Representation.brauerCharacter_one, Representation.brauerCharacter_one]
  · rw [σ.brauerCharacter_of_not_coprime 2 τ (by rw [orderOf_eq_two hg]; decide), mul_zero]

/-- The pairing formula for `P = U = k[C₂]` at `p = 2`: the endomorphism ring of the regular module
has dimension `2`. -/
theorem finrank_end_monoidAlgebra {O : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O] [CharZero O]
    [CharP (ResidueField O) 2] :
    finrank (ResidueField O)
      ((ResidueField O)[C₂] →ₗ[(ResidueField O)[C₂]] (ResidueField O)[C₂]) = 2 := by
  let τ : rootsOfUnity 1 (ResidueField O) ≃* rootsOfUnity 1 O :=
    (rootsOfUnityEquivResidueField (by simp)).symm
  have hm (g : C₂) (hg : Nat.Coprime 2 (orderOf g)) : orderOf g ∣ 1 := by
    by_contra h
    rw [orderOf_eq_two fun h1 ↦ h (by rw [h1, orderOf_one])] at hg
    exact absurd hg (by decide)
  have h := Representation.sum_brauerCharacter_ofModule'_inv_mul_brauerCharacter_eq_card_mul_finrank
    (O := O) (G := C₂) 2 τ hm (P := (ResidueField O)[C₂]) (T := (ResidueField O)[C₂])
  rw [sum_brauerCharacter_inv_mul_brauerCharacter,
    finrank_eq_nat_card_basis (MonoidAlgebra.basis C₂ (ResidueField O))] at h
  have h2 : Nat.card C₂ = 2 := by simp
  rw [h2] at h
  norm_cast at h
  lia

/-- **Projectivity is needed in the pairing formula.** Over a field of characteristic `2` the
trivial module of `C₂` is not projective, and the pairing formula at `p = 2` fails for it. -/
theorem not_projective_and_sum_brauerCharacter_trivial_ne {k L : Type*} [Field k] [CharP k 2]
    [CommRing L] [CharZero L] (τ : rootsOfUnity 1 k ≃* rootsOfUnity 1 L) :
    ¬Module.Projective k[C₂] (Representation.trivial k C₂ k).asModule ∧
      ∑ g, (Representation.trivial k C₂ k).brauerCharacter 2 τ g⁻¹ *
        (Representation.trivial k C₂ k).brauerCharacter 2 τ g ≠
      Nat.card C₂ * finrank k (Representation.IntertwiningMap (Representation.trivial k C₂ k)
        (Representation.trivial k C₂ k)) := by
  have h2 : Nat.card C₂ = 2 := by simp
  constructor
  · -- Otherwise the `2`-part of `|C₂|` would divide the dimension `1`.
    intro h
    have hdvd := (Representation.trivial k C₂ k).ordProj_card_dvd_finrank (p := 2)
      (by rw [CharP.cast_eq_zero]; exact not_isUnit_zero)
    rw [finrank_self, h2, Nat.Prime.factorization_self Nat.prime_two] at hdvd
    exact absurd hdvd (by decide)
  rw [sum_brauerCharacter_inv_mul_brauerCharacter, finrank_self, h2]
  -- The left-hand side is `1`, and the right-hand side is even.
  norm_cast
  lia

end TauCeti.Examples.BrauerCharacterProjectivePairing

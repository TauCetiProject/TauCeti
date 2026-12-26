/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Algebra.Polynomial.Reverse
import TauCeti.NumberTheory.GaloisRepresentation.LocalEulerFactor
import TauCeti.NumberTheory.LocalField.Unramified.Inertia.Cyclotomic
import TauCeti.NumberTheory.Padics.Basic

/-!
# Checks for local Euler factors

For a nonarchimedean local field `K` with residue field of `q` elements and a prime `ℓ` different
from the residue characteristic, the `ℓ`-adic cyclotomic character `ω` has local Euler factor
`1 - q⁻¹ X`. The polynomial `det(1 - X ω(Φ))` formed with an arithmetic Frobenius lift `Φ` is
`1 - q X`, which is different.
-/

open Polynomial TauCeti TauCeti.ContinuousRep ValuativeRel

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  (ℓ : ℕ) [Fact ℓ.Prime]

-- The local Euler factor of the cyclotomic character is `1 - q⁻¹ X` ...
example (hℓ : ℓ.Coprime (ringChar 𝓀[K])) :
    (ofCharacter (unitsMapCharacter ℚ_[ℓ]
      (continuousLocalCyclotomicCharacter ℓ K))).localEulerFactor =
        1 - C (Nat.card 𝓀[K] : ℚ_[ℓ])⁻¹ * X := by
  have hω : ∀ σ ∈ inertiaSubgroup K,
      unitsMapCharacter ℚ_[ℓ] (continuousLocalCyclotomicCharacter ℓ K) σ = 1 := fun σ hσ ↦ by
    ext
    rw [coe_unitsMapCharacter_apply, continuousLocalCyclotomicCharacter_apply,
      localCyclotomicCharacter_eq_one_of_mem_inertiaSubgroup ℓ hℓ hσ, Units.val_one, map_one,
      Units.val_one]
  rw [localEulerFactor_ofCharacter hω (isArithFrobeniusLift_arithFrobLift K), map_inv,
    Units.val_inv_eq_inv_val, coe_unitsMapCharacter_apply,
    continuousLocalCyclotomicCharacter_apply,
    (isArithFrobeniusLift_arithFrobLift K).coe_localCyclotomicCharacter ℓ hℓ, map_natCast]

-- ... whereas an arithmetic Frobenius lift gives `1 - q X`.
example (hℓ : ℓ.Coprime (ringChar 𝓀[K])) {Φ : Field.absoluteGaloisGroup K}
    (hΦ : IsArithFrobeniusLift K Φ) :
    (ofCharacter (unitsMapCharacter ℚ_[ℓ] (continuousLocalCyclotomicCharacter ℓ K))
      Φ).charpoly.reverse = 1 - C (Nat.card 𝓀[K] : ℚ_[ℓ]) * X := by
  rw [charpoly_ofCharacter_apply, coe_unitsMapCharacter_apply,
    continuousLocalCyclotomicCharacter_apply, hΦ.coe_localCyclotomicCharacter ℓ hℓ, map_natCast]
  simpa using reverse_X_sub_C_pow (Nat.card 𝓀[K] : ℚ_[ℓ]) 1

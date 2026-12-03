/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Multiquadratic.Cyclotomic.RootsOfUnity
public import Mathlib.NumberTheory.NumberField.Units.Basic
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import TauCeti.NumberTheory.NumberField.Units.Torsion

/-!
# Torsion order in quadratic cyclotomic composita

A field embedded in the compositum of an even cyclotomic field and the quadratic field of
an odd prime discriminant has the same torsion order as the cyclotomic field, provided it
contains the cyclotomic generator. This follows from the root-of-unity classification.
-/

public section

open IntermediateField NumberField NumberField.Units TauCeti.Multiquadratic

namespace IsPrimitiveRoot

/-- A field containing a primitive root of positive even order `n` has torsion order `n`
if its complex image lies in the compositum of that cyclotomic field with the quadratic
field of odd prime discriminant of absolute value `p > 3`. -/
theorem torsionOrder_eq_of_range_subset_sup_adjoin {K : Type*} [Field K]
    {n p : ℕ} [NeZero n] {ζ : K} (hζ : IsPrimitiveRoot ζ n) (ι : K →+* ℂ)
    (hn : Even n) (hp : p.Prime) (hp3 : 3 < p) {x : ℂ}
    (hx : x ^ 2 = (oddPrimeDiscriminant p : ℂ))
    (hι : Set.range ι ⊆ ↑(ℚ⟮ι ζ⟯ ⊔ ℚ⟮x⟯)) : torsionOrder K = n := by
  have hζ' := hζ.map_of_injective ι.injective
  -- The image lies in a finite extension of ℚ, so K is itself a number field.
  have : CharZero K := ⟨fun a b hab ↦ Nat.cast_injective (R := ℂ) (by
    simpa only [map_natCast] using congrArg ι hab)⟩
  have : FiniteDimensional ℚ ℚ⟮ι ζ⟯ := adjoin.finiteDimensional
    (IsIntegral.of_pow (NeZero.pos n) (by rw [hζ'.pow_eq_one]; exact isIntegral_one))
  have : FiniteDimensional ℚ ℚ⟮x⟯ := adjoin.finiteDimensional
    (IsIntegral.of_pow (by decide : 0 < 2) (hx ▸ isIntegral_intCast _))
  let f := ι.toRatAlgHom.codRestrict (ℚ⟮ι ζ⟯ ⊔ ℚ⟮x⟯).toSubalgebra
    (fun z ↦ hι ⟨z, rfl⟩)
  have : FiniteDimensional ℚ (ℚ⟮ι ζ⟯ ⊔ ℚ⟮x⟯).toSubalgebra :=
    (inferInstance : FiniteDimensional ℚ (ℚ⟮ι ζ⟯ ⊔ ℚ⟮x⟯ : IntermediateField ℚ ℂ))
  have : FiniteDimensional ℚ K := FiniteDimensional.of_injective f.toLinearMap f.injective
  have : NumberField K := ⟨⟩
  obtain ⟨z, hz⟩ := TauCeti.NumberField.Units.exists_isPrimitiveRoot_torsionOrder (K := K)
  have hz' := hz.map_of_injective ι.injective
  obtain ⟨k, _, hk⟩ := hζ'.eq_pow_of_mem_sup_adjoin_of_sq_eq_oddPrimeDiscriminant
    hn hp hp3 hx (hz'.isOfFinOrder (torsionOrder_ne_zero K)) (hι ⟨z, rfl⟩)
  have hdvd : torsionOrder K ∣ n := by
    simpa only [hk, ← hz'.eq_orderOf, ← hζ'.eq_orderOf] using
      (orderOf_pow_dvd (x := ι ζ) k)
  exact Nat.dvd_antisymm hdvd (dvd_torsionOrder_of_isPrimitiveRoot hζ)

end IsPrimitiveRoot

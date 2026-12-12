/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Multiquadratic.Cyclotomic.RootsOfUnity
public import Mathlib.NumberTheory.NumberField.Units.Basic
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import TauCeti.FieldTheory.IntermediateField.Adjoin.Mobius
import TauCeti.NumberTheory.NumberField.Basic
import TauCeti.NumberTheory.NumberField.Units.Torsion
import TauCeti.RingTheory.RootsOfUnity.Basic

/-!
# Torsion order in quadratic cyclotomic composita

A field embedded in the compositum of a cyclotomic field and the quadratic field of an odd
prime discriminant of absolute value greater than three has the same torsion order as the
cyclotomic field, provided it contains the cyclotomic generator. This follows from the
root-of-unity classification at even levels; at odd levels one negates the generator.
-/

public section

open IntermediateField NumberField NumberField.Units TauCeti.Multiquadratic

namespace IsPrimitiveRoot

/-- The torsion order computation at even cyclotomic levels. -/
private theorem torsionOrder_eq_of_range_subset_sup_adjoin_of_even {K : Type*} [Field K]
    {n p : ℕ} [NeZero n] {ζ : K} (hζ : IsPrimitiveRoot ζ n) (ι : K →+* ℂ)
    (hn : Even n) (hp : p.Prime) (hp3 : 3 < p) {x : ℂ}
    (hx : x ^ 2 = (oddPrimeDiscriminant p : ℂ))
    (hι : Set.range ι ⊆ ↑(ℚ⟮ι ζ⟯ ⊔ ℚ⟮x⟯)) : torsionOrder K = n := by
  have hζ' := hζ.map_of_injective ι.injective
  have : NumberField K := by
    have : FiniteDimensional ℚ ℚ⟮ι ζ⟯ := adjoin.finiteDimensional
      (IsIntegral.of_pow (NeZero.pos n) (by rw [hζ'.pow_eq_one]; exact isIntegral_one))
    have : FiniteDimensional ℚ ℚ⟮x⟯ := adjoin.finiteDimensional
      (IsIntegral.of_pow (by decide : 0 < 2) (hx ▸ isIntegral_intCast _))
    have : NumberField (ℚ⟮ι ζ⟯ ⊔ ℚ⟮x⟯ : IntermediateField ℚ ℂ) := ⟨⟩
    exact (ι.codRestrict (ℚ⟮ι ζ⟯ ⊔ ℚ⟮x⟯ : IntermediateField ℚ ℂ)
      (fun z ↦ hι ⟨z, rfl⟩)).numberField
  obtain ⟨z, hz⟩ := TauCeti.NumberField.Units.exists_isPrimitiveRoot_torsionOrder (K := K)
  have hz' := hz.map_of_injective ι.injective
  obtain ⟨k, _, hk⟩ := hζ'.eq_pow_of_mem_sup_adjoin_of_sq_eq_oddPrimeDiscriminant
    hn hp hp3 hx (hz'.isOfFinOrder (torsionOrder_ne_zero K)) (hι ⟨z, rfl⟩)
  have hdvd : torsionOrder K ∣ n := by
    simpa only [hk, ← hz'.eq_orderOf, ← hζ'.eq_orderOf] using
      (orderOf_pow_dvd (x := ι ζ) k)
  exact Nat.dvd_antisymm hdvd (dvd_torsionOrder_of_isPrimitiveRoot hζ)

/-- A field containing a primitive root of positive order `n` has torsion order `n` for even
`n` and `2 * n` for odd `n` if its complex image lies in the compositum of that cyclotomic
field with the quadratic field of odd prime discriminant of absolute value `p > 3`. -/
theorem torsionOrder_eq_of_range_subset_sup_adjoin {K : Type*} [Field K]
    {n p : ℕ} [NeZero n] {ζ : K} (hζ : IsPrimitiveRoot ζ n) (ι : K →+* ℂ)
    (hp : p.Prime) (hp3 : 3 < p) {x : ℂ}
    (hx : x ^ 2 = (oddPrimeDiscriminant p : ℂ))
    (hι : Set.range ι ⊆ ↑(ℚ⟮ι ζ⟯ ⊔ ℚ⟮x⟯)) :
    torsionOrder K = if Even n then n else 2 * n := by
  rcases Nat.even_or_odd n with hn | hn
  · rw [ite_eq_left hn]
    exact torsionOrder_eq_of_range_subset_sup_adjoin_of_even hζ ι hn hp hp3 hx hι
  · rw [ite_eq_right (Nat.not_even_iff_odd.mpr hn)]
    let : CharZero K := ι.charZero
    let : NeZero (2 * n) := ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne n)⟩
    have hneg := hζ.neg_of_odd hn two_ne_zero
    have hadjoin : ℚ⟮ι (-ζ)⟯ = ℚ⟮ι ζ⟯ := by
      -- Negation is the Möbius map with coefficients `(-1, 0, 0, 1)`.
      simpa using TauCeti.IntermediateField.adjoin_simple_mul_add_div_mul_add (K := ℚ)
        (a := -1) (b := 0) (c := 0) (d := 1) (ι ζ) (by simp)
    exact torsionOrder_eq_of_range_subset_sup_adjoin_of_even hneg ι (even_two_mul n) hp hp3 hx
      (by rwa [hadjoin])

end IsPrimitiveRoot

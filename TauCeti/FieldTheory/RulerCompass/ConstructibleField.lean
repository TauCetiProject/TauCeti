/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.Basic.Complex.Basic

/-!
# The field of constructible numbers

This file defines `TauCeti.constructibleField`, the smallest subfield of `ℂ` that contains a
square root of each of its elements (the *Pythagorean closure* of `ℚ` in `ℂ`, Stewart,
*Galois Theory*, Definition 7.6). It is the algebraic description of the points of the plane that
can be constructed with ruler and compass from `0` and `1`; the comparison with the geometric
definition is `TauCeti.isRulerCompassConstructible_iff` in
`TauCeti.FieldTheory.RulerCompass.Basic`.

## Main declarations

* `TauCeti.constructibleField`: the infimum of the subfields of `ℂ` closed under square roots.
* `TauCeti.mem_constructibleField_of_sq_mem`: `constructibleField` is closed under square roots.
* `TauCeti.constructibleField_le`: it lies in every subfield of `ℂ` closed under square roots.
* `TauCeti.conj_mem_constructibleField_iff`: it is stable under complex conjugation.

## References

* I. Stewart, *Galois Theory*, 4th ed., CRC Press, 2015, Definition 7.6.
* A field of constructible numbers is also defined, as the same infimum, in B. J. Braams's
  [lean-POLY](https://github.com/bjbraams/lean-POLY) (Apache-2.0), `POLY/Galois/Constructible.lean`.
-/

public section

open ComplexConjugate

namespace TauCeti

/-- The field of **constructible numbers**: the smallest subfield of `ℂ` that contains a square
root of each of its elements, defined as the infimum of all subfields `K` of `ℂ` such that
`z ^ 2 ∈ K` implies `z ∈ K`. -/
noncomputable def constructibleField : Subfield ℂ :=
  sInf {K : Subfield ℂ | ∀ z : ℂ, z ^ 2 ∈ K → z ∈ K}

/-- Membership in `constructibleField`: `z` is constructible exactly when it lies in every
subfield of `ℂ` closed under square roots. -/
theorem mem_constructibleField_iff {z : ℂ} :
    z ∈ constructibleField ↔ ∀ K : Subfield ℂ, (∀ w : ℂ, w ^ 2 ∈ K → w ∈ K) → z ∈ K := by
  simp [constructibleField, Subfield.mem_sInf]

/-- `constructibleField` lies in every subfield of `ℂ` closed under square roots. -/
theorem constructibleField_le {K : Subfield ℂ} (hK : ∀ z : ℂ, z ^ 2 ∈ K → z ∈ K) :
    constructibleField ≤ K :=
  fun _ hz ↦ mem_constructibleField_iff.1 hz K hK

/-- `constructibleField` contains every complex number whose square it contains. -/
theorem mem_constructibleField_of_sq_mem {z : ℂ} (hz : z ^ 2 ∈ constructibleField) :
    z ∈ constructibleField :=
  mem_constructibleField_iff.2 fun _ hK ↦ hK z (mem_constructibleField_iff.1 hz _ hK)

/-- `z ^ 2 ∈ constructibleField` exactly when `z ∈ constructibleField`. -/
@[simp]
theorem sq_mem_constructibleField_iff {z : ℂ} :
    z ^ 2 ∈ constructibleField ↔ z ∈ constructibleField :=
  ⟨mem_constructibleField_of_sq_mem, fun hz ↦ pow_mem hz 2⟩

/-- `constructibleField` is stable under complex conjugation. -/
@[simp]
theorem conj_mem_constructibleField_iff {z : ℂ} :
    conj z ∈ constructibleField ↔ z ∈ constructibleField := by
  -- The subfield of numbers whose conjugate is constructible is closed under square roots.
  have hle : constructibleField ≤ constructibleField.comap (starRingEnd ℂ) :=
    constructibleField_le fun w hw ↦ by
      rw [Subfield.mem_comap, map_pow] at hw
      exact mem_constructibleField_of_sq_mem hw
  exact ⟨fun h ↦ by simpa using hle h, fun h ↦ hle h⟩

end TauCeti

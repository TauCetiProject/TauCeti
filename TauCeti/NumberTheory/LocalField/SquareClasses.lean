/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.SquareClassGroup.Multiplicative
public import TauCeti.NumberTheory.LocalField.Uniformizer

import Mathlib.FieldTheory.Finite.Basic
import TauCeti.Algebra.Group.Units.Basic
import TauCeti.NumberTheory.LocalField.MultiplicativeGroup
import TauCeti.NumberTheory.LocalField.PowerSubgroup.Basic
import TauCeti.NumberTheory.LocalField.SquareClass
import TauCeti.NumberTheory.LocalField.Squares

/-!
# Square classes of a local field with odd residue characteristic

When two is invertible in the ring of integers of a nonarchimedean local field, its four square
classes are represented by `1`, a unit with nonsquare residue, a uniformizer, and their product.
This description supplies the coordinates used to compute the Hilbert symbol in odd residue
characteristic. The residue square test and the count of four square classes come from the local
field power subgroup theory.

## References

* O. T. O'Meara, *Introduction to Quadratic Forms*, §63, for local square classes and the
  Hilbert symbol.
-/

public section
noncomputable section

open ValuativeRel IsNonarchimedeanLocalField IsLocalRing

namespace TauCeti

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- At odd residue characteristic there is an integer unit whose residue is nonsquare. -/
theorem exists_integerUnit_not_isSquare_residue (h2 : IsUnit (2 : 𝒪[K])) :
    ∃ u : 𝒪[K]ˣ, ¬IsSquare (Units.map ((residue 𝒪[K] : 𝒪[K] →+* 𝓀[K]).toMonoidHom) u) := by
  have h2res : (2 : 𝓀[K]) ≠ 0 := by
    exact_mod_cast (h2.map (residue 𝒪[K])).ne_zero
  have hchar : ringChar 𝓀[K] ≠ 2 := by
    intro hc
    exact h2res (by exact_mod_cast hc ▸ ringChar.Nat.cast_ringChar)
  obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare hchar
  have ha0 : a ≠ 0 := fun h => ha (h ▸ by simp)
  let aunit : 𝓀[K]ˣ := Units.mk0 a ha0
  obtain ⟨u, hu⟩ := surjective_units_map_of_local_ringHom
    (residue 𝒪[K]) residue_surjective inferInstance aunit
  refine ⟨u, ?_⟩
  intro hs
  apply ha
  have hs' : IsSquare aunit := by simpa only [hu] using hs
  exact (Units.isSquare_coe_iff).mpr hs'

/-- Multiplying an integer unit by a uniformizer gives another nonsquare class. -/
theorem not_isSquare_integerUnit_mul_uniformizer (u : 𝒪[K]ˣ) {π : Kˣ}
    (hπ : IsUniformizer (K := K) π) :
    ¬IsSquare (Units.map ((Subring.subtype 𝒪[K] : 𝒪[K] →+* K).toMonoidHom) u * π) := by
  rw [mul_comm]
  exact not_isSquare_mul_of_isUniformizer_of_even_toAdd_normalizedValuation hπ (by simp)

/-- **The four square classes at odd residue characteristic.** If `u` has nonsquare
residue and `π` is any uniformizer, the classes of `1`, `u`, `π`, and `uπ` exhaust the
square-class group. -/
theorem squareClass_eq_representative_of_isUnit_two (h2 : IsUnit (2 : 𝒪[K])) (u : 𝒪[K]ˣ)
    (hu : ¬IsSquare (Units.map ((residue 𝒪[K] : 𝒪[K] →+* 𝓀[K]).toMonoidHom) u))
    {π : Kˣ} (hπ : IsUniformizer (K := K) π) (a : Kˣ) :
    squareClass a = 0 ∨
      squareClass a = squareClass
        (Units.map ((Subring.subtype 𝒪[K] : 𝒪[K] →+* K).toMonoidHom) u) ∨
      squareClass a = squareClass π ∨
      squareClass a = squareClass
        (Units.map ((Subring.subtype 𝒪[K] : 𝒪[K] →+* K).toMonoidHom) u * π) :=
  eq_zero_or_eq_squareClass_of_isUnit_two h2 hπ (by simp)
    ((isSquare_unitsMap_subtype_iff h2 u).not.mpr hu) (squareClass a)

end TauCeti

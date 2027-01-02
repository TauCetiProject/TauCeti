/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.ElementaryTwoQuotient.KleinFour
public import TauCeti.FieldTheory.SquareClassGroup.Multiplicative
public import TauCeti.NumberTheory.LocalField.AbsoluteRamificationIndex
public import TauCeti.NumberTheory.LocalField.Uniformizer
import TauCeti.NumberTheory.LocalField.MultiplicativeGroup
import TauCeti.NumberTheory.LocalField.Padic
import TauCeti.NumberTheory.LocalField.Squares

/-!
# The number of square classes of a nonarchimedean local field

Let `K` be a nonarchimedean local field with normalized valuation `v_K` and uniformizer `π`.
If `K` is a finite extension of `ℚ_[2]`, then

`#(Kˣ/(Kˣ)²) = 4 · #𝓀[K] ^ e(K/ℚ_[2])`.

In particular `ℚ_[2]` has eight square classes. Away from residue characteristic two the
square-class group has four elements, and for a nonsquare `u` of even valuation the four classes
are represented by

`1`, `u`, `π`, `u π`.

The choice of `u` is part of the statement. Up to squares `u` is a unit of `𝒪[K]`, and by
`TauCeti.isSquare_unitsMap_subtype_iff` such a unit is a nonsquare exactly when its residue is a
nonsquare of `𝓀[K]`. The theorem
`TauCeti.exists_mem_unitFiltration_not_isSquare` supplies a nonsquare in the unit filtration
whenever `K` has characteristic different from two. This is the list of representatives used to
compute Hilbert symbols over `K` and to count its quadratic extensions.

## Main results

* `TauCeti.card_squareClass` and `TauCeti.natCard_squareClassGroup`: if `2` is nonzero, there
  are `4 · #𝓀[K] ^ v_K(2)` square classes; in particular they are finite in number
  (`TauCeti.finite_squareClassGroup`). These read the count `TauCeti.card_squareClasses`
  on `Kˣ ⧸ (powMonoidHom 2).range` on the literal quotient by squares and on the square-class
  group.
* `TauCeti.card_squareClasses_dyadic`: a finite extension of `ℚ_[2]` has
  `4 · #𝓀[K] ^ e(K/ℚ_[2])` square classes.
* `TauCeti.card_squareClass_dyadic` and `TauCeti.natCard_squareClassGroup_dyadic`: the same count
  on the literal quotient by squares and on the square-class group.
* `TauCeti.card_squareClasses_padic_two`: `ℚ_[2]` has eight square classes.
* `TauCeti.card_squareClass_of_odd`: away from residue
  characteristic two the literal quotient by squares has four elements.
* `TauCeti.natCard_squareClassGroup_of_isUnit_two`: away from residue characteristic two the
  square-class group has four elements.
* `TauCeti.isAddKleinFour_squareClassGroup_of_isUnit_two`: away from residue characteristic two
  the square-class group is a Klein four-group.
* `TauCeti.squareClass_ne_zero_and_ne_of_isUniformizer_of_even_of_not_isSquare`: the four specified
  square classes are pairwise distinct.
* `TauCeti.eq_zero_or_eq_squareClass_of_isUnit_two`: the four specified square classes
  exhaust the square-class group.
* `TauCeti.exists_isSquare_mul_of_isUnit_two`: every element of `Kˣ` agrees, up to a square,
  with one of `1`, `u`, `π`, `u π`.
* `TauCeti.exists_isSquare_mul_of_integerUnit_residue_not_isSquare`: the four
  representatives can be formed from any specified integer-ring unit with nonsquare residue.
* `TauCeti.isSquare_or_isSquare_mul_of_isUnit_two`: an element of even valuation is a square or
  `u` times a square.

## References

* O. T. O'Meara, *Introduction to Quadratic Forms*, §63A.
* J.-P. Serre, *A Course in Arithmetic*, Chapter II, §3, for `K = ℚ_p`.
* J. Neukirch, *Algebraic Number Theory*, Chapter II, §5.
-/

public section

open ValuativeRel IsLocalRing IsNonarchimedeanLocalField

namespace TauCeti

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- **The multiplicative square-class group of a nonarchimedean local field.** This is
`TauCeti.card_squareClasses` read on the literal quotient `Kˣ ⧸ (Kˣ)²`. -/
@[simp]
theorem card_squareClass (h2 : (2 : K) ≠ 0) :
    Nat.card (MultiplicativeSquareClassGroup K) =
      4 * Nat.card 𝓀[K] ^ natCastValuation K 2 h2 :=
  (Nat.card_congr (QuotientGroup.quotientMulEquivOfEq
    (square_eq_range_powMonoidHom (G := Kˣ))).toEquiv).trans (card_squareClasses h2)

/-- **The square-class group of a nonarchimedean local field.** This is
`TauCeti.card_squareClasses` read on `TauCeti.SquareClassGroup`. -/
@[simp]
theorem natCard_squareClassGroup (h2 : (2 : K) ≠ 0) :
    Nat.card (SquareClassGroup K) = 4 * Nat.card 𝓀[K] ^ natCastValuation K 2 h2 := by
  rw [← natCard_multiplicativeSquareClassGroup]
  exact card_squareClass h2

/-- A nonarchimedean local field of characteristic different from two has finitely many square
classes. -/
theorem finite_squareClassGroup (h2 : (2 : K) ≠ 0) : Finite (SquareClassGroup K) :=
  Nat.finite_of_card_ne_zero <| by
    rw [natCard_squareClassGroup h2]
    exact mul_ne_zero four_ne_zero (pow_ne_zero _ Nat.card_pos.ne')

/-- **The number of square classes of a dyadic local field.** If `K` is a finite compatible
extension of `ℚ_[2]`, then `Kˣ ⧸ (Kˣ)²` has
`4 · #𝓀[K] ^ e(K/ℚ_[2])` elements. -/
@[simp]
theorem card_squareClasses_dyadic [FinitePadicExtension K 2] :
    Nat.card (Kˣ ⧸ (powMonoidHom 2 : Kˣ →* Kˣ).range) =
      4 * Nat.card 𝓀[K] ^ absoluteRamificationIndex K 2 := by
  have := FinitePadicExtension.charZero K 2
  rw [card_squareClasses two_ne_zero, ← absoluteRamificationIndex_eq_natCastValuation K 2]

/-- **The multiplicative square-class group of a dyadic local field.** This is
`TauCeti.card_squareClasses_dyadic` read on the literal quotient `Kˣ ⧸ (Kˣ)²`;
`TauCeti.natCard_squareClassGroup_dyadic` restates it on the additive
`TauCeti.SquareClassGroup`. -/
@[simp]
theorem card_squareClass_dyadic [FinitePadicExtension K 2] :
    Nat.card (MultiplicativeSquareClassGroup K) =
      4 * Nat.card 𝓀[K] ^ absoluteRamificationIndex K 2 := by
  rw [absoluteRamificationIndex_eq_natCastValuation]
  exact card_squareClass _

/-- **The square-class group of a dyadic local field.** This is the count
`#(Kˣ ⧸ (Kˣ)²) = 4 · #𝓀[K] ^ e(K/ℚ_[2])` of `TauCeti.card_squareClasses_dyadic`, read on
`TauCeti.SquareClassGroup`. -/
@[simp]
theorem natCard_squareClassGroup_dyadic [FinitePadicExtension K 2] :
    Nat.card (SquareClassGroup K) = 4 * Nat.card 𝓀[K] ^ absoluteRamificationIndex K 2 := by
  rw [absoluteRamificationIndex_eq_natCastValuation]
  exact natCard_squareClassGroup _

/-- The multiplicative group of `ℚ_[2]` has eight square classes. -/
theorem card_squareClasses_padic_two :
    Nat.card (ℚ_[2]ˣ ⧸ (powMonoidHom 2 : ℚ_[2]ˣ →* ℚ_[2]ˣ).range) = 8 := by
  rw [card_squareClasses_dyadic, Padic.natCard_residueField,
    absoluteRamificationIndex_padic]
  norm_num

/-- **The multiplicative square-class group of a nonarchimedean local field away from residue
characteristic two has four elements.** This is the literal quotient `Kˣ ⧸ (Kˣ)²`;
`TauCeti.natCard_squareClassGroup_of_isUnit_two` restates it on the additive
`TauCeti.SquareClassGroup`. -/
@[simp]
theorem card_squareClass_of_odd (h2 : IsUnit (2 : 𝒪[K])) :
    Nat.card (MultiplicativeSquareClassGroup K) = 4 :=
  (Nat.card_congr (QuotientGroup.quotientMulEquivOfEq
    (square_eq_range_powMonoidHom (G := Kˣ))).toEquiv).trans
      (card_squareClasses_of_isUnit h2)

/-- **The square-class group of a nonarchimedean local field away from residue characteristic
two has four elements.** This is the count `#(Kˣ ⧸ (Kˣ)²) = 4` of
`TauCeti.card_squareClasses_of_isUnit`, read on `TauCeti.SquareClassGroup`. -/
@[simp]
theorem natCard_squareClassGroup_of_isUnit_two (h2 : IsUnit (2 : 𝒪[K])) :
    Nat.card (SquareClassGroup K) = 4 := by
  rw [← natCard_multiplicativeSquareClassGroup]
  exact card_squareClass_of_odd h2

/-- Away from residue characteristic two, the square-class group of a nonarchimedean local field
is a Klein four-group. -/
theorem isAddKleinFour_squareClassGroup_of_isUnit_two (h2 : IsUnit (2 : 𝒪[K])) :
    IsAddKleinFour (SquareClassGroup K) :=
  isAddKleinFour_of_natCard_eq_four (natCard_squareClassGroup_of_isUnit_two h2)

/-- For a nonsquare `u` of even valuation and a uniformizer `π`, the square classes of
`1`, `u`, `π`, and `u * π` are pairwise distinct. -/
theorem squareClass_ne_zero_and_ne_of_isUniformizer_of_even_of_not_isSquare
    {u π : Kˣ} (hπ : IsUniformizer K π)
    (hu : Even (normalizedValuation K u).toAdd) (hu' : ¬IsSquare u) :
    squareClass u ≠ 0 ∧ squareClass π ≠ 0 ∧ squareClass (u * π) ≠ 0 ∧
      squareClass u ≠ squareClass π ∧ squareClass u ≠ squareClass (u * π) ∧
      squareClass π ≠ squareClass (u * π) := by
  let _ : AddCommGroup (SquareClassGroup K) :=
    QuotientAddGroup.Quotient.addCommGroup (Subgroup.square Kˣ).toAddSubgroup
  have h0u : squareClass u ≠ 0 := (squareClass_eq_zero_iff u).not.mpr hu'
  have h0π : squareClass π ≠ 0 :=
    (squareClass_eq_zero_iff π).not.mpr (not_isSquare_of_isUniformizer hπ)
  have hne : ¬IsSquare (u * π) := by
    simpa [mul_comm] using
      not_isSquare_mul_of_isUniformizer_of_even_toAdd_normalizedValuation hπ hu
  have huπ : squareClass u ≠ squareClass π :=
    (squareClass_eq_iff_isSquare_mul u π).not.mpr hne
  have h0uπ : squareClass (u * π) ≠ 0 :=
    (squareClass_eq_zero_iff (u * π)).not.mpr hne
  have hu_uπ : squareClass u ≠ squareClass (u * π) := by
    rw [squareClass_mul]
    exact left_ne_add.mpr h0π
  have hπ_uπ : squareClass π ≠ squareClass (u * π) := by
    rw [squareClass_mul]
    exact right_ne_add.mpr h0u
  exact ⟨h0u, h0π, h0uπ, huπ, hu_uπ, hπ_uπ⟩

/-- **The four square classes of a nonarchimedean local field of odd residue characteristic.**
For a nonsquare `u` of even valuation and a uniformizer `π`, their four classes exhaust the
square-class group. -/
theorem eq_zero_or_eq_squareClass_of_isUnit_two (h2 : IsUnit (2 : 𝒪[K])) {π u : Kˣ}
    (hπ : IsUniformizer K π) (hu : Even (normalizedValuation K u).toAdd) (hu' : ¬IsSquare u) :
    ∀ x : SquareClassGroup K,
      x = 0 ∨ x = squareClass u ∨ x = squareClass π ∨ x = squareClass (u * π) := by
  let _ : IsAddKleinFour (SquareClassGroup K) :=
    isAddKleinFour_squareClassGroup_of_isUnit_two h2
  obtain ⟨h0u, h0π, _, huπ, _, _⟩ :=
    squareClass_ne_zero_and_ne_of_isUniformizer_of_even_of_not_isSquare hπ hu hu'
  intro x
  by_cases hx : x = 0
  · exact Or.inl hx
  by_cases hxu : x = squareClass u
  · exact Or.inr (Or.inl hxu)
  by_cases hxπ : x = squareClass π
  · exact Or.inr (Or.inr (Or.inl hxπ))
  · exact Or.inr (Or.inr (Or.inr <| by
      rw [squareClass_mul]
      exact IsAddKleinFour.eq_add_of_ne_all h0u h0π huπ hx hxu hxπ))

/-- **The four square classes of a nonarchimedean local field of odd residue characteristic.**
For a uniformizer `π` and a nonsquare `u` of even valuation, every element of `Kˣ` becomes a
square after multiplication by one of `1`, `u`, `π`, `u π`. Together with
`TauCeti.natCard_squareClassGroup_of_isUnit_two` this says that the four listed elements
represent the four square classes. -/
theorem exists_isSquare_mul_of_isUnit_two (h2 : IsUnit (2 : 𝒪[K])) {π u : Kˣ}
    (hπ : IsUniformizer K π) (hu : Even (normalizedValuation K u).toAdd) (hu' : ¬IsSquare u)
    (a : Kˣ) :
    ∃ r ∈ ({1, u, π, u * π} : Set Kˣ), IsSquare (a * r) := by
  classical
  rcases eq_zero_or_eq_squareClass_of_isUnit_two h2 hπ hu hu' (squareClass a) with
    h | h | h | h
  · exact ⟨1, by simp, by simpa using (squareClass_eq_zero_iff a).mp h⟩
  · exact ⟨u, by simp, (squareClass_eq_iff_isSquare_mul a u).mp h⟩
  · exact ⟨π, by simp, (squareClass_eq_iff_isSquare_mul a π).mp h⟩
  · exact ⟨u * π, by simp, (squareClass_eq_iff_isSquare_mul a (u * π)).mp h⟩

/-- **The four square classes with an explicitly chosen unramified unit.** If a unit `u` of `𝒪[K]`
has nonsquare residue (which forces odd residue characteristic), then every element of `Kˣ`
agrees, up to a square, with one of `1`, `u`, `π`, and `u π`. -/
theorem exists_isSquare_mul_of_integerUnit_residue_not_isSquare
    {π : Kˣ} (hπ : IsUniformizer K π) (u : 𝒪[K]ˣ)
    (hu : ¬IsSquare (Units.map (residue 𝒪[K] : 𝒪[K] →* 𝓀[K]) u)) (a : Kˣ) :
    ∃ r ∈ ({1, Units.map (Subring.subtype 𝒪[K] : 𝒪[K] →* K) u,
        π, Units.map (Subring.subtype 𝒪[K] : 𝒪[K] →* K) u * π} : Set Kˣ),
      IsSquare (a * r) := by
  -- a nonsquare residue forces odd residue characteristic: in characteristic two every element
  -- of the finite residue field is a square
  have h2 : IsUnit (2 : 𝒪[K]) := by
    by_contra h2
    refine hu ?_
    have h20 : (2 : 𝓀[K]) = 0 := by
      have h := (IsLocalRing.residue_eq_zero_iff (2 : 𝒪[K])).2
        ((IsLocalRing.mem_maximalIdeal _).2 h2)
      rwa [map_ofNat] at h
    have : CharP 𝓀[K] 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero h20
    exact Units.isSquare_coe_iff.mp (isSquare_of_charTwo' _)
  apply exists_isSquare_mul_of_isUnit_two h2 hπ
  · rw [normalizedValuation_integerUnits]
    exact ⟨0, by simp⟩
  · exact fun h ↦ hu ((isSquare_unitsMap_subtype_iff h2 u).mp h)

/-- **The even-valuation square classes away from residue characteristic two.** An element of
even valuation is a square, or `u` times a square, for any fixed nonsquare `u` of even
valuation. -/
theorem isSquare_or_isSquare_mul_of_isUnit_two (h2 : IsUnit (2 : 𝒪[K])) {u w : Kˣ}
    (hu : Even (normalizedValuation K u).toAdd) (hu' : ¬IsSquare u)
    (hw : Even (normalizedValuation K w).toAdd) : IsSquare w ∨ IsSquare (w * u) := by
  obtain ⟨π, hπ⟩ := exists_isUniformizer K
  obtain ⟨r, hr, hsq⟩ := exists_isSquare_mul_of_isUnit_two h2 hπ hu hu' w
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact Or.inl (by simpa using hsq)
  · exact Or.inr hsq
  · exact absurd (by simpa [mul_comm] using hsq)
      (not_isSquare_mul_of_isUniformizer_of_even_toAdd_normalizedValuation hπ hw (w := w))
  · exact absurd (by simpa [mul_assoc, mul_comm, mul_left_comm] using hsq)
      (not_isSquare_mul_of_isUniformizer_of_even_toAdd_normalizedValuation hπ
        (by rw [map_mul, toAdd_mul]; exact hw.add hu) (w := w * u))

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.QuadraticForm.UnramifiedClass
public import TauCeti.NumberTheory.LocalField.SquareClass
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import TauCeti.Algebra.Ring.Int.Units
import TauCeti.NumberTheory.LocalField.MultiplicativeGroup
import TauCeti.NumberTheory.LocalField.QuadraticForm.Bimultiplicativity

/-!
# The Hilbert symbol of a unit and a uniformizer

Over a nonarchimedean local field of odd residue characteristic, the Hilbert symbol of an
integral unit and a uniformizer is the quadratic character of the unit's residue. The
unramified quadratic class detects the nonsquare residue class, while squares have positive
symbol. This calculation is one of the three values determining the local symbol on square
classes. More generally, for `a` of even valuation, the symbol of `a` and `b` is `1` exactly when
`a` is a square or `b` has even valuation (`TauCeti.hilbertSymbol_eq_one_iff_of_even`).

This gives two criteria for `(a, b) (a', b') = 1` in terms of squares. If `aa'` and `bb'` have odd
valuation and `(aa', bb') = 1`, it holds exactly when the one of `a`, `a'` and the one of `b`, `b'`
that have even valuation are both squares or both not
(`TauCeti.hilbertSymbol_mul_hilbertSymbol_eq_one_iff`). If `aa'` is a square, `a` has even valuation
and `bb'` has odd valuation, it holds exactly when `a` is a square
(`TauCeti.hilbertSymbol_mul_hilbertSymbol_eq_one_iff_isSquare`).

## References

* J.-P. Serre, *A Course in Arithmetic*, Chapter III, §1, Theorem 1.
* O. T. O'Meara, *Introduction to Quadratic Forms*, §63:11.
-/

public section

open ValuativeRel IsLocalRing

namespace TauCeti

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- The residue field is finite for the quadratic character calculation. -/
noncomputable local instance instFintypeResidueField : Fintype 𝓀[K] := Fintype.ofFinite _

/-- **The Hilbert symbol of an element of even valuation.** In odd residue characteristic, if
`v_K(a)` is even, then `(a, b) = 1` exactly when `a` is a square or `v_K(b)` is even. -/
theorem hilbertSymbol_eq_one_iff_of_even (h2 : IsUnit (2 : 𝒪[K])) {a : Kˣ}
    (ha : Even (normalizedValuation K a).toAdd) (b : Kˣ) :
    hilbertSymbol a b = 1 ↔ IsSquare a ∨ Even (normalizedValuation K b).toAdd := by
  have : Invertible (2 : K) := invertibleOfNonzero (two_ne_zero_of_isUnit_two h2)
  by_cases hsq : IsSquare a
  · simp [hsq, hilbertSymbol_eq_one_of_isSquare_left hsq b]
  obtain ⟨Δ, hΔsq, hΔval, -, hΔ⟩ := exists_unramified_class (two_ne_zero_of_isUnit_two h2)
  -- `a` lies in the square class of the unramified class `Δ`.
  have haΔ : IsSquare (a * Δ) :=
    (isSquare_or_isSquare_mul_of_isUnit_two h2 (by simp [hΔval]) hΔsq ha).resolve_left hsq
  rw [hilbertSymbol_congr_sq a Δ b b haΔ ⟨b, rfl⟩, hilbertSymbol_eq_one_iff, hΔ]
  simp [hsq]

/-- In odd residue characteristic, let `aa'` and `bb'` have odd valuation and symbol
`(aa', bb') = 1`. Then exactly one of `a`, `a'` and exactly one of `b`, `b'` have even valuation.
Let `P` be a proposition equivalent to that element of the first pair being a square (hypotheses
`hP`, `hP'`), and `Q` one for the second pair (`hQ`, `hQ'`). Then `(a, b) (a', b') = 1` exactly when
`P ↔ Q`, that is, when both elements are squares or neither is. -/
theorem hilbertSymbol_mul_hilbertSymbol_eq_one_iff (h2 : IsUnit (2 : 𝒪[K])) {a a' b b' : Kˣ}
    (hab : hilbertSymbol (a * a') (b * b') = 1)
    (ha : Odd (normalizedValuation K (a * a')).toAdd)
    (hb : Odd (normalizedValuation K (b * b')).toAdd) {P Q : Prop}
    (hP : Even (normalizedValuation K a).toAdd → (P ↔ IsSquare a))
    (hP' : Even (normalizedValuation K a').toAdd → (P ↔ IsSquare a'))
    (hQ : Even (normalizedValuation K b).toAdd → (Q ↔ IsSquare b))
    (hQ' : Even (normalizedValuation K b').toAdd → (Q ↔ IsSquare b')) :
    hilbertSymbol a b * hilbertSymbol a' b' = 1 ↔ (P ↔ Q) := by
  have : Invertible (2 : K) := invertibleOfNonzero (two_ne_zero_of_isUnit_two h2)
  -- One of the two factors of an element of odd valuation has even valuation.
  have hodd {c c' : Kˣ} (h : Odd (normalizedValuation K (c * c')).toAdd) :
      Even (normalizedValuation K c).toAdd ∧ ¬Even (normalizedValuation K c').toAdd ∨
        Even (normalizedValuation K c').toAdd ∧ ¬Even (normalizedValuation K c).toAdd := by
    rw [map_mul, toAdd_mul] at h
    grind
  -- The product for one factor of even and one of odd valuation on each side.
  have hsym {c c' d d' : Kˣ} (hc : Even (normalizedValuation K c).toAdd)
      (hc' : ¬Even (normalizedValuation K c').toAdd) (hd : Even (normalizedValuation K d).toAdd)
      (hd' : ¬Even (normalizedValuation K d').toAdd) :
      hilbertSymbol c d' * hilbertSymbol c' d = 1 ↔ (IsSquare c ↔ IsSquare d) := by
    have hcd' : hilbertSymbol c d' = 1 ↔ IsSquare c := by
      simp only [hilbertSymbol_eq_one_iff_of_even h2 hc, hd', or_false]
    have hc'd : hilbertSymbol c' d = 1 ↔ IsSquare d := by
      simp only [hilbertSymbol_comm c', hilbertSymbol_eq_one_iff_of_even h2 hd, hc', or_false]
    rw [← Int.units_eq_iff_mul_eq_one, ← Int.units_eq_one_iff_eq_one_iff_eq, hcd', hc'd]
  -- Exchanging `b` and `b'` multiplies the product by `(aa', bb') = 1`.
  rw [hilbertSymbol_mul_mul (two_ne_zero_of_isUnit_two h2), ← Int.units_eq_iff_mul_eq_one] at hab
  rcases hodd ha with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;> rcases hodd hb with ⟨h3, h3'⟩ | ⟨h3, h3'⟩
  · rw [hab, hsym h1 h1' h3 h3', hP h1, hQ h3]
  · rw [hsym h1 h1' h3 h3', hP h1, hQ' h3]
  · rw [mul_comm, hsym h1 h1' h3 h3', hP' h1, hQ h3]
  · rw [hab, mul_comm, hsym h1 h1' h3 h3', hP' h1, hQ' h3]

/-- In odd residue characteristic, let `aa'` be a square, `a` of even valuation and `bb'` of odd
valuation. Then `(a, b) (a', b') = 1` exactly when `a` is a square. -/
theorem hilbertSymbol_mul_hilbertSymbol_eq_one_iff_isSquare (h2 : IsUnit (2 : 𝒪[K]))
    {a a' b b' : Kˣ} (hsq : IsSquare (a * a')) (ha : Even (normalizedValuation K a).toAdd)
    (hb : Odd (normalizedValuation K (b * b')).toAdd) :
    hilbertSymbol a b * hilbertSymbol a' b' = 1 ↔ IsSquare a := by
  have : Invertible (2 : K) := invertibleOfNonzero (two_ne_zero_of_isUnit_two h2)
  -- `a'` lies in the square class of `a`, so `(a', b') = (a, b')`.
  rw [← hilbertSymbol_congr_sq _ _ b' _ hsq (IsSquare.mul_self _),
    ← hilbertSymbol_mul_right (two_ne_zero_of_isUnit_two h2),
    hilbertSymbol_eq_one_iff_of_even h2 ha, or_iff_left (Int.not_even_iff_odd.mpr hb)]

open Classical in
/-- The symbol of a unit and an element of odd valuation is positive exactly when the unit has
square residue, in odd residue characteristic. -/
theorem hilbertSymbol_unit_eq_ite_of_odd (h2 : IsUnit (2 : 𝒪[K]))
    (u : 𝒪[K]ˣ) {b : Kˣ} (hb : Odd (normalizedValuation K b).toAdd) :
    hilbertSymbol (Units.map (Subring.subtype 𝒪[K] : 𝒪[K] →* K) u) b =
      if IsSquare (Units.map (residue 𝒪[K] : 𝒪[K] →* 𝓀[K]) u) then 1 else -1 := by
  have hiff : hilbertSymbol (Units.map (Subring.subtype 𝒪[K] : 𝒪[K] →* K) u) b = 1 ↔
      IsSquare (Units.map (residue 𝒪[K] : 𝒪[K] →* 𝓀[K]) u) := by
    rw [hilbertSymbol_eq_one_iff_of_even h2 (by simp [normalizedValuation_integerUnits]),
      or_iff_left (Int.not_even_iff_odd.mpr hb), isSquare_unitsMap_subtype_iff h2 u]
  split_ifs with hu
  · exact hiff.mpr hu
  · exact (Int.units_eq_one_or _).resolve_left (hiff.not.mpr hu)

open Classical in
/-- The unit–odd-valuation symbol equals the quadratic residue character of the reduced unit. -/
theorem hilbertSymbol_unit_eq_quadraticChar_of_odd (h2 : IsUnit (2 : 𝒪[K]))
    (u : 𝒪[K]ˣ) {b : Kˣ} (hb : Odd (normalizedValuation K b).toAdd) :
    ((hilbertSymbol (Units.map (Subring.subtype 𝒪[K] : 𝒪[K] →* K) u) b : ℤˣ) : ℤ) =
      quadraticChar 𝓀[K] ((Units.map (residue 𝒪[K] : 𝒪[K] →* 𝓀[K]) u : 𝓀[K]ˣ) : 𝓀[K]) := by
  classical
  rw [hilbertSymbol_unit_eq_ite_of_odd h2 u hb]
  by_cases hs : IsSquare (Units.map (residue 𝒪[K] : 𝒪[K] →* 𝓀[K]) u)
  · simp only [hs, ↓reduceIte]
    exact ((quadraticChar_one_iff_isSquare (Units.ne_zero _)).mpr
      (Units.isSquare_coe_iff.mpr hs)).symm
  · simp only [hs, ↓reduceIte]
    exact (quadraticChar_neg_one_iff_not_isSquare.mpr
      (Units.isSquare_coe_iff.not.mpr hs)).symm

open Classical in
/-- The symbol of a unit and a uniformizer is positive exactly when the unit has square residue.
This is the unit–uniformizer entry of the Hilbert-symbol table in odd residue characteristic. -/
theorem hilbertSymbol_unit_uniformizer_eq_ite (h2 : IsUnit (2 : 𝒪[K]))
    (u : 𝒪[K]ˣ) {π : Kˣ} (hπ : IsUniformizer K π) :
    hilbertSymbol (Units.map (Subring.subtype 𝒪[K] : 𝒪[K] →* K) u) π =
      if IsSquare (Units.map (residue 𝒪[K] : 𝒪[K] →* 𝓀[K]) u) then 1 else -1 := by
  apply hilbertSymbol_unit_eq_ite_of_odd h2 u
  rw [(isUniformizer_def π).mp hπ, toAdd_ofAdd]
  exact odd_one

open Classical in
/-- The unit–uniformizer symbol equals the quadratic residue character of the reduced unit. -/
theorem hilbertSymbol_unit_uniformizer_eq_quadraticChar (h2 : IsUnit (2 : 𝒪[K]))
    (u : 𝒪[K]ˣ) {π : Kˣ} (hπ : IsUniformizer K π) :
    ((hilbertSymbol (Units.map (Subring.subtype 𝒪[K] : 𝒪[K] →* K) u) π : ℤˣ) : ℤ) =
      quadraticChar 𝓀[K] ((Units.map (residue 𝒪[K] : 𝒪[K] →* 𝓀[K]) u : 𝓀[K]ˣ) : 𝓀[K]) := by
  apply hilbertSymbol_unit_eq_quadraticChar_of_odd h2 u
  rw [(isUniformizer_def π).mp hπ, toAdd_ofAdd]
  exact odd_one

open Classical in
/-- For a valuation-zero element of `Kˣ`, the unit–uniformizer symbol is positive exactly
when that element is a square, in odd residue characteristic. -/
theorem hilbertSymbol_eq_one_iff_isSquare_of_valuation_zero_of_isUniformizer
    (h2 : IsUnit (2 : 𝒪[K])) {u π : Kˣ}
    (hu : (normalizedValuation K u).toAdd = 0) (hπ : IsUniformizer K π) :
    hilbertSymbol u π = 1 ↔ IsSquare u := by
  rw [hilbertSymbol_eq_one_iff_of_even h2 (by simp [hu]), or_iff_left]
  simp [(isUniformizer_def π).mp hπ]

namespace Units

/-- The sign of the quadratic character of the reduction of an integral unit. -/
noncomputable def oddResidueSign (u : 𝒪[K]ˣ) : ℤˣ := by
  classical
  exact if IsSquare (Units.map (residue 𝒪[K] : 𝒪[K] →* 𝓀[K]) u) then 1 else -1

/-- The sign is one exactly when the reduced unit is a square. -/
theorem oddResidueSign_eq_one_iff (u : 𝒪[K]ˣ) :
    oddResidueSign u = 1 ↔
      IsSquare (Units.map (residue 𝒪[K] : 𝒪[K] →* 𝓀[K]) u) := by
  classical
  simp [oddResidueSign]

open Classical in
/-- As an integer, the residue sign is the usual quadratic character. -/
theorem oddResidueSign_int (u : 𝒪[K]ˣ) :
    ((oddResidueSign u : ℤˣ) : ℤ) =
      quadraticChar 𝓀[K] ((Units.map (residue 𝒪[K] : 𝒪[K] →* 𝓀[K]) u : 𝓀[K]ˣ) :
        𝓀[K]) := by
  classical
  by_cases hs : IsSquare (Units.map (residue 𝒪[K] : 𝒪[K] →* 𝓀[K]) u)
  · simp only [oddResidueSign, hs, ↓reduceIte, Units.val_one]
    exact ((quadraticChar_one_iff_isSquare (Units.ne_zero _)).mpr
      (Units.isSquare_coe_iff.mpr hs)).symm
  · simp only [oddResidueSign, hs, ↓reduceIte, Units.val_neg, Units.val_one]
    exact (quadraticChar_neg_one_iff_not_isSquare.mpr
      (Units.isSquare_coe_iff.not.mpr hs)).symm

/-- The residue sign is multiplicative on integral units. -/
@[simp]
theorem oddResidueSign_mul (u v : 𝒪[K]ˣ) :
    oddResidueSign (u * v) = oddResidueSign u * oddResidueSign v := by
  classical
  apply Units.ext
  rw [oddResidueSign_int, Units.val_mul, oddResidueSign_int, oddResidueSign_int]
  simp only [map_mul, Units.val_mul]

/-- The residue sign of one is one. -/
@[simp] theorem oddResidueSign_one : oddResidueSign (1 : 𝒪[K]ˣ) = 1 := by
  classical
  simp [oddResidueSign]

/-- The residue sign of an inverse is the inverse sign. -/
@[simp]
theorem oddResidueSign_inv (u : 𝒪[K]ˣ) :
    oddResidueSign u⁻¹ = (oddResidueSign u)⁻¹ := by
  have h := oddResidueSign_mul u u⁻¹
  rw [mul_inv_cancel, oddResidueSign_one] at h
  exact eq_inv_of_mul_eq_one_right h.symm

/-- The residue sign of an integer power is the corresponding power of the sign. -/
@[simp]
theorem oddResidueSign_zpow (u : 𝒪[K]ˣ) (n : ℤ) :
    oddResidueSign (u ^ n) = oddResidueSign u ^ n := by
  let f : 𝒪[K]ˣ →* ℤˣ :=
    { toFun := oddResidueSign
      map_one' := oddResidueSign_one
      map_mul' := oddResidueSign_mul }
  exact map_zpow f u n

end Units

open _root_.TauCeti.Units

/-- The sign is the Hilbert symbol against any uniformizer. -/
theorem oddResidueSign_eq_hilbertSymbol (h2 : IsUnit (2 : 𝒪[K]))
    (u : 𝒪[K]ˣ) {π : Kˣ} (hπ : IsUniformizer K π) :
    oddResidueSign u =
      hilbertSymbol (Units.map (Subring.subtype 𝒪[K] : 𝒪[K] →* K) u) π := by
  classical
  by_cases hs : IsSquare (Units.map (residue 𝒪[K] : 𝒪[K] →* 𝓀[K]) u)
  · rw [hilbertSymbol_unit_uniformizer_eq_ite h2 u hπ]
    simp [oddResidueSign, hs]
  · rw [hilbertSymbol_unit_uniformizer_eq_ite h2 u hπ]
    simp [oddResidueSign, hs]

open Classical in
/-- The uniformizer diagonal sign is `(-1)^((q-1)/2)`, where `q` is the residue cardinality. -/
theorem oddResidueSign_neg_one (h2 : IsUnit (2 : 𝒪[K])) :
    oddResidueSign (-1 : 𝒪[K]ˣ) =
      (-1 : ℤˣ) ^ ((Fintype.card 𝓀[K] - 1) / 2) := by
  have h2res : (2 : 𝓀[K]) ≠ 0 := by
    exact_mod_cast (h2.map (residue 𝒪[K])).ne_zero
  have hchar : ringChar 𝓀[K] ≠ 2 := by
    intro hc
    exact h2res (by exact_mod_cast hc ▸ ringChar.Nat.cast_ringChar)
  have hodd := FiniteField.odd_card_of_char_ne_two hchar
  apply Units.ext
  rw [oddResidueSign_int]
  have hr : Units.map (residue 𝒪[K] : 𝒪[K] →* 𝓀[K]) (-1 : 𝒪[K]ˣ) =
      (-1 : 𝓀[K]ˣ) := by simp
  rw [hr]
  simp only [Units.val_neg, Units.val_one]
  rw [quadraticChar_neg_one hchar, ZMod.χ₄_eq_neg_one_pow hodd]
  congr 1
  omega

end TauCeti

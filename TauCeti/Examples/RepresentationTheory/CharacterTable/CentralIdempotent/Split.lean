/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import TauCeti.RepresentationTheory.CharacterTable.CentralIdempotent.Split
public import TauCeti.RepresentationTheory.Irreducible
public import TauCeti.RepresentationTheory.LinearCharacter.Basic

/-!
# Examples: central idempotents of characters over a splitting field

* The trivial character of `S₃` gives `(1/6) ∑_g g`.
* `C₂ = ℤˣ` over `ℚ₂`: the characters `1` and `t ↦ -1` give `e_± = (1 ± t)/2`, which are
  orthogonal idempotents with sum `1` (both characters stay irreducible over an algebraic closure
  of `ℚ₂`), and neither lies in the image of `ℤ₂[C₂]`.
* `C₃ = Multiplicative (ZMod 3)` over a field `K` containing a primitive cube root of unity `ζ`:
  the characters `r ↦ ζ ^ j` give `e_j = (1/3)(1 + ζ^{-j} r + ζ^{-2j} r²)`, and `∑_j e_j = 1`.
-/

public section

open scoped MonoidAlgebra

open Representation TauCeti.Representation

namespace TauCeti.Examples.SplitCentralIdempotent

-- The trivial character of `S₃` over `ℚ` gives `(1/6) ∑_g g`.
example (g : Equiv.Perm (Fin 3)) :
    (primitiveCentralIdempotent (Representation.trivial ℚ (Equiv.Perm (Fin 3)) ℚ)).coeff g =
      1 / 6 := by
  simp [Representation.char_trivial, Fintype.card_perm, Nat.factorial]

/-- The sign character `t ↦ -1` of `C₂ = ℤˣ` over `ℚ₂`. -/
noncomputable abbrev signCharacter : ℤˣ →* ℚ_[2]ˣ := Units.map (Int.castRingHom ℚ_[2])

noncomputable instance invertibleNatCardUnitsInt : Invertible (Nat.card ℤˣ : ℚ_[2]) :=
  invertibleOfNonzero (by simp [Nat.card_eq_fintype_card, Fintype.card_units_int])

/-- `e₊ = (1 + t)/2`, from the trivial character of `C₂ = ℤˣ` over `ℚ₂`. -/
noncomputable abbrev ePlus : MonoidAlgebra ℚ_[2] ℤˣ :=
  primitiveCentralIdempotent (Representation.ofLinearCharacter (1 : ℤˣ →* ℚ_[2]ˣ))

/-- `e₋ = (1 - t)/2`, from the sign character of `C₂ = ℤˣ` over `ℚ₂`. -/
noncomputable abbrev eMinus : MonoidAlgebra ℚ_[2] ℤˣ :=
  primitiveCentralIdempotent (Representation.ofLinearCharacter signCharacter)

-- The coefficients of `e₊` and `e₋` at `t = -1` are `1/2` and `-1/2`, at `1` both are `1/2`.
example : ePlus.coeff (-1) = 1 / 2 ∧ eMinus.coeff (-1) = -1 / 2 ∧
    ePlus.coeff 1 = 1 / 2 ∧ eMinus.coeff 1 = 1 / 2 := by
  simp only [primitiveCentralIdempotent_coeff, Representation.char_ofLinearCharacter, signCharacter,
    Nat.card_eq_fintype_card, Fintype.card_units_int]
  norm_num

instance (χ : ℤˣ →* ℚ_[2]ˣ) :
    ((Representation.ofLinearCharacter χ).baseChange (AlgebraicClosure ℚ_[2])).IsIrreducible :=
  Representation.isIrreducible_of_finrank_eq_one _ (by simp)

/-- The base changes of the trivial and sign characters to `ℚ₂^alg` are not isomorphic: their
characters differ at `t = -1`. -/
theorem isEmpty_equiv_baseChange :
    IsEmpty (((Representation.ofLinearCharacter (1 : ℤˣ →* ℚ_[2]ˣ)).baseChange
        (AlgebraicClosure ℚ_[2])).Equiv
      ((Representation.ofLinearCharacter signCharacter).baseChange (AlgebraicClosure ℚ_[2]))) := by
  refine ⟨fun φ ↦ ?_⟩
  have h := congrFun (Representation.char_iso φ) (-1)
  simp only [Representation.character_baseChange, Representation.char_ofLinearCharacter,
    signCharacter] at h
  norm_num at h

-- `e₊` and `e₋` are orthogonal.
example : ePlus * eMinus = 0 :=
  primitiveCentralIdempotent_mul_primitiveCentralIdempotent_of_baseChange _
    (AlgebraicClosure ℚ_[2]) _ isEmpty_equiv_baseChange

-- `e₊` is idempotent.
example : IsIdempotentElem ePlus :=
  isIdempotentElem_primitiveCentralIdempotent_of_baseChange _ (AlgebraicClosure ℚ_[2])

-- `e₊ + e₋ = 1`: the two characters are a complete list for `C₂`, which has two classes.
example : ePlus + eMinus = 1 := by
  have hcard : Nat.card (ConjClasses ℤˣ) = 2 := by
    rw [Nat.card_congr ConjClasses.mkEquiv.symm]
    simp [Fintype.card_units_int]
  have (i : Fin 2) : ((![Representation.ofLinearCharacter 1,
      Representation.ofLinearCharacter signCharacter] i : Representation ℚ_[2] ℤˣ ℚ_[2]).baseChange
        (AlgebraicClosure ℚ_[2])).IsIrreducible :=
    Representation.isIrreducible_of_finrank_eq_one _ (by simp)
  have h := sum_primitiveCentralIdempotent_of_baseChange (AlgebraicClosure ℚ_[2])
    (![Representation.ofLinearCharacter 1, Representation.ofLinearCharacter signCharacter] :
      Fin 2 → Representation ℚ_[2] ℤˣ ℚ_[2])
    (by
      intro i j hij
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact isEmpty_equiv_baseChange
      · exact ⟨fun φ ↦ isEmpty_equiv_baseChange.false φ.symm⟩
      · exact absurd rfl hij)
    (by rw [hcard, Nat.card_eq_fintype_card, Fintype.card_fin])
  simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using h

-- Neither `e₊` nor `e₋` lies in the image of `ℤ₂[C₂]`: their coefficient `± 1/2` at `1` has norm
-- `2 > 1`.
example : ePlus ∉ Set.range (MonoidAlgebra.mapRingHom ℤˣ (algebraMap ℤ_[2] ℚ_[2])) ∧
    eMinus ∉ Set.range (MonoidAlgebra.mapRingHom ℤˣ (algebraMap ℤ_[2] ℚ_[2])) := by
  have key (e : MonoidAlgebra ℚ_[2] ℤˣ) (he : e.coeff 1 = 1 / 2) :
      e ∉ Set.range (MonoidAlgebra.mapRingHom ℤˣ (algebraMap ℤ_[2] ℚ_[2])) := by
    rintro ⟨x, rfl⟩
    rw [MonoidAlgebra.coeff_mapRingHom] at he
    have h1 : ‖algebraMap ℤ_[2] ℚ_[2] (x.coeff 1)‖ ≤ 1 := (x.coeff 1).norm_le_one
    rw [he, one_div, norm_inv, show ((2 : ℚ_[2])) = ((2 : ℕ) : ℚ_[2]) by norm_num,
      Padic.norm_p] at h1
    norm_num at h1
  refine ⟨key _ ?_, key _ ?_⟩ <;>
    simp only [primitiveCentralIdempotent_coeff, Representation.char_ofLinearCharacter,
      signCharacter, Nat.card_eq_fintype_card, Fintype.card_units_int] <;>
    norm_num

section CyclicThree

variable {K : Type*} [Field K] {ζ : K} (hζ : IsPrimitiveRoot ζ 3)

/-- The character `r ↦ ζ ^ j` of `C₃ = Multiplicative (ZMod 3)`, for a primitive cube root of
unity `ζ`, where `r = ofAdd 1`. -/
noncomputable def cubeCharacter (j : ℕ) : Multiplicative (ZMod 3) →* Kˣ :=
  (AddChar.zmodChar 3 (by
    rw [← pow_mul, mul_comm, pow_mul, (hζ.isUnit_unit (by norm_num)).pow_eq_one, one_pow] :
      ((hζ.isUnit (by norm_num)).unit ^ j) ^ 3 = 1)).toMonoidHom

@[simp]
theorem cubeCharacter_apply (j : ℕ) (m : ZMod 3) :
    (cubeCharacter hζ j (Multiplicative.ofAdd m) : K) = ζ ^ (j * m.val) := by
  simp [cubeCharacter, AddChar.zmodChar_apply, pow_mul]

/-- `e_j = (1/3)(1 + ζ^{-j} r + ζ^{-2j} r²)` for the character `r ↦ ζ ^ j` of `C₃`. -/
theorem primitiveCentralIdempotent_cubeCharacter (j : ℕ) :
    primitiveCentralIdempotent (Representation.ofLinearCharacter (cubeCharacter hζ j)) =
      (3 : K)⁻¹ • (MonoidAlgebra.single 1 1 +
        MonoidAlgebra.single (Multiplicative.ofAdd 1) (ζ ^ j)⁻¹ +
        MonoidAlgebra.single (Multiplicative.ofAdd 2) (ζ ^ (2 * j))⁻¹) := by
  ext g
  obtain ⟨m, rfl⟩ : ∃ m : ZMod 3, Multiplicative.ofAdd m = g := ⟨g.toAdd, rfl⟩
  have h20 : (2 : ZMod 3) ≠ 0 := by decide
  have h21 : (2 : ZMod 3) ≠ 1 := by decide
  have hv1 : (1 : ZMod 3).val = 1 := rfl
  have hv2 : (2 : ZMod 3).val = 2 := rfl
  have hm : (1 : Multiplicative (ZMod 3)) ≠ Multiplicative.ofAdd 2 := by decide
  obtain rfl | rfl | rfl : m = 0 ∨ m = 1 ∨ m = 2 := by revert m; decide
  all_goals
    simp [primitiveCentralIdempotent_coeff, Representation.char_ofLinearCharacter,
      MonoidAlgebra.coeff_single, Nat.card_eq_fintype_card, ZMod.card, h20, h21,
      h21.symm, hv1, hv2, hm, mul_comm j 2]

instance isIrreducible_baseChange_cubeCharacter (j : ℕ) :
    ((Representation.ofLinearCharacter (cubeCharacter hζ j)).baseChange
      (AlgebraicClosure K)).IsIrreducible :=
  Representation.isIrreducible_of_finrank_eq_one _ (by simp)

/-- For `i ≠ j` in `{0, 1, 2}` the characters `r ↦ ζ ^ i` and `r ↦ ζ ^ j` stay non-isomorphic over
an algebraic closure: they differ at `r`. -/
theorem isEmpty_equiv_baseChange_cubeCharacter {i j : ℕ} (hi : i < 3) (hj : j < 3) (hij : i ≠ j) :
    IsEmpty (((Representation.ofLinearCharacter (cubeCharacter hζ i)).baseChange
        (AlgebraicClosure K)).Equiv
      ((Representation.ofLinearCharacter (cubeCharacter hζ j)).baseChange
        (AlgebraicClosure K))) := by
  refine ⟨fun φ ↦ hij (hζ.pow_inj hi hj ?_)⟩
  have h := congrFun (Representation.char_iso φ) (Multiplicative.ofAdd 1)
  simp only [Representation.character_baseChange, Representation.char_ofLinearCharacter,
    cubeCharacter_apply] at h
  simpa [show (1 : ZMod 3).val = 1 from rfl] using (algebraMap K (AlgebraicClosure K)).injective h

-- `e_i e_j = 0` for `i ≠ j` in `{0, 1, 2}`.
example {i j : ℕ} (hi : i < 3) (hj : j < 3) (hij : i ≠ j) :
    primitiveCentralIdempotent (Representation.ofLinearCharacter (cubeCharacter hζ i)) *
      primitiveCentralIdempotent (Representation.ofLinearCharacter (cubeCharacter hζ j)) = 0 :=
  have := hζ.neZero'
  have : Invertible (Nat.card (Multiplicative (ZMod 3)) : K) :=
    invertibleOfNonzero (by simpa using NeZero.ne ((3 : ℕ) : K))
  primitiveCentralIdempotent_mul_primitiveCentralIdempotent_of_baseChange _ (AlgebraicClosure K) _
    (isEmpty_equiv_baseChange_cubeCharacter hζ hi hj hij)

-- `e_0 + e_1 + e_2 = 1`: the three characters are a complete list for `C₃`, which has three
-- classes.
example : ∑ j : Fin 3,
    primitiveCentralIdempotent (Representation.ofLinearCharacter (cubeCharacter hζ j)) = 1 := by
  have := hζ.neZero'
  have : Invertible (Nat.card (Multiplicative (ZMod 3)) : K) :=
    invertibleOfNonzero (by simpa using NeZero.ne ((3 : ℕ) : K))
  refine sum_primitiveCentralIdempotent_of_baseChange (AlgebraicClosure K)
    (fun j : Fin 3 ↦ Representation.ofLinearCharacter (cubeCharacter hζ j))
    (fun i j hij ↦
      isEmpty_equiv_baseChange_cubeCharacter hζ i.isLt j.isLt (Fin.val_injective.ne hij))
    ?_
  rw [Nat.card_congr ConjClasses.mkEquiv.symm]
  simp [Nat.card_eq_fintype_card, ZMod.card]

end CyclicThree

end TauCeti.Examples.SplitCentralIdempotent

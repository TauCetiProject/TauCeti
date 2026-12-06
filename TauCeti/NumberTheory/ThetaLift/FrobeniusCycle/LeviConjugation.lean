/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ThetaLift.FrobeniusCycle.Parahoric
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.TwoBlockLabel
import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InnerAut
import TauCeti.LinearAlgebra.Matrix.RowCol

/-!
# Levi conjugation of row-dependent Frobenius substitutions

Rows of a letter's substitution matrix can use products of different lengths: the deep and
shallow blocks select different products. At an odd letter the products are replaced by their
cofactor matrices. Conjugating the factors by an element of the two-block Levi conjugates the
assembled matrix by the twisted letter matrix, including at odd letters. This matrix identity
is the input for passing conjugation through the polynomial substitution.

The conjugation identity is from `New.FrobeniusCycle.substitutionOperator_map_eq_conj` in
[`FrobeniusFactors.lean` of lsernau/grh-lean][source].

[source]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/ElementaryDivisors/FrobeniusFactors.lean
-/

public section

open Matrix TauCeti.GeneralLinear

namespace TauCeti.FrobeniusCycle

variable {W R S : Type*} [CommRing W] [IsLocalRing W] [CommRing R] [CommRing S]
  {N k : ℕ} (T : FrobeniusCycle W R N) (f : R →+* S)

/-- Conjugating all factors of the row-dependent products conjugates the assembled letter
matrix. Choose the list of factors separately for deep and shallow rows. For a shallow list
of length `ℓ` and a deep list of length `ℓ + 1`, these are the letter matrices of the mixed
Frobenius substitution. At an odd letter, the cofactor convention changes the conjugator to
its inverse transpose, as in `FrobeniusCycle.letterMatrix`. -/
theorem letterMatrix_mul_of_row_products {ι : Type*} {r : ℕ} {g : GL (Fin k) W}
    (hg : g ∈ leviSubgroup (twoBlockLabel r) W) (s : ZMod N)
    (L : Bool → List ι) (A : ι → Matrix (Fin k) (Fin k) S) :
    let u := GeneralLinearGroup.map (f.comp (T.ι s)) g
    let P := fun t ↦ (L t |>.map A).prod
    let Q := fun t ↦ (L t |>.map fun d ↦ (u : Matrix _ _ S) * A d * (↑u⁻¹ : Matrix _ _ S)).prod
    let C := fun (B : Matrix (Fin k) (Fin k) S) ↦ if T.isEven s then B else B.adjugateᵀ
    let label := fun i ↦ decide (T.IsDeep r (i, s))
    (T.letterMatrix s g).map f * of (fun i j ↦ C (P (label i)) i j) =
      of (fun i j ↦ C (Q (label i)) i j) * (T.letterMatrix s g).map f := by
  intro u P Q C label
  have hp (l : List ι) :
      (l.map fun d ↦ (u : Matrix _ _ S) * A d * (↑u⁻¹ : Matrix _ _ S)).prod =
        (u : Matrix _ _ S) * (l.map A).prod * (↑u⁻¹ : Matrix _ _ S) := by
    simp_rw [← GeneralLinearGroup.innerAut_apply]
    rw [map_list_prod, List.map_map, Function.comp_def]
  refine Matrix.mul_of_row_eq_of_row_mul _ _ label (C ∘ P) (C ∘ Q) ?_ ?_
  · intro i j hij
    rw [Matrix.map_apply, T.letterMatrix_apply_eq_zero_of_mem_leviSubgroup hg s, map_zero]
    intro h
    exact hij (decide_eq_decide.mpr ((T.twoBlockLabel_eq_iff_isDeep_iff r i j s).mp h))
  · intro t
    dsimp only [Function.comp_apply, C, Q, P]
    rw [hp]
    cases hs : T.isEven s
    · have hU : (T.letterMatrix s g).map f = (↑u⁻¹ : Matrix (Fin k) (Fin k) S)ᵀ := by
        rw [T.letterMatrix_of_not_isEven hs, Matrix.map_map, Matrix.transpose_map]
        simp only [u, ← map_inv]
        rfl
      have hcancel : (↑u : Matrix (Fin k) (Fin k) S)ᵀ * (↑u⁻¹ : Matrix _ _ S)ᵀ = 1 := by
        rw [← Matrix.transpose_mul, u.inv_mul, Matrix.transpose_one]
      simp only [Bool.false_eq_true, ↓reduceIte, hU]
      rw [Matrix.adjugate_mul_mul_of_mul_eq_one u.mul_inv]
      simp only [Matrix.transpose_mul, Matrix.mul_assoc, hcancel, Matrix.mul_one]
    · have hU : (T.letterMatrix s g).map f = (↑u : Matrix (Fin k) (Fin k) S) := by
        rw [T.letterMatrix_of_isEven hs, Matrix.map_map]
        rfl
      simp only [↓reduceIte, hU, Units.inv_mul_cancel_right]

end TauCeti.FrobeniusCycle

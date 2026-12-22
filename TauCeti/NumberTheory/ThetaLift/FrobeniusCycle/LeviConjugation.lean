/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ThetaLift.FrobeniusCycle.Parahoric
import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InnerAut
import TauCeti.LinearAlgebra.Matrix.RowCol

/-!
# Levi conjugation of row-dependent Frobenius substitutions

Rows of a letter's substitution matrix can use products of different lengths, with each Levi
block selecting a product. In the two-block substitution the deep and shallow rows can select
products of lengths `ℓ + 1` and `ℓ` respectively. At an odd letter the products are replaced by
their cofactor matrices. Conjugating the factors by a Levi element conjugates the assembled
matrix by the twisted letter matrix. This matrix identity is the input for passing conjugation
through the polynomial substitution.

The matrix conjugation identity is from `New.FrobeniusCycle.substitutionLetterMatrix_map` in
[`FrobeniusFactors.lean` of lsernau/grh-lean][source].

[source]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/ElementaryDivisors/FrobeniusFactors.lean
-/

public section

open Matrix TauCeti.GeneralLinear

namespace TauCeti.FrobeniusCycle

variable {W R S : Type*} [CommRing W] [IsLocalRing W] [CommRing R] [CommRing S]
  {N k : ℕ} (T : FrobeniusCycle W R N) (f : R →+* S)

/-- The mapped letter matrix intertwines the original and conjugated products assembled by
rows. Row `i` uses the ordered product from `L (τ i)`, where `τ` labels the Levi blocks.
At odd letters the row is taken from the transposed adjugate of that product, and the mapped
letter matrix acts by the inverse transpose of the factor conjugator. -/
theorem letterMatrix_map_mul_of_eq_of_mul_letterMatrix_map {ι α : Type*} {τ : Fin k → α}
    {g : GL (Fin k) W} (hg : g ∈ leviSubgroup τ W) (s : ZMod N)
    (L : α → List ι) (A : ι → Matrix (Fin k) (Fin k) S) :
    (T.letterMatrix s g).map f * of (fun i ↦
      let P := ((L (τ i)).map A).prod
      (if T.isEven s then P else P.adjugateᵀ) i) =
    of (fun i ↦
      let u := GeneralLinearGroup.map (f.comp (T.ι s)) g
      let Q := ((L (τ i)).map fun d ↦ (u : Matrix _ _ S) * A d * (↑u⁻¹ : Matrix _ _ S)).prod
      (if T.isEven s then Q else Q.adjugateᵀ) i) * (T.letterMatrix s g).map f := by
  let u := GeneralLinearGroup.map (f.comp (T.ι s)) g
  let P := fun t ↦ (L t |>.map A).prod
  let Q := fun t ↦ (L t |>.map fun d ↦ (u : Matrix _ _ S) * A d * (↑u⁻¹ : Matrix _ _ S)).prod
  let C := fun (B : Matrix (Fin k) (Fin k) S) ↦ if T.isEven s then B else B.adjugateᵀ
  have hp (l : List ι) :
      (l.map fun d ↦ (u : Matrix _ _ S) * A d * (↑u⁻¹ : Matrix _ _ S)).prod =
        (u : Matrix _ _ S) * (l.map A).prod * (↑u⁻¹ : Matrix _ _ S) := by
    simp_rw [← GeneralLinearGroup.innerAut_apply]
    rw [map_list_prod, List.map_map, Function.comp_def]
  refine Matrix.mul_of_label_eq_of_label_mul _ _ τ (C ∘ P) (C ∘ Q) zero_mul ?_ ?_
  · intro i j hij
    rw [Matrix.map_apply, T.letterMatrix_apply_eq_zero_of_mem_leviSubgroup hg s hij, map_zero]
  · intro t
    dsimp only [Function.comp_apply, C, Q, P]
    rw [hp]
    cases hs : T.isEven s
    · have hU : (T.letterMatrix s g).map f = (↑u⁻¹ : Matrix (Fin k) (Fin k) S)ᵀ := by
        rw [T.letterMatrix_of_not_isEven hs, Matrix.map_map, Matrix.transpose_map]
        simp only [u, ← map_inv, GeneralLinearGroup.val_map_apply, RingHom.coe_comp]
      have hcancel : (↑u : Matrix (Fin k) (Fin k) S)ᵀ * (↑u⁻¹ : Matrix _ _ S)ᵀ = 1 := by
        rw [← Matrix.transpose_mul, u.inv_mul, Matrix.transpose_one]
      simp only [Bool.false_eq_true, ↓reduceIte, hU]
      rw [Matrix.adjugate_mul_mul_of_mul_eq_one u.mul_inv]
      simp only [Matrix.transpose_mul, Matrix.mul_assoc, hcancel, Matrix.mul_one]
    · have hU : (T.letterMatrix s g).map f = (↑u : Matrix (Fin k) (Fin k) S) := by
        rw [T.letterMatrix_of_isEven hs, Matrix.map_map]
        simp only [u, GeneralLinearGroup.val_map_apply, RingHom.coe_comp]
      simp only [↓reduceIte, hU, Units.inv_mul_cancel_right]

end TauCeti.FrobeniusCycle

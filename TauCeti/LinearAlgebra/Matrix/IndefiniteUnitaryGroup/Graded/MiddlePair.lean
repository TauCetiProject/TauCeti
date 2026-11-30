/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Graded.Basic

/-!
# Grade zero for a pair of consecutive string maps

For two consecutive shortenings of an odd string of length at least three, the grade-zero
part of the signed sum of the outer spaces consists of the two definite parts and a
hyperbolic plane. If `z` and `z'` are the two middle string vectors, the hyperbolic basis
is `(z - z') / (2N), z + z'`. The grade-zero part of the stacked string map lands on the
second isotropic line and depends only on the grade-one coordinate of the intervening space.

This is the middle-pair calculation of `New.Seesaw.middleDoubleLift` in
[lsernau/grh-lean, `New/UpperBound/Seesaw/EdgePairEvaluation.lean`][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Seesaw/EdgePairEvaluation.lean
-/

public section

open Matrix

namespace TauCeti

variable {X Y Z R : Type*} {r : ℕ}

/-- Index the grade-zero coordinates in the signed sum of the outer spaces. The two final
coordinates are the middle string vectors, first from the longer string. -/
def middlePairIndex (X Z : Type*) (r : ℕ) :
    (X ⊕ Z) ⊕ Fin 2 → (X ⊕ Fin (2 * (r + 1) + 1)) ⊕ (Z ⊕ Fin (2 * r + 1))
  | .inl (.inl x) => .inl (.inl x)
  | .inl (.inr z) => .inr (.inl z)
  | .inr i => Fin.cases (.inl (.inr ⟨r + 1, by omega⟩))
      (fun _ ↦ .inr (.inr ⟨r, by omega⟩)) i

/-- The longer side's definite coordinates retain their labels. -/
@[simp] theorem middlePairIndex_inl_inl (x : X) :
    middlePairIndex X Z r (.inl (.inl x)) = .inl (.inl x) := (rfl)

/-- The shorter side's definite coordinates retain their labels. -/
@[simp] theorem middlePairIndex_inl_inr (z : Z) :
    middlePairIndex X Z r (.inl (.inr z)) = .inr (.inl z) := (rfl)

/-- The first extra coordinate is the middle of the longer string. -/
@[simp] theorem middlePairIndex_inr_zero :
    middlePairIndex X Z r (.inr 0) = .inl (.inr ⟨r + 1, by omega⟩) := (rfl)

/-- The second extra coordinate is the middle of the shorter string. -/
@[simp] theorem middlePairIndex_inr_one :
    middlePairIndex X Z r (.inr 1) = .inr (.inr ⟨r, by omega⟩) := (rfl)

/-- Each grade-zero coordinate of the signed sum occurs exactly once. -/
theorem middlePairIndex_injective : Function.Injective (middlePairIndex X Z r) := by
  intro i j hij
  rcases i with (x | z) | i <;> rcases j with (y | w) | j
  all_goals try fin_cases i
  all_goals try fin_cases j
  all_goals simp_all

/-- The indexed coordinates are precisely the grade-zero part of the two outer spaces. -/
theorem range_middlePairIndex : Set.range (middlePairIndex X Z r) =
    {i | Sum.elim (gradedGrade X (2 * (r + 1) + 1)) (gradedGrade Z (2 * r + 1)) i = 0} := by
  ext i
  constructor
  · rintro ⟨(x | z) | j, rfl⟩
    · simp
    · simp
    · fin_cases j <;> simp
  · rcases i with (x | a) | (z | b)
    · exact fun _ ↦ ⟨.inl (.inl x), rfl⟩
    · simp only [Set.mem_ofPred_eq, Sum.elim_inl, gradedGrade_inr]
      intro ha
      exact ⟨.inr 0, by simp [Fin.ext_iff]; omega⟩
    · exact fun _ ↦ ⟨.inl (.inr z), rfl⟩
    · simp only [Set.mem_ofPred_eq, Sum.elim_inr, gradedGrade_inr]
      intro hb
      exact ⟨.inr 1, by simp [Fin.ext_iff]; omega⟩

/-- In the original grade-zero coordinates the two middle vectors have opposite norms,
`N` and `-N`, and are perpendicular to the signed definite part. -/
theorem submatrix_gradedGram_middlePairIndex [AddGroup R] [One R]
    [DecidableEq X] [DecidableEq Z] (N : R) :
    (fromBlocks (-gradedGram X (2 * (r + 1) + 1) N) 0 0 (gradedGram Z (2 * r + 1) N)).submatrix
        (middlePairIndex X Z r) (middlePairIndex X Z r) =
      fromBlocks (fromBlocks (-1 : Matrix X X R) 0 0 (1 : Matrix Z Z R)) 0 0 !![N, 0; 0, -N] := by
  have h₀ : (⟨r + 1, by omega⟩ : Fin (2 * (r + 1) + 1)).rev = ⟨r + 1, by omega⟩ := by
    simp only [Fin.ext_iff, Fin.val_rev]; omega
  have h₁ : (⟨r, by omega⟩ : Fin (2 * r + 1)).rev = ⟨r, by omega⟩ := by
    simp only [Fin.ext_iff, Fin.val_rev]; omega
  ext ((x | z) | a) ((y | w) | b)
  all_goals try fin_cases a
  all_goals try fin_cases b
  all_goals simp [h₀, h₁]

section Basis

variable [CommRing R] [Invertible (2 : R)]

/-- Change of basis on the middle coordinates from `(z, z')` to
`((z - z') / (2N), z + z')`, with the two new vectors as columns. -/
def middlePairBasis (N : Rˣ) : Matrix (Fin 2) (Fin 2) R :=
  !![⅟ (2 : R) * ↑N⁻¹, 1; -(⅟ (2 : R) * ↑N⁻¹), 1]

/-- The entries of the change of basis on the two middle coordinates. -/
theorem middlePairBasis_def (N : Rˣ) : middlePairBasis N =
    !![⅟ (2 : R) * ↑N⁻¹, 1; -(⅟ (2 : R) * ↑N⁻¹), 1] := (rfl)

/-- The determinant is the inverse of the middle scale, so the columns form a basis. -/
@[simp] theorem det_middlePairBasis (N : Rˣ) : (middlePairBasis N).det = (↑N⁻¹ : R) := by
  simp [middlePairBasis_def, Matrix.det_fin_two, ← two_mul, ← mul_assoc]

/-- In the new basis the signed middle block is the hyperbolic plane. -/
theorem conjTranspose_middlePairBasis_mul [StarRing R] (N : Rˣ) (hN : star (N : R) = ↑N) :
    (middlePairBasis N)ᴴ * !![(N : R), 0; 0, -↑N] * middlePairBasis N = !![0, 1; 1, 0] := by
  have hN' : star (↑N⁻¹ : R) = ↑N⁻¹ := by
    have h : star N = N := Units.ext hN
    rw [← Units.coe_star_inv, h]
  let a := ⅟ (2 : R) * (↑N⁻¹ : R)
  have ha : star a = a := by simp [a, star_mul, star_invOf, hN', mul_comm]
  have hNa : (N : R) * a + ↑N * a = 1 := by
    rw [← two_mul]
    calc
      _ = (2 * ⅟ (2 : R)) * ((N : R) * ↑N⁻¹) := by dsimp only [a]; ring
      _ = _ := by simp
  rw [middlePairBasis_def]
  -- Use the scalar `a` to keep the two-by-two multiplication independent of unit coercions.
  change (!![a, 1; -a, 1] : Matrix (Fin 2) (Fin 2) R)ᴴ * _ * !![a, 1; -a, 1] = _
  ext i j
  fin_cases i <;> fin_cases j
  · simp [Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, ha, mul_comm]
  · simpa [Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, ha, mul_comm] using hNa
  · simpa [Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, ha, mul_comm] using hNa
  · simp [Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply]

end Basis

section StringMap

variable [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [CommRing R] [StarRing R]

/-- The row of the form adjoint at the middle vector of the longer string picks out the unique
intervening string coordinate of grade one. -/
private theorem formAdjoint_stringMap_middle (N : Rˣ) (c : R) (hN : star (N : R) = ↑N)
    (hc : star c = c) (j : Y ⊕ Fin (2 * (r + 1))) :
    formAdjoint (gradedGram X (2 * (r + 1) + 1) (N : R)) (gradedGram Y (2 * (r + 1)) ↑N)
        (stringMap X Y (2 * (r + 1)) ↑N c) (.inr ⟨r + 1, by omega⟩) j =
      if j = .inr ⟨r, by omega⟩ then c else 0 := by
  let m : Fin (2 * (r + 1) + 1) := ⟨r + 1, by omega⟩
  let a : Fin (2 * (r + 1)) := ⟨r + 1, by omega⟩
  have hm : m.rev = m := by simp only [m, Fin.ext_iff, Fin.val_rev]; omega
  have ha : a.castSucc = m := (rfl)
  have har : a.rev = ⟨r, by omega⟩ := by simp only [a, Fin.ext_iff, Fin.val_rev]; omega
  have hn : ∀ j, (stringMap X Y (2 * (r + 1)) (N : R) c) j (.inr m) =
      if j = .inr a then -↑N * c else 0 := by
    rintro (y | b)
    · simp
    · have hab : m = b.castSucc ↔ b = a := by rw [← ha, Fin.castSucc_inj, eq_comm]
      have he : Even (2 * (r + 1)) := even_two_mul _
      simp [hab, stringMapCoeff_def, he, m]
  have hG : gradedGram Y (2 * (r + 1)) (N : R) (.inr a) j =
      if j = .inr a.rev then 1 else 0 := by
    have hne : a ≠ a.rev := by
      rw [har]
      intro h
      have := congrArg Fin.val h
      simp [a] at this
    rcases j with y | b
    · simp
    · by_cases hb : a.rev = b
      · subst b; simp [hne]
      · simp [hb, Ne.symm hb]
  have hrow : gradedGram X (2 * (r + 1) + 1) (↑N⁻¹ : R) (.inr m) (.inr m) = -↑N⁻¹ := by
    simp [hm]
  -- The middle row of the inverse Gram matrix has just one nonzero entry, at `m`.
  have H : formAdjoint (gradedGram X (2 * (r + 1) + 1) (N : R)) (gradedGram Y (2 * (r + 1)) ↑N)
      (stringMap X Y (2 * (r + 1)) ↑N c) (.inr m) j = if j = .inr ⟨r, by omega⟩ then c else 0 := by
    rw [formAdjoint_def, inv_gradedGram N.mul_inv, Matrix.mul_assoc,
      gradedGram_mul_apply_inr, hm, hrow]
    simp only [Matrix.mul_apply, conjTranspose_apply, hn, apply_ite star, star_zero, ite_mul,
      zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hG, har]
    by_cases hj : j = .inr (⟨r, by omega⟩ : Fin (2 * (r + 1)))
    · simp [hj, star_mul, hN, hc, mul_comm c, ← mul_assoc]
    · simp [hj]
  exact H

/-- After restricting the stacked string map to grade zero, its two middle rows are both `c`
times the grade-one coordinate functional, and all of its definite rows vanish. -/
theorem submatrix_stackedStringMap_middlePairIndex (N : Rˣ) (c : R)
    (hN : star (N : R) = ↑N) (hc : star c = c) :
    (fromRows
      (formAdjoint (gradedGram X (2 * (r + 1) + 1) (N : R)) (gradedGram Y (2 * (r + 1)) ↑N)
        (stringMap X Y (2 * (r + 1)) ↑N c))
      (stringMap Y Z (2 * r + 1) ↑N c)).submatrix (middlePairIndex X Z r) id =
        Matrix.of (fun i j ↦ if i.isRight ∧ j = Sum.inr ⟨r, by omega⟩ then c else 0) := by
  ext ((x | z) | i) j
  · simp only [submatrix_apply, middlePairIndex_inl_inl, fromRows_apply_inl, id_eq,
      formAdjoint_def, inv_gradedGram N.mul_inv, Matrix.mul_assoc,
      Matrix.mul_apply, conjTranspose_apply, of_apply]
    simp
  · simp
  · fin_cases i
    · simpa using formAdjoint_stringMap_middle (r := r) (X := X) N c hN hc j
    · rcases j with y | a
      · simp
      · have ho : ¬ Even (2 * r + 1) := Nat.not_even_iff_odd.mpr (odd_two_mul_add_one r)
        by_cases ha : a = ⟨r, by omega⟩
        · subst a; simp [stringMapCoeff_def, ho]
        · simp [stringMapCoeff_def, ho, Fin.ext_iff] at ha ⊢
          simp [ha]

end StringMap

/-- The only grade-one coordinate in the intervening space is the string coordinate `r`. -/
theorem gradedGrade_eq_one_iff {j : Y ⊕ Fin (2 * (r + 1))} :
    gradedGrade Y (2 * (r + 1)) j = 1 ↔ j = .inr ⟨r, by omega⟩ := by
  rcases j with y | a
  · simp
  · simp only [gradedGrade_inr, Sum.inr.injEq, Fin.ext_iff]
    omega

section Split

variable [Fintype X] [Fintype Z] [DecidableEq X] [DecidableEq Z]
  [CommRing R] [StarRing R] [Invertible (2 : R)]

/-- Extend the hyperbolic change of basis by the identity on the two definite parts. It takes
coordinates on the signed definite parts and the hyperbolic plane to the original grade-zero
coordinates. -/
theorem conjTranspose_fromBlocks_middlePairBasis_mul (N : Rˣ) (hN : star (N : R) = ↑N) :
    let B := fromBlocks (1 : Matrix (X ⊕ Z) (X ⊕ Z) R) 0 0 (middlePairBasis N)
    let G := (fromBlocks (-gradedGram X (2 * (r + 1) + 1) (N : R)) 0 0
      (gradedGram Z (2 * r + 1) ↑N)).submatrix (middlePairIndex X Z r) (middlePairIndex X Z r)
    Bᴴ * G * B =
      fromBlocks (fromBlocks (-1 : Matrix X X R) 0 0 (1 : Matrix Z Z R)) 0 0 !![0, 1; 1, 0] := by
  dsimp only
  rw [submatrix_gradedGram_middlePairIndex]
  simp only [fromBlocks_conjTranspose, conjTranspose_one, conjTranspose_zero, fromBlocks_multiply,
    Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.one_mul, Matrix.mul_one,
    conjTranspose_middlePairBasis_mul N hN]

/-- In the split basis the grade-zero part of the stacked string map has just one entry:
`c` at the second hyperbolic row and the grade-one column. The formula expresses the matrix
in the original basis by multiplying this single-entry matrix by the change of basis. -/
theorem submatrix_stackedStringMap_eq_fromBlocks_mul_single [Fintype Y] [DecidableEq Y]
    (N : Rˣ) (c : R) (hN : star (N : R) = ↑N) (hc : star c = c) :
    (fromRows
      (formAdjoint (gradedGram X (2 * (r + 1) + 1) (N : R)) (gradedGram Y (2 * (r + 1)) ↑N)
        (stringMap X Y (2 * (r + 1)) ↑N c))
      (stringMap Y Z (2 * r + 1) ↑N c)).submatrix (middlePairIndex X Z r) id =
      fromBlocks (1 : Matrix (X ⊕ Z) (X ⊕ Z) R) 0 0 (middlePairBasis N) *
        Matrix.single (.inr 1) (.inr ⟨r, by omega⟩) c := by
  rw [submatrix_stackedStringMap_middlePairIndex N c hN hc]
  ext i j
  by_cases hj : j = .inr ⟨r, by omega⟩
  · subst j
    rw [mul_single_apply_same]
    rcases i with i | i
    · simp
    · fin_cases i <;> simp [middlePairBasis_def]
  · rw [mul_single_apply_of_ne _ _ _ _ _ hj]
    simp [hj]

end Split

end TauCeti

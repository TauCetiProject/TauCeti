/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Graded.Basic

/-!
# The last pair of graded spaces in a chain of theta lifts

In the terminal pair, the first space has one string vector and the other two spaces
have no strings. The signed sum of the outer spaces is entirely of grade zero. Its
last string line becomes a standard positive line after dividing its basis vector by
`p`, where `p * star p` is the graded form's parameter. In these coordinates the
outer actions extend by the identity on the extra line, and the stacked string map
vanishes. Thus there is no hyperbolic plane to remove in the terminal evaluation.

The normalization is that of `New.Seesaw.lastDoubleLift` in
`grh/src/New/UpperBound/Seesaw/EdgePairEvaluation.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead1).
-/

public section

open Matrix

namespace TauCeti

variable {X Y Z R : Type*}

/-- Strings of length at most one contribute only grade-zero vectors. -/
theorem gradedGrade_eq_zero_of_le_one {s : ℕ} (hs : s ≤ 1) (i : X ⊕ Fin s) :
    gradedGrade X s i = 0 := by
  cases i with
  | inl x => simp
  | inr i =>
    have hi := i.isLt
    simp only [gradedGrade_inr]
    omega

/-- The Gram matrix without a string is the identity. -/
@[simp] theorem gradedGram_zero [Zero R] [One R] [Neg R] [DecidableEq X] (N : R) :
    gradedGram X 0 N = 1 := by
  ext (i | i) (j | j)
  · simp [Matrix.one_apply]
  all_goals first | exact Fin.elim0 i | exact Fin.elim0 j

/-- The Gram matrix of a one-vector string has last diagonal entry `-N`. -/
theorem gradedGram_one_eq_fromBlocks [Zero R] [One R] [Neg R] [DecidableEq X] (N : R) :
    gradedGram X 1 N = fromBlocks 1 0 0 (diagonal (fun _ : Fin 1 ↦ -N)) := by
  ext (i | i) (j | j)
  · simp
  · simp
  · simp
  · rw [Subsingleton.elim i j]
    simp [Subsingleton.elim j.rev j]

/-- A string map from a string of length one into a space with no string vanishes. -/
@[simp] theorem stringMap_zero_length [Ring R] (N c : R) :
    stringMap X Y 0 N c = 0 := by
  ext (i | i) j
  · simp
  · exact Fin.elim0 i

variable (X Z)

/-- Move the last string coordinate to the end of the positive block. -/
def lastDoubleLiftIndexEquiv : (X ⊕ Fin 1) ⊕ (Z ⊕ Fin 0) ≃ X ⊕ (Z ⊕ Fin 1) :=
  ((Equiv.refl _).sumCongr (Equiv.sumEmpty Z (Fin 0))).trans <|
    (Equiv.sumAssoc X (Fin 1) Z).trans <| (Equiv.refl X).sumCongr (Equiv.sumComm (Fin 1) Z)

@[simp] theorem lastDoubleLiftIndexEquiv_inl_inl (x : X) :
    lastDoubleLiftIndexEquiv X Z (.inl (.inl x)) = .inl x := (rfl)

@[simp] theorem lastDoubleLiftIndexEquiv_inl_inr (i : Fin 1) :
    lastDoubleLiftIndexEquiv X Z (.inl (.inr i)) = .inr (.inr i) := (rfl)

@[simp] theorem lastDoubleLiftIndexEquiv_inr_inl (z : Z) :
    lastDoubleLiftIndexEquiv X Z (.inr (.inl z)) = .inr (.inl z) := (rfl)

@[simp] theorem lastDoubleLiftIndexEquiv_symm_inl (x : X) :
    (lastDoubleLiftIndexEquiv X Z).symm (.inl x) = .inl (.inl x) := (rfl)

@[simp] theorem lastDoubleLiftIndexEquiv_symm_inr_inl (z : Z) :
    (lastDoubleLiftIndexEquiv X Z).symm (.inr (.inl z)) = .inr (.inl z) := (rfl)

@[simp] theorem lastDoubleLiftIndexEquiv_symm_inr_inr (i : Fin 1) :
    (lastDoubleLiftIndexEquiv X Z).symm (.inr (.inr i)) = .inl (.inr i) := (rfl)

section Basis

variable [MonoidWithZero R] [DecidableEq X] [DecidableEq Z]

/-- The terminal basis, before permuting its columns. It scales the string by `p⁻¹`
and leaves both definite summands unchanged. -/
private def lastDoubleLiftScaling (p : Rˣ) :
    Matrix ((X ⊕ Fin 1) ⊕ (Z ⊕ Fin 0)) ((X ⊕ Fin 1) ⊕ (Z ⊕ Fin 0)) R :=
  diagonal (Sum.elim (Sum.elim 1 (fun _ : Fin 1 ↦ ↑p⁻¹)) 1)

/-- The normalized terminal basis, with the rescaled string in the last positive coordinate. -/
def lastDoubleLiftBasis (p : Rˣ) :
    Matrix ((X ⊕ Fin 1) ⊕ (Z ⊕ Fin 0)) (X ⊕ (Z ⊕ Fin 1)) R :=
  (lastDoubleLiftScaling X Z p).submatrix id (lastDoubleLiftIndexEquiv X Z).symm

/-- Each column is supported on its matching outer coordinate. Its only entry is `p⁻¹`
for the string, and one otherwise. -/
theorem lastDoubleLiftBasis_apply (p : Rˣ) (i : (X ⊕ Fin 1) ⊕ (Z ⊕ Fin 0))
    (j : X ⊕ (Z ⊕ Fin 1)) :
    lastDoubleLiftBasis X Z p i j =
      if lastDoubleLiftIndexEquiv X Z i = j then
        j.elim (fun _ ↦ 1) (Sum.elim (fun _ ↦ 1) (fun _ ↦ ↑p⁻¹))
      else 0 := by
  simp only [lastDoubleLiftBasis, lastDoubleLiftScaling, submatrix_apply, id_eq, diagonal_apply,
    Equiv.eq_symm_apply]
  split_ifs with h
  · subst j
    rcases i with (x | i) | (z | i)
    · rfl
    · rfl
    · rfl
    · exact Fin.elim0 i
  · rfl

end Basis

variable [DecidableEq X] [DecidableEq Z] [Fintype X] [Fintype Z]

/-- The terminal basis spans the entire signed sum of the outer spaces. -/
theorem bijective_mulVec_lastDoubleLiftBasis [Semiring R] (p : Rˣ) :
    Function.Bijective (lastDoubleLiftBasis X Z p).mulVec := by
  let d : (X ⊕ Fin 1) ⊕ (Z ⊕ Fin 0) → Rˣ := Sum.elim (Sum.elim 1 (fun _ ↦ p⁻¹)) 1
  let e := Equiv.arrowCongr (lastDoubleLiftIndexEquiv X Z).symm (Equiv.refl R)
  let S := Equiv.piCongrRight fun i ↦ (d i).mulLeft
  have heq : (lastDoubleLiftBasis X Z p).mulVec = S ∘ e := by
    funext v i
    simp only [lastDoubleLiftBasis, submatrix_mulVec_equiv, lastDoubleLiftScaling,
      Function.comp_apply, id_eq, mulVec_diagonal]
    rcases i with (x | i) | i <;> rfl
  exact heq ▸ S.bijective.comp e.bijective

/-- The terminal basis intertwines the outer block actions with the action on the
model in which the right-hand matrix fixes the extra line. -/
theorem lastDoubleLiftBasis_intertwines [Semiring R] (p : Rˣ)
    (A : Matrix X X R) (B : Matrix Z Z R) :
    fromBlocks (fromBlocks A 0 0 (1 : Matrix (Fin 1) (Fin 1) R)) 0 0
        (fromBlocks B 0 0 (1 : Matrix (Fin 0) (Fin 0) R)) * lastDoubleLiftBasis X Z p =
      lastDoubleLiftBasis X Z p *
        fromBlocks A 0 0 (fromBlocks B 0 0 (1 : Matrix (Fin 1) (Fin 1) R)) := by
  let T := fromBlocks (fromBlocks A 0 0 (1 : Matrix (Fin 1) (Fin 1) R)) 0 0
    (fromBlocks B 0 0 (1 : Matrix (Fin 0) (Fin 0) R))
  let e := (lastDoubleLiftIndexEquiv X Z).symm
  have hreindex : T.submatrix e e =
      fromBlocks A 0 0 (fromBlocks B 0 0 (1 : Matrix (Fin 1) (Fin 1) R)) := by
    ext i j
    rcases i with x | z | a <;> rcases j with y | w | b <;>
      simp [T, e]
  have hcomm : T * lastDoubleLiftScaling X Z p = lastDoubleLiftScaling X Z p * T := by
    unfold lastDoubleLiftScaling
    ext i j
    rw [mul_diagonal, diagonal_mul]
    rcases i with (x | a) | (z | i) <;> rcases j with (y | b) | (w | j)
    all_goals first | exact Fin.elim0 i | exact Fin.elim0 j |
      simp [T, Matrix.one_apply, ite_mul, mul_ite]
  calc
    _ = (T * lastDoubleLiftScaling X Z p).submatrix id e := by
      simpa only [submatrix_id_id, lastDoubleLiftBasis] using
        (submatrix_mul T (lastDoubleLiftScaling X Z p) id id e Function.bijective_id).symm
    _ = _ := by
      rw [hcomm, submatrix_mul _ _ id e e e.bijective, hreindex]
      rfl

variable [CommRing R] [StarRing R]

/-- The signed sum of the outer forms becomes the negative identity on `X` and the
positive identity on `Z` with its extra line. -/
theorem conjTranspose_lastDoubleLiftBasis_mul_gradedGram (p : Rˣ) :
    let N := (p : R) * star (p : R)
    let U := lastDoubleLiftBasis X Z p
    Uᴴ * fromBlocks (-gradedGram X 1 N) 0 0 (gradedGram Z 0 N) * U =
      fromBlocks (-(1 : Matrix X X R)) 0 0 (1 : Matrix (Z ⊕ Fin 1) (Z ⊕ Fin 1) R) := by
  dsimp only
  rw [lastDoubleLiftBasis, conjTranspose_submatrix, ← submatrix_id_id
    (fromBlocks (-gradedGram X 1 ((p : R) * star (p : R))) 0 0
      (gradedGram Z 0 ((p : R) * star (p : R)))),
    ← submatrix_mul _ _ _ id _ Function.bijective_id,
    ← submatrix_mul _ _ _ id _ Function.bijective_id]
  simp only [lastDoubleLiftScaling, gradedGram_zero, gradedGram_one_eq_fromBlocks,
    ← diagonal_one, ← diagonal_neg, diagonal_conjTranspose]
  have hstar : star (↑(p⁻¹) : R) * star (p : R) = 1 := by
    rw [← star_mul, Units.mul_inv, star_one]
  have hscale : star (↑(p⁻¹) : R) * ((p : R) * star (p : R)) * ↑(p⁻¹) = 1 := by
    calc
      _ = (star (↑(p⁻¹) : R) * star (p : R)) * ((p : R) * ↑(p⁻¹)) := by ring
      _ = 1 := by simp [hstar]
  ext i j
  rcases i with x | z | a <;> rcases j with y | w | b <;>
    simp [Matrix.one_apply, diagonal_apply, neg_ite, hscale]

end TauCeti

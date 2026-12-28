/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.Pi
public import TauCeti.Algebra.Star.Matrix.Units
import TauCeti.Algebra.GroupWithZero.Pi
import TauCeti.Algebra.Star.Basic

/-!
# `⋆`-homomorphisms out of a direct sum of matrix algebras

A `⋆`-homomorphism from a finite direct sum `∀ i, Matrix (n i) (n i) R` of matrix algebras into a
`⋆`-algebra `B`, neither unital in general, is the same thing as a system of matrix units in `B`:
for each block `i` a star-closed family `E i` of matrix units (`TauCeti.IsStarMatrixUnits`), with
the families of different blocks orthogonal. No completeness is asked of the system, since the
homomorphism need not preserve a unit. For a single block the homomorphism is
`TauCeti.IsStarMatrixUnits.matrixHom`.

Such systems arise from partial isometries: if elements `wₐ` of `B`, indexed by `a : Σ i, n i`,
satisfy `wₐ wₐ⋆ = pᵢ` and `pᵢ wₐ = wₐ` for `a` in the block `i`, with `pᵢ` depending only on the
block, and `wₐ wᵦ⋆ = 0` for `a ≠ b`, then the elements `wₐ⋆ wᵦ`, for `a` and `b` in a common block,
are matrix units.

## Main definitions

* `TauCeti.IsPiStarMatrixUnits E`: the families `E i` are star-closed matrix units, orthogonal for
  different blocks `i`.
* `TauCeti.IsPiStarMatrixUnits.lift`: the `⋆`-homomorphism
  `(∀ i, Matrix (n i) (n i) R) →⋆ₙₐ[R] B` determined by such a system.

## Main statements

* `TauCeti.IsPiStarMatrixUnits.lift_single`: the lift sends matrix units to the given system.
* `TauCeti.isPiStarMatrixUnits_map_single`: a `⋆`-homomorphism sends the matrix units to a system
  of `⋆`-matrix units.
* `NonUnitalStarAlgHom.pi_matrix_ext`: a `⋆`-homomorphism is determined by the images of the
  matrix units.
* `TauCeti.isPiStarMatrixUnits_star_mul`: the matrix units `wₐ⋆ wᵦ` of a family of partial
  isometries.
* `TauCeti.IsPiStarMatrixUnits.lift_map_single`: every `⋆`-homomorphism out of the direct sum is the
  lift of the images of the matrix units.
-/

public section

open Matrix

variable {ι : Type*} {n : ι → Type*} {R B : Type*}

namespace TauCeti

/-- A family `E i a b`, for `a b : n i`, is a **system of `⋆`-matrix units** of type `(n i)ᵢ` if
each `E i` is a star-closed family of matrix units and products of elements of different blocks
vanish. The diagonal elements are not required to sum to a unit. -/
structure IsPiStarMatrixUnits [Mul B] [Zero B] [Star B] (E : ∀ i, n i → n i → B) : Prop where
  /-- Each block is a star-closed family of matrix units. -/
  isStarMatrixUnits (i : ι) : IsStarMatrixUnits (E i)
  /-- Different blocks are orthogonal. -/
  mul_eq_zero {i j : ι} (h : i ≠ j) (a b : n i) (c d : n j) : E i a b * E j c d = 0

/-- The images of the matrix units of `∀ i, Matrix (n i) (n i) R` under a `⋆`-homomorphism form a
system of `⋆`-matrix units. -/
theorem isPiStarMatrixUnits_map_single [DecidableEq ι] [∀ i, Fintype (n i)]
    [∀ i, DecidableEq (n i)] [NonAssocSemiring R] [StarRing R] [Mul B] [Zero B] [Star B]
    {F : Type*} [FunLike F (∀ i, Matrix (n i) (n i) R) B]
    [MulHomClass F (∀ i, Matrix (n i) (n i) R) B] [ZeroHomClass F (∀ i, Matrix (n i) (n i) R) B]
    [StarHomClass F (∀ i, Matrix (n i) (n i) R) B] (φ : F) :
    IsPiStarMatrixUnits fun i a b ↦ φ (Pi.single i (single a b 1)) where
  isStarMatrixUnits i :=
    { mul_same a b c := by rw [← map_mul, ← Pi.single_mul, single_mul_single_same, mul_one]
      mul_of_ne a b c d h := by
        rw [← map_mul, ← Pi.single_mul, single_mul_single_of_ne _ _ _ _ h, Pi.single_zero, map_zero]
      star_eq a b := by
        rw [← map_star, ← Pi.single_star, star_eq_conjTranspose, conjTranspose_single, star_one] }
  mul_eq_zero h a b c d := by rw [← map_mul, Pi.single_mul_single_of_ne h, map_zero]

/-- **Matrix units from partial isometries.** Let the elements `w a`, indexed by `Σ i, n i`, have
`w a * star (w a) = p i` and `p i * w a = w a` for `a` in the block `i`, and
`w a * star (w b) = 0` for `a ≠ b`. Then the elements `star (w a) * w b`, for `a` and `b` in a
common block, form a system of `⋆`-matrix units. -/
theorem isPiStarMatrixUnits_star_mul [SemigroupWithZero B] [StarMul B]
    {w : (Σ i, n i) → B} {p : ι → B} (hw : ∀ a, w a * star (w a) = p a.1)
    (hne : ∀ a b, a ≠ b → w a * star (w b) = 0) (hp : ∀ a, p a.1 * w a = w a) :
    IsPiStarMatrixUnits fun i a b ↦ star (w ⟨i, a⟩) * w ⟨i, b⟩ where
  isStarMatrixUnits i :=
    { mul_same a b c := by rw [mul_assoc, ← mul_assoc (w _), hw, hp ⟨i, c⟩]
      mul_of_ne a b c d h := by
        rw [mul_assoc, ← mul_assoc (w _), hne _ _ (by simpa using h), zero_mul, mul_zero]
      star_eq a b := by rw [star_mul, star_star] }
  mul_eq_zero h a b c d := by
    rw [mul_assoc, ← mul_assoc (w _), hne _ _ fun h' ↦ h (congrArg Sigma.fst h'), zero_mul,
      mul_zero]

/-- Two `⋆`-homomorphisms out of a finite direct sum of matrix algebras that agree on the matrix
units are equal. -/
theorem _root_.NonUnitalStarAlgHom.pi_matrix_ext [Finite ι] [DecidableEq ι] [∀ i, Fintype (n i)]
    [∀ i, DecidableEq (n i)] [Semiring R] [Star R]
    [NonUnitalNonAssocSemiring B] [DistribMulAction R B] [Star B]
    {φ ψ : (∀ i, Matrix (n i) (n i) R) →⋆ₙₐ[R] B}
    (h : ∀ i a b, φ (Pi.single i (single a b 1)) = ψ (Pi.single i (single a b 1))) : φ = ψ := by
  cases nonempty_fintype ι
  ext x
  rw [piMatrix_eq_sum_single x]
  simp only [map_sum, map_smul, h]

namespace IsPiStarMatrixUnits

variable [Fintype ι] [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] [CommSemiring R] [StarRing R]
  [NonUnitalSemiring B] [StarRing B] [Module R B] [IsScalarTower R B B] [StarModule R B]
  {E : ∀ i, n i → n i → B}

variable (R) in
/-- The `⋆`-homomorphism `(∀ i, Matrix (n i) (n i) R) →⋆ₙₐ[R] B`, `x ↦ ∑ᵢ ∑ₐᵦ (xᵢ)ₐᵦ Eⁱₐᵦ`,
determined by a system `E` of `⋆`-matrix units in `B`: the sum of the homomorphisms
`TauCeti.IsStarMatrixUnits.matrixHom` of the blocks. -/
noncomputable def lift (hE : IsPiStarMatrixUnits E) : (∀ i, Matrix (n i) (n i) R) →⋆ₙₐ[R] B :=
  have := smulCommClass_of_starModule R B
  { toFun x := ∑ i, (hE.isStarMatrixUnits i).matrixHom R (x i)
    map_smul' c x := by simp [Finset.smul_sum]
    map_zero' := by simp
    map_add' x y := by simp [Finset.sum_add_distrib]
    map_mul' x y := by
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i (fun j _ hj ↦ ?_) (by simp), Pi.mul_apply, map_mul]
      simp [IsStarMatrixUnits.matrixHom_apply, Finset.sum_mul_sum, smul_mul_smul_comm,
        hE.mul_eq_zero hj.symm]
    map_star' x := by simp [star_sum, map_star] }

/-- The lift of a system of `⋆`-matrix units is `x ↦ ∑ᵢ ∑ₐᵦ (xᵢ)ₐᵦ Eⁱₐᵦ`. -/
theorem lift_apply (hE : IsPiStarMatrixUnits E) (x : ∀ i, Matrix (n i) (n i) R) :
    hE.lift R x = ∑ i, ∑ a, ∑ b, x i a b • E i a b :=
  have := smulCommClass_of_starModule R B
  Finset.sum_congr rfl fun i _ ↦ (hE.isStarMatrixUnits i).matrixHom_apply (x i)

/-- The lift of a system of `⋆`-matrix units sends `r` times a matrix unit to `r • Eⁱₐᵦ`. -/
@[simp]
theorem lift_single [DecidableEq ι] (hE : IsPiStarMatrixUnits E) (i : ι) (a b : n i) (r : R) :
    hE.lift R (Pi.single i (single a b r)) = r • E i a b := by
  have := smulCommClass_of_starModule R B
  rw [lift_apply, Finset.sum_eq_single i (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj]) (by simp),
    Pi.single_eq_same, ← (hE.isStarMatrixUnits i).matrixHom_apply,
    IsStarMatrixUnits.matrixHom_single]

/-- Every `⋆`-homomorphism out of a finite direct sum of matrix algebras is the lift of the images
of the matrix units. -/
@[simp]
theorem lift_map_single [DecidableEq ι] (φ : (∀ i, Matrix (n i) (n i) R) →⋆ₙₐ[R] B) :
    (isPiStarMatrixUnits_map_single φ).lift R = φ :=
  NonUnitalStarAlgHom.pi_matrix_ext fun i a b ↦ by rw [lift_single, one_smul]

end IsPiStarMatrixUnits

end TauCeti

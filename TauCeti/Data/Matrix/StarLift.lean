/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.Pi
public import Mathlib.Algebra.Star.StarAlgHom
public import Mathlib.Data.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Algebra.Module.BigOperators
import TauCeti.Algebra.GroupWithZero.Pi
import TauCeti.Data.Matrix.Basis

/-!
# `⋆`-homomorphisms out of a direct sum of matrix algebras

A `⋆`-homomorphism from a finite direct sum `∀ i, Matrix (n i) (n i) R` of matrix algebras into a
`⋆`-algebra `B`, neither unital in general, is the same thing as a system of matrix units in `B`:
elements `E i a b` with `E i a b * E i b c = E i a c`, all other products zero, and
`star (E i a b) = E i b a`. No completeness is asked of the system, since the homomorphism need not
preserve a unit; for one block and unital algebra maps see `TauCeti.IsMatrixUnits`.

Such systems arise from partial isometries: if the rows `wₐ`, indexed by `Σ i, n i`, satisfy
`wₐ wₐ⋆ = pᵢ` and `wₐ wᵦ⋆ = 0` for `a ≠ b`, where `pᵢ wₐ = wₐ` depends only on the block `i` of `a`,
then the elements `wₐ⋆ wᵦ` are matrix units.

## Main definitions

* `TauCeti.IsStarMatrixUnits E`: the family `E i a b` is a system of `⋆`-matrix units of type
  `(n i)ᵢ`.
* `TauCeti.IsStarMatrixUnits.lift`: the `⋆`-homomorphism
  `(∀ i, Matrix (n i) (n i) R) →⋆ₙₐ[R] B` determined by a system of `⋆`-matrix units.

## Main statements

* `TauCeti.IsStarMatrixUnits.lift_single`: the lift sends matrix units to the given system.
* `TauCeti.isStarMatrixUnits_map_single`: a `⋆`-homomorphism sends the matrix units to a system
  of `⋆`-matrix units.
* `NonUnitalStarAlgHom.pi_matrix_ext`: a `⋆`-homomorphism is determined by the images of the
  matrix units.
* `TauCeti.isStarMatrixUnits_star_mul`: the matrix units `wₐ⋆ wᵦ` of a family of partial
  isometries.
* `TauCeti.smulCommClass_of_starModule`: in a `⋆`-algebra, one of the two compatibilities of scalar
  and algebra multiplication implies the other.
-/

public section

open Matrix

variable {ι : Type*} {n : ι → Type*} {R B : Type*}

namespace TauCeti

/-- A family `E i a b`, for `a b : n i`, is a **system of `⋆`-matrix units** in a `⋆`-ring `B` if
`E i a b * E i c d` is `E i a d` for `b = c` and `0` otherwise, products of elements of different
blocks vanish and `star (E i a b) = E i b a`. The
diagonal elements are not required to sum to a unit. -/
structure IsStarMatrixUnits [∀ i, DecidableEq (n i)] [NonUnitalNonAssocSemiring B] [Star B]
    (E : ∀ i, n i → n i → B) : Prop where
  /-- The multiplication rule within a block. -/
  mul_eq (i : ι) (a b c d : n i) : E i a b * E i c d = if b = c then E i a d else 0
  /-- Different blocks are orthogonal. -/
  mul_eq_zero {i j : ι} (h : i ≠ j) (a b : n i) (c d : n j) : E i a b * E j c d = 0
  /-- The adjoint of `Eⁱₐᵦ` is `Eⁱᵦₐ`. -/
  star_eq (i : ι) (a b : n i) : star (E i a b) = E i b a

/-- The images of the matrix units of `∀ i, Matrix (n i) (n i) R` under a `⋆`-homomorphism form a
system of `⋆`-matrix units. -/
theorem isStarMatrixUnits_map_single [DecidableEq ι] [∀ i, Fintype (n i)]
    [∀ i, DecidableEq (n i)] [NonAssocSemiring R] [StarRing R] [NonUnitalNonAssocSemiring B]
    [Star B] {F : Type*} [FunLike F (∀ i, Matrix (n i) (n i) R) B]
    [NonUnitalRingHomClass F (∀ i, Matrix (n i) (n i) R) B]
    [StarHomClass F (∀ i, Matrix (n i) (n i) R) B] (φ : F) :
    IsStarMatrixUnits fun i a b ↦ φ (Pi.single i (single a b 1)) where
  mul_eq i a b c d := by
    rw [← map_mul, ← Pi.single_mul, single_mul_single_eq_ite, mul_one]
    split_ifs <;> simp
  mul_eq_zero h a b c d := by rw [← map_mul, Pi.single_mul_single_of_ne h, map_zero]
  star_eq i a b := by
    rw [← map_star, ← Pi.single_star, star_eq_conjTranspose, conjTranspose_single, star_one]

/-- **Matrix units from partial isometries.** Let the elements `w a`, indexed by `Σ i, n i`, have
`w a * star (w a) = p i` and `p i * w a = w a` for `a` in the block `i`, and
`w a * star (w b) = 0` for `a ≠ b`. Then the elements `star (w a) * w b`, for `a` and `b` in a
common block, form a system of `⋆`-matrix units. -/
theorem isStarMatrixUnits_star_mul [∀ i, DecidableEq (n i)] [NonUnitalSemiring B] [StarRing B]
    {w : (Σ i, n i) → B} {p : ι → B} (hw : ∀ a, w a * star (w a) = p a.1)
    (hne : ∀ a b, a ≠ b → w a * star (w b) = 0) (hp : ∀ a, p a.1 * w a = w a) :
    IsStarMatrixUnits fun i a b ↦ star (w ⟨i, a⟩) * w ⟨i, b⟩ where
  mul_eq i a b c d := by
    rw [mul_assoc, ← mul_assoc (w _)]
    split_ifs with h
    · rw [h, hw, hp ⟨i, d⟩]
    · rw [hne _ _ (by simpa using h), zero_mul, mul_zero]
  mul_eq_zero h a b c d := by
    rw [mul_assoc, ← mul_assoc (w _), hne _ _ fun h' ↦ h (congrArg Sigma.fst h'), zero_mul,
      mul_zero]
  star_eq i a b := by rw [star_mul, star_star]

/-- In a `⋆`-algebra `(r • a) * b = r • (a * b)` implies `a * (r • b) = r • (a * b)`. -/
theorem smulCommClass_of_starModule (R B : Type*) [Star R] [Mul B] [StarMul B] [SMul R B]
    [IsScalarTower R B B] [StarModule R B] : SMulCommClass R B B where
  smul_comm r a b := star_injective (by
    simp only [smul_eq_mul, star_smul, star_mul, smul_mul_assoc])

namespace IsStarMatrixUnits

variable [Fintype ι] [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] [CommSemiring R] [StarRing R]
  [NonUnitalSemiring B] [StarRing B] [Module R B] [IsScalarTower R B B] [StarModule R B]
  {E : ∀ i, n i → n i → B}

variable (R) in
/-- The `⋆`-homomorphism `(∀ i, Matrix (n i) (n i) R) →⋆ₙₐ[R] B`, `x ↦ ∑ᵢ ∑ₐᵦ (xᵢ)ₐᵦ Eⁱₐᵦ`,
determined by a system `E` of `⋆`-matrix units in `B`. -/
def lift (hE : IsStarMatrixUnits E) : (∀ i, Matrix (n i) (n i) R) →⋆ₙₐ[R] B where
  toFun x := ∑ i, ∑ a, ∑ b, x i a b • E i a b
  map_smul' c x := by simp [Finset.smul_sum, mul_smul]
  map_zero' := by simp
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]
  map_mul' x y := by
    have := smulCommClass_of_starModule R B
    simp only [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i (fun j _ hj ↦ ?_) (by simp)]
    · refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_comm]
      simp only [Pi.mul_apply, Matrix.mul_apply, Finset.sum_smul,
        smul_mul_smul_comm, hE.mul_eq, smul_ite, smul_zero, Finset.sum_ite_irrel,
        Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      rw [Finset.sum_comm]
    · simp [smul_mul_smul_comm, hE.mul_eq_zero hj.symm]
  map_star' x := by
    simp only [star_sum, star_smul, hE.star_eq, Pi.star_apply, Matrix.star_apply]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm

/-- The lift of a system of `⋆`-matrix units is `x ↦ ∑ᵢ ∑ₐᵦ (xᵢ)ₐᵦ Eⁱₐᵦ`. -/
theorem lift_apply (hE : IsStarMatrixUnits E) (x : ∀ i, Matrix (n i) (n i) R) :
    hE.lift R x = ∑ i, ∑ a, ∑ b, x i a b • E i a b :=
  (rfl)

/-- The lift of a system of `⋆`-matrix units sends `r` times a matrix unit to `r • Eⁱₐᵦ`. -/
@[simp]
theorem lift_single [DecidableEq ι] (hE : IsStarMatrixUnits E) (i : ι) (a b : n i) (r : R) :
    hE.lift R (Pi.single i (single a b r)) = r • E i a b := by
  rw [lift_apply, Finset.sum_eq_single i (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj]) (by simp),
    Pi.single_eq_same, Finset.sum_eq_single a (fun c _ hc ↦ by simp [hc.symm])
      (by simp), Finset.sum_eq_single b (fun c _ hc ↦ by simp [hc.symm]) (by simp),
    single_apply_same]

end IsStarMatrixUnits

end TauCeti

/-- Two `⋆`-homomorphisms out of a finite direct sum of matrix algebras that agree on the matrix
units are equal. -/
theorem NonUnitalStarAlgHom.pi_matrix_ext [Finite ι] [DecidableEq ι] [∀ i, Fintype (n i)]
    [∀ i, DecidableEq (n i)] [Semiring R] [StarRing R]
    [NonUnitalNonAssocSemiring B] [Module R B] [Star B]
    {φ ψ : (∀ i, Matrix (n i) (n i) R) →⋆ₙₐ[R] B}
    (h : ∀ i a b, φ (Pi.single i (single a b 1)) = ψ (Pi.single i (single a b 1))) : φ = ψ := by
  cases nonempty_fintype ι
  ext x
  rw [piMatrix_eq_sum_single x]
  simp only [map_sum, map_smul, h]

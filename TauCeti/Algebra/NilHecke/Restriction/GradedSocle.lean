/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.NilHecke.Coinvariant.PairingGrading
public import TauCeti.Algebra.NilHecke.Restriction.Duality
public import TauCeti.Algebra.NilHecke.Restriction.GradedHead

/-!
# The graded socle of parabolic nilHecke restriction

The Poincaré transpose of block splitting raises polynomial degree by `2nm` for blocks of
sizes `n` and `m`. Its image, the simple socle over a field, is therefore homogeneous.
After shifting the polynomial coinvariants to the normalized modules `L(r)`, the socle of
the restriction of `L(n + m)` is `(L(n) ⊠ L(m))⟨nm⟩`.

The degree computation holds over every commutative coefficient ring and includes empty
blocks. Only identifying the image with the simple socle requires a field.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.2 and Proposition 3.11, for Kato's restriction theorem.
* The dual construction for the head in `TauCeti.Algebra.NilHecke.Restriction.GradedHead`,
  in particular `quotientJacobsonEquivTensorProduct_mem_normalized_piece_iff`, is the formal
  model for the socle grading and its normalization.
-/

public section

noncomputable section

namespace TauCeti.NilHeckeAlgebra

open PolynomialCoinvariant
open scoped TensorProduct TauCeti.Algebra.TensorProduct.External

variable {R : Type*} [CommRing R] {n m : ℕ}

/-- The Poincaré transpose of block splitting raises polynomial degree by `2nm`. -/
theorem splitBlocksTranspose_mem_coinvariantGrading_piece {d : ℤ}
    {u : PolynomialCoinvariant R (Fin n) ⊗[R] PolynomialCoinvariant R (Fin m)}
    (hu : u ∈ ((coinvariantGrading R n).tensorProduct (coinvariantGrading R m)).piece d) :
    splitBlocksTranspose R n m u ∈ (coinvariantGrading R (n + m)).piece
      (d + 2 * (n : ℤ) * m) := by
  rw [mem_coinvariantGrading_piece_iff_longestDemazure_mul_eq_zero]
  intro e q hq hde
  rw [longestDemazure_splitBlocksTranspose_mul]
  have hc : ((n + m).choose 2 : ℤ) = n.choose 2 + m.choose 2 + (n : ℤ) * m := by
    exact_mod_cast Nat.add_choose_two n m
  exact outerCoinvariantPairing_eq_zero_of_mem_tensorProduct_piece hu
    (splitBlocks_mem_tensorProduct_piece hq) (by rw [hc, mul_assoc] at hde; omega)

/-- The equivariant transpose has degree `2nm` for the two-block polynomial gradings. -/
theorem isHomogeneous_splitBlocksTransposeLinearMap :
    LinearMap.IsHomogeneous (splitBlocksTransposeLinearMap R n m)
      ((coinvariantGrading R n).tensorProduct (coinvariantGrading R m)).piece
      (coinvariantGrading R (n + m)).piece (2 * (n : ℤ) * m) := by
  apply LinearMap.isHomogeneous_def.mpr
  intro d u hu
  rw [splitBlocksTransposeLinearMap_apply]
  exact splitBlocksTranspose_mem_coinvariantGrading_piece hu

variable {K : Type*} [Field K]

/-- The socle of restriction to two nilHecke blocks is a homogeneous submodule. -/
theorem isHomogeneous_socle_tensorProduct :
    DirectSum.SetLike.IsHomogeneous (coinvariantGrading K (n + m)).piece
      (socle (NilHeckeAlgebra K n ⊗[K] NilHeckeAlgebra K m)
        (PolynomialCoinvariant K (Fin (n + m)))) := by
  rw [← range_splitBlocksTransposeLinearMap]
  exact isHomogeneous_splitBlocksTransposeLinearMap.isHomogeneous_range

/-- The grading inherited by the socle of a parabolic nilHecke restriction. -/
def parabolicSocleGrading (K : Type*) [Field K] (n m : ℕ) : InternalGrading K
    (socle (NilHeckeAlgebra K n ⊗[K] NilHeckeAlgebra K m)
      (PolynomialCoinvariant K (Fin (n + m)))) ℤ :=
  (coinvariantGrading K (n + m)).submodule _ isHomogeneous_socle_tensorProduct

/-- The socle grading is the submodule grading inherited from polynomial coinvariants. -/
theorem parabolicSocleGrading_def :
    parabolicSocleGrading K n m =
      (coinvariantGrading K (n + m)).submodule _ isHomogeneous_socle_tensorProduct := (rfl)

/-- A socle vector has the same polynomial degree as its underlying coinvariant class. -/
@[simp]
theorem mem_parabolicSocleGrading_piece_iff {d : ℤ}
    {q : socle (NilHeckeAlgebra K n ⊗[K] NilHeckeAlgebra K m)
      (PolynomialCoinvariant K (Fin (n + m)))} :
    q ∈ (parabolicSocleGrading K n m).piece d ↔
      q.val ∈ (coinvariantGrading K (n + m)).piece d :=
  (coinvariantGrading K (n + m)).mem_submodule_piece _ _

/-- The socle identification preserves and reflects degree, with the polynomial shift `2nm`. -/
@[simp]
theorem socleEquivTensorProduct_mem_piece_iff (d : ℤ)
    (q : socle (NilHeckeAlgebra K n ⊗[K] NilHeckeAlgebra K m)
      (PolynomialCoinvariant K (Fin (n + m)))) :
    socleEquivTensorProduct K n m q ∈
        ((coinvariantGrading K n).tensorProduct (coinvariantGrading K m)).piece d ↔
      q ∈ (parabolicSocleGrading K n m).piece (d + 2 * (n : ℤ) * m) := by
  rw [mem_parabolicSocleGrading_piece_iff,
    ← splitBlocksTranspose_socleEquivTensorProduct q, ← splitBlocksTransposeLinearMap_apply]
  constructor
  · exact (isHomogeneous_splitBlocksTransposeLinearMap (R := K) (n := n) (m := m)).map_mem
  · exact (isHomogeneous_splitBlocksTransposeLinearMap (R := K) (n := n) (m := m)).mem_of_injective
      splitBlocksTransposeLinearMap_injective

/-- **The normalized parabolic socle has shift `nm`.** Under the equivariant socle
identification, the socle of `L(n + m)` is the tensor product of `L(n)` and `L(m)` with degrees
raised by `nm`. Internal grading shifts have the opposite sign to module shifts. -/
theorem socleEquivTensorProduct_mem_normalized_piece_iff (d : ℤ)
    (q : socle (NilHeckeAlgebra K n ⊗[K] NilHeckeAlgebra K m)
      (PolynomialCoinvariant K (Fin (n + m)))) :
    socleEquivTensorProduct K n m q ∈
        (((normalizedCoinvariantModule K n).grading.tensorProduct
          (normalizedCoinvariantModule K m).grading).shift (-(n * m : ℤ))).piece d ↔
      q ∈ ((parabolicSocleGrading K n m).shift ((n + m).choose 2 : ℤ)).piece d := by
  have hc : ((n + m).choose 2 : ℤ) = n.choose 2 + m.choose 2 + (n : ℤ) * m := by
    exact_mod_cast Nat.add_choose_two n m
  rw [normalizedCoinvariantModule_grading, normalizedCoinvariantModule_grading]
  simp only [InternalGrading.shift_tensorProduct_shift_piece, InternalGrading.shift_piece]
  have he : d + -(n * m : ℤ) + (n.choose 2 + m.choose 2) + 2 * (n : ℤ) * m =
      d + ((n + m).choose 2 : ℤ) := by
    rw [hc]
    ring
  rw [← he]
  exact socleEquivTensorProduct_mem_piece_iff _ _

end TauCeti.NilHeckeAlgebra

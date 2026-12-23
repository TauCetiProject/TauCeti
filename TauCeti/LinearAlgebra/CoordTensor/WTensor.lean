/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.CoordTensor.OfArray3
import Mathlib.RingTheory.Nilpotent.Basic

/-!
# Tensor rank and border rank of multiplication in the dual numbers

Multiplying two linear polynomials modulo `X²` gives the bilinear forms `a₀b₀` and
`a₀b₁ + a₁b₀`. Their coordinate tensor `wTensor` separates tensor rank from border rank
over every nontrivial commutative ring, including every finite field.

* `TauCeti.CoordTensor.tensorRank_wTensor` gives rank three even over nontrivial
  commutative semirings.
* `TauCeti.CoordTensor.hasBorderDecomposition_wTensor` gives a degree-one approximation
  with two terms over any commutative ring.
* `TauCeti.CoordTensor.borderRank_wTensor` gives border rank two over every nontrivial
  commutative ring.

## References

* M. Bläser, *Fast matrix multiplication*, Theory of Computing Library, Graduate Surveys 5
  (2013), pp. 25–26, for the example over fields and the two approximate products.
-/

public section

namespace TauCeti.CoordTensor

section Defs

variable (F : Type*) [Zero F] [One F]

/-- The tensor of multiplication modulo `X²` in the basis `1, X`. The first two indices
select input coefficients and the third selects an output coefficient. The input degrees
add in `ℕ`, so the product of two degree-one terms contributes to neither output. -/
-- As for `ofArray3`, clients need the dimensions at 0, 1 and 2 to reduce to 2 when
-- constructing an index tuple from three elements of `Fin 2`.
@[expose]
def wTensor : CoordTensor F (Fin 3) :=
  ofArray3 F 2 2 2 fun i j k => if i.val + j.val = k.val then 1 else 0

/-- The array of the multiplication tensor uses addition of natural exponents. -/
theorem wTensor_eq_ofArray3 :
    wTensor F = ofArray3 F 2 2 2 fun i j k => if i.val + j.val = k.val then 1 else 0 :=
  rfl

/-- Each of the three parties has dimension two. -/
@[simp]
theorem dim_wTensor : (wTensor F).dim = fun _ => 2 := by
  simp only [wTensor_eq_ofArray3, dim_ofArray3, Matrix.vec_single_eq_const, Matrix.vecCons_const]

/-- The coordinate is one when the input degrees sum to the output degree and zero otherwise. -/
@[simp]
theorem coeff_wTensor (x : ∀ p, Fin ((wTensor F).dim p)) :
    (wTensor F).coeff x = if (x 0).val + (x 1).val = (x 2).val then 1 else 0 := by
  simp only [wTensor_eq_ofArray3, coeff_ofArray3] at x ⊢

end Defs

/-- Multiplication in the dual numbers has tensor rank three over every nontrivial
commutative semiring. -/
@[simp]
theorem tensorRank_wTensor (F : Type*) [CommSemiring F] [Nontrivial F] :
    (wTensor F).tensorRank = 3 := by
  rw [wTensor_eq_ofArray3]
  apply le_antisymm
  · refine tensorRank_le_iff.mpr (hasDecomposition_ofArray3_iff.mpr
      ⟨!![1, 1, 0; 0, 0, 1], !![1, 0, 1; 0, 1, 0], !![1, 0, 0; 0, 1, 1], ?_⟩)
    simp [Fin.forall_fin_two, Fin.sum_univ_three]
  · apply Nat.succ_le_of_lt
    by_contra! hle
    obtain ⟨A, B, C, h⟩ := hasDecomposition_ofArray3_iff.mp (tensorRank_le_iff.mp hle)
    -- The entry at (0,0,0) would express one as a sum of nilpotents.
    apply not_isNilpotent_one (R := F)
    have h₀ : (1 : F) = ∑ t, A 0 t * B 0 t * C 0 t := by simpa using h 0 0 0
    rw [h₀]
    refine isNilpotent_sum fun l _ => (Commute.all _ _).isNilpotent_mul_left ⟨2, ?_⟩
    -- Only the product of the two off-diagonal entries of the second slice survives.
    simpa using slice_det_identity_of_two_term_decomposition h l

open Polynomial

/-- Over a commutative ring the dual numbers tensor has a two-term approximate
decomposition of degree one. -/
theorem hasBorderDecomposition_wTensor (F : Type*) [CommRing F] :
    (wTensor F).HasBorderDecomposition 1 2 := by
  -- The columns give (1, X) ⊗ (1, X) ⊗ (0, 1) and (1, 0) ⊗ (1, 0) ⊗ (X, -1).
  let A : Matrix (Fin 2) (Fin 2) F[X] := !![1, 1; X, 0]
  let B : Matrix (Fin 2) (Fin 2) F[X] := !![0, X; 1, -1]
  simp only [hasBorderDecomposition_iff, coeff_wTensor]
  rw [dim_wTensor]
  refine ⟨![A, A, B], fun x => ?_⟩
  simp only [Fin.sum_univ_two, Fin.prod_univ_three, Nat.lt_one_iff, forall_eq]
  generalize x 0 = i, x 1 = j, x 2 = k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [A, B, mul_coeff_zero, mul_coeff_one]

/-- Multiplication in the dual numbers has border rank two over every nontrivial
commutative ring. -/
@[simp]
theorem borderRank_wTensor (F : Type*) [CommRing F] [Nontrivial F] :
    (wTensor F).borderRank = 2 := by
  refine le_antisymm (hasBorderDecomposition_wTensor F).borderRank_le ?_
  -- In the output flattening, columns (0, 0) and (0, 1) form the identity matrix.
  rw [wTensor_eq_ofArray3]
  refine (Fintype.card_fin 2).symm.trans_le
    (card_le_borderRank_ofArray3_of_eq_ite _ 2 (fun _ => 0) id id ?_)
  intro i j
  simp [Fin.val_inj, eq_comm]

end TauCeti.CoordTensor

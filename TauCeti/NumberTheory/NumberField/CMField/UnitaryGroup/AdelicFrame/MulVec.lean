/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.Hom
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.RationalVectors
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ArchimedeanCoordinates
import TauCeti.LinearAlgebra.Matrix.Vec

/-!
# Maps between two hermitian spaces with an adelic frame acting on vectors

Let `S` and `T` be hermitian spaces over a CM field `E` with adelic frames, on `n` and `n′`. A
rational `n′ × n` matrix `M`, read as the vector `vec Mᵀ` of the space of maps `Hom(S, T)`, sends
vectors of `S` to vectors of `T`. In the frame coordinates this is again the product of a matrix
and a vector. So a lattice vector of `Hom(S, T)` maps the lattice of `S` to that of `T`, and the
length of `M y` is at most the product of the lengths of `M` and `y`.

## Main results

* `TauCeti.FramedHermitianSpace.rationalVectors_mulVec_fst`,
  `TauCeti.FramedHermitianSpace.rationalVectors_mulVec_snd`: the frame coordinates of `M y` are
  those of `M` in `Hom(S, T)` times those of `y` in `S`.
* `TauCeti.FramedHermitianSpace.mulVec_mem_lattice`: lattice vectors of `Hom(S, T)` map the lattice
  of `S` to the lattice of `T`.
* `TauCeti.FramedHermitianSpace.archCoords_mulVec`: the same for the archimedean coordinates.
* `TauCeti.FramedHermitianSpace.vectorLength_mulVec_le`: the length of `M y` is at most the product
  of the lengths of `M` and `y`.

## References

Adapted from the proof of `New.Rows.firstMinimum_mul_le_hom` in
`src/New/OneLift/ComparisonOperator/ThetaKernelEstimates.lean` of
leanprover-community/riemann-hypothesis at bc0e48a9c6 (Apache 2.0). Here the length of `M y` is
bounded through the Euclidean norms of the matrices at the infinite places.
-/

public section

open Matrix NumberField
open scoped Kronecker

namespace TauCeti.FramedHermitianSpace

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {n n' : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {s : n → ℤˣ} {s' : n' → ℤˣ} (S : FramedHermitianSpace E s) (T : FramedHermitianSpace E s')

/-- **Infinite frame coordinates of `M y`**: the matrix of the frame coordinates of `M` in
`Hom(S, T)` times the vector of the frame coordinates of `y` in `S`. -/
theorem rationalVectors_mulVec_fst (M : Matrix n' n E) (y : n → E) (i : n') :
    (T.rationalVectors (M *ᵥ y)).1 i =
      ∑ j, ((S.hom T).rationalVectors (vec Mᵀ)).1 (i, j) * (S.rationalVectors y).1 j := by
  simp only [rationalVectors_apply, coe_inv_frame_fst_hom]
  rw [show _ ∘ (M *ᵥ y) = _ from funext (RingHom.map_mulVec _ M y), ← vec_map, transpose_map]
  exact mulVec_mulVec_apply_eq_sum_kronecker_mulVec_vec _ (Units.mul_inv _) _ _ i

/-- **Finite frame coordinates of `M y`**: the matrix of the frame coordinates of `M` in
`Hom(S, T)` times the vector of the frame coordinates of `y` in `S`. -/
theorem rationalVectors_mulVec_snd (M : Matrix n' n E) (y : n → E) (i : n') :
    (T.rationalVectors (M *ᵥ y)).2 i =
      ∑ j, ((S.hom T).rationalVectors (vec Mᵀ)).2 (i, j) * (S.rationalVectors y).2 j := by
  simp only [rationalVectors_apply, coe_inv_frame_snd_hom]
  rw [show _ ∘ (M *ᵥ y) = _ from funext (RingHom.map_mulVec _ M y), ← vec_map, transpose_map]
  exact mulVec_mulVec_apply_eq_sum_kronecker_mulVec_vec _ (Units.mul_inv _) _ _ i

variable {S T}

/-- **Lattice vectors of `Hom(S, T)` map the lattice of `S` to the lattice of `T`.** -/
theorem mulVec_mem_lattice {M : Matrix n' n E} (hM : vec Mᵀ ∈ (S.hom T).lattice) {y : n → E}
    (hy : y ∈ S.lattice) : M *ᵥ y ∈ T.lattice := by
  rw [mem_lattice_iff] at hM hy ⊢
  intro i
  have h := S.rationalVectors_mulVec_snd T M y i
  simp only [rationalVectors_apply] at h
  rw [h]
  exact sum_mem fun j _ ↦ mul_mem (hM (i, j)) (hy j)

variable (S T)

/-- The archimedean coordinates of `M y` are the matrix of those of `M` in `Hom(S, T)` times the
vector of those of `y` in `S`. -/
theorem archCoords_mulVec (M : Matrix n' n E) (y : n → E) (i : n') (w : InfinitePlace E) :
    T.archCoords (M *ᵥ y) (i, w) =
      ∑ j, (S.hom T).archCoords (vec Mᵀ) ((i, j), w) * S.archCoords y (j, w) := by
  have h := S.rationalVectors_mulVec_fst T M y i
  simp only [rationalVectors_apply] at h
  rw [archCoords_apply, h, Finset.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Pi.mul_apply, map_mul, archCoords_apply, archCoords_apply]

/-- **Length of `M y`**: the length of `M y` in `T` is at most the product of the lengths of `M` in
`Hom(S, T)` and of `y` in `S`. -/
theorem vectorLength_mulVec_le (M : Matrix n' n E) (y : n → E) :
    T.vectorLength (M *ᵥ y) ≤ (S.hom T).vectorLength (vec Mᵀ) * S.vectorLength y := by
  -- At each place this is the Cauchy-Schwarz inequality for the rows of `M`; the sum over places
  -- of the products is at most the product of the sums.
  refine le_of_sq_le_sq ?_ (mul_nonneg (vectorLength_nonneg _ _) (S.vectorLength_nonneg y))
  have h_row (w : InfinitePlace E) (i : n') : ‖T.archCoords (M *ᵥ y) (i, w)‖ ^ 2 ≤
      (∑ j, ‖(S.hom T).archCoords (vec Mᵀ) ((i, j), w)‖ ^ 2) * ‖S.archCoordsAt w y‖ ^ 2 := by
    rw [S.archCoords_mulVec T, EuclideanSpace.norm_sq_eq]
    simp only [archCoordsAt_apply]
    refine le_trans ?_ (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
    gcongr
    exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ norm_mul _ _)
  calc T.vectorLength (M *ᵥ y) ^ 2
    _ = ∑ w : InfinitePlace E, ∑ i, ‖T.archCoords (M *ᵥ y) (i, w)‖ ^ 2 := by
      simp only [vectorLength_sq_eq_sum_norm_archCoordsAt_sq, EuclideanSpace.norm_sq_eq,
        archCoordsAt_apply]
    _ ≤ ∑ w : InfinitePlace E, ‖(S.hom T).archCoordsAt w (vec Mᵀ)‖ ^ 2 *
        S.vectorLength y ^ 2 := by
      gcongr with w
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Finset.sum_mul]
      gcongr with i
      refine (h_row w i).trans ?_
      simp only [archCoordsAt_apply]
      gcongr
      exact S.norm_archCoordsAt_le_vectorLength w y
    _ = _ := by
      rw [mul_pow, (S.hom T).vectorLength_sq_eq_sum_norm_archCoordsAt_sq, Finset.sum_mul]

end TauCeti.FramedHermitianSpace

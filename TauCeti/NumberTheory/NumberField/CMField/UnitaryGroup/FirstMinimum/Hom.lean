/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.Different
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.Hom
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.RationalVectors
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.FirstMinimum
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ShortBasis.Signed

/-!
# The first minimum of a space of maps

Let `S` and `T` be hermitian spaces over a CM field `E` with adelic frames, on `n` and `n′`. A
rational `n′ × n` matrix `M`, read as the vector `vec Mᵀ` of the space of maps `Hom(S, T)`, sends
vectors of `S` to vectors of `T`. In the frame coordinates this is again the product of a matrix
and a vector. So a lattice vector of `Hom(S, T)` maps the lattice of `S` to that of `T`, and the
length of `M y` is at most the product of the lengths of `M` and `y`.

A nonzero `M` does not kill all vectors of a basis of `E^n`. Applied to a basis of short vectors in
the lattice of `S`, this bounds the first minimum of `Hom(S, T)` from below by a constant times the
product of the first minima of `S` and `T`.

## Main results

* `TauCeti.FramedHermitianSpace.mulVec_mem_lattice`: lattice vectors of `Hom(S, T)` map the lattice
  of `S` to the lattice of `T`.
* `TauCeti.FramedHermitianSpace.vectorLength_mulVec_le`: the length of `M y` is at most the product
  of the lengths of `M` and `y`.
* `TauCeti.FramedHermitianSpace.firstMinimum_mul_firstMinimum_le_hom`: if the positive integer `N`
  lies in the different of `E`, then `λ(S) λ(T) ≤ ([E : ℚ] · n · N / 2) λ(Hom(S, T))`.
* `TauCeti.FramedHermitianSpace.height_onHom_le`: the same bound for the heights,
  `ht(x ↦ h x g⁻¹) ≤ ([E : ℚ] · n · N / 2) ht_S(g) ht_T(h)`.

## References

The bound follows `New.Rows.firstMinimum_mul_le_hom` in
`src/New/OneLift/ComparisonOperator/ThetaKernelEstimates.lean` of
leanprover-community/riemann-hypothesis at bc0e48a9c6 (Apache 2.0). There the constant is
`6 N (f n)² n′ n`, with `f = [E : ℚ] / 2`; here the length of `M y` is bounded through the Euclidean
norms of the matrices at the infinite places, without the factor `n′ n`, and the short basis is
that of `TauCeti.FramedHermitianSpace.exists_basis_mem_lattice_vectorLength_le`, so that the
constant is `f n N`.
-/

public section

open Matrix Module NumberField
open scoped Kronecker

namespace TauCeti.FramedHermitianSpace

/-- If `X X' = 1`, then `A (M y)` is the matrix with entries `(A ⊗ Xᵀ) (vec Mᵀ)` times `X' y`. -/
private theorem sum_kronecker_transpose_mulVec_vec_mul {E R n n' : Type*} [CommRing E]
    [CommRing R] [Algebra E R] [Fintype n] [DecidableEq n] [Fintype n'] (A : Matrix n' n' R)
    {X X' : Matrix n n R} (h : X * X' = 1) (M : Matrix n' n E) (y : n → E) (i : n') :
    (A *ᵥ (algebraMap E R ∘ (M *ᵥ y))) i =
      ∑ j, ((A ⊗ₖ Xᵀ) *ᵥ (algebraMap E R ∘ vec Mᵀ)) (i, j) *
        (X' *ᵥ (algebraMap E R ∘ y)) j := by
  -- Both sides have the entries `algebraMap E R (M i j)`.
  have hM : algebraMap E R ∘ vec Mᵀ = vec (M.map (algebraMap E R))ᵀ := rfl
  have hy : algebraMap E R ∘ (M *ᵥ y) = M.map (algebraMap E R) *ᵥ (algebraMap E R ∘ y) :=
    funext fun i ↦ RingHom.map_mulVec _ _ _ i
  have hprod : A *ᵥ (M.map (algebraMap E R) *ᵥ (algebraMap E R ∘ y)) =
      (A * M.map (algebraMap E R) * X) *ᵥ (X' *ᵥ (algebraMap E R ∘ y)) := by
    rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc _ X, h, Matrix.mul_one]
  rw [hy, hprod, hM, kronecker_mulVec_vec]
  simp [mulVec, dotProduct, vec, Matrix.mul_assoc, ← transpose_mul]

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {n n' : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {s : n → ℤˣ} {s' : n' → ℤˣ} (S : FramedHermitianSpace E s) (T : FramedHermitianSpace E s')

/-- **Infinite frame coordinates of `M y`**: the matrix of the frame coordinates of `M` in
`Hom(S, T)` times the vector of the frame coordinates of `y` in `S`. -/
theorem rationalVectors_mulVec_fst (M : Matrix n' n E) (y : n → E) (i : n') :
    (T.rationalVectors (M *ᵥ y)).1 i =
      ∑ j, ((S.hom T).rationalVectors (vec Mᵀ)).1 (i, j) * (S.rationalVectors y).1 j := by
  simp only [rationalVectors_apply, coe_inv_frame_fst_hom]
  exact sum_kronecker_transpose_mulVec_vec_mul _ (Units.mul_inv _) M y i

/-- **Finite frame coordinates of `M y`**: the matrix of the frame coordinates of `M` in
`Hom(S, T)` times the vector of the frame coordinates of `y` in `S`. -/
theorem rationalVectors_mulVec_snd (M : Matrix n' n E) (y : n → E) (i : n') :
    (T.rationalVectors (M *ᵥ y)).2 i =
      ∑ j, ((S.hom T).rationalVectors (vec Mᵀ)).2 (i, j) * (S.rationalVectors y).2 j := by
  simp only [rationalVectors_apply, coe_inv_frame_snd_hom]
  exact sum_kronecker_transpose_mulVec_vec_mul _ (Units.mul_inv _) M y i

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

/-- **The first minimum of a space of maps.** If the positive integer `N` lies in the different of
`E` and `S` has positive rank `n`, then `λ(S) λ(T) ≤ ([E : ℚ] · n · N / 2) λ(Hom(S, T))`. -/
theorem firstMinimum_mul_firstMinimum_le_hom [Nonempty n] {N : ℕ} (hN : N ≠ 0)
    (hNd : (N : 𝓞 E) ∈ differentIdeal ℤ (𝓞 E)) :
    S.firstMinimum * T.firstMinimum ≤
      finrank ℚ E * Fintype.card n * N / 2 * (S.hom T).firstMinimum := by
  set C : ℝ := finrank ℚ E * Fintype.card n * N / 2 with hC
  have hC_one : 1 ≤ C := by
    have h2 : (2 : ℝ) ≤ finrank ℚ E := by
      have h := IsTotallyComplex.finrank E
      have h_pos : 0 < finrank ℚ E := finrank_pos
      exact_mod_cast (by lia : 2 ≤ finrank ℚ E)
    have hn : (1 : ℝ) ≤ Fintype.card n := Nat.one_le_cast.2 Fintype.card_pos
    have hN' : (1 : ℝ) ≤ N := Nat.one_le_cast.2 (Nat.pos_of_ne_zero hN)
    rw [hC, le_div_iff₀ two_pos, one_mul]
    nlinarith [mul_le_mul hn hN' zero_le_one (zero_le_one.trans hn)]
  have hC_pos : 0 < C := zero_lt_one.trans_le hC_one
  have hS := S.firstMinimum_pos
  rw [← div_le_iff₀' hC_pos, le_firstMinimum_iff]
  refine ⟨(div_le_one hC_pos).2 ((mul_le_of_le_one_right hS.le
    T.firstMinimum_le_one).trans (S.firstMinimum_le_one.trans hC_one)), fun z hz hz_ne ↦ ?_⟩
  -- Every vector `z` is `vec Mᵀ` for the matrix `M` with entries `z (i, j)`, by definition.
  obtain ⟨M, rfl⟩ : ∃ M : Matrix n' n E, vec Mᵀ = z := ⟨of (Function.curry z), rfl⟩
  obtain ⟨b, hb⟩ := S.exists_basis_mem_lattice_vectorLength_le hN hNd
  -- As `M ≠ 0`, some vector of the short basis has a nonzero image, which is a vector of `Λ_T`.
  obtain ⟨j, hj⟩ : ∃ j, M *ᵥ b j ≠ 0 := by
    by_contra! h
    have hM : M.mulVecLin = 0 := b.ext h
    refine hz_ne ?_
    rw [← mulVecLin_zero, mulVecLin_injective.eq_iff] at hM
    simp [hM]
  rw [div_le_iff₀ hC_pos]
  calc S.firstMinimum * T.firstMinimum
    _ ≤ S.firstMinimum * ((S.hom T).vectorLength (vec Mᵀ) * (C / S.firstMinimum)) := by
      gcongr
      refine (T.firstMinimum_le_vectorLength (mulVec_mem_lattice hz (hb j).1) hj).trans
        ((S.vectorLength_mulVec_le T M (b j)).trans ?_)
      gcongr
      · exact vectorLength_nonneg _ _
      · exact (hb j).2.trans_eq (by rw [hC]; ring)
    _ = (S.hom T).vectorLength (vec Mᵀ) * C := by field_simp

/-- **Heights on a space of maps.** If the positive integer `N` lies in the different of `E` and
`S` has positive rank `n`, then the height of the action `x ↦ h x g⁻¹` on `Hom(S, T)` is at most
`[E : ℚ] · n · N / 2` times the product of the heights of `g` and `h`. -/
theorem height_onHom_le [Nonempty n] {N : ℕ} (hN : N ≠ 0)
    (hNd : (N : 𝓞 E) ∈ differentIdeal ℤ (𝓞 E)) (g : adelicUnitaryGroup E s)
    (h : adelicUnitaryGroup E s') :
    (S.hom T).height (adelicUnitaryGroup.onHom E s s' (g, h)) ≤
      finrank ℚ E * Fintype.card n * N / 2 * (S.height g * T.height h) := by
  have hmin := firstMinimum_mul_firstMinimum_le_hom (MulOpposite.op g • S) (MulOpposite.op h • T)
    hN hNd
  rw [height_def, height_def, height_def, smul_onHom_hom, ← mul_inv, inv_le_iff_one_le_mul₀
    (firstMinimum_pos _), mul_right_comm, ← div_eq_mul_inv, one_le_div₀
    (mul_pos (firstMinimum_pos _) (firstMinimum_pos _))]
  exact hmin

end TauCeti.FramedHermitianSpace

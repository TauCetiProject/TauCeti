/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Spectrum
public import TauCeti.LinearAlgebra.Matrix.Block.Extend
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.Analysis.Matrix.DotProduct
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.LinearAlgebra.Pi.Coordinates

/-!
# Indices of inertia of a Hermitian matrix and the sign of its determinant

Let `G` be a Hermitian matrix over an `RCLike` field, with its Hermitian form
`v ↦ star v ⬝ᵥ G *ᵥ v`. The eigenvectors of `G` with positive eigenvalues span a subspace on which
the form is positive definite, so it meets every subspace on which the form is nonpositive only in
`0`. Hence the number of positive eigenvalues of `G` plus the dimension of any subspace on which
the form is nonpositive is at most the size of `G`, and likewise for the negative eigenvalues and
the subspaces on which the form is nonnegative. Consequently, if the form is at most `θ` times the
squared norm on a subspace, then at least as many sorted eigenvalues of `G` as its dimension are
at most `θ` (apply the first count to `G - θ • 1`). If the form is less than `θ` times the squared
norm at every nonzero vector of a subspace, then at least as many sorted eigenvalues as its
dimension are less than `θ`: the eigenvectors with eigenvalue at least `θ` span a subspace on
which the form is at least `θ` times the squared norm. If the form is only at most `θ` times the
squared norm on the subspace, the vectors where that span meets it are eigenvectors for `θ`, so its
dimension is at most the number of sorted eigenvalues less than `θ` plus the dimension of its
intersection with the eigenspace of `θ`.

If the form is nonpositive on a subspace `W`, nonnegative on a subspace `W'`, and the dimensions
of `W` and `W'` add up to at least the size of `G`, then either `G` is singular or exactly
`dim W` of its eigenvalues are negative. In both cases `(-1) ^ dim W * det G ≥ 0`.

## Main results

* `Matrix.IsHermitian.card_eigenvalues_fromBlocks`: eigenvalue counts for any predicate add
  across diagonal blocks.

* `Matrix.IsHermitian.card_pos_eigenvalues_add_finrank_le`: the number of positive eigenvalues
  plus the dimension of a subspace on which the form is nonpositive is at most the size.
* `Matrix.IsHermitian.card_neg_eigenvalues_add_finrank_le`: the same for the negative eigenvalues
  and a subspace on which the form is nonnegative.
* `Matrix.IsHermitian.card_pos_eigenvalues₀_mul_diagonal_mul_conjTranspose_le`: the matrix
  `U diag(θ) Uᴴ` has at most as many positive eigenvalues as `θ` has positive entries.
* `Matrix.IsHermitian.finrank_le_card_eigenvalues₀_le`: if the form is at most `θ` times the
  squared norm on a subspace, at least its dimension of the sorted eigenvalues are at most `θ`.
* `Matrix.IsHermitian.finrank_le_card_eigenvalues₀_lt`: if the form is less than `θ` times the
  squared norm at every nonzero vector of a subspace, at least its dimension of the sorted
  eigenvalues are less than `θ`.
* `Matrix.IsHermitian.finrank_le_card_lt_eigenvalues₀`: if the form is greater than `θ` times the
  squared norm at every nonzero vector of a subspace, at least its dimension of the sorted
  eigenvalues are greater than `θ`.
* `Matrix.IsHermitian.finrank_le_card_eigenvalues₀_lt_add_finrank_inf_eigenspace`: if the form is
  at most `θ` times the squared norm on a subspace, its dimension is at most the number of sorted
  eigenvalues less than `θ` plus the dimension of its intersection with the eigenspace of `θ`.
* `Matrix.IsHermitian.neg_one_pow_finrank_mul_re_det_nonneg`: the sign of the determinant.
* `Matrix.IsHermitian.card_neg_eigenvalues_le_rank`: there are at most as many negative
  eigenvalues as the rank.
* `Matrix.IsHermitian.card_neg_eigenvalues_le_of_re_dotProduct_le`: if the form of `H` at `v` is at
  least the form of `G` at `C v`, for a linear map `C`, then `H` has at most as many negative
  eigenvalues as `G`.
* `Matrix.IsHermitian.card_neg_eigenvalues_conjTranspose_mul_mul`: **Sylvester's law of inertia**,
  `Bᴴ * G * B` has as many negative eigenvalues as `G` if `B` is invertible.
* `Matrix.IsHermitian.one_le_card_neg_eigenvalues_of_diag_neg`: a negative diagonal entry gives a
  negative eigenvalue.
* `Matrix.IsHermitian.card_le_card_pos_eigenvalues_add_one`: if the form is positive at the
  nonzero vectors vanishing at one coordinate, at most one eigenvalue is not positive.
-/

public section

open Module

namespace Matrix.IsHermitian

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι] {G : Matrix ι ι 𝕜}

/-- The eigenvectors of `G` with index satisfying `P`, as the columns of a matrix. -/
private noncomputable abbrev eigenColumns (hG : G.IsHermitian) (P : ι → Prop) :
    Matrix ι {i // P i} 𝕜 :=
  (hG.eigenvectorUnitary : Matrix ι ι 𝕜).submatrix id Subtype.val

/-- Compressing a matrix to the span of some of the eigenvectors of `G` is taking a square
block of its conjugate by the eigenvector unitary. -/
private theorem conjTranspose_eigenColumns_mul_mul (hG : G.IsHermitian) (P : ι → Prop)
    (M : Matrix ι ι 𝕜) :
    (hG.eigenColumns P)ᴴ * M * hG.eigenColumns P =
      (star (hG.eigenvectorUnitary : Matrix ι ι 𝕜) * M * hG.eigenvectorUnitary).submatrix
        Subtype.val Subtype.val := by
  rw [conjTranspose_submatrix, ← submatrix_id_id M, ← submatrix_mul _ _ _ _ _ Function.bijective_id,
    ← submatrix_mul _ _ _ _ _ Function.bijective_id, star_eq_conjTranspose, submatrix_id_id]

/-- The form of `G` on the span of the eigenvectors with index satisfying `P`, in the
coordinates given by these eigenvectors. -/
private theorem re_star_dotProduct_mulVec_eigenColumns (hG : G.IsHermitian) (P : ι → Prop)
    [DecidablePred P] (c : {i // P i} → 𝕜) :
    RCLike.re (star (hG.eigenColumns P *ᵥ c) ⬝ᵥ G *ᵥ (hG.eigenColumns P *ᵥ c)) =
      ∑ i, hG.eigenvalues i.val * ‖c i‖ ^ 2 := by
  have h_diag : (hG.eigenColumns P)ᴴ * G * hG.eigenColumns P =
      diagonal fun i => (hG.eigenvalues i.val : 𝕜) := by
    have h := hG.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at h
    rw [conjTranspose_eigenColumns_mul_mul, h, submatrix_diagonal _ _ Subtype.val_injective]
    rfl
  rw [← star_dotProduct_conjTranspose_mul_mul_mulVec, h_diag]
  simp only [dotProduct, mulVec_diagonal, Pi.star_apply, RCLike.star_def, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_left_comm, RCLike.conj_mul, ← RCLike.ofReal_pow, ← RCLike.ofReal_mul,
    RCLike.ofReal_re]

/-- The eigenvectors of `G` with index satisfying `P` are orthonormal. -/
private theorem conjTranspose_eigenColumns_mul_self (hG : G.IsHermitian) (P : ι → Prop) :
    (hG.eigenColumns P)ᴴ * hG.eigenColumns P = 1 := by
  rw [← Matrix.mul_one (hG.eigenColumns P)ᴴ, conjTranspose_eigenColumns_mul_mul,
    Matrix.mul_one, Unitary.coe_star_mul_self, submatrix_one _ Subtype.val_injective]

/-- The squared norm of a vector in the span of the eigenvectors of `G` with index satisfying `P`,
in the coordinates given by these eigenvectors. -/
private theorem re_star_dotProduct_eigenColumns (hG : G.IsHermitian) (P : ι → Prop)
    [DecidablePred P] (c : {i // P i} → 𝕜) :
    RCLike.re (star (hG.eigenColumns P *ᵥ c) ⬝ᵥ hG.eigenColumns P *ᵥ c) = ∑ i, ‖c i‖ ^ 2 := by
  have h := star_dotProduct_conjTranspose_mul_mulVec (hG.eigenColumns P) (hG.eigenColumns P) c c
  rw [hG.conjTranspose_eigenColumns_mul_self, one_mulVec] at h
  rw [← h]
  simp only [dotProduct, Pi.star_apply, RCLike.star_def, map_sum, RCLike.conj_mul,
    ← RCLike.ofReal_pow, RCLike.ofReal_re]

/-- The span of the eigenvectors of `G` with index satisfying `P` has dimension the number of
these indices. -/
private theorem finrank_range_eigenColumns (hG : G.IsHermitian) (P : ι → Prop)
    [DecidablePred P] :
    finrank 𝕜 (LinearMap.range (hG.eigenColumns P).mulVecLin) = Fintype.card {i // P i} := by
  have h_one := hG.conjTranspose_eigenColumns_mul_self P
  have h_inj : Function.Injective (hG.eigenColumns P).mulVecLin := fun c c' hcc' => by
    have h := congrArg ((hG.eigenColumns P)ᴴ *ᵥ ·) hcc'
    simpa only [mulVecLin_apply, mulVec_mulVec, h_one, one_mulVec] using h
  rw [LinearMap.finrank_range_of_inj h_inj, finrank_fintype_fun_eq_card]

/-- If no nonzero vector of the span of the eigenvectors with index satisfying `P` lies in `W`,
then the number of these indices plus the dimension of `W` is at most the size of `G`. -/
private theorem card_add_finrank_le (hG : G.IsHermitian) (P : ι → Prop) [DecidablePred P]
    {W : Submodule 𝕜 (ι → 𝕜)}
    (hW : ∀ c : {i // P i} → 𝕜, c ≠ 0 → hG.eigenColumns P *ᵥ c ∉ W) :
    Fintype.card {i // P i} + finrank 𝕜 W ≤ Fintype.card ι := by
  set V := LinearMap.range (hG.eigenColumns P).mulVecLin
  have h_inf : V ⊓ W = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun v ⟨⟨c, hc⟩, hvW⟩ => ?_
    subst hc
    by_contra hv
    exact hW c (by rintro rfl; simp at hv) hvW
  simpa [V, finrank_range_eigenColumns, finrank_fintype_fun_eq_card] using
    Submodule.finrank_add_finrank_le_of_disjoint (disjoint_iff.2 h_inf)

/-- **Positive eigenvalues against nonpositive subspaces.** If the form of the Hermitian matrix
`G` is nonpositive on a subspace `W`, then the number of positive eigenvalues of `G` plus the
dimension of `W` is at most the size of `G`. -/
theorem card_pos_eigenvalues_add_finrank_le (hG : G.IsHermitian) {W : Submodule 𝕜 (ι → 𝕜)}
    (hW : ∀ v ∈ W, RCLike.re (star v ⬝ᵥ G *ᵥ v) ≤ 0) :
    Fintype.card {i // 0 < hG.eigenvalues i} + finrank 𝕜 W ≤ Fintype.card ι := by
  refine hG.card_add_finrank_le _ fun c hc hcW => (hW _ hcW).not_gt ?_
  rw [re_star_dotProduct_mulVec_eigenColumns]
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hc
  exact Finset.sum_pos' (fun j _ => mul_nonneg j.property.le (sq_nonneg _))
    ⟨i, Finset.mem_univ _, mul_pos i.property (pow_pos (norm_pos_iff.2 (by simpa using hi)) 2)⟩

open Finset in
/-- **Inertia of a congruence.** For a real vector `θ` the matrix `U diag(θ) Uᴴ`, where `U` may be
rectangular, has at most as many positive eigenvalues as `θ` has positive entries. -/
theorem card_pos_eigenvalues₀_mul_diagonal_mul_conjTranspose_le {m : Type*} [Fintype m]
    [DecidableEq m] {U : Matrix ι m 𝕜} {θ : m → ℝ}
    (h : (U * diagonal (fun i ↦ (θ i : 𝕜)) * Uᴴ).IsHermitian) :
    #{j | 0 < h.eigenvalues₀ j} ≤ #{i | 0 < θ i} := by
  -- The form is nonpositive at the vectors `v` for which `(Uᴴ v) i = 0` whenever `θ i > 0`.
  obtain ⟨W, hdim, hW⟩ := Uᴴ.mulVecLin.exists_submodule_finrank_le_card_add_finrank {i | 0 < θ i}
  have hle := h.card_pos_eigenvalues_add_finrank_le (W := W) fun v hv ↦ by
    have hform := star_dotProduct_conjTranspose_mul_mul_mulVec Uᴴ
      (diagonal fun i ↦ (θ i : 𝕜)) Uᴴ v v
    rw [conjTranspose_conjTranspose] at hform
    rw [hform, star_dotProduct_diagonal_mulVec, map_sum]
    refine sum_nonpos fun i _ ↦ ?_
    rw [RCLike.re_ofReal_mul, RCLike.ofReal_re]
    by_cases hi : 0 < θ i
    · rw [← mulVecLin_apply, hW v hv i (by simpa using hi), norm_zero]
      simp
    · exact mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hi) (sq_nonneg _)
  rw [h.card_eigenvalues_eq_card_eigenvalues₀ (0 < ·)] at hle
  rw [finrank_fintype_fun_eq_card] at hdim
  omega

private theorem re_dotProduct_neg_eigenColumns (hG : G.IsHermitian)
    {c : {i // hG.eigenvalues i < 0} → 𝕜} (hc : c ≠ 0) :
    RCLike.re (star (hG.eigenColumns (hG.eigenvalues · < 0) *ᵥ c) ⬝ᵥ
      G *ᵥ (hG.eigenColumns (hG.eigenvalues · < 0) *ᵥ c)) < 0 := by
  rw [re_star_dotProduct_mulVec_eigenColumns]
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hc
  exact Finset.sum_neg' (fun j _ => mul_nonpos_of_nonpos_of_nonneg j.property.le (sq_nonneg _))
    ⟨i, Finset.mem_univ _,
      mul_neg_of_neg_of_pos i.property (pow_pos (norm_pos_iff.2 (by simpa using hi)) 2)⟩

/-- **Negative eigenvalues against nonnegative subspaces.** If the form of the Hermitian matrix
`G` is nonnegative on a subspace `W`, then the number of negative eigenvalues of `G` plus the
dimension of `W` is at most the size of `G`. -/
theorem card_neg_eigenvalues_add_finrank_le (hG : G.IsHermitian) {W : Submodule 𝕜 (ι → 𝕜)}
    (hW : ∀ v ∈ W, 0 ≤ RCLike.re (star v ⬝ᵥ G *ᵥ v)) :
    Fintype.card {i // hG.eigenvalues i < 0} + finrank 𝕜 W ≤ Fintype.card ι := by
  exact hG.card_add_finrank_le _ fun c hc hcW =>
    (hW _ hcW).not_gt (hG.re_dotProduct_neg_eigenColumns hc)

open Finset in
/-- **Eigenvalues below a bound against subspaces.** If the form of the Hermitian matrix `G` is at
most `θ` times the squared norm on a subspace `W`, then at least `dim W` of the sorted eigenvalues
of `G` are at most `θ`. -/
theorem finrank_le_card_eigenvalues₀_le (hG : G.IsHermitian) {θ : ℝ} {W : Submodule 𝕜 (ι → 𝕜)}
    (hW : ∀ v ∈ W, RCLike.re (star v ⬝ᵥ G *ᵥ v) ≤ θ * RCLike.re (star v ⬝ᵥ v)) :
    finrank 𝕜 W ≤ #{i | hG.eigenvalues₀ i ≤ θ} := by
  -- The form of `G - θ • 1` is nonpositive on `W`, and its eigenvalues are those of `G` minus `θ`.
  have hθ : (G + (-θ) • (1 : Matrix ι ι 𝕜)).IsHermitian := hG.add (isHermitian_one.smul (.all _))
  have h := hθ.card_pos_eigenvalues_add_finrank_le (W := W) fun v hv ↦ by
    have hv := hW v hv
    simp only [add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul, map_add,
      RCLike.real_smul_eq_coe_mul, RCLike.re_ofReal_mul]
    linarith
  rw [hθ.card_eigenvalues_eq_card_eigenvalues₀ (0 < ·), hG.eigenvalues₀_add_smul_one (-θ) hθ] at h
  have hsplit := card_filter_add_card_filter_not (s := univ) fun i ↦ hG.eigenvalues₀ i ≤ θ
  simp only [Pi.add_apply, ← sub_eq_add_neg, sub_pos] at h
  simp only [not_le, card_univ, Fintype.card_fin] at hsplit
  omega

open Finset in
/-- **Eigenvalues strictly below a bound against subspaces.** If the form of the Hermitian
matrix `G` is less than `θ` times the squared norm at every nonzero vector of a subspace `W`, then
at least `dim W` of the sorted eigenvalues of `G` are less than `θ`. -/
theorem finrank_le_card_eigenvalues₀_lt (hG : G.IsHermitian) {θ : ℝ} {W : Submodule 𝕜 (ι → 𝕜)}
    (hW : ∀ v ∈ W, v ≠ 0 → RCLike.re (star v ⬝ᵥ G *ᵥ v) < θ * RCLike.re (star v ⬝ᵥ v)) :
    finrank 𝕜 W ≤ #{i | hG.eigenvalues₀ i < θ} := by
  -- On the span of the eigenvectors with eigenvalue at least `θ`, the form is at least `θ` times
  -- the squared norm, so this span meets `W` only in `0`.
  have h := hG.card_add_finrank_le (fun i ↦ θ ≤ hG.eigenvalues i) (W := W) fun c hc hcW ↦ by
    have hpos := hG.re_star_dotProduct_eigenColumns (fun i ↦ θ ≤ hG.eigenvalues i) c
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hc
    refine (hW _ hcW fun h0 ↦ ?_).not_ge ?_
    · rw [h0, star_zero, zero_dotProduct, map_zero] at hpos
      exact (Finset.sum_pos' (fun j _ ↦ sq_nonneg ‖c j‖)
        ⟨i, mem_univ _, pow_pos (norm_pos_iff.2 hi) 2⟩).ne hpos
    · rw [re_star_dotProduct_mulVec_eigenColumns, hpos, mul_sum]
      exact sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right j.property (sq_nonneg _)
  rw [hG.card_eigenvalues_eq_card_eigenvalues₀ (θ ≤ ·)] at h
  have hsplit := card_filter_add_card_filter_not (s := univ) fun i ↦ hG.eigenvalues₀ i < θ
  simp only [not_lt, card_univ, Fintype.card_fin] at hsplit
  omega

open Finset in
/-- **Eigenvalues strictly above a bound against subspaces.** If the form of the Hermitian
matrix `G` is greater than `θ` times the squared norm at every nonzero vector of a subspace `W`,
then at least `dim W` of the sorted eigenvalues of `G` are greater than `θ`. -/
theorem finrank_le_card_lt_eigenvalues₀ (hG : G.IsHermitian) {θ : ℝ} {W : Submodule 𝕜 (ι → 𝕜)}
    (hW : ∀ v ∈ W, v ≠ 0 → θ * RCLike.re (star v ⬝ᵥ v) < RCLike.re (star v ⬝ᵥ G *ᵥ v)) :
    finrank 𝕜 W ≤ #{i | θ < hG.eigenvalues₀ i} := by
  -- Apply the previous bound to `-G`, whose sorted eigenvalues are those of `G` negated.
  refine (hG.neg.finrank_le_card_eigenvalues₀_lt (θ := -θ) (W := W) fun v hv hv₀ ↦ ?_).trans_eq ?_
  · rw [neg_mulVec, dotProduct_neg, map_neg]
    linarith [hW v hv hv₀]
  · exact card_equiv Fin.revPerm fun i ↦ by simp [hG.eigenvalues₀_neg]

/-- The eigenvectors of `G` with index satisfying `P` are eigenvectors: `G` acts on their
coordinates by the eigenvalues. -/
private theorem mul_eigenColumns (hG : G.IsHermitian) (P : ι → Prop) [DecidablePred P] :
    G * hG.eigenColumns P =
      hG.eigenColumns P * diagonal fun i : {i // P i} ↦ (hG.eigenvalues i.val : 𝕜) := by
  -- `G U = U (Uᴴ G U)` is `U` times the diagonal matrix of eigenvalues, as `U` is unitary.
  have hU : G * (hG.eigenvectorUnitary : Matrix ι ι 𝕜) =
      (hG.eigenvectorUnitary : Matrix ι ι 𝕜) * diagonal (RCLike.ofReal ∘ hG.eigenvalues) := by
    have h := hG.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at h
    rw [← h, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Unitary.mul_star_self_of_mem hG.eigenvectorUnitary.property, Matrix.one_mul]
  calc G * hG.eigenColumns P = (G * hG.eigenvectorUnitary).submatrix id Subtype.val := by
        rw [submatrix_mul _ _ _ _ _ Function.bijective_id, submatrix_id_id]
    _ = _ := by
        rw [hU]
        ext k j
        simp only [submatrix_apply, mul_diagonal, Function.comp_apply, id]

/-- A combination of eigenvectors of `G` whose eigenvalues are at least `θ`, on which the form of
`G` is at most `θ` times the squared norm, is an eigenvector of `G` for `θ`. -/
private theorem eigenColumns_mulVec_mem_eigenspace (hG : G.IsHermitian) {θ : ℝ}
    (c : {i // θ ≤ hG.eigenvalues i} → 𝕜)
    (hc : RCLike.re (star (hG.eigenColumns _ *ᵥ c) ⬝ᵥ G *ᵥ (hG.eigenColumns _ *ᵥ c)) ≤
      θ * RCLike.re (star (hG.eigenColumns _ *ᵥ c) ⬝ᵥ hG.eigenColumns _ *ᵥ c)) :
    hG.eigenColumns _ *ᵥ c ∈ Module.End.eigenspace (toLin' G) (θ : 𝕜) := by
  rw [re_star_dotProduct_mulVec_eigenColumns, re_star_dotProduct_eigenColumns, Finset.mul_sum,
    ← sub_nonpos, ← Finset.sum_sub_distrib] at hc
  -- Every term `(λᵢ - θ) ‖cᵢ‖²` is nonnegative and their sum is not positive, so each vanishes.
  have hterm (i : {i // θ ≤ hG.eigenvalues i}) : (hG.eigenvalues i - θ) * ‖c i‖ ^ 2 = 0 := by
    have hnn (j : {i // θ ≤ hG.eigenvalues i}) : 0 ≤ (hG.eigenvalues j - θ) * ‖c j‖ ^ 2 :=
      mul_nonneg (sub_nonneg.2 j.property) (sq_nonneg _)
    refine (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hnn j).1 ?_ i (Finset.mem_univ _)
    refine le_antisymm (le_of_eq_of_le (Finset.sum_congr rfl fun j _ ↦ ?_) hc)
      (Finset.sum_nonneg fun j _ ↦ hnn j)
    ring
  -- The columns are eigenvectors, so `G` acts on the coordinates by the eigenvalues.
  rw [Module.End.mem_eigenspace_iff, toLin'_apply', mulVecLin_apply, mulVec_mulVec,
    hG.mul_eigenColumns, ← mulVec_mulVec, ← mulVec_smul]
  congr 1
  ext i
  rw [mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
  rcases mul_eq_zero.1 (hterm i) with h | h
  · rw [sub_eq_zero.1 h]
  · rw [norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h), mul_zero, mul_zero]

open Finset in
/-- **Eigenvalues below a bound and the eigenspace.** If the form of the Hermitian matrix `G` is
at most `θ` times the squared norm on a subspace `W`, then the dimension of `W` is at most the
number of sorted eigenvalues of `G` less than `θ` plus the dimension of the part of `W` in the
eigenspace of `θ`. -/
theorem finrank_le_card_eigenvalues₀_lt_add_finrank_inf_eigenspace (hG : G.IsHermitian)
    {θ : ℝ} {W : Submodule 𝕜 (ι → 𝕜)}
    (hW : ∀ v ∈ W, RCLike.re (star v ⬝ᵥ G *ᵥ v) ≤ θ * RCLike.re (star v ⬝ᵥ v)) :
    finrank 𝕜 W ≤ #{i | hG.eigenvalues₀ i < θ} +
      finrank 𝕜 ↥(W ⊓ Module.End.eigenspace (toLin' G) (θ : 𝕜)) := by
  -- The span `U` of the eigenvectors with eigenvalue at least `θ` meets `W` inside the
  -- eigenspace of `θ`, and `dim W + dim U ≤ size + dim (W ⊓ U)`.
  set U := LinearMap.range (hG.eigenColumns fun i ↦ θ ≤ hG.eigenvalues i).mulVecLin
  have hsub : W ⊓ U ≤ W ⊓ Module.End.eigenspace (toLin' G) (θ : 𝕜) := by
    rintro _ ⟨hvW, c, rfl⟩
    exact ⟨hvW, hG.eigenColumns_mulVec_mem_eigenspace c (hW _ hvW)⟩
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq W U
  have hsup := Submodule.finrank_le (W ⊔ U)
  have hU : finrank 𝕜 U = _ := hG.finrank_range_eigenColumns fun i ↦ θ ≤ hG.eigenvalues i
  have hmono := Submodule.finrank_mono hsub
  rw [hG.card_eigenvalues_eq_card_eigenvalues₀ (θ ≤ ·)] at hU
  have hsplit := card_filter_add_card_filter_not (s := univ) fun i ↦ hG.eigenvalues₀ i < θ
  simp only [not_lt, card_univ, Fintype.card_fin] at hsplit
  rw [finrank_fintype_fun_eq_card] at hsup
  omega

/-- **The sign of the determinant of a Hermitian matrix.** If the form of the Hermitian matrix
`G` is nonpositive on a subspace `W` and nonnegative on a subspace `W'`, and the dimensions of
`W` and `W'` add up to at least the size of `G`, then `(-1) ^ dim W * det G ≥ 0`: either `G` is
singular, or exactly `dim W` of its eigenvalues are negative. -/
theorem neg_one_pow_finrank_mul_re_det_nonneg (hG : G.IsHermitian) {W W' : Submodule 𝕜 (ι → 𝕜)}
    (hW : ∀ v ∈ W, RCLike.re (star v ⬝ᵥ G *ᵥ v) ≤ 0)
    (hW' : ∀ v ∈ W', 0 ≤ RCLike.re (star v ⬝ᵥ G *ᵥ v))
    (h : Fintype.card ι ≤ finrank 𝕜 W + finrank 𝕜 W') :
    0 ≤ (-1) ^ finrank 𝕜 W * RCLike.re G.det := by
  rw [hG.det_eq_prod_eigenvalues, ← RCLike.ofReal_prod, RCLike.ofReal_re]
  by_cases h0 : ∃ i, hG.eigenvalues i = 0
  · obtain ⟨i, hi⟩ := h0
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hi, mul_zero]
  push Not at h0
  -- With no zero eigenvalue, the indices split into those of negative and positive eigenvalues.
  have h_split : Fintype.card {i // hG.eigenvalues i < 0} +
      Fintype.card {i // 0 < hG.eigenvalues i} = Fintype.card ι := by
    have e : {i // 0 < hG.eigenvalues i} ≃ {i // ¬hG.eigenvalues i < 0} :=
      Equiv.subtypeEquivRight fun i =>
        ⟨fun hi => not_lt.2 hi.le, fun hi => lt_of_le_of_ne (not_lt.1 hi) (h0 i).symm⟩
    rw [Fintype.card_congr e, Fintype.card_subtype_compl]
    have := Fintype.card_subtype_le fun i => hG.eigenvalues i < 0
    omega
  have h_neg : Fintype.card {i // hG.eigenvalues i < 0} = finrank 𝕜 W := by
    have := hG.card_pos_eigenvalues_add_finrank_le hW
    have := hG.card_neg_eigenvalues_add_finrank_le hW'
    omega
  rw [← h_neg, Fintype.card_subtype, ← Finset.prod_filter_mul_prod_filter_not Finset.univ
    (fun i => hG.eigenvalues i < 0), ← mul_assoc, ← Finset.prod_neg]
  exact mul_nonneg
    (Finset.prod_nonneg fun i hi => neg_nonneg.2 (Finset.mem_filter.1 hi).2.le)
    (Finset.prod_nonneg fun i hi => not_lt.1 (Finset.mem_filter.1 hi).2)

open Finset in
/-- A Hermitian matrix has at most as many negative eigenvalues as its rank. -/
theorem card_neg_eigenvalues_le_rank (hG : G.IsHermitian) :
    #{i | hG.eigenvalues i < 0} ≤ G.rank := by
  rw [hG.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
  exact card_le_card (monotone_filter_right _ fun _ _ ↦ ne_of_lt)

section Comparison

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

open Finset in
/-- **Comparison of negative indices.** If the form of the Hermitian matrix `H` at every vector `v`
is at least the form of the Hermitian matrix `G` at `C v`, where `C` is a linear map, then `H` has
at most as many negative eigenvalues as `G`. The map `C` need not be injective. -/
theorem card_neg_eigenvalues_le_of_re_dotProduct_le {H : Matrix κ κ 𝕜} (hH : H.IsHermitian)
    (hG : G.IsHermitian) (C : (κ → 𝕜) →ₗ[𝕜] ι → 𝕜)
    (h : ∀ v, RCLike.re (star (C v) ⬝ᵥ G *ᵥ C v) ≤ RCLike.re (star v ⬝ᵥ H *ᵥ v)) :
    #{i | hH.eigenvalues i < 0} ≤ #{i | hG.eigenvalues i < 0} := by
  -- `T` maps coordinates in the negative eigenvectors of `H` to vectors where `G` is negative
  let T := C ∘ₗ (hH.eigenColumns (hH.eigenvalues · < 0)).mulVecLin
  have hneg (c) (hc : c ≠ 0) : RCLike.re (star (T c) ⬝ᵥ G *ᵥ T c) < 0 := by
    exact (h _).trans_lt (hH.re_dotProduct_neg_eigenColumns hc)
  have hT : Function.Injective T := LinearMap.ker_eq_bot.1 <| LinearMap.ker_eq_bot'.2 fun c hc ↦ by
    by_contra h0
    simpa [hc] using hneg c h0
  have hW := hG.finrank_le_card_eigenvalues₀_lt (θ := 0) (W := LinearMap.range T) <| by
    rintro _ ⟨c, rfl⟩ hc
    simpa using hneg c fun h0 ↦ hc (by rw [h0, map_zero])
  rw [LinearMap.finrank_range_of_inj hT, finrank_fintype_fun_eq_card,
    ← hG.card_eigenvalues_eq_card_eigenvalues₀ (· < 0)] at hW
  simpa only [Fintype.card_subtype] using hW

open Finset in
/-- **Sylvester's law of inertia** for the negative index: for an invertible matrix `B`, the
Hermitian matrices `Bᴴ * G * B` and `G` have the same number of negative eigenvalues. -/
theorem card_neg_eigenvalues_conjTranspose_mul_mul (hG : G.IsHermitian) {B : Matrix ι ι 𝕜}
    (hB : IsUnit B) :
    #{i | (isHermitian_conjTranspose_mul_mul B hG).eigenvalues i < 0} =
      #{i | hG.eigenvalues i < 0} := by
  have hform (v : ι → 𝕜) :
      star (B *ᵥ v) ⬝ᵥ G *ᵥ (B *ᵥ v) = star v ⬝ᵥ (Bᴴ * G * B) *ᵥ v :=
    (star_dotProduct_conjTranspose_mul_mul_mulVec B G B v v).symm
  refine le_antisymm (card_neg_eigenvalues_le_of_re_dotProduct_le _ hG B.mulVecLin fun v ↦ ?_)
    (card_neg_eigenvalues_le_of_re_dotProduct_le hG _ B⁻¹.mulVecLin fun v ↦ ?_)
  · rw [mulVecLin_apply, hform]
  · rw [mulVecLin_apply, ← hform, mulVec_mulVec, B.mul_nonsing_inv ((isUnit_iff_isUnit_det B).1 hB),
      one_mulVec]

open Finset in
/-- Adding an identity block to a real symmetric matrix preserves its negative index. -/
theorem card_neg_eigenvalues_extendByOne {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (f : ι ↪ κ) :
    #{i | (isHermitian_iff_isSymm.2 ((isHermitian_iff_isSymm.1 hM).extendByOne
      (f := f))).eigenvalues i < 0} = #{i | hM.eigenvalues i < 0} := by
  have hE : (extendByOne f M).IsHermitian :=
    isHermitian_iff_isSymm.2 (isHermitian_iff_isSymm.1 hM).extendByOne
  refine le_antisymm
    (hE.card_neg_eigenvalues_le_of_re_dotProduct_le hM (LinearMap.funLeft ℝ ℝ f) fun v ↦ ?_)
    (hM.card_neg_eigenvalues_le_of_re_dotProduct_le hE
      (Function.ExtendByZero.linearMap ℝ ℝ f) fun w ↦ ?_)
  · have hd : (0 : κ → ℝ) ≤ (Set.range f)ᶜ.indicator 1 := by
      intro x
      simp [Set.indicator_apply]
      split <;> simp
    simp only [star_trivial, RCLike.re_to_real, dotProduct_extendByOne_mulVec]
    exact le_add_of_nonneg_right (by
      simpa only [star_trivial] using (PosSemidef.diagonal hd).dotProduct_mulVec_nonneg v)
  · have h := star_dotProduct_submatrix_mulVec f.injective (extendByOne f M) w
    rw [submatrix_extendByOne] at h
    exact (congrArg RCLike.re h.symm).le

end Comparison

open Finset in
/-- A negative value of the Hermitian form guarantees a negative eigenvalue. -/
theorem one_le_card_neg_eigenvalues_of_re_dotProduct_neg (hG : G.IsHermitian) {x : ι → 𝕜}
    (hx : RCLike.re (star x ⬝ᵥ G *ᵥ x) < 0) : 1 ≤ #{i | hG.eigenvalues i < 0} := by
  by_contra h
  simp only [not_le, Nat.lt_one_iff, card_eq_zero, filter_eq_empty_iff, mem_univ, not_lt,
    true_imp_iff] at h
  have hpos := hG.posSemidef_iff_eigenvalues_nonneg.2 fun i ↦ by simpa using h (x := i)
  exact hx.not_ge (hpos.re_dotProduct_nonneg x)

open Finset in
open scoped ComplexOrder in
/-- A Hermitian matrix with a negative diagonal entry has a negative eigenvalue. -/
theorem one_le_card_neg_eigenvalues_of_diag_neg (hG : G.IsHermitian) {v : ι} (hv : G v v < 0) :
    1 ≤ #{i | hG.eigenvalues i < 0} := by
  apply hG.one_le_card_neg_eigenvalues_of_re_dotProduct_neg (x := Pi.single v 1)
  simpa [Pi.star_single, single_dotProduct, mulVec_single] using (RCLike.neg_iff.mp hv).1

open Finset in
/-- The dimension of a subspace on which the Hermitian form is positive definite is bounded
by the number of positive eigenvalues. -/
theorem finrank_le_card_pos_eigenvalues (hG : G.IsHermitian) {W : Submodule 𝕜 (ι → 𝕜)}
    (hW : ∀ x ∈ W, x ≠ 0 → 0 < RCLike.re (star x ⬝ᵥ G *ᵥ x)) :
    finrank 𝕜 W ≤ #{i | 0 < hG.eigenvalues i} := by
  have h := hG.finrank_le_card_lt_eigenvalues₀ (θ := 0) (W := W)
    fun x hx hx0 ↦ by simpa using hW x hx hx0
  rwa [← hG.card_eigenvalues_eq_card_eigenvalues₀ (0 < ·), Fintype.card_subtype] at h

open Finset in
/-- **Codimension one.** If the form of the Hermitian matrix `G` is positive at the nonzero
vectors that vanish at the coordinate `v`, then at most one eigenvalue of `G` is not positive. -/
theorem card_le_card_pos_eigenvalues_add_one (hG : G.IsHermitian) (v : ι)
    (h : ∀ x : ι → 𝕜, x v = 0 → x ≠ 0 → 0 < RCLike.re (star x ⬝ᵥ G *ᵥ x)) :
    Fintype.card ι ≤ #{i | 0 < hG.eigenvalues i} + 1 := by
  let p : (ι → 𝕜) →ₗ[𝕜] 𝕜 := LinearMap.proj v
  have hW := hG.finrank_le_card_pos_eigenvalues (W := LinearMap.ker p) fun x hx ↦
    h x (by simpa [p] using hx)
  have hp : p ≠ 0 := LinearMap.ne_zero_of_surjective (LinearMap.proj_surjective v)
  simpa only [Module.Dual.finrank_ker_add_one_of_ne_zero hp, finrank_fintype_fun_eq_card] using
    Nat.add_le_add_right hW 1

open Finset in
/-- The number of eigenvalues satisfying `p` in a block diagonal Hermitian matrix is the sum
of the corresponding counts for its two blocks. -/
theorem card_eigenvalues_fromBlocks {κ : Type*} [Fintype κ] [DecidableEq κ]
    {A : Matrix ι ι 𝕜} {B : Matrix κ κ 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (p : ℝ → Prop) [DecidablePred p] :
    #{i | p ((hA.fromBlocks (B := 0) (C := 0) (by simp) hB).eigenvalues i)} =
      #{i | p (hA.eigenvalues i)} + #{i | p (hB.eigenvalues i)} := by
  have hM : (Matrix.fromBlocks A 0 0 B).IsHermitian := .fromBlocks hA (by simp) hB
  have h := congrArg Polynomial.roots (charpoly_fromBlocks_zero₁₂ (M₁₁ := A) (M₂₁ := 0) (M₂₂ := B))
  rw [Polynomial.roots_mul (mul_ne_zero A.charpoly_monic.ne_zero B.charpoly_monic.ne_zero),
    hM.roots_charpoly_eq_eigenvalues, hA.roots_charpoly_eq_eigenvalues,
    hB.roots_charpoly_eq_eigenvalues] at h
  simpa [Multiset.countP_map, Function.comp_def, ← filter_val] using
    congrArg (fun s : Multiset 𝕜 ↦ (s.map RCLike.re).countP p) h

end Matrix.IsHermitian

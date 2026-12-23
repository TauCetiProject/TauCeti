/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.EckartYoung
public import TauCeti.LinearAlgebra.Tensor.TensorTrain.Basic
import TauCeti.LinearAlgebra.Matrix.StarProjection.Basic

/-!
# TT-SVD truncation of tensors

For frames `U k` with `r k` columns, indexed by the row modes of the inner cuts `0 < k < d` of a
tensor `T : (∀ i, Fin (n i)) → 𝕜` of order `d`, the TT-SVD truncation `TauCeti.ttTruncate U T`
applies the projections `U k * (U k)ᴴ` on the row side of the cuts `k = d - 1, …, 1`, in this
order, the cut `d - 1` first.

Over a field with a star operation and whatever the frames, the truncation is a tensor train with
bond dimensions `r` when `d ≥ 1` and the end ranks are trivial
(`TauCeti.hasTensorTrain_ttTruncate`): the projection at the cut `k` bounds the rank of the
unfolding at the cut `k` by `r k`, and the projections applied after it act on row modes of the
cut `k` only, by left multiplication (`TauCeti.exists_cutUnfold_cutApply_eq_mul`), which does not
raise that rank.

Over `ℝ` or `ℂ`, a star projection `P` at the cut `k` satisfies
`‖T - P W‖² ≤ ‖T - P T‖² + ‖T - W‖²` (`TauCeti.sqDist_cutApply_le`), so when every `U k * (U k)ᴴ`
is a star projection, for instance for frames with orthonormal columns, the squared error of the
truncation is at most the sum over the inner cuts of the errors of the single projections
(`TauCeti.sqDist_ttTruncate_le_sum`). When the columns of `U k` are orthonormal leading left
singular vectors of the unfolding `T_[k]` at the cut `k`, each of these errors is the squared
tail of the singular values of `T_[k]` (`TauCeti.sqDist_cutApply_mul_conjTranspose_eq_tailSq`),
which gives the error bound of the TT-SVD, `TauCeti.sqDist_ttTruncate_le`. By the
Eckart–Young–Mirsky theorem each tail is at most the squared distance from `T` to any tensor
train with bond dimensions `r`, so for `d ≥ 1` the TT-SVD is quasi-optimal with the factor
`d - 1` (`TauCeti.ttTruncate_quasi_optimal`).

## Main definitions

* `TauCeti.ttTruncate U T`: the projections `U k * (U k)ᴴ` applied at the inner cuts
  `k = d - 1, …, 1`; `TauCeti.ttTruncate_of_le_one`: with at most one mode it is `T`.

## Main results

* `TauCeti.hasTensorTrain_ttTruncate`: the truncation is a tensor train with bond dimensions `r`.
* `TauCeti.sqDist_cutApply_le`: `‖T - P W‖² ≤ ‖T - P T‖² + ‖T - W‖²` for a star projection `P`
  at a cut.
* `TauCeti.sqDist_ttTruncate_le_sum`: the squared error of the truncation is at most the sum of
  the squared errors of the single projections.
* `TauCeti.sqDist_cutApply_mul_conjTranspose_eq_tailSq`: the error of the projection onto
  leading left singular vectors of the unfolding at a cut is the squared tail of its singular
  values.
* `TauCeti.sqDist_ttTruncate_le`: the TT-SVD error bound
  `‖T - ttTruncate U T‖² ≤ ∑_{0 < k < d} ∑_{i ≥ r k} σᵢ(T_[k])²`.
* `TauCeti.tailSq_cutUnfold_le_sqDist`: Eckart–Young at a cut.
* `TauCeti.ttTruncate_quasi_optimal`: for `d ≥ 1`, the squared error of the TT-SVD is at most
  `d - 1` times the squared distance from `T` to any tensor train with bond dimensions `r`.

## References

* W. Hackbusch, *Tensor Spaces and Numerical Tensor Calculus*, Springer Series in Computational
  Mathematics 42, Springer, 2012: Theorem 11.58, (11.60) and (11.61), p. 357, and §12.2.7,
  p. 379.
-/

public section

open Finset Matrix
open scoped Matrix.Norms.Frobenius

namespace TauCeti

variable {𝕜 : Type*} {d : ℕ} {n : Fin d → ℕ}

/-- The TT-SVD truncation: the projections `U k * (U k)ᴴ` on the row side of the inner cuts
`0 < k < d`, applied in the order `k = d - 1, …, 1`, the cut `d - 1` first. For `d ≤ 1` there is
no inner cut and the truncation is `T`. -/
def ttTruncate [NonUnitalNonAssocSemiring 𝕜] [Star 𝕜] {r : Fin (d + 1) → ℕ}
    (U : ∀ k : Fin (d + 1), Matrix (∀ j : {j : Fin d // j.val < k.val}, Fin (n j.val))
      (Fin (r k)) 𝕜) (T : (∀ i, Fin (n i)) → 𝕜) : (∀ i, Fin (n i)) → 𝕜 :=
  ((List.finRange (d + 1)).filter fun k ↦ 0 < k.val ∧ k.val < d).foldr
    (fun k S ↦ cutApply S k.val (U k * (U k)ᴴ)) T

/-- Unfolding `ttTruncate`. -/
theorem ttTruncate_def [NonUnitalNonAssocSemiring 𝕜] [Star 𝕜] {r : Fin (d + 1) → ℕ}
    (U : ∀ k : Fin (d + 1), Matrix (∀ j : {j : Fin d // j.val < k.val}, Fin (n j.val))
      (Fin (r k)) 𝕜) (T : (∀ i, Fin (n i)) → 𝕜) :
    ttTruncate U T = ((List.finRange (d + 1)).filter fun k ↦ 0 < k.val ∧ k.val < d).foldr
      (fun k S ↦ cutApply S k.val (U k * (U k)ᴴ)) T :=
  (rfl)

/-- With at most one mode there is no inner cut, and the TT-SVD truncation of `T` is `T`. -/
theorem ttTruncate_of_le_one [NonUnitalNonAssocSemiring 𝕜] [Star 𝕜] {r : Fin (d + 1) → ℕ}
    (h : d ≤ 1)
    (U : ∀ k : Fin (d + 1), Matrix (∀ j : {j : Fin d // j.val < k.val}, Fin (n j.val))
      (Fin (r k)) 𝕜) (T : (∀ i, Fin (n i)) → 𝕜) : ttTruncate U T = T := by
  rw [ttTruncate_def, List.filter_eq_nil_iff.2 fun k _ ↦ by simp only [decide_eq_true_eq]; omega,
    List.foldr_nil]

/-- **The TT-SVD truncation is a tensor train.** For any frames `U k` with `r k` columns, at least
one mode and trivial end ranks, `ttTruncate U T` has a tensor train with bond dimensions `r`. -/
theorem hasTensorTrain_ttTruncate [Field 𝕜] [Star 𝕜] {r : Fin (d + 1) → ℕ} (h : 0 < d)
    (h₀ : r 0 = 1) (hd : r (Fin.last d) = 1)
    (U : ∀ k : Fin (d + 1), Matrix (∀ j : {j : Fin d // j.val < k.val}, Fin (n j.val))
      (Fin (r k)) 𝕜) (T : (∀ i, Fin (n i)) → 𝕜) :
    HasTensorTrain (ttTruncate U T) r := by
  classical
  -- Along a list of increasing cuts, every cut of the list has rank at most `r k` at the end.
  have key (L : List (Fin (d + 1))) (hL : L.Pairwise (· < ·)) (X : (∀ i, Fin (n i)) → 𝕜) :
      ∀ k ∈ L, (cutUnfold (L.foldr (fun k S ↦ cutApply S k.val (U k * (U k)ᴴ)) X) k.val).rank ≤
        r k := by
    induction L with
    | nil => simp
    | cons a L ih =>
      rw [List.pairwise_cons] at hL
      intro k hk
      rw [List.foldr_cons]
      rcases List.mem_cons.1 hk with rfl | hk
      · rw [cutUnfold_cutApply, Matrix.mul_assoc]
        exact (rank_mul_le_left _ _).trans ((rank_le_card_width _).trans (Fintype.card_fin _).le)
      · obtain ⟨N, hN⟩ := exists_cutUnfold_cutApply_eq_mul
          (L.foldr (fun k S ↦ cutApply S k.val (U k * (U k)ᴴ)) X) (hL.1 k hk).le
          (U a * (U a)ᴴ)
        rw [hN]
        exact (rank_mul_le_right _ _).trans (ih hL.2 k hk)
  exact (hasTensorTrain_iff_cutRank_le _ r h h₀ hd).2 fun k hk₀ hkd ↦
    key _ ((List.pairwise_lt_finRange (d + 1)).filter _) T k
      (List.mem_filter.2 ⟨List.mem_finRange k, by simp [hk₀, hkd]⟩)

/-- A sum over the list of inner cuts is the sum over the finite set of inner cuts. -/
private theorem sum_map_filter_finRange (g : Fin (d + 1) → ℝ) :
    (((List.finRange (d + 1)).filter fun k ↦ 0 < k.val ∧ k.val < d).map g).sum =
      ∑ k : Fin (d + 1) with 0 < k.val ∧ k.val < d, g k := by
  classical
  rw [← List.sum_toFinset g ((List.nodup_finRange _).filter _)]
  congr 1
  ext k
  simp

variable [RCLike 𝕜]

/-- A star projection `P` acting on the row side of the cut `k`: the squared distance from `T` to
`P W` is at most the squared distance from `T` to `P T` plus the squared distance from `T` to
`W`. -/
theorem sqDist_cutApply_le (k : ℕ)
    {P : Matrix (∀ j : {j : Fin d // j.val < k}, Fin (n j.val))
      (∀ j : {j : Fin d // j.val < k}, Fin (n j.val)) 𝕜}
    (hP : IsStarProjection P) (T W : (∀ i, Fin (n i)) → 𝕜) :
    sqDist T (cutApply W k P) ≤ sqDist T (cutApply T k P) + sqDist T W := by
  simp only [sqDist_eq_frobenius_norm_cutUnfold_sub_sq _ _ k, cutUnfold_cutApply]
  exact hP.frobenius_norm_sub_mul_sq_le _ _

/-- **The error of successive projections at the cuts.** If `U k * (U k)ᴴ` is a star projection
at every inner cut, for instance for frames `U k` with orthonormal columns, the squared distance
from `T` to its TT-SVD truncation is at most the sum over the inner cuts `k` of the squared
distances from `T` to its projection at the cut `k` alone. -/
theorem sqDist_ttTruncate_le_sum {r : Fin (d + 1) → ℕ}
    (U : ∀ k : Fin (d + 1), Matrix (∀ j : {j : Fin d // j.val < k.val}, Fin (n j.val))
      (Fin (r k)) 𝕜) (T : (∀ i, Fin (n i)) → 𝕜)
    (hP : ∀ k : Fin (d + 1), 0 < k.val → k.val < d → IsStarProjection (U k * (U k)ᴴ)) :
    sqDist T (ttTruncate U T) ≤
      ∑ k : Fin (d + 1) with 0 < k.val ∧ k.val < d,
        sqDist T (cutApply T k.val (U k * (U k)ᴴ)) := by
  classical
  have key (L : List (Fin (d + 1))) (hL : ∀ k ∈ L, 0 < k.val ∧ k.val < d) :
      sqDist T (L.foldr (fun k S ↦ cutApply S k.val (U k * (U k)ᴴ)) T) ≤
        (L.map fun k ↦ sqDist T (cutApply T k.val (U k * (U k)ᴴ))).sum := by
    induction L with
    | nil => simp
    | cons a L ih =>
      have ha := hL a List.mem_cons_self
      rw [List.foldr_cons, List.map_cons, List.sum_cons]
      exact (sqDist_cutApply_le _ (hP a ha.1 ha.2) T _).trans
        (add_le_add le_rfl (ih fun k hk ↦ hL k (List.mem_cons_of_mem a hk)))
  exact (key _ fun k hk ↦ by simpa using (List.mem_filter.1 hk).2).trans_eq
    (sum_map_filter_finRange _)

/-- If the columns of `U` are orthonormal and are eigenvectors of `T_[k] T_[k]ᴴ` for the first
`r` squared singular values of the unfolding `T_[k]` at the cut `k`, then the squared distance
from `T` to its projection `U * Uᴴ` at the cut `k` is the squared tail `∑_{i ≥ r} σᵢ(T_[k])²`. -/
theorem sqDist_cutApply_mul_conjTranspose_eq_tailSq (T : (∀ i, Fin (n i)) → 𝕜) (k : ℕ) {r : ℕ}
    (U : Matrix (∀ j : {j : Fin d // j.val < k}, Fin (n j.val)) (Fin r) 𝕜) (hU : Uᴴ * U = 1)
    (hcut : cutUnfold T k * (cutUnfold T k)ᴴ * U =
      U * Matrix.diagonal fun i : Fin r ↦
        (((toEuclideanLin (cutUnfold T k)).singularValues i ^ 2 : ℝ) : 𝕜)) :
    sqDist T (cutApply T k (U * Uᴴ)) = tailSq (cutUnfold T k) r := by
  rw [sqDist_eq_frobenius_norm_cutUnfold_sub_sq _ _ k, cutUnfold_cutApply]
  exact frobenius_norm_sub_mul_conjTranspose_mul_sq _ U hU hcut

/-- **The TT-SVD error** (Hackbusch, Theorem 11.58, (11.61), with §12.2.7). If, for every inner
cut `0 < k < d`, the columns of `U k` are orthonormal and are eigenvectors of `T_[k] T_[k]ᴴ` for
the first `r k` squared singular values of the unfolding `T_[k]` at the cut `k`, then
`‖T - ttTruncate U T‖² ≤ ∑_{0 < k < d} ∑_{i ≥ r k} σᵢ(T_[k])²`. -/
theorem sqDist_ttTruncate_le {r : Fin (d + 1) → ℕ}
    (U : ∀ k : Fin (d + 1), Matrix (∀ j : {j : Fin d // j.val < k.val}, Fin (n j.val))
      (Fin (r k)) 𝕜) (T : (∀ i, Fin (n i)) → 𝕜)
    (hU : ∀ k : Fin (d + 1), 0 < k.val → k.val < d → (U k)ᴴ * U k = 1)
    (hcut : ∀ k : Fin (d + 1), 0 < k.val → k.val < d →
      cutUnfold T k.val * (cutUnfold T k.val)ᴴ * U k = U k * Matrix.diagonal (fun i : Fin (r k) ↦
        (((toEuclideanLin (cutUnfold T k.val)).singularValues i ^ 2 : ℝ) : 𝕜))) :
    sqDist T (ttTruncate U T) ≤
      ∑ k : Fin (d + 1) with 0 < k.val ∧ k.val < d, tailSq (cutUnfold T k.val) (r k) :=
  (sqDist_ttTruncate_le_sum U T fun k hk₀ hkd ↦
    (U k).isStarProjection_mul_conjTranspose_of_conjTranspose_mul_self_eq_one
      (hU k hk₀ hkd)).trans_eq <| sum_congr rfl fun k hk ↦ by
    obtain ⟨hk₀, hkd⟩ := (mem_filter.1 hk).2
    exact sqDist_cutApply_mul_conjTranspose_eq_tailSq T k.val (U k) (hU k hk₀ hkd)
      (hcut k hk₀ hkd)

/-- **Eckart–Young at a cut.** For every tensor `w` whose unfolding at the cut `k` has rank at
most `r`, the squared tail `∑_{i ≥ r} σᵢ(T_[k])²` of the singular values of the unfolding of `T`
at the cut `k` is at most the squared distance from `T` to `w`. -/
theorem tailSq_cutUnfold_le_sqDist (T w : (∀ i, Fin (n i)) → 𝕜) (k : ℕ) {r : ℕ}
    (hw : (cutUnfold w k).rank ≤ r) : tailSq (cutUnfold T k) r ≤ sqDist T w := by
  rw [sqDist_eq_frobenius_norm_cutUnfold_sub_sq T w k]
  exact (isLeast_rankApproximation_frobenius_sq _ _).2 ⟨_, hw, rfl⟩

/-- **Quasi-optimality of the TT-SVD** (Hackbusch, §12.2.7). Under the hypotheses of
`TauCeti.sqDist_ttTruncate_le` and for at least one mode, the squared error of the TT-SVD is at
most `d - 1` times the squared distance from `T` to any tensor `w` with a tensor train with bond
dimensions `r`. -/
theorem ttTruncate_quasi_optimal {r : Fin (d + 1) → ℕ} (h : 0 < d)
    (U : ∀ k : Fin (d + 1), Matrix (∀ j : {j : Fin d // j.val < k.val}, Fin (n j.val))
      (Fin (r k)) 𝕜) (T : (∀ i, Fin (n i)) → 𝕜)
    (hU : ∀ k : Fin (d + 1), 0 < k.val → k.val < d → (U k)ᴴ * U k = 1)
    (hcut : ∀ k : Fin (d + 1), 0 < k.val → k.val < d →
      cutUnfold T k.val * (cutUnfold T k.val)ᴴ * U k = U k * Matrix.diagonal (fun i : Fin (r k) ↦
        (((toEuclideanLin (cutUnfold T k.val)).singularValues i ^ 2 : ℝ) : 𝕜)))
    (w : (∀ i, Fin (n i)) → 𝕜) (hw : HasTensorTrain w r) :
    sqDist T (ttTruncate U T) ≤ ((d : ℝ) - 1) * sqDist T w := by
  -- There are at most `d - 1` inner cuts.
  have hcard : (#{k : Fin (d + 1) | 0 < k.val ∧ k.val < d} : ℝ) ≤ (d : ℝ) - 1 := by
    have : #{k : Fin (d + 1) | 0 < k.val ∧ k.val < d} ≤ #(Ioo 0 d) :=
      card_le_card_of_injOn (fun k ↦ k.val) (fun k hk ↦ by simpa using (mem_filter.1 hk).2)
        (Fin.val_injective.injOn)
    rw [Nat.card_Ioo, Nat.sub_zero] at this
    exact (Nat.cast_le.2 this).trans_eq (Nat.cast_pred h)
  calc sqDist T (ttTruncate U T)
      ≤ ∑ k : Fin (d + 1) with 0 < k.val ∧ k.val < d, tailSq (cutUnfold T k.val) (r k) :=
        sqDist_ttTruncate_le U T hU hcut
    _ ≤ ∑ _k ∈ univ.filter fun k : Fin (d + 1) ↦ 0 < k.val ∧ k.val < d, sqDist T w :=
        sum_le_sum fun k _ ↦ tailSq_cutUnfold_le_sqDist T w k.val (hw.rank_cutUnfold_le k)
    _ ≤ ((d : ℝ) - 1) * sqDist T w := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hcard (sqDist_nonneg T w)

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Tensor.Tucker
import Mathlib.Algebra.BigOperators.Fin
import TauCeti.LinearAlgebra.Matrix.Rank.Closed
import TauCeti.LinearAlgebra.Matrix.Rank.Factorization

/-!
# The tensor-train format

A tensor of order `d` with dimensions `n : Fin d → ℕ` is a function
`T : (∀ i, Fin (n i)) → F`. Its unfolding `cutUnfold T k` at the cut `k` is the matrix with rows
indexed by the modes `0, …, k - 1` and columns by the others, and `cutApply T k M` applies a
matrix `M` on its row side. The tensor has a tensor train with bond dimensions
`r : Fin (d + 1) → ℕ`, `HasTensorTrain T r`, when `r 0 = r d = 1` and there are cores
`G j : Fin (r j) → Fin (r (j + 1)) → Fin (n j) → F` with
`T i = ∑ b, ∏ j, G j (b j) (b (j + 1)) (i j)`, the sum running over all bond indices `b`; in
matrix form, `T i` is the product of the `r j × r (j + 1)` matrices `G j (·) (·) (i j)`.

Summing a tensor train over all bonds but the bond at `k` factors its unfolding at the cut `k`
through `F ^ r k`, so the unfolding has rank at most `r k`
(`TauCeti.HasTensorTrain.rank_cutUnfold_le`). Conversely, over a field, if every inner cut
unfolding of `T` has rank at most `r k`, then `T` has a tensor train with bond dimensions `r`
(`TauCeti.hasTensorTrain_iff_cutRank_le`, for `d ≥ 1` and trivial end ranks): at each cut `k`
choose `r k` combinations of the columns of the unfolding that span all of its columns, and let
the core `G k` express those at the cut `k + 1` through those at the cut `k`. Since rank is
lower semicontinuous, the format is then closed (`TauCeti.isClosed_setOf_hasTensorTrain`), and
over a proper normed field every tensor has a nearest tensor in the format for the squared
Frobenius distance `sqDist` (`TauCeti.exists_isMinOn_sqDist_hasTensorTrain`).

## Main definitions

* `TauCeti.cutUnfold`: the unfolding of a tensor at the cut between its first `k` modes and the
  others.
* `TauCeti.cutApply`: the action of a matrix on the row side of the cut `k`.
* `TauCeti.HasTensorTrain`: the tensor-train format with bond dimensions `r`, trivial at both
  ends.

## Main results

* `TauCeti.cutUnfold_injective`, `TauCeti.cutUnfold_cutApply`,
  `TauCeti.sqDist_eq_frobenius_norm_cutUnfold_sub_sq`: a tensor is determined by its unfolding at
  the cut `k`, on which `cutApply` is matrix multiplication and which preserves squared Frobenius
  distances.
* `TauCeti.cutApply_one`, `TauCeti.cutApply_cutApply`: `cutApply` is an action of the matrix
  monoid.
* `TauCeti.exists_cutUnfold_cutApply_eq_mul`: acting on the row side of a cut `j ≤ k` acts on
  the unfolding at the cut `k` by left multiplication.
* `TauCeti.HasTensorTrain.rank_cutUnfold_le`: the unfolding of a tensor train at the cut `k` has
  rank at most `r k`.
* `TauCeti.hasTensorTrain_iff_cutRank_le`: tensor-train ranks are cut ranks.
* `TauCeti.isClosed_setOf_hasTensorTrain`: the tensor-train format is closed.
* `TauCeti.exists_isMinOn_sqDist_hasTensorTrain`: every tensor has a best approximation in the
  tensor-train format.

The names and statements of `cutUnfold`, `HasTensorTrain` and `hasTensorTrain_iff_cutRank_le`
are adapted from B. Braams, `lean-NASC` (<https://github.com/bjbraams/lean-NASC>),
`NASC/LowRankApproximation`, which leaves the theorem as `sorry`. The proofs here are independent,
and the scalar factor of its tensor trains is dropped, so the characterization assumes `d ≥ 1`.

## References

* W. Hackbusch, *Tensor Spaces and Numerical Tensor Calculus*, Springer Series in Computational
  Mathematics 42, Springer, 2012: Definition 12.1, (12.4), and Theorem 12.2, p. 373.
* I. V. Oseledets, *Tensor-train decomposition*, SIAM J. Sci. Comput. 33 (2011), 2295–2317,
  Theorem 2.1.
-/

public section

open Finset Matrix
open scoped Matrix.Norms.Frobenius

namespace TauCeti

variable {d : ℕ} {n : Fin d → ℕ}

section CutUnfold

variable {F : Type*}

/-- The unfolding of a tensor `T` at the cut `k`: the matrix with rows indexed by the modes
`j < k` and columns by the modes `j ≥ k`, whose entry at `(a, b)` is `T` at the index that is `a`
on the first modes and `b` on the others. -/
def cutUnfold (T : (∀ i, Fin (n i)) → F) (k : ℕ) :
    Matrix (∀ j : {j : Fin d // j.val < k}, Fin (n j.val))
      (∀ j : {j : Fin d // k ≤ j.val}, Fin (n j.val)) F :=
  of fun a b ↦ T fun j ↦ if hj : j.val < k then a ⟨j, hj⟩ else b ⟨j, Nat.le_of_not_gt hj⟩

/-- Unfolding `cutUnfold`. -/
theorem cutUnfold_def (T : (∀ i, Fin (n i)) → F) (k : ℕ) :
    cutUnfold T k =
      of fun a b ↦ T fun j ↦ if hj : j.val < k then a ⟨j, hj⟩ else b ⟨j, Nat.le_of_not_gt hj⟩ :=
  (rfl)

/-- The entries of the unfolding at the cut `k`. -/
@[simp]
theorem cutUnfold_apply (T : (∀ i, Fin (n i)) → F) (k : ℕ)
    (a : ∀ j : {j : Fin d // j.val < k}, Fin (n j.val))
    (b : ∀ j : {j : Fin d // k ≤ j.val}, Fin (n j.val)) :
    cutUnfold T k a b =
      T fun j ↦ if hj : j.val < k then a ⟨j, hj⟩ else b ⟨j, Nat.le_of_not_gt hj⟩ := (rfl)

/-- The index that is `a` on the modes `j < k` and `b` on the others. -/
private def cutMerge (k : ℕ) (a : ∀ j : {j : Fin d // j.val < k}, Fin (n j.val))
    (b : ∀ j : {j : Fin d // k ≤ j.val}, Fin (n j.val)) : ∀ i, Fin (n i) :=
  fun j ↦ if hj : j.val < k then a ⟨j, hj⟩ else b ⟨j, Nat.le_of_not_gt hj⟩

private theorem cutUnfold_eq_cutMerge (T : (∀ i, Fin (n i)) → F) (k : ℕ)
    (a : ∀ j : {j : Fin d // j.val < k}, Fin (n j.val))
    (b : ∀ j : {j : Fin d // k ≤ j.val}, Fin (n j.val)) :
    cutUnfold T k a b = T (cutMerge k a b) := (rfl)

private theorem cutMerge_of_lt {k : ℕ} (a : ∀ j : {j : Fin d // j.val < k}, Fin (n j.val))
    (b : ∀ j : {j : Fin d // k ≤ j.val}, Fin (n j.val)) {j : Fin d} (hj : j.val < k) :
    cutMerge k a b j = a ⟨j, hj⟩ := by
  simp [cutMerge, hj]

private theorem cutMerge_of_le {k : ℕ} (a : ∀ j : {j : Fin d // j.val < k}, Fin (n j.val))
    (b : ∀ j : {j : Fin d // k ≤ j.val}, Fin (n j.val)) {j : Fin d} (hj : k ≤ j.val) :
    cutMerge k a b j = b ⟨j, hj⟩ := by
  simp [cutMerge, Nat.not_lt.mpr hj]

private theorem cutMerge_self (k : ℕ) (x : ∀ i, Fin (n i)) :
    cutMerge k (fun j ↦ x j) (fun j ↦ x j) = x := by
  funext j
  by_cases hj : j.val < k
  · exact cutMerge_of_lt _ _ hj
  · exact cutMerge_of_le _ _ (Nat.le_of_not_gt hj)

/-- The entry of the unfolding at the cut `k` at the row and the column given by the
coordinates of `x` is `T x`. -/
theorem cutUnfold_apply_self (T : (∀ i, Fin (n i)) → F) (k : ℕ) (x : ∀ i, Fin (n i)) :
    cutUnfold T k (fun j ↦ x j) (fun j ↦ x j) = T x := by
  rw [cutUnfold_eq_cutMerge, cutMerge_self]

/-- The splitting of an index at the cut `k` into its coordinates at the modes `j < k` and at the
others. -/
private def cutEquiv (k : ℕ) :
    (∀ i, Fin (n i)) ≃ (∀ j : {j : Fin d // j.val < k}, Fin (n j.val)) ×
      (∀ j : {j : Fin d // k ≤ j.val}, Fin (n j.val)) where
  toFun x := (fun j ↦ x j, fun j ↦ x j)
  invFun p := cutMerge k p.1 p.2
  left_inv := cutMerge_self k
  right_inv _ :=
    Prod.ext (funext fun j ↦ cutMerge_of_lt _ _ j.property)
      (funext fun j ↦ cutMerge_of_le _ _ j.property)

/-- A tensor is determined by its unfolding at the cut `k`. -/
theorem cutUnfold_injective (k : ℕ) :
    Function.Injective fun T : (∀ i, Fin (n i)) → F ↦ cutUnfold T k := by
  intro T u h
  funext x
  rw [← cutUnfold_apply_self T k x, ← cutUnfold_apply_self u k x]
  exact congrFun₂ h _ _

/-- The squared Frobenius distance of two tensors is the squared Frobenius norm of the difference
of their unfoldings at the cut `k`, for every `k`. -/
theorem sqDist_eq_frobenius_norm_cutUnfold_sub_sq [SeminormedAddCommGroup F]
    (T u : (∀ i, Fin (n i)) → F) (k : ℕ) :
    sqDist T u = ‖cutUnfold T k - cutUnfold u k‖ ^ 2 := by
  rw [sqDist_def, frobenius_norm_sq_eq_sum_norm_sq, ← Fintype.sum_prod_type',
    ← (cutEquiv k).sum_comp]
  simp only [Matrix.sub_apply, cutEquiv, Equiv.coe_fn_mk, cutUnfold_apply_self]

/-- The unfolding at the cut `k` depends continuously on the tensor. -/
@[fun_prop]
theorem continuous_cutUnfold [TopologicalSpace F] (k : ℕ) :
    Continuous fun T : (∀ i, Fin (n i)) → F ↦ cutUnfold T k :=
  continuous_matrix fun _ _ ↦ continuous_apply _

section Semiring

variable [NonUnitalNonAssocSemiring F]

/-- The action of a matrix `M` on the row side of the cut `k`: the tensor whose unfolding at the
cut `k` is `M * cutUnfold T k`. -/
def cutApply (T : (∀ i, Fin (n i)) → F) (k : ℕ)
    (M : Matrix (∀ j : {j : Fin d // j.val < k}, Fin (n j.val))
      (∀ j : {j : Fin d // j.val < k}, Fin (n j.val)) F) : (∀ i, Fin (n i)) → F :=
  fun x ↦ (M * cutUnfold T k) (fun j ↦ x j.val) (fun j ↦ x j.val)

/-- Unfolding `cutApply`. -/
theorem cutApply_def (T : (∀ i, Fin (n i)) → F) (k : ℕ)
    (M : Matrix (∀ j : {j : Fin d // j.val < k}, Fin (n j.val))
      (∀ j : {j : Fin d // j.val < k}, Fin (n j.val)) F) :
    cutApply T k M = fun x ↦ (M * cutUnfold T k) (fun j ↦ x j.val) (fun j ↦ x j.val) := (rfl)

/-- The unfolding at the cut `k` of `cutApply T k M` is `M * cutUnfold T k`. -/
@[simp]
theorem cutUnfold_cutApply (T : (∀ i, Fin (n i)) → F) (k : ℕ)
    (M : Matrix (∀ j : {j : Fin d // j.val < k}, Fin (n j.val))
      (∀ j : {j : Fin d // j.val < k}, Fin (n j.val)) F) :
    cutUnfold (cutApply T k M) k = M * cutUnfold T k := by
  ext a b
  rw [cutUnfold_eq_cutMerge, cutApply_def]
  exact congrArg₂ (M * cutUnfold T k) (funext fun j ↦ cutMerge_of_lt _ _ j.property)
    (funext fun j ↦ cutMerge_of_le _ _ j.property)

/-- A matrix acts trivially on the row side of the cut `k` exactly when it fixes the unfolding at
the cut `k`. -/
theorem cutApply_eq_self_iff (T : (∀ i, Fin (n i)) → F) (k : ℕ)
    (M : Matrix (∀ j : {j : Fin d // j.val < k}, Fin (n j.val))
      (∀ j : {j : Fin d // j.val < k}, Fin (n j.val)) F) :
    cutApply T k M = T ↔ M * cutUnfold T k = cutUnfold T k := by
  rw [← (cutUnfold_injective k).eq_iff, cutUnfold_cutApply]

/-- `cutApply` is additive in the matrix. -/
theorem cutApply_add (T : (∀ i, Fin (n i)) → F) (k : ℕ)
    (M N : Matrix (∀ j : {j : Fin d // j.val < k}, Fin (n j.val))
      (∀ j : {j : Fin d // j.val < k}, Fin (n j.val)) F) :
    cutApply T k (M + N) = cutApply T k M + cutApply T k N := by
  funext x
  simp only [cutApply_def, Matrix.add_mul, Matrix.add_apply, Pi.add_apply]

end Semiring

/-- `cutApply` commutes with subtraction in the matrix. -/
theorem cutApply_sub [NonUnitalNonAssocRing F] (T : (∀ i, Fin (n i)) → F) (k : ℕ)
    (M N : Matrix (∀ j : {j : Fin d // j.val < k}, Fin (n j.val))
      (∀ j : {j : Fin d // j.val < k}, Fin (n j.val)) F) :
    cutApply T k (M - N) = cutApply T k M - cutApply T k N := by
  funext x
  simp only [cutApply_def, Matrix.sub_mul, Matrix.sub_apply, Pi.sub_apply]

/-- The identity matrix acts trivially on the row side of the cut `k`. -/
@[simp]
theorem cutApply_one [NonAssocSemiring F] (T : (∀ i, Fin (n i)) → F) (k : ℕ) :
    cutApply T k 1 = T :=
  (cutApply_eq_self_iff T k 1).mpr (Matrix.one_mul _)

/-- Acting by `N` and then by `M` on the row side of the cut `k` is acting by `M * N`. -/
@[simp]
theorem cutApply_cutApply [NonUnitalSemiring F] (T : (∀ i, Fin (n i)) → F) (k : ℕ)
    (M N : Matrix (∀ j : {j : Fin d // j.val < k}, Fin (n j.val))
      (∀ j : {j : Fin d // j.val < k}, Fin (n j.val)) F) :
    cutApply (cutApply T k N) k M = cutApply T k (M * N) :=
  cutUnfold_injective k <| by simp only [cutUnfold_cutApply, Matrix.mul_assoc]

/-- Acting by a matrix on the row side of a cut `j ≤ k` acts on the unfolding at the cut `k` by
left multiplication with some matrix: the modes `0, …, j - 1` are row modes of both cuts, and the
modes `j, …, k - 1`, row modes of the cut `k` but column modes of the cut `j`, are left
untouched. -/
theorem exists_cutUnfold_cutApply_eq_mul [NonUnitalNonAssocSemiring F]
    (T : (∀ i, Fin (n i)) → F) {j k : ℕ} (hjk : j ≤ k)
    (M : Matrix (∀ i : {i : Fin d // i.val < j}, Fin (n i.val))
      (∀ i : {i : Fin d // i.val < j}, Fin (n i.val)) F) :
    ∃ N : Matrix (∀ i : {i : Fin d // i.val < k}, Fin (n i.val))
        (∀ i : {i : Fin d // i.val < k}, Fin (n i.val)) F,
      cutUnfold (cutApply T j M) k = N * cutUnfold T k := by
  classical
  -- The row index at the cut `k` that is `c` on the modes `i < j` and `a` on the others.
  let glue (c : ∀ i : {i : Fin d // i.val < j}, Fin (n i.val))
      (a : ∀ i : {i : Fin d // i.val < k}, Fin (n i.val)) :
      ∀ i : {i : Fin d // i.val < k}, Fin (n i.val) :=
    fun i ↦ if h : i.val.val < j then c ⟨i.val, h⟩ else a i
  let restrict (a : ∀ i : {i : Fin d // i.val < k}, Fin (n i.val)) :
      ∀ i : {i : Fin d // i.val < j}, Fin (n i.val) :=
    fun i ↦ a ⟨i.val, i.property.trans_le hjk⟩
  refine ⟨of fun a a' ↦ ∑ c, if a' = glue c a then M (restrict a) c else 0, ?_⟩
  ext a b
  simp only [Matrix.mul_apply, of_apply, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, cutUnfold_eq_cutMerge, cutApply_def]
  refine Finset.sum_congr rfl fun c _ ↦ congrArg₂ _ (congrArg₂ M ?_ rfl) (congrArg T ?_)
  · exact funext fun i ↦ cutMerge_of_lt _ _ (i.property.trans_le hjk)
  · funext i
    by_cases hij : i.val < j
    · rw [cutMerge_of_lt _ _ (hij.trans_le hjk)]
      simp [glue, hij]
    · simp only [hij, ↓reduceDIte]
      by_cases hik : i.val < k
      · rw [cutMerge_of_lt _ _ hik, cutMerge_of_lt _ _ hik]
        simp [glue, hij]
      · rw [cutMerge_of_le _ _ (Nat.le_of_not_gt hik), cutMerge_of_le _ _ (Nat.le_of_not_gt hik)]

end CutUnfold

section TensorTrain

variable {F : Type*} [CommSemiring F]

/-- `HasTensorTrain T r`: the tensor `T` has a tensor train with bond dimensions `r`, trivial at
both ends, that is, `r 0 = r d = 1` and `T i = ∑ b, ∏ j, G j (b j) (b (j + 1)) (i j)` for cores
`G j : Fin (r j) → Fin (r (j + 1)) → Fin (n j) → F`, the sum running over all bond indices
`b : ∀ j, Fin (r j)`. -/
def HasTensorTrain (T : (∀ i, Fin (n i)) → F) (r : Fin (d + 1) → ℕ) : Prop :=
  r 0 = 1 ∧ r (Fin.last d) = 1 ∧
    ∃ G : ∀ j : Fin d, Fin (r j.castSucc) → Fin (r j.succ) → Fin (n j) → F,
      ∀ i, T i = ∑ b : (∀ j, Fin (r j)), ∏ j, G j (b j.castSucc) (b j.succ) (i j)

/-- Unfolding `HasTensorTrain`. -/
theorem hasTensorTrain_def (T : (∀ i, Fin (n i)) → F) (r : Fin (d + 1) → ℕ) :
    HasTensorTrain T r ↔ r 0 = 1 ∧ r (Fin.last d) = 1 ∧
      ∃ G : ∀ j : Fin d, Fin (r j.castSucc) → Fin (r j.succ) → Fin (n j) → F,
        ∀ i, T i = ∑ b : (∀ j, Fin (r j)), ∏ j, G j (b j.castSucc) (b j.succ) (i j) :=
  Iff.rfl

/-- With at least one mode and trivial end ranks, the zero tensor has a tensor train with bond
dimensions `r`. -/
theorem hasTensorTrain_zero {r : Fin (d + 1) → ℕ} (h : 0 < d) (h₀ : r 0 = 1)
    (hd : r (Fin.last d) = 1) : HasTensorTrain (0 : (∀ i, Fin (n i)) → F) r :=
  ⟨h₀, hd, 0, fun _ ↦ by
    simp [prod_eq_zero (mem_univ (⟨0, h⟩ : Fin d))]⟩

variable {r : Fin (d + 1) → ℕ}

/-- The product of the first `m` cores of a tensor train at the index `x`, as a row vector
indexed by the bond at `m`. -/
private def trainLeft (G : ∀ j : Fin d, Fin (r j.castSucc) → Fin (r j.succ) → Fin (n j) → F)
    (x : ∀ i, Fin (n i)) : (m : ℕ) → (hm : m ≤ d) → Fin (r ⟨m, Nat.lt_succ_of_le hm⟩) → F
  | 0, _ => fun _ ↦ 1
  | m + 1, hm => trainLeft G x m (Nat.le_of_succ_le hm) ᵥ* of fun α γ ↦ G ⟨m, hm⟩ α γ (x ⟨m, hm⟩)

/-- The product of the `t` cores of a tensor train following the bond at `k`, at the index
`x`. -/
private def trainProp (G : ∀ j : Fin d, Fin (r j.castSucc) → Fin (r j.succ) → Fin (n j) → F)
    (x : ∀ i, Fin (n i)) (k : ℕ) :
    (t : ℕ) → (h : k + t ≤ d) →
      Matrix (Fin (r ⟨k, by omega⟩)) (Fin (r ⟨k + t, Nat.lt_succ_of_le h⟩)) F
  | 0, _ => 1
  | t + 1, h => trainProp G x k t (by omega) *
      (of fun α γ ↦ G ⟨k + t, h⟩ α γ (x ⟨k + t, h⟩) :
        Matrix (Fin (r ⟨k + t, Nat.lt_succ_of_lt h⟩)) (Fin (r ⟨k + t + 1, Nat.lt_succ_of_le h⟩)) F)

private theorem trainLeft_zero
    (G : ∀ j : Fin d, Fin (r j.castSucc) → Fin (r j.succ) → Fin (n j) → F)
    (x : ∀ i, Fin (n i)) (h : 0 ≤ d) : trainLeft G x 0 h = fun _ ↦ 1 := by
  rw [trainLeft]

private theorem trainLeft_succ
    (G : ∀ j : Fin d, Fin (r j.castSucc) → Fin (r j.succ) → Fin (n j) → F)
    (x : ∀ i, Fin (n i)) (m : ℕ) (hm : m + 1 ≤ d) (γ : Fin (r ⟨m + 1, by omega⟩)) :
    trainLeft G x (m + 1) hm γ =
      ∑ α, trainLeft G x m (Nat.le_of_succ_le hm) α * G ⟨m, hm⟩ α γ (x ⟨m, hm⟩) := by
  rw [trainLeft]
  -- the entries of `v ᵥ* M` are by definition the sums `∑ α, v α * M α γ`
  rfl

/-- The product of the first `m` cores depends only on the coordinates of the index before
`m`. -/
private theorem trainLeft_congr
    (G : ∀ j : Fin d, Fin (r j.castSucc) → Fin (r j.succ) → Fin (n j) → F)
    {x y : ∀ i, Fin (n i)} :
    ∀ (m : ℕ) (hm : m ≤ d), (∀ j : Fin d, j.val < m → x j = y j) →
      trainLeft G x m hm = trainLeft G y m hm
  | 0, _, _ => by simp only [trainLeft_zero]
  | m + 1, hm, hxy => by
    funext γ
    rw [trainLeft_succ, trainLeft_succ,
      trainLeft_congr G m _ fun j hj ↦ hxy j (Nat.lt_succ_of_lt hj),
      hxy ⟨m, hm⟩ (Nat.lt_succ_self m)]

/-- The product of the cores following the bond at `k` depends only on the coordinates of the
index from `k` on. -/
private theorem trainProp_congr
    (G : ∀ j : Fin d, Fin (r j.castSucc) → Fin (r j.succ) → Fin (n j) → F)
    {x y : ∀ i, Fin (n i)} (k : ℕ) (hxy : ∀ j : Fin d, k ≤ j.val → x j = y j) :
    ∀ (t : ℕ) (h : k + t ≤ d), trainProp G x k t h = trainProp G y k t h
  | 0, _ => by simp only [trainProp]
  | t + 1, h => by
    simp only [trainProp]
    rw [trainProp_congr G k hxy t, hxy ⟨k + t, h⟩ (Nat.le_add_right k t)]

/-- Multiplying the first `k` cores by the `t` cores following them gives the first `k + t`
cores. -/
private theorem trainLeft_add
    (G : ∀ j : Fin d, Fin (r j.castSucc) → Fin (r j.succ) → Fin (n j) → F)
    (x : ∀ i, Fin (n i)) (k : ℕ) :
    ∀ (t : ℕ) (h : k + t ≤ d),
      trainLeft G x (k + t) h = trainLeft G x k (by omega) ᵥ* trainProp G x k t h
  | 0, h => by
    simp only [trainProp]
    exact (vecMul_one _).symm
  | t + 1, h => by
    rw [trainProp, ← vecMul_vecMul, ← trainLeft_add G x k t (by omega)]
    -- `trainLeft` at `k + (t + 1) = (k + t) + 1` unfolds to the product with the core `k + t`
    rfl

/-- Restricting a tensor train to its first `d` cores does not change the products of its
first `m ≤ d` cores. -/
private theorem trainLeft_castSucc {n : Fin (d + 1) → ℕ} {r : Fin (d + 2) → ℕ}
    (G : ∀ j : Fin (d + 1), Fin (r j.castSucc) → Fin (r j.succ) → Fin (n j) → F)
    (x : ∀ i, Fin (n i)) :
    ∀ (m : ℕ) (hm : m ≤ d),
      trainLeft (n := n ∘ Fin.castSucc) (r := r ∘ Fin.castSucc) (fun j ↦ G j.castSucc)
        (Fin.init x) m hm = trainLeft G x m (hm.trans (Nat.le_succ d))
  | 0, _ => by
    simp only [trainLeft_zero]
    -- both sides are `fun _ ↦ 1` on `Fin (r (Fin.castSucc ⟨0, _⟩))`, which is `Fin (r ⟨0, _⟩)`
    rfl
  | m + 1, hm => by
    funext γ
    rw [trainLeft_succ, trainLeft_succ, trainLeft_castSucc G x m]
    -- the restricted core at `m` is `G (Fin.castSucc ⟨m, _⟩)`, which is `G ⟨m, _⟩`
    rfl

/-- The sum over all bond indices of a tensor train, weighted by a function of the last bond, is
the weighted sum of the products of all cores. -/
private theorem sum_mul_prod_eq_sum_mul_trainLeft :
    ∀ {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
      (G : ∀ j : Fin d, Fin (r j.castSucc) → Fin (r j.succ) → Fin (n j) → F)
      (x : ∀ i, Fin (n i)) (w : Fin (r (Fin.last d)) → F),
      ∑ b : (∀ j, Fin (r j)), w (b (Fin.last d)) * ∏ j, G j (b j.castSucc) (b j.succ) (x j) =
        ∑ γ : Fin (r (Fin.last d)), w γ * trainLeft G x d le_rfl γ
  | 0, n, r, G, x, w => by
    simp only [Fin.prod_univ_zero, mul_one, trainLeft_zero]
    -- `Equiv.piUnique` evaluates at `default : Fin 1`, which is `Fin.last 0`
    exact Fintype.sum_equiv (Equiv.piUnique fun j : Fin 1 ↦ Fin (r j)) _ _ fun _ ↦ rfl
  | d + 1, n, r, G, x, w => by
    have key := sum_mul_prod_eq_sum_mul_trainLeft (n := n ∘ Fin.castSucc)
      (r := r ∘ Fin.castSucc) (fun j ↦ G j.castSucc) (Fin.init x)
      (fun α ↦ ∑ c, w c * G (Fin.last d) α c (x (Fin.last d)))
    calc ∑ b : (∀ j, Fin (r j)), w (b (Fin.last (d + 1))) *
          ∏ j, G j (b j.castSucc) (b j.succ) (x j)
        = ∑ p : Fin (r (Fin.last (d + 1))) × (∀ i : Fin (d + 1), Fin (r i.castSucc)),
            w p.1 * ((∏ j : Fin d, G j.castSucc (p.2 j.castSucc) (p.2 j.succ) (x j.castSucc)) *
              G (Fin.last d) (p.2 (Fin.last d)) p.1 (x (Fin.last d))) :=
          Fintype.sum_equiv (Fin.snocEquiv fun j ↦ Fin (r j)).symm _ _ fun b ↦ by
            rw [Fin.prod_univ_castSucc]
            -- `Fin.init b j.succ` is `b j.succ.castSucc`, which is `b j.castSucc.succ`, and
            -- `(Fin.last d).succ` is `Fin.last (d + 1)`
            rfl
      _ = ∑ b : (∀ i : Fin (d + 1), Fin (r i.castSucc)),
            (∑ c, w c * G (Fin.last d) (b (Fin.last d)) c (x (Fin.last d))) *
              ∏ j : Fin d, G j.castSucc (b j.castSucc) (b j.succ) (x j.castSucc) := by
          rw [Fintype.sum_prod_type, Finset.sum_comm]
          refine sum_congr rfl fun b _ ↦ ?_
          rw [sum_mul]
          exact sum_congr rfl fun c _ ↦ by ring
      _ = ∑ α : Fin (r (Fin.last d).castSucc),
            (∑ c, w c * G (Fin.last d) α c (x (Fin.last d))) *
              trainLeft (n := n ∘ Fin.castSucc) (r := r ∘ Fin.castSucc) (fun j ↦ G j.castSucc)
                (Fin.init x) d le_rfl α := key
      _ = ∑ c, w c * trainLeft G x (d + 1) le_rfl c := by
          simp only [trainLeft_castSucc, trainLeft_succ, mul_sum, sum_mul]
          rw [sum_comm]
          refine sum_congr rfl fun c _ ↦ sum_congr rfl fun α _ ↦ ?_
          rw [mul_right_comm, mul_assoc]
          -- `Fin.last d` is `⟨d, _⟩`, the core used by `trainLeft` at `d + 1`
          rfl

/-- The sum over all bond indices of a tensor train is the sum of the products of all cores. -/
private theorem sum_prod_eq_sum_trainLeft
    (G : ∀ j : Fin d, Fin (r j.castSucc) → Fin (r j.succ) → Fin (n j) → F)
    (x : ∀ i, Fin (n i)) :
    ∑ b : (∀ j, Fin (r j)), ∏ j, G j (b j.castSucc) (b j.succ) (x j) =
      ∑ γ : Fin (r (Fin.last d)), trainLeft G x d le_rfl γ := by
  simpa only [Pi.one_apply, one_mul] using sum_mul_prod_eq_sum_mul_trainLeft G x 1

/-- Summing a tensor train over all bonds but the bond at `k` factors its unfolding at the cut
`k` through `Fin (r k)`. -/
private theorem exists_cutUnfold_eq_mul {T : (∀ i, Fin (n i)) → F}
    (G : ∀ j : Fin d, Fin (r j.castSucc) → Fin (r j.succ) → Fin (n j) → F)
    (hT : ∀ i, T i = ∑ b : (∀ j, Fin (r j)), ∏ j, G j (b j.castSucc) (b j.succ) (i j))
    (k : ℕ) (hk : k ≤ d) :
    ∃ (L : Matrix (∀ j : {j : Fin d // j.val < k}, Fin (n j.val))
        (Fin (r ⟨k, Nat.lt_succ_of_le hk⟩)) F)
      (R : Matrix (Fin (r ⟨k, Nat.lt_succ_of_le hk⟩))
        (∀ j : {j : Fin d // k ≤ j.val}, Fin (n j.val)) F),
      cutUnfold T k = L * R := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk
  rcases isEmpty_or_nonempty (∀ i, Fin (n i)) with hx | ⟨⟨x₀⟩⟩
  · exact ⟨0, 0, ext fun a c ↦ (hx.false (cutMerge k a c)).elim⟩
  refine ⟨of fun a β ↦ trainLeft G (cutMerge k a fun j ↦ x₀ j) k hk β,
    of fun β c ↦ ∑ γ, trainProp G (cutMerge k (fun j ↦ x₀ j) c) k t le_rfl β γ, ?_⟩
  ext a c
  rw [cutUnfold_eq_cutMerge, hT, sum_prod_eq_sum_trainLeft, trainLeft_add G _ k t le_rfl]
  simp only [Matrix.mul_apply, of_apply, vecMul, dotProduct, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun β _ ↦ sum_congr rfl fun γ _ ↦ ?_
  rw [trainLeft_congr G (y := cutMerge k a fun j ↦ x₀ j) k hk fun j hj ↦ by
      rw [cutMerge_of_lt _ _ hj, cutMerge_of_lt _ _ hj],
    trainProp_congr G (y := cutMerge k (fun j ↦ x₀ j) c) k (fun j hj ↦ by
      rw [cutMerge_of_le _ _ hj, cutMerge_of_le _ _ hj]) t le_rfl]

/-- **Tensor-train ranks bound cut ranks** (Hackbusch, Theorem 12.2): the unfolding of a tensor
train with bond dimensions `r` at the cut `k` has rank at most `r k`. -/
theorem HasTensorTrain.rank_cutUnfold_le [StrongRankCondition F] {T : (∀ i, Fin (n i)) → F}
    (hT : HasTensorTrain T r) (k : Fin (d + 1)) : (cutUnfold T k.val).rank ≤ r k := by
  obtain ⟨-, -, G, hG⟩ := hT
  obtain ⟨L, R, h⟩ := exists_cutUnfold_eq_mul G hG k.val (Nat.lt_succ_iff.mp k.isLt)
  rw [h]
  exact (rank_mul_le_left L R).trans ((rank_le_card_width L).trans (Fintype.card_fin _).le)

end TensorTrain

section Field

variable {F : Type*} [Field F] {r : Fin (d + 1) → ℕ}

/-- The suffix index at the cut `j` that is `i` at the mode `j` and `z` after it. -/
private def sufCons (x₀ : ∀ i, Fin (n i)) (j : Fin d) (i : Fin (n j))
    (z : ∀ l : {l : Fin d // j.val + 1 ≤ l.val}, Fin (n l.val)) :
    ∀ l : {l : Fin d // j.val ≤ l.val}, Fin (n l.val) :=
  fun l ↦ Function.update (cutMerge (j.val + 1) (fun l ↦ x₀ l) z) j i l.val

private theorem cutMerge_sufCons (x₀ x : ∀ i, Fin (n i)) (m : ℕ) (hm : m < d)
    (z : ∀ l : {l : Fin d // m + 1 ≤ l.val}, Fin (n l.val)) :
    cutMerge m (fun l ↦ x l) (sufCons x₀ ⟨m, hm⟩ (x ⟨m, hm⟩) z) =
      cutMerge (m + 1) (fun l ↦ x l) z := by
  funext l
  rcases lt_trichotomy l.val m with h | h | h
  · rw [cutMerge_of_lt _ _ h, cutMerge_of_lt _ _ (by omega)]
  · obtain rfl : l = ⟨m, hm⟩ := Fin.ext h
    rw [cutMerge_of_le (k := m) _ _ (Nat.le_refl m),
      cutMerge_of_lt (k := m + 1) _ _ (Nat.lt_succ_self m)]
    exact Function.update_self ..
  · rw [cutMerge_of_le _ _ h.le, cutMerge_of_le _ _ h]
    refine (Function.update_of_ne (fun e ↦ ?_) ..).trans (cutMerge_of_le _ _ h)
    have := congrArg Fin.val e
    simp at this
    omega

/-- A frame at the cut `k`: matrices `V` and `Z` with `M * V * Z = M` for the unfolding `M` at
`k`, so that the `r k` columns of `M * V` are combinations of the columns of `M` that span them.
At the first cut, `Z` is the single row of `M`; at the last cut, `V` and `Z` are all ones. -/
private theorem exists_frame {T : (∀ i, Fin (n i)) → F} (x₀ : ∀ i, Fin (n i)) (h : 0 < d)
    (h₀ : r 0 = 1) (hd : r (Fin.last d) = 1)
    (hrank : ∀ k : Fin (d + 1), 0 < k.val → k.val < d → (cutUnfold T k.val).rank ≤ r k)
    (k : Fin (d + 1)) :
    ∃ (V : Matrix (∀ j : {j : Fin d // k.val ≤ j.val}, Fin (n j.val)) (Fin (r k)) F)
      (Z : Matrix (Fin (r k)) (∀ j : {j : Fin d // k.val ≤ j.val}, Fin (n j.val)) F),
      (k.val = 0 → ∀ (x : ∀ i, Fin (n i)) c, cutUnfold T k.val (fun j ↦ x j) c = ∑ α, Z α c) ∧
      (0 < k.val → cutUnfold T k.val * V * Z = cutUnfold T k.val) ∧
      (k = Fin.last d → ∀ α c, Z α c = 1) := by
  by_cases hk0 : k.val = 0
  · obtain rfl : k = 0 := Fin.ext hk0
    refine ⟨0, of fun _ c ↦ cutUnfold T 0 (fun j ↦ x₀ j) c, fun _ x c ↦ ?_, fun hk ↦ by simp at hk,
      fun hk ↦ absurd (congrArg Fin.val hk) (by simpa using h.ne)⟩
    simp only [of_apply, sum_const, card_univ, Fintype.card_fin, h₀, one_smul]
    congr 1
    funext j
    exact absurd j.property (by simp)
  by_cases hkd : k = Fin.last d
  · subst hkd
    have : Subsingleton (∀ j : {j : Fin d // (Fin.last d).val ≤ j.val}, Fin (n j.val)) :=
      ⟨fun _ _ ↦ funext fun j ↦ absurd j.property (by simp [j.val.isLt])⟩
    refine ⟨of fun _ _ ↦ 1, of fun _ _ ↦ 1, fun h' ↦ absurd h' hk0, fun _ ↦ ?_, fun _ _ _ ↦ rfl⟩
    ext a c
    simp only [Matrix.mul_apply, of_apply, mul_one, sum_const, card_univ, Fintype.card_fin, hd,
      one_smul, Fintype.sum_subsingleton _ c]
  obtain ⟨U, W, hUW⟩ := exists_mul_mul_eq_self_of_rank_le (cutUnfold T k.val)ᵀ
    ((rank_transpose _).trans_le (hrank k (Nat.pos_of_ne_zero hk0) (Fin.val_lt_last hkd)))
  refine ⟨Wᵀ, Uᵀ, fun h' ↦ absurd h' hk0, fun _ ↦ ?_, fun h' ↦ absurd h' hkd⟩
  simpa [transpose_mul, Matrix.mul_assoc] using congrArg transpose hUW

/-- The cores built from frames `V` and `Z`: the core `j` expresses the frame `M * V` at the cut
`j + 1` through the frame at the cut `j`. -/
private def frameCore (x₀ : ∀ i, Fin (n i))
    (V : ∀ k : Fin (d + 1),
      Matrix (∀ j : {j : Fin d // k.val ≤ j.val}, Fin (n j.val)) (Fin (r k)) F)
    (Z : ∀ k : Fin (d + 1),
      Matrix (Fin (r k)) (∀ j : {j : Fin d // k.val ≤ j.val}, Fin (n j.val)) F)
    (j : Fin d) (α : Fin (r j.castSucc)) (β : Fin (r j.succ)) (i : Fin (n j)) : F :=
  ∑ z, Z j.castSucc α (sufCons x₀ j i z) * V j.succ z β

/-- With the cores built from frames, the product of the first `m` cores is the frame `M * V` at
the cut `m`, and the unfolding `M` at `m` is that frame times `Z`. -/
private theorem cutUnfold_eq_sum_trainLeft_frameCore {T : (∀ i, Fin (n i)) → F}
    (x₀ : ∀ i, Fin (n i))
    (V : ∀ k : Fin (d + 1),
      Matrix (∀ j : {j : Fin d // k.val ≤ j.val}, Fin (n j.val)) (Fin (r k)) F)
    (Z : ∀ k : Fin (d + 1),
      Matrix (Fin (r k)) (∀ j : {j : Fin d // k.val ≤ j.val}, Fin (n j.val)) F)
    (h0 : ∀ (x : ∀ i, Fin (n i)) c,
      cutUnfold T 0 (fun j ↦ x j) c = ∑ α, Z ⟨0, Nat.zero_lt_succ d⟩ α c)
    (hVZ : ∀ k : Fin (d + 1), 0 < k.val → cutUnfold T k.val * V k * Z k = cutUnfold T k.val)
    (x : ∀ i, Fin (n i)) :
    ∀ (m : ℕ) (hm : m ≤ d) c, cutUnfold T m (fun l ↦ x l) c =
      ∑ α, trainLeft (frameCore x₀ V Z) x m hm α * Z ⟨m, Nat.lt_succ_of_le hm⟩ α c
  | 0, _, c => by
    simp only [trainLeft_zero, one_mul]
    exact h0 x c
  | m + 1, hm, c => by
    have hL : ∀ α, trainLeft (frameCore x₀ V Z) x (m + 1) hm α =
        ∑ z, cutUnfold T (m + 1) (fun l ↦ x l) z * V ⟨m + 1, Nat.lt_succ_of_le hm⟩ z α := by
      intro α
      calc trainLeft (frameCore x₀ V Z) x (m + 1) hm α
          = ∑ z, (∑ β, trainLeft (frameCore x₀ V Z) x m (Nat.le_of_succ_le hm) β *
              Z ⟨m, Nat.lt_succ_of_lt hm⟩ β (sufCons x₀ ⟨m, hm⟩ (x ⟨m, hm⟩) z)) *
                V ⟨m + 1, Nat.lt_succ_of_le hm⟩ z α := by
            rw [trainLeft_succ]
            simp only [frameCore, mul_sum, sum_mul, mul_assoc]
            exact sum_comm
        _ = ∑ z, cutUnfold T (m + 1) (fun l ↦ x l) z *
              V ⟨m + 1, Nat.lt_succ_of_le hm⟩ z α := by
            simp only [← cutUnfold_eq_sum_trainLeft_frameCore x₀ V Z h0 hVZ x m,
              cutUnfold_eq_cutMerge, cutMerge_sufCons]
    calc cutUnfold T (m + 1) (fun l ↦ x l) c
        = (cutUnfold T (m + 1) * V ⟨m + 1, Nat.lt_succ_of_le hm⟩ *
            Z ⟨m + 1, Nat.lt_succ_of_le hm⟩) (fun l ↦ x l) c := by
          rw [hVZ ⟨m + 1, Nat.lt_succ_of_le hm⟩ (Nat.succ_pos m)]
      _ = _ := by simp only [Matrix.mul_apply, hL]

/-- Over a field, a tensor whose unfolding at every inner cut `k` has rank at most `r k` has a
tensor train with bond dimensions `r`, for `d ≥ 1` and trivial end ranks. -/
private theorem hasTensorTrain_of_rank_cutUnfold_le {T : (∀ i, Fin (n i)) → F} (h : 0 < d)
    (h₀ : r 0 = 1) (hd : r (Fin.last d) = 1)
    (hrank : ∀ k : Fin (d + 1), 0 < k.val → k.val < d → (cutUnfold T k.val).rank ≤ r k) :
    HasTensorTrain T r := by
  refine ⟨h₀, hd, ?_⟩
  rcases isEmpty_or_nonempty (∀ i, Fin (n i)) with hx | ⟨⟨x₀⟩⟩
  · exact ⟨fun _ _ _ _ ↦ 0, fun i ↦ (hx.false i).elim⟩
  choose V Z h0 hVZ hlast using exists_frame x₀ h h₀ hd hrank
  refine ⟨frameCore x₀ V Z, fun x ↦ ?_⟩
  rw [← cutUnfold_apply_self T d x,
    cutUnfold_eq_sum_trainLeft_frameCore x₀ V Z (h0 ⟨0, Nat.zero_lt_succ d⟩ rfl) hVZ x d le_rfl]
  rw [sum_prod_eq_sum_trainLeft]
  -- `Fin.last d` is by definition `⟨d, _⟩`, the cut at which the unfolding is `T`
  have hZ : ∀ α c, Z ⟨d, Nat.lt_succ_self d⟩ α c = 1 := hlast (Fin.last d) rfl
  exact sum_congr rfl fun α _ ↦ by rw [hZ, mul_one]

/-- **Tensor-train ranks are cut ranks** (Hackbusch, Theorem 12.2). Over a field, for `d ≥ 1`
and trivial end ranks, `T` has a tensor train with bond dimensions `r` exactly when its
unfolding at every inner cut `k` has rank at most `r k`. -/
theorem hasTensorTrain_iff_cutRank_le (T : (∀ i, Fin (n i)) → F) (r : Fin (d + 1) → ℕ)
    (h : 0 < d) (h₀ : r 0 = 1) (hd : r (Fin.last d) = 1) :
    HasTensorTrain T r ↔ ∀ k : Fin (d + 1), 0 < k.val → k.val < d →
      (cutUnfold T k.val).rank ≤ r k :=
  ⟨fun hT k _ _ ↦ hT.rank_cutUnfold_le k, hasTensorTrain_of_rank_cutUnfold_le h h₀ hd⟩

end Field

/-- **The tensor-train format is closed**: over a field with continuous ring operations and
closed points, the tensors with a tensor train with bond dimensions `r` form a closed set. -/
theorem isClosed_setOf_hasTensorTrain {𝕜 : Type*} [Field 𝕜] [TopologicalSpace 𝕜]
    [IsTopologicalRing 𝕜] [T1Space 𝕜] (r : Fin (d + 1) → ℕ) :
    IsClosed {T : (∀ i, Fin (n i)) → 𝕜 | HasTensorTrain T r} := by
  by_cases hr : r 0 = 1 ∧ r (Fin.last d) = 1
  swap
  · have : {T : (∀ i, Fin (n i)) → 𝕜 | HasTensorTrain T r} = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ hT ↦ hr ⟨hT.1, hT.2.1⟩
    rw [this]
    exact isClosed_empty
  rcases Nat.eq_zero_or_pos d with rfl | h
  · -- With no mode, the tensors with a tensor train are the constant `∑ b, 1`.
    have : {T : (∀ i, Fin (n i)) → 𝕜 | HasTensorTrain T r} =
        {T | ∀ i, T i = ∑ b : (∀ j, Fin (r j)), 1} := by
      ext T
      simp [hasTensorTrain_def, hr]
    rw [this, Set.ofPred_forall]
    exact isClosed_iInter fun i ↦ isClosed_eq (continuous_apply i) continuous_const
  simp_rw [hasTensorTrain_iff_cutRank_le _ r h hr.1 hr.2, Set.ofPred_forall]
  exact isClosed_iInter fun k ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
    (isClosed_setOfPred_rank_le (r k)).preimage (continuous_cutUnfold k.val)

/-- **Best approximation in the tensor-train format**: over a proper normed field, for trivial
end ranks, every tensor `T` has a nearest tensor `u`, for the squared Frobenius distance, among
the tensors with a tensor train with bond dimensions `r`. -/
theorem exists_isMinOn_sqDist_hasTensorTrain {𝕜 : Type*} [NormedField 𝕜] [ProperSpace 𝕜]
    (r : Fin (d + 1) → ℕ) (h₀ : r 0 = 1) (hd : r (Fin.last d) = 1)
    (T : (∀ i, Fin (n i)) → 𝕜) :
    ∃ u, HasTensorTrain u r ∧ ∀ w, HasTensorTrain w r → sqDist T u ≤ sqDist T w := by
  obtain ⟨u, hu, hmin⟩ := exists_isMinOn_sqDist_of_isClosed T (isClosed_setOf_hasTensorTrain r)
    ⟨_, h₀, hd, 0, fun _ ↦ rfl⟩
  exact ⟨u, hu, fun w hw ↦ hmin hw⟩

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.Compact
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Matrix.Rank.Closed
import TauCeti.LinearAlgebra.Matrix.Rank.Factorization

/-!
# The Tucker format of tensors

A tensor of order `d` with dimensions `n : Fin d → ℕ` is a function
`T : (∀ i, Fin (n i)) → 𝕜`. Its mode-`j` unfolding `modeUnfold T j` is the matrix with rows
indexed by mode `j` and columns by the other modes; `modeApply j M T` applies a matrix `M` along
mode `j`, and `kronApply P T` applies one matrix `P j` along every mode `j`. The tensor `T` is in
the Tucker format `r : Fin d → ℕ`, `IsTuckerLE r T`, when it has a core tensor `C` of
dimensions `r` and one factor matrix `U j` with `r j` columns per mode:
`T x = ∑ y, C y * ∏ j, U j (x j) (y j)`.

Over a field, the Tucker format `r` is the set of tensors whose mode-`j` unfolding has rank at
most `r j` for every `j` (`TauCeti.isTuckerLE_iff_rank_modeUnfold_le`). One direction factors
each unfolding through `U j`; for the other, a projection `U j * W j` through `Fin (r j)` fixes
the columns of the `j`-th unfolding, so the Kronecker action of all these projections fixes `T`
(`TauCeti.kronApply_eq_self_of_forall_modeApply_eq_self`), and its core is the action of the
`W j` on `T`. Since rank is lower semicontinuous, the format is closed
(`TauCeti.isClosed_setOf_isTuckerLE`), and over a proper normed field every tensor has a nearest
tensor in the Tucker format for the squared Frobenius distance `sqDist`
(`TauCeti.exists_isMinOn_sqDist_isTuckerLE`).

## Main definitions

* `TauCeti.sqDist`: the squared Frobenius distance of two tensors.
* `TauCeti.modeUnfold`: the mode-`j` unfolding of a tensor.
* `TauCeti.modeApply`: the action of a matrix along mode `j`.
* `TauCeti.kronApply`: the action of one matrix per mode.
* `TauCeti.IsTuckerLE`: the Tucker format with core dimensions `r`.

## Main results

* `TauCeti.kronApply_kronApply`, `TauCeti.kronApply_one`, `TauCeti.kronApply_mulSingle`: the
  Kronecker action is multiplicative, the identity matrices act trivially, and a single matrix
  acts along its mode.
* `TauCeti.isTuckerLE_iff_rank_modeUnfold_le`: Tucker ranks are unfolding ranks.
* `TauCeti.isClosed_setOf_isTuckerLE`: the Tucker format is closed.
* `TauCeti.exists_isMinOn_sqDist_isTuckerLE`: every tensor has a best approximation in the
  Tucker format.

The mode-`j` unfolding is adapted from B. Braams, `lean-NASC`
(<https://github.com/bjbraams/lean-NASC>), `NASC/LowRankApproximation/Tensors.lean`
(`modeUnfold`, `modeUnfold_apply`), here written through `Equiv.piSplitAt`.

## References

* W. Hackbusch, *Tensor Spaces and Numerical Tensor Calculus*, Springer Series in Computational
  Mathematics 42, Springer, 2012: §8.1, Definition 8.1, Remark 8.4 and Lemma 8.6, pp. 218–219,
  and Theorem 10.8, p. 290.
-/

public section

open Finset Matrix

namespace TauCeti

section SqDist

variable {𝕜 : Type*} [SeminormedAddCommGroup 𝕜]

/-- The squared Frobenius distance `∑ x, ‖T x - u x‖ ^ 2` of two tensors `T` and `u`. -/
noncomputable def sqDist {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ}
    (T u : (∀ p, Fin (n p)) → 𝕜) : ℝ :=
  ∑ x, ‖T x - u x‖ ^ 2

/-- Unfolding `sqDist`. -/
theorem sqDist_def {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ}
    (T u : (∀ p, Fin (n p)) → 𝕜) : sqDist T u = ∑ x, ‖T x - u x‖ ^ 2 := (rfl)

/-- The squared Frobenius distance is nonnegative. -/
theorem sqDist_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ}
    (T u : (∀ p, Fin (n p)) → 𝕜) : 0 ≤ sqDist T u :=
  sum_nonneg fun _ _ ↦ by positivity

/-- The squared Frobenius distance to a fixed tensor is continuous. -/
@[fun_prop]
theorem continuous_sqDist {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ}
    (T : (∀ p, Fin (n p)) → 𝕜) : Continuous (sqDist T) := by
  unfold sqDist
  fun_prop

end SqDist

variable {𝕜 : Type*} {d : ℕ} {n : Fin d → ℕ}

/-- The mode-`j` unfolding of a tensor `T`: the matrix with rows indexed by mode `j` and columns
by the other modes, whose entry at `(a, b)` is `T` at the index that is `a` at mode `j` and `b`
elsewhere. -/
def modeUnfold (T : (∀ i, Fin (n i)) → 𝕜) (j : Fin d) :
    Matrix (Fin (n j)) (∀ k : {k : Fin d // k ≠ j}, Fin (n k.val)) 𝕜 :=
  of fun a b ↦ T ((Equiv.piSplitAt j fun i ↦ Fin (n i)).symm (a, b))

/-- Unfolding `modeUnfold`. -/
theorem modeUnfold_def (T : (∀ i, Fin (n i)) → 𝕜) (j : Fin d) :
    modeUnfold T j = of fun a b ↦ T ((Equiv.piSplitAt j fun i ↦ Fin (n i)).symm (a, b)) :=
  (rfl)

/-- The entries of the mode-`j` unfolding. -/
@[simp]
theorem modeUnfold_apply (T : (∀ i, Fin (n i)) → 𝕜) (j : Fin d) (a : Fin (n j))
    (b : ∀ k : {k : Fin d // k ≠ j}, Fin (n k.val)) :
    modeUnfold T j a b = T ((Equiv.piSplitAt j fun i ↦ Fin (n i)).symm (a, b)) := (rfl)

/-- The entry of the mode-`j` unfolding at the row `x j` and the column given by the other
coordinates of `x` is `T x`. -/
theorem modeUnfold_apply_self (T : (∀ i, Fin (n i)) → 𝕜) (j : Fin d) (x : ∀ i, Fin (n i)) :
    modeUnfold T j (x j) (fun k ↦ x k.val) = T x :=
  congrArg T ((Equiv.piSplitAt j fun i ↦ Fin (n i)).symm_apply_apply x)

/-- The mode-`j` unfolding depends continuously on the tensor. -/
@[fun_prop]
theorem continuous_modeUnfold [TopologicalSpace 𝕜] (j : Fin d) :
    Continuous fun T : (∀ i, Fin (n i)) → 𝕜 ↦ modeUnfold T j :=
  continuous_matrix fun _ _ ↦ continuous_apply _

section Semiring

variable [NonUnitalNonAssocSemiring 𝕜]

/-- The action of a matrix `M` along mode `j`: the tensor whose mode-`j` unfolding is
`M * modeUnfold T j`. -/
def modeApply (j : Fin d) (M : Matrix (Fin (n j)) (Fin (n j)) 𝕜) (T : (∀ i, Fin (n i)) → 𝕜) :
    (∀ i, Fin (n i)) → 𝕜 :=
  fun x ↦ (M * modeUnfold T j) (x j) (fun k ↦ x k.val)

/-- Unfolding `modeApply`. -/
theorem modeApply_def (j : Fin d) (M : Matrix (Fin (n j)) (Fin (n j)) 𝕜)
    (T : (∀ i, Fin (n i)) → 𝕜) :
    modeApply j M T = fun x ↦ (M * modeUnfold T j) (x j) (fun k ↦ x k.val) := (rfl)

/-- The mode-`j` unfolding of `modeApply j M T` is `M * modeUnfold T j`. -/
@[simp]
theorem modeUnfold_modeApply (j : Fin d) (M : Matrix (Fin (n j)) (Fin (n j)) 𝕜)
    (T : (∀ i, Fin (n i)) → 𝕜) : modeUnfold (modeApply j M T) j = M * modeUnfold T j := by
  ext a b
  rw [modeUnfold_def, of_apply, modeApply_def]
  exact congrArg₂ (M * modeUnfold T j) (by simp) (funext fun k ↦ by simp [k.property])

/-- A matrix acts trivially along mode `j` exactly when it fixes the mode-`j` unfolding. -/
theorem modeApply_eq_self_iff (j : Fin d) (M : Matrix (Fin (n j)) (Fin (n j)) 𝕜)
    (T : (∀ i, Fin (n i)) → 𝕜) : modeApply j M T = T ↔ M * modeUnfold T j = modeUnfold T j := by
  refine ⟨fun h ↦ by rw [← modeUnfold_modeApply, h], fun h ↦ funext fun x ↦ ?_⟩
  simp only [modeApply_def]
  rw [h, modeUnfold_apply_self]

end Semiring

section CommSemiring

variable [CommSemiring 𝕜]

/-- The Kronecker action `(P₀ ⊗ ⋯ ⊗ P_{d-1}) T` of one matrix `P j` along every mode `j`. -/
def kronApply (P : ∀ j, Matrix (Fin (n j)) (Fin (n j)) 𝕜) (T : (∀ i, Fin (n i)) → 𝕜) :
    (∀ i, Fin (n i)) → 𝕜 :=
  fun x ↦ ∑ y, (∏ j, P j (x j) (y j)) * T y

/-- Unfolding `kronApply`. -/
theorem kronApply_def (P : ∀ j, Matrix (Fin (n j)) (Fin (n j)) 𝕜) (T : (∀ i, Fin (n i)) → 𝕜) :
    kronApply P T = fun x ↦ ∑ y, (∏ j, P j (x j) (y j)) * T y := (rfl)

/-- The Kronecker action is multiplicative: acting by `Q` and then by `P` is acting by the
products `P j * Q j`. -/
theorem kronApply_kronApply (P Q : ∀ j, Matrix (Fin (n j)) (Fin (n j)) 𝕜)
    (T : (∀ i, Fin (n i)) → 𝕜) :
    kronApply P (kronApply Q T) = kronApply (fun j ↦ P j * Q j) T := by
  funext x
  simp only [kronApply_def, Matrix.mul_apply, Fintype.prod_sum, prod_mul_distrib, mul_sum,
    sum_mul, mul_assoc]
  exact sum_comm

/-- The identity matrices act trivially. -/
@[simp]
theorem kronApply_one (T : (∀ i, Fin (n i)) → 𝕜) :
    kronApply (fun j ↦ (1 : Matrix (Fin (n j)) (Fin (n j)) 𝕜)) T = T := by
  funext x
  simp only [kronApply_def]
  rw [Fintype.sum_eq_single x fun y hy ↦ ?_]
  · simp [one_apply_eq]
  · obtain ⟨k, hk⟩ := Function.ne_iff.mp hy
    rw [prod_eq_zero (i := k) (mem_univ k) (by simp [one_apply_ne' hk]), zero_mul]

/-- A single matrix `M` at mode `j`, with identity matrices at the other modes, acts as
`modeApply j M`. -/
theorem kronApply_mulSingle (j : Fin d) (M : Matrix (Fin (n j)) (Fin (n j)) 𝕜)
    (T : (∀ i, Fin (n i)) → 𝕜) : kronApply (Pi.mulSingle j M) T = modeApply j M T := by
  funext x
  let e := Equiv.piSplitAt j fun i ↦ Fin (n i)
  have hj a b : e.symm (a, b) j = a := by simp [e]
  have hk a b (k : {k // k ≠ j}) : e.symm (a, b) k = b k := by simp [e, k.property]
  simp only [kronApply_def, modeApply_def]
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  simp only [Matrix.mul_apply, modeUnfold_def, of_apply]
  refine sum_congr rfl fun a _ ↦
    (Fintype.sum_eq_single (fun k : {k // k ≠ j} ↦ x k.val) fun b hb ↦ ?_).trans ?_
  · obtain ⟨k, hbk⟩ := Function.ne_iff.mp hb
    simp only [Fintype.prod_eq_mul_prod_subtype_ne _ j, hk]
    rw [prod_eq_zero (i := k) (mem_univ _)
      (by simp [Pi.mulSingle_eq_of_ne k.property, Ne.symm hbk]), mul_zero,
      zero_mul]
  · have hone : ∏ k : {k // k ≠ j},
        Pi.mulSingle (M := fun j ↦ Matrix (Fin (n j)) (Fin (n j)) 𝕜) j M k (x k) (x k) = 1 :=
      prod_eq_one fun k _ ↦ by rw [Pi.mulSingle_eq_of_ne k.property, one_apply_eq]
    simp only [Fintype.prod_eq_mul_prod_subtype_ne _ j, hj, hk, hone, Pi.mulSingle_eq_same,
      mul_one, e]

/-- If each `P j` acts trivially on `T` along mode `j`, then the Kronecker action of all the
`P j` fixes `T`. -/
theorem kronApply_eq_self_of_forall_modeApply_eq_self
    (P : ∀ j, Matrix (Fin (n j)) (Fin (n j)) 𝕜) (T : (∀ i, Fin (n i)) → 𝕜)
    (h : ∀ j, modeApply j (P j) T = T) : kronApply P T = T := by
  classical
  have key (S : Finset (Fin d)) : kronApply (fun j ↦ if j ∈ S then P j else 1) T = T := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert i S hi ih =>
      have hfac : (fun j ↦ if j ∈ insert i S then P j else 1) =
          fun j ↦ (if j ∈ S then P j else 1) *
            Pi.mulSingle (M := fun j ↦ Matrix (Fin (n j)) (Fin (n j)) 𝕜) i (P i) j := by
        funext j
        by_cases hj : j = i
        · subst hj
          simp [hi]
        · simp [hj]
      rw [hfac, ← kronApply_kronApply, kronApply_mulSingle, h, ih]
  simpa using key univ

/-- `IsTuckerLE r T`: the tensor `T` is in the Tucker format with core dimensions `r`, that is,
`T x = ∑ y, C y * ∏ j, U j (x j) (y j)` for a core tensor `C` of dimensions `r` and one factor
matrix `U j` with `r j` columns per mode. -/
def IsTuckerLE (r : Fin d → ℕ) (T : (∀ i, Fin (n i)) → 𝕜) : Prop :=
  ∃ (C : (∀ j, Fin (r j)) → 𝕜) (U : ∀ j, Matrix (Fin (n j)) (Fin (r j)) 𝕜),
    T = fun x ↦ ∑ y, C y * ∏ j, U j (x j) (y j)

/-- Unfolding `IsTuckerLE`. -/
theorem isTuckerLE_def (r : Fin d → ℕ) (T : (∀ i, Fin (n i)) → 𝕜) :
    IsTuckerLE r T ↔ ∃ (C : (∀ j, Fin (r j)) → 𝕜) (U : ∀ j, Matrix (Fin (n j)) (Fin (r j)) 𝕜),
      T = fun x ↦ ∑ y, C y * ∏ j, U j (x j) (y j) := Iff.rfl

/-- The zero tensor is in every Tucker format. -/
@[simp]
theorem isTuckerLE_zero (r : Fin d → ℕ) : IsTuckerLE r (0 : (∀ i, Fin (n i)) → 𝕜) :=
  ⟨0, 0, funext fun _ ↦ by simp⟩

/-- In the Tucker format, the mode-`j` unfolding factors through the factor matrix `U j`. -/
theorem modeUnfold_eq_mul_of_eq_sum {r : Fin d → ℕ} (C : (∀ j, Fin (r j)) → 𝕜)
    (U : ∀ j, Matrix (Fin (n j)) (Fin (r j)) 𝕜) (j : Fin d) :
    modeUnfold (fun x ↦ ∑ y, C y * ∏ j, U j (x j) (y j)) j =
      U j * of fun c b ↦
        ∑ y, if y j = c then C y * ∏ k : {k : Fin d // k ≠ j}, U k (b k) (y k) else 0 := by
  ext a b
  let e := Equiv.piSplitAt j fun i ↦ Fin (n i)
  have hj : e.symm (a, b) j = a := by simp [e]
  have hk (k : {k // k ≠ j}) : e.symm (a, b) k = b k := by simp [e, k.property]
  simp only [modeUnfold_apply, Matrix.mul_apply, of_apply, mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun y _ ↦ ?_
  simp only [sum_ite_eq, mem_univ, ite_true, Fintype.prod_eq_mul_prod_subtype_ne _ j]
  simp only [e] at hj hk
  rw [hj]
  simp only [hk]
  ring

end CommSemiring

/-- **Tucker ranks are unfolding ranks** (Hackbusch, Remark 8.4). Over a field, `T` is in the
Tucker format `r` exactly when every mode-`j` unfolding of `T` has rank at most `r j`. -/
theorem isTuckerLE_iff_rank_modeUnfold_le [Field 𝕜] (r : Fin d → ℕ)
    (T : (∀ i, Fin (n i)) → 𝕜) : IsTuckerLE r T ↔ ∀ j, (modeUnfold T j).rank ≤ r j := by
  refine ⟨fun ⟨C, U, hT⟩ j ↦ ?_, fun h ↦ ?_⟩
  · rw [rank_le_iff_exists_eq_mul, hT]
    exact ⟨U j, _, modeUnfold_eq_mul_of_eq_sum C U j⟩
  choose U W hUW using fun j ↦ exists_mul_mul_eq_self_of_rank_le (modeUnfold T j) (h j)
  have hP : kronApply (fun j ↦ U j * W j) T = T :=
    kronApply_eq_self_of_forall_modeApply_eq_self _ T fun j ↦
      (modeApply_eq_self_iff j _ T).mpr (hUW j)
  refine ⟨fun c ↦ ∑ y, (∏ j, W j (c j) (y j)) * T y, U, ?_⟩
  conv_lhs => rw [← hP]
  funext x
  simp only [kronApply_def, Matrix.mul_apply, Fintype.prod_sum, prod_mul_distrib, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun c _ ↦ sum_congr rfl fun y _ ↦ by ring

/-- **The Tucker format is closed** (Hackbusch, Lemma 8.6): over a field with continuous ring
operations and closed points, it is an intersection of preimages of the closed sets of matrices
of bounded rank under the continuous unfoldings. -/
theorem isClosed_setOf_isTuckerLE [Field 𝕜] [TopologicalSpace 𝕜] [IsTopologicalRing 𝕜]
    [T1Space 𝕜] (r : Fin d → ℕ) : IsClosed {T : (∀ i, Fin (n i)) → 𝕜 | IsTuckerLE r T} := by
  simp_rw [isTuckerLE_iff_rank_modeUnfold_le, Set.ofPred_forall]
  exact isClosed_iInter fun j ↦
    (isClosed_setOfPred_rank_le (r j)).preimage (continuous_modeUnfold j)

/-- **Best approximation in the Tucker format** (Hackbusch, Theorem 10.8): over a proper normed
field, every tensor `T` has a nearest tensor `u` in the Tucker format `r` for the squared
Frobenius distance. The format is closed and contains `0`, and a tensor far from `0` is farther
from `T` than `0` is. -/
theorem exists_isMinOn_sqDist_isTuckerLE [NormedField 𝕜] [ProperSpace 𝕜] (r : Fin d → ℕ)
    (T : (∀ i, Fin (n i)) → 𝕜) :
    ∃ u, IsTuckerLE r u ∧ ∀ w, IsTuckerLE r w → sqDist T u ≤ sqDist T w := by
  have h0 := sqDist_nonneg T 0
  have hR : 0 ≤ ‖T‖ + sqDist T 0 + 1 := by positivity
  have hfar : ∀ᶠ w in Filter.cocompact ((∀ i, Fin (n i)) → 𝕜), sqDist T 0 ≤ sqDist T w := by
    refine (tendsto_norm_cocompact_atTop.eventually_gt_atTop (‖T‖ + sqDist T 0 + 1)).mono
      fun w hw ↦ ?_
    obtain ⟨x, hx⟩ : ∃ x, ‖T‖ + sqDist T 0 + 1 < ‖w x‖ := by
      by_contra! H
      exact hw.not_ge ((pi_norm_le_iff_of_nonneg hR).mpr H)
    have h1 : ‖T x‖ ≤ ‖T‖ := norm_le_pi_norm T x
    have h2 : ‖w x‖ - ‖T x‖ ≤ ‖T x - w x‖ := by
      rw [norm_sub_rev]
      exact norm_sub_norm_le _ _
    have h3 : ‖T x - w x‖ ≤ ‖T x - w x‖ ^ 2 := le_self_pow₀ (by linarith) two_ne_zero
    have h4 : ‖T x - w x‖ ^ 2 ≤ sqDist T w :=
      single_le_sum (f := fun x ↦ ‖T x - w x‖ ^ 2) (fun _ _ ↦ by positivity) (mem_univ x)
    linarith
  obtain ⟨u, hu, hmin⟩ := (continuous_sqDist T).continuousOn.exists_isMinOn'
    (isClosed_setOf_isTuckerLE r) (isTuckerLE_zero r) (hfar.filter_mono inf_le_left)
  exact ⟨u, hu, fun w hw ↦ hmin hw⟩

end TauCeti

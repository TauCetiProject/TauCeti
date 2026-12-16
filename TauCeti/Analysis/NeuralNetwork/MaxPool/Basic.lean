/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Topology.MetricSpace.Pseudo.Pi
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Abs
import TauCeti.Data.Real.Supremum

/-!
# Max pooling and its Lipschitz constants

A max pooling layer of a neural network replaces each window of an array by the largest entry in
that window. Here the windows are an arbitrary family `S : κ → Finset ι` of finite sets of
positions, so the definition covers two-dimensional pooling over `kh × kw` windows with stride
`s` on each channel (`ι = Fin C × Fin H × Fin W`, `κ = Fin C × Fin H' × Fin W'`), as well as
overlapping, padded or irregular windows. An empty window outputs `0`.

For finitely many input and output positions (`ι` and `κ` finite), max pooling is `1`-Lipschitz
for the sup norms: each output moves by at most the largest change of an entry in its window. For
the sums of squares, the least nonnegative `L` with
`∑ k, (maxPool S x k - maxPool S y k) ^ 2 ≤ L * ∑ i, (x i - y i) ^ 2` for all `x, y` is `q`, the
largest number of windows containing one position; hence the least Lipschitz constant of max
pooling for the `ℓ²` norms is `√q`. Overlapping windows thus enlarge the `ℓ²` Lipschitz
constant, which matters when bounding the Lipschitz constant of a whole convolutional network
layer by layer.

## Main definitions

* `TauCeti.maxPool S x k`: the maximum of `x` on the window `S k`, and `0` when `S k` is empty.

## Main results

* `TauCeti.maxPool_eq_of_forall_le`: on a window where `x i` is a largest entry, the pool is
  `x i`.
* `TauCeti.exists_abs_maxPool_sub_maxPool_le`: on a nonempty window, the outputs at two inputs
  differ by at most the change of a single entry of the window.
* `TauCeti.lipschitzWith_one_maxPool`: max pooling is `1`-Lipschitz for the sup norms.
* `TauCeti.sum_sq_maxPool_sub_maxPool_le`:
  `∑ k, (maxPool S x k - maxPool S y k) ^ 2 ≤ q * ∑ i, (x i - y i) ^ 2`, with `q` the largest
  number of windows containing one position.
* `TauCeti.isLeast_sum_sq_lipschitz_maxPool`: `q` is the least nonnegative such constant.

## Prior formalizations

* B. Koonce, *Verified Deep Learning with Lean 4* (repository brettkoonce/lean4-mlir), proves the
  sup-norm bound for product windows of nonempty offset sets on `Fin` arrays
  (`LeanMlir/Proofs/Architectures/WindowMax.lean`, `Proofs.windowMax_close`).
-/

public section

open Finset

namespace TauCeti

variable {ι κ : Type*}

/-- Max pooling over the windows `S : κ → Finset ι`: output `k` is the largest entry of `x` on
the window `S k`, and `0` when `S k` is empty. -/
noncomputable def maxPool (S : κ → Finset ι) (x : ι → ℝ) : κ → ℝ :=
  fun k => if hk : (S k).Nonempty then (S k).sup' hk x else 0

variable {S : κ → Finset ι} {x y : ι → ℝ} {k : κ}

theorem maxPool_apply (S : κ → Finset ι) (x : ι → ℝ) (k : κ) :
    maxPool S x k = if hk : (S k).Nonempty then (S k).sup' hk x else 0 :=
  (rfl)

theorem maxPool_of_nonempty (hk : (S k).Nonempty) : maxPool S x k = (S k).sup' hk x := by
  simp [maxPool, hk]

@[simp]
theorem maxPool_of_eq_empty (hk : S k = ∅) : maxPool S x k = 0 := by
  simp [maxPool, hk]

/-- Every entry of a window is at most the pooled value of that window. -/
theorem le_maxPool {i : ι} (hi : i ∈ S k) : x i ≤ maxPool S x k := by
  rw [maxPool_of_nonempty ⟨i, hi⟩]
  exact le_sup' x hi

theorem maxPool_le_iff (hk : (S k).Nonempty) {a : ℝ} :
    maxPool S x k ≤ a ↔ ∀ i ∈ S k, x i ≤ a := by
  rw [maxPool_of_nonempty hk, sup'_le_iff]

/-- The pooled value of a nonempty window is attained at some position of the window. -/
theorem exists_mem_maxPool_eq (hk : (S k).Nonempty) : ∃ i ∈ S k, maxPool S x k = x i := by
  rw [maxPool_of_nonempty hk]
  exact exists_mem_eq_sup' hk x

/-- If `x i` is a largest entry of `x` on the window `S k` containing `i`, the pool of that
window is `x i`. -/
theorem maxPool_eq_of_forall_le {i : ι} (hi : i ∈ S k) (h : ∀ j ∈ S k, x j ≤ x i) :
    maxPool S x k = x i :=
  le_antisymm ((maxPool_le_iff ⟨i, hi⟩).2 h) (le_maxPool hi)

@[simp]
theorem maxPool_zero (S : κ → Finset ι) : maxPool S 0 = 0 := by
  ext k
  by_cases hk : (S k).Nonempty
  · rw [maxPool_of_nonempty hk]
    exact sup'_const hk (0 : ℝ)
  · simp [maxPool, hk]

/-- If `x i` is the pooled value of the window `S k` containing `i`, the pool at `x` exceeds the
pool at any `y` by at most `x i - y i`. -/
theorem maxPool_sub_maxPool_le {i : ι} (hi : i ∈ S k) (hxi : maxPool S x k = x i) :
    maxPool S x k - maxPool S y k ≤ x i - y i := by
  rw [hxi]
  exact sub_le_sub_left (le_maxPool hi) _

/-- On a nonempty window, the pooled values at two inputs differ by at most the change of a
single entry of the window. -/
theorem exists_abs_maxPool_sub_maxPool_le (hk : (S k).Nonempty) (x y : ι → ℝ) :
    ∃ i ∈ S k, |maxPool S x k - maxPool S y k| ≤ |x i - y i| := by
  obtain ⟨i, hi, hmax⟩ := (S k).exists_max_image (fun j => |x j - y j|) hk
  refine ⟨i, hi, ?_⟩
  rw [maxPool_of_nonempty hk, maxPool_of_nonempty hk, sup'_eq_csSup_image, sup'_eq_csSup_image]
  exact Real.abs_sSup_image_sub_sSup_image_le_of_abs_le (abs_nonneg _) hmax

/-- The squared change of the pool of one window is at most the sum of the squared changes of
the entries of that window. -/
theorem sq_maxPool_sub_maxPool_le_sum (S : κ → Finset ι) (x y : ι → ℝ) (k : κ) :
    (maxPool S x k - maxPool S y k) ^ 2 ≤ ∑ i ∈ S k, (x i - y i) ^ 2 := by
  by_cases hk : (S k).Nonempty
  · obtain ⟨i, hi, h⟩ := exists_abs_maxPool_sub_maxPool_le hk x y
    calc (maxPool S x k - maxPool S y k) ^ 2 ≤ (x i - y i) ^ 2 := sq_le_sq.2 h
      _ ≤ ∑ j ∈ S k, (x j - y j) ^ 2 :=
        single_le_sum (f := fun j => (x j - y j) ^ 2) (fun _ _ => sq_nonneg _) hi
  · simp [not_nonempty_iff_eq_empty.1 hk]

/-- The pool of the indicator of a position `i₀` is `1` on the windows containing `i₀` and `0`
on the others. -/
theorem maxPool_single [DecidableEq ι] (S : κ → Finset ι) (i₀ : ι) (k : κ) :
    maxPool S (Pi.single i₀ 1) k = if i₀ ∈ S k then 1 else 0 := by
  split_ifs with h
  · refine (maxPool_eq_of_forall_le h fun j _ => ?_).trans (Pi.single_eq_same i₀ 1)
    rw [Pi.single_eq_same, Pi.single_apply]
    split_ifs <;> norm_num
  by_cases hk : (S k).Nonempty
  · rw [maxPool_of_nonempty hk]
    exact sup'_eq_of_forall hk _ fun j hj => Pi.single_eq_of_ne (fun hji : j = i₀ => h (hji ▸ hj)) _
  · simp [maxPool, hk]

/-- Max pooling is `1`-Lipschitz for the sup norms on `ι → ℝ` and `κ → ℝ`. -/
theorem lipschitzWith_one_maxPool [Fintype ι] [Fintype κ] (S : κ → Finset ι) :
    LipschitzWith 1 (maxPool S) := by
  refine LipschitzWith.mk_one fun x y => (dist_pi_le_iff dist_nonneg).2 fun k => ?_
  by_cases hk : (S k).Nonempty
  · obtain ⟨i, -, h⟩ := exists_abs_maxPool_sub_maxPool_le hk x y
    rw [Real.dist_eq]
    exact h.trans ((Real.dist_eq _ _).symm.trans_le (dist_le_pi_dist x y i))
  · simp [maxPool, hk]

section Fintype

variable [Fintype ι] [Fintype κ] [DecidableEq ι]

/-- The `ℓ²` Lipschitz bound of max pooling: the sum of squared changes of the outputs is at most
`q` times the sum of squared changes of the inputs, where
`q = univ.sup fun i => #{k | i ∈ S k}` is the largest number of windows containing one
position. -/
theorem sum_sq_maxPool_sub_maxPool_le (S : κ → Finset ι) (x y : ι → ℝ) :
    ∑ k, (maxPool S x k - maxPool S y k) ^ 2 ≤
      ((univ.sup fun i => #{k | i ∈ S k} : ℕ) : ℝ) * ∑ i, (x i - y i) ^ 2 := by
  calc ∑ k, (maxPool S x k - maxPool S y k) ^ 2
      ≤ ∑ k, ∑ i ∈ S k, (x i - y i) ^ 2 :=
        sum_le_sum fun k _ => sq_maxPool_sub_maxPool_le_sum S x y k
    _ = ∑ i, (#{k | i ∈ S k} : ℝ) * (x i - y i) ^ 2 := by
      rw [sum_comm' (t' := univ) (s' := fun i => {k | i ∈ S k}) (by simp)]
      simp only [sum_const, nsmul_eq_mul]
    _ ≤ ∑ i, ((univ.sup fun i => #{k | i ∈ S k} : ℕ) : ℝ) * (x i - y i) ^ 2 :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
        (Nat.cast_le.2 (le_sup (f := fun i => #{k | i ∈ S k}) (mem_univ i))) (sq_nonneg _)
    _ = _ := (mul_sum ..).symm

/-- **The least `ℓ²` Lipschitz constant of max pooling.** The least `L ≥ 0` with
`∑ k, (maxPool S x k - maxPool S y k) ^ 2 ≤ L * ∑ i, (x i - y i) ^ 2` for all `x, y` is the
largest number `q` of windows containing one position (`0` when `ι` is empty). Equivalently,
`√q` is the least Lipschitz constant of max pooling for the `ℓ²` norms. -/
theorem isLeast_sum_sq_lipschitz_maxPool (S : κ → Finset ι) :
    IsLeast {L : ℝ | 0 ≤ L ∧ ∀ x y : ι → ℝ,
        ∑ k, (maxPool S x k - maxPool S y k) ^ 2 ≤ L * ∑ i, (x i - y i) ^ 2}
      ((univ.sup fun i => #{k | i ∈ S k} : ℕ) : ℝ) := by
  refine ⟨⟨Nat.cast_nonneg _, sum_sq_maxPool_sub_maxPool_le S⟩, fun L ⟨hL, h⟩ => ?_⟩
  rcases isEmpty_or_nonempty ι with hι | hι
  · simpa [univ_eq_empty] using hL
  obtain ⟨i₀, -, hi₀⟩ := exists_mem_eq_sup univ univ_nonempty fun i => #{k | i ∈ S k}
  have := h (Pi.single i₀ 1) 0
  simp only [maxPool_zero, Pi.zero_apply, sub_zero, maxPool_single] at this
  simpa [hi₀, Pi.single_apply, sum_ite_eq', sum_boole] using this

end Fintype

end TauCeti

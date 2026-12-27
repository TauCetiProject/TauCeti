/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Finset
import TauCeti.Algebra.BigOperators.Finset.Filter

/-!
# Max pooling and its Lipschitz constants

A max-pooling layer of a neural network replaces each window of positions of its input by the
largest entry in that window. Here a family of windows is any map `S : κ → Finset ι` between
index types, and `TauCeti.maxPool S x k` is the supremum of `x : ι → R` over the window `S k`,
with the value `0` on an empty window; for linearly ordered values it is attained as a maximum.
Two-dimensional max pooling over `kh × kw` windows with stride `s` on each channel of an image
with `C` channels is the case `ι = Fin C × Fin H × Fin W`,
`κ = Fin C × Fin H' × Fin W'`, with `S (c, i, j)` the positions `(c, s i + a, s j + b)`; windows
may overlap, and padded or truncated windows are allowed.

This file gives the basic API of the layer and computes its Lipschitz constants. In the sup norms
of `ι → R` and `κ → R`, for values in a linearly ordered normed group with solid norm such as `ℝ`,
the layer is `1`-Lipschitz. For the sums of squares (the `ℓ²` norms) the
least nonnegative constant `L` with
`∑ k, (maxPool S x k - maxPool S y k) ^ 2 ≤ L * ∑ i, (x i - y i) ^ 2` is
`TauCeti.windowOverlap S`, the largest number of windows containing one position; so the least
`ℓ²` Lipschitz constant of max pooling is its square root. The derivative of the layer is in
`TauCeti.Analysis.NeuralNetwork.MaxPool.Deriv`.

## Main definitions

* `TauCeti.maxPool S x`: max pooling of `x` over the windows `S`.
* `TauCeti.windowOverlap S`: the largest number of windows of `S` containing one position.

## Main results

* `TauCeti.exists_mem_abs_maxPool_sub_maxPool_le`: the change of the maximum over a nonempty
  window is bounded by the change of one entry of that window.
* `TauCeti.lipschitzWith_one_maxPool`: max pooling is `1`-Lipschitz in the sup norms.
* `TauCeti.sum_sq_maxPool_sub_maxPool_le`:
  `∑ k, (maxPool S x k - maxPool S y k) ^ 2 ≤ windowOverlap S * ∑ i, (x i - y i) ^ 2`.
* `TauCeti.isLeast_sum_sq_maxPool_sub_maxPool`: `windowOverlap S` is the least such nonnegative
  constant.
* `TauCeti.windowOverlap_product`: the overlap of a family of product windows is the product of the
  overlaps of its factors.

## References

* I. Goodfellow, Y. Bengio and A. Courville, *Deep Learning*, MIT Press, 2016, §9.3: pooling.

## Prior formalizations

* B. Koonce, *Verified Deep Learning with Lean 4* (repository brettkoonce/lean4-mlir), proves the
  sup-norm bound for max pooling over product windows on `Fin` arrays
  (`LeanMlir/Proofs/Architectures/WindowMax.lean`, `Proofs.windowMax_close`).
-/

public section

open Finset

namespace TauCeti

variable {ι κ R : Type*}

/-! ### Max pooling -/

section Order

variable [SemilatticeSup R] [Zero R]

/-- Max pooling over the family of windows `S : κ → Finset ι`: the entry at `k` is the supremum of
`x` over the window `S k` (a maximum when `R` is linearly ordered), and `0` when `S k` is
empty. -/
noncomputable def maxPool (S : κ → Finset ι) (x : ι → R) : κ → R :=
  fun k => if hk : (S k).Nonempty then (S k).sup' hk x else 0

variable (S : κ → Finset ι) (x : ι → R) {k : κ}

theorem maxPool_apply_of_nonempty (hk : (S k).Nonempty) : maxPool S x k = (S k).sup' hk x := by
  simp [maxPool, hk]

@[simp]
theorem maxPool_apply_of_eq_empty (hk : S k = ∅) : maxPool S x k = 0 := by
  simp [maxPool, hk]

variable {S x}

theorem le_maxPool {i : ι} (hi : i ∈ S k) : x i ≤ maxPool S x k := by
  rw [maxPool_apply_of_nonempty S x ⟨i, hi⟩]
  exact le_sup' x hi

theorem maxPool_le_iff (hk : (S k).Nonempty) {a : R} : maxPool S x k ≤ a ↔ ∀ i ∈ S k, x i ≤ a := by
  rw [maxPool_apply_of_nonempty S x hk, sup'_le_iff]

/-- If the entry at `j ∈ S k` is a maximum of `x` on the window `S k`, it is the pooled value. -/
theorem maxPool_eq_of_forall_le {j : ι} (hj : j ∈ S k) (h : ∀ i ∈ S k, x i ≤ x j) :
    maxPool S x k = x j :=
  le_antisymm ((maxPool_le_iff ⟨j, hj⟩).2 h) (le_maxPool hj)

variable (S) in
@[simp]
theorem maxPool_zero : maxPool S (0 : ι → R) = 0 := by
  ext k
  rcases (S k).eq_empty_or_nonempty with hk | ⟨j, hj⟩
  · simp [hk]
  · exact maxPool_eq_of_forall_le hj fun _ _ => le_rfl

/-- Max pooling of a nonnegative multiple of an indicator: the pooled value is `a` on the windows
containing its position and `0` on the others. -/
theorem maxPool_single [DecidableEq ι] (S : κ → Finset ι) (i₀ : ι) {a : R} (ha : 0 ≤ a) (k : κ) :
    maxPool S (Pi.single i₀ a) k = if i₀ ∈ S k then a else 0 := by
  split_ifs with hi₀
  · rw [maxPool_eq_of_forall_le hi₀ fun i _ => ?_, Pi.single_eq_same]
    rcases eq_or_ne i i₀ with rfl | hi
    · exact le_rfl
    · simpa [Pi.single_eq_of_ne hi] using ha
  rcases (S k).eq_empty_or_nonempty with hk | hk
  · simp [hk]
  rw [maxPool_apply_of_nonempty S _ hk]
  exact sup'_eq_of_forall hk _ fun i hi => Pi.single_eq_of_ne (ne_of_mem_of_not_mem hi hi₀) _

end Order

/-- On a nonempty window, the pooled value is attained at some position of the window. -/
theorem exists_mem_maxPool_eq [LinearOrder R] [Zero R] (S : κ → Finset ι) (x : ι → R) {k : κ}
    (hk : (S k).Nonempty) : ∃ i ∈ S k, maxPool S x k = x i := by
  rw [maxPool_apply_of_nonempty S x hk]
  exact exists_mem_eq_sup' hk x

/-! ### Lipschitz constants -/

section Lipschitz

variable (S : κ → Finset ι)

/-- If `x i` is the pooled value of the window `S k` containing `i`, the pool at `x` exceeds the
pool at any `y` by at most `x i - y i`. -/
theorem maxPool_sub_maxPool_le [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]
    {x y : ι → R} {k : κ} {i : ι} (hi : i ∈ S k) (hxi : maxPool S x k = x i) :
    maxPool S x k - maxPool S y k ≤ x i - y i := by
  rw [hxi]
  exact sub_le_sub_left (le_maxPool hi) _

/-- The change of the pooled value of a nonempty window is at most the change of one entry of the
window. -/
theorem exists_mem_abs_maxPool_sub_maxPool_le [AddCommGroup R] [LinearOrder R]
    [IsOrderedAddMonoid R] (x y : ι → R) {k : κ} (hk : (S k).Nonempty) :
    ∃ i ∈ S k, |maxPool S x k - maxPool S y k| ≤ |x i - y i| := by
  obtain ⟨i, hi, hxi⟩ := exists_mem_maxPool_eq S x hk
  obtain ⟨j, hj, hyj⟩ := exists_mem_maxPool_eq S y hk
  have h := abs_max_sub_max_le_max (x i) (x j) (y i) (y j)
  rw [max_eq_left ((le_maxPool hj).trans hxi.le), max_eq_right ((le_maxPool hi).trans hyj.le)] at h
  rw [hxi, hyj]
  rcases le_max_iff.1 h with h | h
  · exact ⟨i, hi, h⟩
  · exact ⟨j, hj, h⟩

/-- The squared change of a pooled value is at most the sum of the squared changes of the entries
of its window. -/
theorem sq_maxPool_sub_maxPool_le_sum [Ring R] [LinearOrder R] [IsOrderedRing R]
    (x y : ι → R) (k : κ) :
    (maxPool S x k - maxPool S y k) ^ 2 ≤ ∑ i ∈ S k, (x i - y i) ^ 2 := by
  rcases (S k).eq_empty_or_nonempty with hk | hk
  · simp [hk]
  obtain ⟨i, hi, h⟩ := exists_mem_abs_maxPool_sub_maxPool_le S x y hk
  have h2 := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs, sq_abs] at h2
  exact h2.trans (single_le_sum (f := fun i => (x i - y i) ^ 2) (fun _ _ => sq_nonneg _) hi)

/-- Max pooling is `1`-Lipschitz for the sup norms, for values in any linearly ordered normed group
with a solid norm. -/
theorem lipschitzWith_one_maxPool [NormedAddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]
    [HasSolidNorm R] [Fintype ι] [Fintype κ] :
    LipschitzWith 1 (maxPool S : (ι → R) → κ → R) := by
  refine LipschitzWith.mk_one fun x y => ?_
  refine (dist_pi_le_iff dist_nonneg).2 fun k => ?_
  rcases (S k).eq_empty_or_nonempty with hk | hk
  · simp [hk]
  obtain ⟨i, -, h⟩ := exists_mem_abs_maxPool_sub_maxPool_le S x y hk
  rw [dist_eq_norm]
  exact (norm_le_norm_of_abs_le_abs h).trans ((dist_eq_norm _ _).ge.trans (dist_le_pi_dist x y i))

end Lipschitz

/-! ### The `ℓ²` Lipschitz constant -/

section Overlap

variable [Fintype ι] [DecidableEq ι] [Fintype κ] (S : κ → Finset ι)

/-- The largest number of windows of `S` containing one position, `max_i #{k | i ∈ S k}`, and `0`
when `ι` is empty. -/
def windowOverlap : ℕ :=
  univ.sup fun i => #{k | i ∈ S k}

theorem windowOverlap_def : windowOverlap S = univ.sup fun i => #{k | i ∈ S k} := by
  rw [windowOverlap]

theorem card_filter_mem_le_windowOverlap (i : ι) : #{k | i ∈ S k} ≤ windowOverlap S :=
  le_sup (f := fun i => #{k | i ∈ S k}) (mem_univ i)

theorem exists_card_filter_mem_eq_windowOverlap [Nonempty ι] :
    ∃ i, #{k | i ∈ S k} = windowOverlap S := by
  obtain ⟨i, -, hi⟩ := exists_mem_eq_sup univ univ_nonempty fun i => #{k | i ∈ S k}
  exact ⟨i, hi.symm⟩

@[simp]
theorem windowOverlap_le_iff {n : ℕ} : windowOverlap S ≤ n ↔ ∀ i, #{k | i ∈ S k} ≤ n := by
  simp [windowOverlap]

@[simp]
theorem windowOverlap_of_isEmpty [IsEmpty ι] : windowOverlap S = 0 := by
  simp [windowOverlap]

/-- The windows consisting of one position each have overlap `1`. -/
@[simp]
theorem windowOverlap_singleton [Nonempty ι] :
    windowOverlap (fun i : ι => ({i} : Finset ι)) = 1 := by
  simp [windowOverlap, filter_eq, sup_const univ_nonempty]

/-- The squared `ℓ²` distance of two pooled arrays is at most `windowOverlap S` times the squared
`ℓ²` distance of the inputs. -/
theorem sum_sq_maxPool_sub_maxPool_le [Ring R] [LinearOrder R] [IsOrderedRing R]
    (x y : ι → R) :
    ∑ k, (maxPool S x k - maxPool S y k) ^ 2 ≤ windowOverlap S * ∑ i, (x i - y i) ^ 2 := by
  calc ∑ k, (maxPool S x k - maxPool S y k) ^ 2 ≤ ∑ k, ∑ i ∈ S k, (x i - y i) ^ 2 :=
        sum_le_sum fun k _ => sq_maxPool_sub_maxPool_le_sum S x y k
    _ = ∑ i, (#{k | i ∈ S k} : R) * (x i - y i) ^ 2 := by
        simpa [nsmul_eq_mul] using
          sum_sum_filter_eq_sum_card_nsmul univ univ (fun i => (x i - y i) ^ 2) (fun i k => i ∈ S k)
    _ ≤ ∑ i, (windowOverlap S : R) * (x i - y i) ^ 2 :=
        sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
          (Nat.mono_cast (card_filter_mem_le_windowOverlap S i)) (sq_nonneg _)
    _ = windowOverlap S * ∑ i, (x i - y i) ^ 2 := (mul_sum _ _ _).symm

/-- The least constant `L ≥ 0` with
`∑ k, (maxPool S x k - maxPool S y k) ^ 2 ≤ L * ∑ i, (x i - y i) ^ 2` for all `x` and `y` is the
largest number `windowOverlap S` of windows containing one position. So the least Lipschitz
constant of max pooling for the `ℓ²` norms is `√(windowOverlap S)`. -/
theorem isLeast_sum_sq_maxPool_sub_maxPool [Ring R] [LinearOrder R] [IsOrderedRing R] :
    IsLeast {L : R | 0 ≤ L ∧ ∀ x y : ι → R,
        ∑ k, (maxPool S x k - maxPool S y k) ^ 2 ≤ L * ∑ i, (x i - y i) ^ 2}
      (windowOverlap S) := by
  refine ⟨⟨Nat.cast_nonneg _, sum_sq_maxPool_sub_maxPool_le S⟩, fun L ⟨hL, h⟩ => ?_⟩
  cases isEmpty_or_nonempty ι
  · simpa using hL
  -- The indicator of a position lying in `windowOverlap S` windows attains the bound.
  obtain ⟨i₀, hi₀⟩ := exists_card_filter_mem_eq_windowOverlap S
  have := h (Pi.single i₀ 1) 0
  simpa [maxPool_single S i₀ zero_le_one, ← hi₀, Pi.single_apply] using this

end Overlap

/-! ### Product windows -/

section Product

variable {ι' κ' : Type*} [DecidableEq ι] [DecidableEq ι'] [Fintype κ] [Fintype κ']
  (S : κ → Finset ι) (T : κ' → Finset ι')

/-- The number of product windows `S k ×ˢ T k'` containing a position is the product of the numbers
of windows of `S` and of `T` containing its coordinates. -/
theorem card_filter_mem_product (x : ι × ι') :
    #{k : κ × κ' | x ∈ S k.1 ×ˢ T k.2} = #{k | x.1 ∈ S k} * #{k | x.2 ∈ T k} := by
  simp_rw [mem_product, ← univ_product_univ]
  rw [filter_product (x.1 ∈ S ·) (x.2 ∈ T ·), card_product]

/-- The largest number of product windows `S k ×ˢ T k'` containing one position is the product of
the largest numbers of windows of `S` and of `T` containing one position. -/
theorem windowOverlap_product [Fintype ι] [Fintype ι'] :
    windowOverlap (fun k : κ × κ' => S k.1 ×ˢ T k.2) = windowOverlap S * windowOverlap T := by
  simp_rw [windowOverlap, card_filter_mem_product, ← univ_product_univ, sup_product_left,
    Finset.sup_mul₀, Finset.mul_sup₀]

end Product

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.NeuralNetwork.ReLU.Constructions
public import TauCeti.Analysis.Real.AffineOffFinset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination

/-!
# One hidden layer suffices in one variable

A continuous function `g : ℝ → ℝ` that is affine off a nonempty finite set `s` is computed by a
ReLU network of depth `2` with `s.card + 1` hidden units. With `p` the largest point of `s`, the
units are `σ(x - p)` and `σ(a - x)` for `a ∈ s`, and the output bias is a constant. Conversely,
`TauCeti.exists_affineOffFinset_card_lt_prod` shows that a network of depth `2` with `k` hidden
units is affine off a set of at most `k` points. So a continuous function with `q ≥ 2` affine
pieces needs at least `q - 1` hidden units in one hidden layer, and `q` suffice.

The set `s` must be nonempty: `x ↦ x` is affine off `∅`, but a single unit computes
`x ↦ v * σ(w * x + b) + c`, which is constant on a half-line or everywhere.

## Main statements

* `TauCeti.reluNetComputes_of_affineOffFinset`: a continuous function on `ℝ` affine off a nonempty
  finite set `s` is computed by a network of widths `1, s.card + 1, 1`.

## References

* Raman Arora, Amitabh Basu, Poorya Mianjy and Anirbit Mukherjee, *Understanding Deep Neural
  Networks with Rectified Linear Units*, ICLR 2018, Theorem 2.2 and its proof in Appendix A.
-/

public section

namespace TauCeti

open Matrix

/-- One hidden layer suffices in one variable (Arora, Basu, Mianjy and Mukherjee, Theorem 2.2):
a continuous function `g : ℝ → ℝ` affine off a nonempty finite set `s` is computed by a ReLU
network of depth `2` with `s.card + 1` hidden units. -/
theorem reluNetComputes_of_affineOffFinset {g : ℝ → ℝ} {s : Finset ℝ} (hc : Continuous g)
    (hg : AffineOffFinset g s) (hs : s.Nonempty) :
    ReLUNetComputes ![1, s.card + 1, 1] fun x : Fin 1 → ℝ => g (x 0) := by
  classical
  obtain ⟨c, e, t, hg⟩ := hg.exists_eq_mul_add_add_sum_mul_max_zero hc
  set p := s.max' hs
  have hpmem : p ∈ s := s.max'_mem hs
  -- Since `x - p = σ(x - p) - σ(p - x)`, the affine part `c * x + e` is
  -- `c * σ(x - p) - c * σ(p - x) + (c * p + e)`: the unit `σ(p - x)` absorbs `-c`.
  let t' : ℝ → ℝ := fun b => t b - if b = p then c else 0
  let a : Fin s.card → ℝ := fun j => s.equivFin.symm j
  refine reluNetComputes_depth_two_iff.2 ⟨Fin.cons (fun _ => 1) fun _ _ => -1,
    Fin.cons (-p) a, Fin.cons c fun j => t' (a j), c * p + e, fun x => ?_⟩
  have hsum : ∑ j, t' (a j) * max 0 (-x 0 + a j) = ∑ b ∈ s, t' b * max 0 (b - x 0) := by
    rw [← Finset.sum_coe_sort s, ← s.equivFin.symm.sum_comp]
    simp [a, neg_add_eq_sub]
  have hp : ∑ b ∈ s, t' b * max 0 (b - x 0) =
      ∑ b ∈ s, t b * max 0 (b - x 0) - c * max 0 (p - x 0) := by
    simp only [t', sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
      hpmem, ↓reduceIte]
  have hx : max 0 (x 0 - p) - max 0 (p - x 0) = x 0 - p := by
    have h := max_zero_sub_max_neg_zero_eq_self (x 0 - p)
    rwa [neg_sub, max_comm, max_comm (p - x 0)] at h
  simp only [dotProduct, Fin.sum_univ_one]
  simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, one_mul, neg_one_mul, hsum, hp,
    hg (x 0), ← sub_eq_add_neg]
  linear_combination -c * hx

end TauCeti

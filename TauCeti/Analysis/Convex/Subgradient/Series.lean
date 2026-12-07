/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
import TauCeti.Analysis.Convex.Differentiability
import TauCeti.Analysis.Convex.Function.Topology
import TauCeti.Analysis.Convex.Subgradient.Image

/-!
# Subgradients of series of convex functions

A summable series `∑' i, c i * F i` of real convex functions with nonnegative weights on a
finite-dimensional real inner product space is not differentiable at a point where some term with
positive weight has two distinct subgradients (`TauCeti.not_differentiableAt_tsum_mul`).

## Main statements

* `TauCeti.not_differentiableAt_tsum_mul` — a summable series of convex functions with
  nonnegative weights is not differentiable where a term with positive weight has two distinct
  subgradients.
-/

public section

namespace TauCeti

open Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A summable series `∑' i, c i * F i` of real convex functions with nonnegative weights is not
differentiable at a point `x` where some term `F j` with `c j > 0` has two distinct
subgradients. -/
theorem not_differentiableAt_tsum_mul {ι : Type*} {F : ι → E → ℝ} {c : ι → ℝ}
    (hF : ∀ i, ConvexOn ℝ univ (F i)) (hc : ∀ i, 0 ≤ c i)
    (hsum : ∀ x, Summable fun i => c i * F i x) {j : ι} (hcj : 0 < c j) {x p q : E}
    (hp : ∀ y, F j x + inner ℝ (y - x) p ≤ F j y) (hq : ∀ y, F j x + inner ℝ (y - x) q ≤ F j y)
    (hpq : p ≠ q) : ¬ DifferentiableAt ℝ (fun x => ∑' i, c i * F i x) x := by
  classical
  intro hdiff
  -- Adding a subgradient of the remaining terms gives two distinct subgradients of the sum.
  -- Split off the `j`-th term; the rest is convex and has a subgradient `r` at `x`.
  set c' : ι → ℝ := Function.update c j 0
  have hc' (i : ι) : 0 ≤ c' i := by
    rcases eq_or_ne i j with rfl | hij
    · simp [c']
    · simp [c', hij, hc i]
  have hsum' (y : E) : Summable fun i => c' i * F i y :=
    ((hsum y).update j 0).congr fun i => by
      rcases eq_or_ne i j with rfl | hij <;> simp [c', *]
  have hsplit (y : E) : ∑' i, c i * F i y = c j * F j y + ∑' i, c' i * F i y := by
    rw [(hsum y).tsum_eq_add_tsum_ite j]
    congr 1
    exact tsum_congr fun i => by rcases eq_or_ne i j with rfl | hij <;> simp [c', *]
  obtain ⟨r, hr⟩ := (convexOn_tsum convex_univ (fun i => (hF i).smul (hc' i))
    fun y _ => hsum' y).exists_forall_add_inner_le isOpen_univ (mem_univ x)
  have hsubgrad {s : E} (hs : ∀ y, F j x + inner ℝ (y - x) s ≤ F j y) (y : E) :
      ∑' i, c i * F i x + inner ℝ (y - x) (c j • s + r) ≤ ∑' i, c i * F i y := by
    have hry := hr y (mem_univ y)
    simp only [smul_eq_mul] at hry
    rw [hsplit, hsplit, inner_add_right, real_inner_smul_right]
    nlinarith [hs y, hcj]
  have heq := eq_of_forall_add_inner_le_of_differentiableAt hdiff (hsubgrad hp) (hsubgrad hq)
  have h : c j • (p - q) = 0 := by
    rw [smul_sub]
    exact sub_eq_zero.2 (add_right_cancel heq)
  rw [smul_eq_zero, sub_eq_zero] at h
  exact h.elim hcj.ne' hpq

end TauCeti

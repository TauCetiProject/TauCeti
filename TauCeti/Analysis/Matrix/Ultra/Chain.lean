/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import TauCeti.Analysis.Matrix.Ultra.Mul
public import TauCeti.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.LinearAlgebra.LinearMap.Comp

/-!
# Ultrametric bounds along finite chains of matrix kernels

Let `A j : Matrix (I (j + 1)) (I j) R` be a chain of rectangular matrices over a commutative
semiring, with finite index types that may change from stage to stage, and let
`LinearMap.compUpTo (fun j ↦ (A j).mulVecLin) n` be the composite of the first `n` stages. After
applying a coefficient homomorphism `f : R →ₙ+* S` to an ultrametric ring, entry bounds
`‖f (A j i k)‖ ≤ B j` multiply along the chain, with no factor for the sizes of the intermediate
index types (`IsUltrametricDist.norm_comp_compUpTo_mulVecLin_le`). The source ring `R` need not
carry a norm.

A finite combination of such chains with coefficients of norm at most one obeys the same bound as
its summands (`IsUltrametricDist.norm_map_sum_mul_compUpTo_mulVecLin_apply_le`). If moreover the
input coordinates have norm at most one and the kernel entries are bounded by `p ^ r j`, the
combination is bounded by `p ^ ∑ j < n, r j`
(`IsUltrametricDist.norm_map_sum_mul_compUpTo_mulVecLin_apply_le_rpow`). For a chain of class
sums, the indices at each stage are pairs of a class representative and a coefficient coordinate.

## Provenance

Adapted from Tau Ceti PR #49183 by sqrt-of-2. The class-sum application is
`New.Data.gaugeLe_chainCombination` in `New/UpperBound/Divisibility/ChainValuation.lean` of
[grh-lean](https://github.com/lsernau/grh-lean) at revision `72fead1` (Apache 2.0, Copyright 2026
Anthropic, PBC).
-/

public section

open Finset
open scoped Matrix

namespace IsUltrametricDist

variable {R S : Type*} [CommSemiring R] [NonUnitalSeminormedRing S] [IsUltrametricDist S]
  {I : ℕ → Type*} [∀ j, Fintype (I j)]

/-- **Ultrametric bound along a matrix chain.** If the input coordinates have norm at most `C`
and the entries of the `j`-th matrix have norm at most `B j` after `f`, then the output of the
first `n` stages has sup norm at most `(∏ j < n, B j) * C` after `f`. Only the matrices before
stage `n` are constrained. -/
theorem norm_comp_compUpTo_mulVecLin_le (f : R →ₙ+* S) (A : ∀ j, Matrix (I (j + 1)) (I j) R)
    {v : I 0 → R} {C : ℝ} (hC : 0 ≤ C) (hv : ∀ i, ‖f (v i)‖ ≤ C) {B : ℕ → ℝ}
    {n : ℕ} (hB : ∀ j < n, 0 ≤ B j) (hA : ∀ j < n, ∀ i k, ‖f (A j i k)‖ ≤ B j) :
    ‖f ∘ LinearMap.compUpTo (fun j ↦ (A j).mulVecLin) n v‖ ≤ (∏ j ∈ range n, B j) * C := by
  induction n with
  | zero =>
    rw [LinearMap.compUpTo_zero_apply, range_zero, prod_empty, one_mul]
    exact (pi_norm_le_iff_of_nonneg hC).2 fun i ↦ by simpa only [Function.comp_apply] using hv i
  | succ n ih =>
    have hmap : f ∘ LinearMap.compUpTo (fun j ↦ (A j).mulVecLin) (n + 1) v =
        (A n).map f *ᵥ (f ∘ LinearMap.compUpTo (fun j ↦ (A j).mulVecLin) n v) := by
      funext i
      simp only [Function.comp_apply, LinearMap.compUpTo_succ_apply, Matrix.mulVecLin_apply,
        Matrix.mulVec_apply_eq_sum, Matrix.map_apply, map_sum, map_mul]
    rw [hmap, prod_range_succ, mul_right_comm, mul_comm _ (B n)]
    refine (Matrix.norm_mulVec_le_of_norm_le (hB n n.lt_succ_self) (fun i k ↦ ?_) _).trans
      (mul_le_mul_of_nonneg_left (ih (fun j hj ↦ hB j (Nat.lt_succ_of_lt hj))
        fun j hj ↦ hA j (Nat.lt_succ_of_lt hj)) (hB n n.lt_succ_self))
    simpa only [Matrix.map_apply] using hA n n.lt_succ_self i k

/-- A combination of matrix chains with coefficients of norm at most one after `f` has the
same coordinate bound `(∏ j < n, B j) * C` as its summands. The chains may differ from summand
to summand, as long as they share the index types and the bounds. -/
theorem norm_map_sum_mul_compUpTo_mulVecLin_apply_le {X : Type*} (f : R →ₙ+* S)
    (A : X → ∀ j, Matrix (I (j + 1)) (I j) R) (t : Finset X) {c : X → R}
    (hc : ∀ x ∈ t, ‖f (c x)‖ ≤ 1) {v : X → I 0 → R} {C : ℝ} (hC : 0 ≤ C)
    (hv : ∀ x ∈ t, ∀ i, ‖f (v x i)‖ ≤ C) {B : ℕ → ℝ} {n : ℕ} (hB : ∀ j < n, 0 ≤ B j)
    (hA : ∀ x ∈ t, ∀ j < n, ∀ i k, ‖f (A x j i k)‖ ≤ B j) (i : I n) :
    ‖f (∑ x ∈ t, c x * LinearMap.compUpTo (fun j ↦ (A x j).mulVecLin) n (v x) i)‖ ≤
      (∏ j ∈ range n, B j) * C := by
  rw [map_sum]
  refine norm_sum_le_of_forall_le_of_nonneg
    (mul_nonneg (prod_nonneg fun j hj ↦ hB j (mem_range.1 hj)) hC) fun x hx ↦ ?_
  have hchain := (norm_le_pi_norm _ i).trans
    (norm_comp_compUpTo_mulVecLin_le f (A x) hC (hv x hx) hB (hA x hx))
  rw [map_mul, ← one_mul ((∏ j ∈ range n, B j) * C)]
  exact norm_mul_le_of_le (hc x hx) hchain

/-- For coefficients and input coordinates of norm at most one after `f`, entry bounds
`p ^ r j` on the kernels give the bound `p ^ ∑ j < n, r j` on the combined chain. The
exponents may have either sign. -/
theorem norm_map_sum_mul_compUpTo_mulVecLin_apply_le_rpow {X : Type*} (f : R →ₙ+* S)
    (A : X → ∀ j, Matrix (I (j + 1)) (I j) R) (t : Finset X) {c : X → R}
    (hc : ∀ x ∈ t, ‖f (c x)‖ ≤ 1) {v : X → I 0 → R} (hv : ∀ x ∈ t, ∀ i, ‖f (v x i)‖ ≤ 1)
    {p : ℝ} (hp : 0 ≤ p) {r : ℕ → ℝ} {n : ℕ}
    (hA : ∀ x ∈ t, ∀ j < n, ∀ i k, ‖f (A x j i k)‖ ≤ p ^ r j) (i : I n) :
    ‖f (∑ x ∈ t, c x * LinearMap.compUpTo (fun j ↦ (A x j).mulVecLin) n (v x) i)‖ ≤
      p ^ ∑ j ∈ range n, r j := by
  refine (norm_map_sum_mul_compUpTo_mulVecLin_apply_le f A t hc zero_le_one hv
    (fun j _ ↦ Real.rpow_nonneg hp (r j)) hA i).trans ?_
  rw [mul_one]
  exact Real.prod_rpow_le_rpow_sum hp r _

end IsUltrametricDist

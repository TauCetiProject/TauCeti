/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.LinearAlgebra.Matrix.IteratedMulVec

/-!
# Ultrametric bounds for finite chains of matrix kernels

If every entry of a kernel is bounded by `p ^ r`, applying the kernel to a vector increases its
coordinate bound by at most this factor, independently of the number of input coordinates.
Consequently a finite linear combination of chains with integral coefficients has a bound with
the sum of the step exponents. For a chain of class sums, the indices at each stage are pairs
of a class representative and a coefficient coordinate. One can test all bounds after a ring
homomorphism to an ultrametric ring without assuming that the source carries the same norm.

The class-sum application is `New.Data.gaugeLe_chainCombination` in
`New/UpperBound/Divisibility/ChainValuation.lean` of
[grh-lean](https://github.com/lsernau/grh-lean) at revision `72fead1`.
-/

public section

open Finset
open scoped NNReal

namespace Matrix

/-- In an ultrametric ring, a matrix whose entries are bounded by `B` sends a vector with
coordinates bounded by `C` to one with coordinates bounded by `B * C`. -/
theorem norm_mulVec_apply_le_of_forall_le {S m k : Type*} [SeminormedRing S] [IsUltrametricDist S]
    [Fintype k] {A : Matrix m k S} {v : k → S} {B C : ℝ≥0}
    (hA : ∀ i j, ‖A i j‖ ≤ B) (hv : ∀ j, ‖v j‖ ≤ C) (i : m) :
    ‖(A *ᵥ v) i‖ ≤ (B : ℝ) * C := by
  rw [Matrix.mulVec, dotProduct]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun j _ ↦
    (norm_mul_le _ _).trans (mul_le_mul (hA i j) (hv j) (norm_nonneg _) B.coe_nonneg)

/-- Coordinate bounds multiply under iteration, with no factor for the number of intermediate
indices. The bound at stage `j` need only hold for the first `n` matrices. -/
theorem norm_mulVecChain_apply_le {S : Type*} [SeminormedRing S] [IsUltrametricDist S]
    {I : ℕ → Type*} [∀ j, Fintype (I j)] (A : ∀ j, Matrix (I (j + 1)) (I j) S)
    {v : I 0 → S} {C : ℝ≥0} (hv : ∀ i, ‖v i‖ ≤ C) (B : ℕ → ℝ≥0) (n : ℕ)
    (hA : ∀ j < n, ∀ i k, ‖A j i k‖ ≤ B j) (i : I n) :
    ‖mulVecChain A v n i‖ ≤ ↑((∏ j ∈ range n, B j) * C) := by
  induction n with
  | zero => simpa using hv i
  | succ n ih =>
    rw [mulVecChain_succ, prod_range_succ]
    simpa only [NNReal.coe_mul, mul_left_comm, mul_comm, mul_assoc] using
      norm_mulVec_apply_le_of_forall_le (hA n (Nat.lt_succ_self n))
        (ih (fun j hj ↦ hA j (Nat.lt_succ_of_lt hj))) i

/-- An integral linear combination of matrix chains has the same coordinate bound as its
individual summands. All the entry and coefficient bounds are tested after `f`. The same
bound works for chains at any output coordinate, even when some intermediate index type
is empty. -/
theorem norm_map_sum_mulVecChain_apply_le {R S X : Type*} [NonAssocSemiring R] [SeminormedRing S]
    [IsUltrametricDist S] {I : ℕ → Type*} [∀ j, Fintype (I j)]
    (A : X → ∀ j, Matrix (I (j + 1)) (I j) R) (f : R →+* S) (t : Finset X)
    (c : X → R) (hc : ∀ x ∈ t, ‖f (c x)‖ ≤ 1) {v : X → I 0 → R}
    {C : ℝ≥0} (hv : ∀ x ∈ t, ∀ i, ‖f (v x i)‖ ≤ C) (B : ℕ → ℝ≥0) (n : ℕ)
    (hA : ∀ x ∈ t, ∀ j < n, ∀ i k, ‖f (A x j i k)‖ ≤ B j) (i : I n) :
    ‖f (∑ x ∈ t, c x * mulVecChain (A x) (v x) n i)‖ ≤ ↑((∏ j ∈ range n, B j) * C) := by
  rw [map_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun x hx ↦ ?_
  have hchain : ‖f (mulVecChain (A x) (v x) n i)‖ ≤ ↑((∏ j ∈ range n, B j) * C) := by
    rw [← Function.comp_apply (f := f), map_mulVecChain]
    exact norm_mulVecChain_apply_le _ (hv x hx) B n (hA x hx) i
  rw [map_mul]
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (hc x hx)).trans hchain)

/-- For integral inputs and coefficients, bounds `p ^ r j` on the kernels give the bound
`p ^ (∑ j < n, r j)` on the combined chain. Exponents can have either sign. -/
theorem norm_map_sum_mulVecChain_apply_le_rpow {R S X : Type*} [NonAssocSemiring R]
    [SeminormedRing S] [IsUltrametricDist S] {I : ℕ → Type*} [∀ j, Fintype (I j)]
    (A : X → ∀ j, Matrix (I (j + 1)) (I j) R) (f : R →+* S) (t : Finset X)
    (c : X → R) (hc : ∀ x ∈ t, ‖f (c x)‖ ≤ 1) {v : X → I 0 → R}
    (hv : ∀ x ∈ t, ∀ i, ‖f (v x i)‖ ≤ 1) {p : ℝ} (hp : 0 ≤ p) (r : ℕ → ℝ) (n : ℕ)
    (hA : ∀ x ∈ t, ∀ j < n, ∀ i k, ‖f (A x j i k)‖ ≤ p ^ r j) (i : I n) :
    ‖f (∑ x ∈ t, c x * mulVecChain (A x) (v x) n i)‖ ≤ p ^ (∑ j ∈ range n, r j) := by
  let B (j : ℕ) : ℝ≥0 := ⟨p ^ r j, Real.rpow_nonneg hp _⟩
  have hprod : (∏ j ∈ range n, p ^ r j) ≤ p ^ (∑ j ∈ range n, r j) := by
    clear i hA
    induction n with
    | zero => simp
    | succ n ih =>
      rw [prod_range_succ, sum_range_succ]
      exact (mul_le_mul_of_nonneg_right ih (Real.rpow_nonneg hp _)).trans (Real.le_rpow_add hp ..)
  have hbound := norm_map_sum_mulVecChain_apply_le A f t c hc (C := 1) hv B n hA i
  rw [mul_one, NNReal.coe_prod] at hbound
  exact hbound.trans hprod

end Matrix

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Polynomial.Path
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Matrix products and polynomial tests on paths

A degree bound on the entries of a matrix path gives a degree bound on
each polynomial test, uniform under multiplication by a fixed matrix.
-/

public section

open Polynomial TauCeti.Polynomial

variable {ι κ σ : Type*} {d e : ℕ}

namespace Polynomial

/-- Constant coordinates have degree zero. -/
theorem isPolynomialPath_const (v : ι → ℝ) : IsPolynomialPath 0 (fun _ ↦ v) :=
  ⟨fun i ↦ ⟨C (v i), (natDegree_C _).le, fun _ ↦ eval_C⟩⟩

end Polynomial

namespace TauCeti.Polynomial

/-- The degree bound for the scalar product is the sum of the two bounds. -/
theorem IsPolynomialPath.dotProduct [Fintype ι] {v w : ℝ → ι → ℝ}
    (hv : IsPolynomialPath d v) (hw : IsPolynomialPath e w) :
    ∃ p : ℝ[X], p.natDegree ≤ d + e ∧ ∀ t, p.eval t = _root_.dotProduct (v t) (w t) := by
  choose p hp hv' using hv.exists_polynomial
  choose q hq hw' using hw.exists_polynomial
  refine ⟨∑ i, p i * q i, ?_, fun t ↦ ?_⟩
  · apply natDegree_sum_le_of_forall_le
    exact fun i _ ↦ natDegree_mul_le.trans (Nat.add_le_add (hp i) (hq i))
  · simp [eval_finsetSum, hv', hw', _root_.dotProduct]

/-- Multiplication by a polynomial matrix path sends a fixed vector to a
polynomial path of the same degree bound. -/
theorem IsPolynomialPath.mulVec [Fintype κ] {M : ℝ → Matrix ι κ ℝ}
    (hM : IsPolynomialPath d (fun t ↦ Function.uncurry (M t))) (v : κ → ℝ) :
    IsPolynomialPath d (fun t ↦ (M t).mulVec v) := by
  refine ⟨fun i ↦ ?_⟩
  have hrow : IsPolynomialPath d (fun t ↦ M t i) :=
    ⟨fun j ↦ hM.exists_polynomial (i, j)⟩
  exact hrow.dotProduct (isPolynomialPath_const v)

/-- The degree bound for matrix products is the sum of the two bounds. -/
theorem IsPolynomialPath.matrix_mul [Fintype κ] {M : ℝ → Matrix ι κ ℝ}
    {N : ℝ → Matrix κ σ ℝ}
    (hM : IsPolynomialPath d (fun t ↦ Function.uncurry (M t)))
    (hN : IsPolynomialPath e (fun t ↦ Function.uncurry (N t))) :
    IsPolynomialPath (d + e) (fun t ↦ Function.uncurry (M t * N t)) := by
  refine ⟨fun ⟨i, j⟩ ↦ ?_⟩
  have hrow : IsPolynomialPath d (fun t ↦ M t i) :=
    ⟨fun k ↦ hM.exists_polynomial (i, k)⟩
  have hcol : IsPolynomialPath e (fun t k ↦ N t k j) :=
    ⟨fun k ↦ hN.exists_polynomial (k, j)⟩
  exact hrow.dotProduct hcol

end TauCeti.Polynomial

namespace MvPolynomial

/-- Composition with a polynomial preserves a uniform degree bound.
The new bound depends only on the polynomial and the old bound. -/
theorem exists_degree_bound_eval (d : ℕ) (p : MvPolynomial ι ℝ) :
    ∃ k : ℕ, ∀ f : ℝ → ι → ℝ, IsPolynomialPath d f →
      ∃ q : ℝ[X], q.natDegree ≤ k ∧ ∀ t, q.eval t = eval (f t) p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    exact ⟨0, fun _ _ ↦ ⟨Polynomial.C a, by simp, fun _ ↦ by simp⟩⟩
  | add p q hp hq =>
    obtain ⟨m, hm⟩ := hp
    obtain ⟨n, hn⟩ := hq
    refine ⟨max m n, fun f hf ↦ ?_⟩
    obtain ⟨a, ha, he⟩ := hm f hf
    obtain ⟨b, hb, he'⟩ := hn f hf
    exact ⟨a + b, Polynomial.natDegree_add_le _ _ |>.trans (max_le_max ha hb),
      fun t ↦ by simp [he, he']⟩
  | mul_X p i hp =>
    obtain ⟨m, hm⟩ := hp
    refine ⟨m + d, fun f hf ↦ ?_⟩
    obtain ⟨a, ha, he⟩ := hm f hf
    obtain ⟨b, hb, he'⟩ := hf.exists_polynomial i
    exact ⟨a * b, Polynomial.natDegree_mul_le.trans (Nat.add_le_add ha hb),
      fun t ↦ by simp [he, he']⟩

end MvPolynomial

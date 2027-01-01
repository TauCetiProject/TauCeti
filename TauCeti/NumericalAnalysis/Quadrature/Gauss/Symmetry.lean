/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.Chebyshev
public import TauCeti.Analysis.OrthogonalPolynomials.GaussQuadrature
public import TauCeti.Analysis.SpecialFunctions.Legendre.Measure
import Mathlib.MeasureTheory.Group.Integral

/-!
# Symmetry of Gauss quadrature

Exactness through degree `2m - 1` for a symmetric measure forces any `m`-node rule to vanish
on *all* odd functions. Interpolating on the union of the nodes and their reflections
allows one to compare the rule with its reflection without having to pair the nodes.

In particular, only even Chebyshev modes can contribute to the Gauss–Legendre quadrature
error of a function with an absolutely convergent Chebyshev expansion.
-/

public section

open Polynomial Finset MeasureTheory

namespace TauCeti

open OrthogonalPolynomials

variable {μ : Measure ℝ} [μ.IsNegInvariant]

/-- For a measure invariant under negation, an `m`-node rule exact on polynomials of degree
below `2m` vanishes on every odd function, without any regularity assumption on the function. -/
theorem sum_mul_eq_zero_of_exact_of_odd {ι : Type*} [Fintype ι] {w x : ι → ℝ}
    (hexact : ∀ p : ℝ[X], p.natDegree < 2 * Fintype.card ι →
      ∫ t, p.eval t ∂μ = ∑ i, w i * p.eval (x i))
    {f : ℝ → ℝ} (hf : ∀ t, f (-t) = -f t) :
    ∑ i, w i * f (x i) = 0 := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl h => simp
  | inr h =>
    let s := univ.image x ∪ univ.image (fun i ↦ -x i)
    have hs : #s ≤ 2 * Fintype.card ι := by
      rw [two_mul, ← card_univ]
      exact (card_union_le _ _).trans (add_le_add card_image_le card_image_le)
    let p := Lagrange.interpolate s id f
    have hp : p.natDegree < 2 * Fintype.card ι := by
      have hpos := Fintype.card_pos (α := ι)
      exact (natDegree_le_of_degree_le
        (Lagrange.degree_interpolate_le (s := s) (v := id) f (Set.injOn_id _))).trans_lt (by omega)
    have heval (t : ℝ) (ht : t ∈ s) : p.eval t = f t :=
      Lagrange.eval_interpolate_at_node f (Set.injOn_id _) ht
    have h₁ (i : ι) : p.eval (x i) = f (x i) :=
      heval _ (mem_union_left _ (mem_image_of_mem x (mem_univ i)))
    have h₂ (i : ι) : p.eval (-x i) = -f (x i) :=
      (heval _ (mem_union_right _ (mem_image_of_mem (fun j ↦ -x j) (mem_univ i)))).trans (hf _)
    have hneg := hexact (p.comp (-X)) (by simpa [natDegree_comp] using hp)
    simp only [eval_comp, eval_neg, eval_X, h₂, mul_neg, sum_neg_distrib] at hneg
    rw [integral_neg_eq_self (fun t ↦ p.eval t) μ, hexact p hp] at hneg
    simp only [h₁] at hneg
    linarith

/-- Gauss quadrature for a symmetric orthogonality measure vanishes on every odd function. -/
theorem OrthogonalPolynomials.IsOrthogonalityMeasure.sum_christoffelNumber_mul_of_odd
    (hμ : IsOrthogonalityMeasure μ) (n : ℕ) {f : ℝ → ℝ} (hf : ∀ t, f (-t) = -f t) :
    ∑ i, christoffelNumber μ n i * f (zeros μ n i) = 0 :=
  sum_mul_eq_zero_of_exact_of_odd (μ := μ)
    (fun p hp ↦ hμ.integral_eq_sum_christoffelNumber (by simpa using hp)) hf

/-- Gauss–Legendre quadrature vanishes on every odd Chebyshev polynomial, even above
the degree of exactness. -/
theorem sum_christoffelNumber_legendreMeasure_mul_eval_T_of_odd (n : ℕ) {k : ℕ} (hk : Odd k) :
    ∑ i, christoffelNumber legendreMeasure n i *
      (Chebyshev.T ℝ k).eval (zeros legendreMeasure n i) = 0 := by
  refine isOrthogonalityMeasure_legendreMeasure.sum_christoffelNumber_mul_of_odd n
    (f := fun t ↦ (Chebyshev.T ℝ k).eval t) fun t ↦ ?_
  simp [Chebyshev.T_eval_neg, Int.negOnePow_odd _ (by exact_mod_cast hk.natCast)]

end TauCeti

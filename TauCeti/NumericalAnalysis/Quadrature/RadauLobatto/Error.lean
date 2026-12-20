/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.Quadrature.RadauLobatto.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import TauCeti.NumericalAnalysis.Quadrature.HermiteError

/-!
# The error of the Gauss-Radau and Gauss-Lobatto rules

Let `μ` be an orthogonality measure concentrated on `[a, b]`. For `f` of class `C^{2n+1}` on
`[a, b]`, the `(n + 1)`-point Radau rule with the fixed node `a` has the error
`γ f⁽²ⁿ⁺¹⁾(ξ) / (2n+1)!` for some `ξ ∈ [a, b]`, where `γ > 0` is the squared norm of the `n`-th
monic orthogonal polynomial of the Radau measure `|x - a| dμ(x)`. For `f` of class `C^{2n+2}` on
`[a, b]`, the `(n + 2)`-point Lobatto rule with the fixed nodes `a` and `b` has the error
`-γ f⁽²ⁿ⁺²⁾(ξ) / (2n+2)!`, with `γ > 0` the squared norm of the `n`-th monic orthogonal polynomial
of the Lobatto measure `|x - a| |x - b| dμ(x)`. Derivatives are taken within `[a, b]`.

Both are instances of `TauCeti.exists_quadrature_remainder_of_exact`, with the prescribed nodes of
multiplicity one and the other nodes of multiplicity two. The signs are those of
`(x - a) π_n(x)² ≥ 0` and `(x - a) (x - b) π_n(x)² ≤ 0` on `[a, b]`.

## Main results

* `TauCeti.OrthogonalPolynomials.exists_radau_remainder`: the error of the Radau rule.
* `TauCeti.OrthogonalPolynomials.exists_lobatto_remainder`: the error of the Lobatto rule.

## References

* W. Gautschi, *Orthogonal Polynomials: Computation and Approximation*, Oxford University Press,
  2004, §1.4.2, (1.4.23)–(1.4.24), p. 26.
-/

public section

open MeasureTheory Polynomial Set
open scoped Nat

namespace TauCeti.OrthogonalPolynomials

variable {μ : Measure ℝ} {a b : ℝ} {f : ℝ → ℝ}

/-- **The error of the Radau rule** (Gautschi, (1.4.23)). Let `μ` be an orthogonality measure
concentrated on `[a, b]`, and let `γ` be the squared norm of the `n`-th monic orthogonal polynomial
of the Radau measure `radauMeasure μ a`. Then `γ > 0`, and for `f` of class `C^{2n+1}` on `[a, b]`
the error of the `(n + 1)`-point Radau rule is `f⁽²ⁿ⁺¹⁾(ξ) / (2n+1)! * γ` for some `ξ ∈ [a, b]`. -/
theorem exists_radau_remainder (hμ : IsOrthogonalityMeasure μ) (hab : ∀ᵐ x ∂μ, x ∈ Icc a b)
    (n : ℕ) (hf : ContDiffOn ℝ (2 * n + 1 : ℕ) f (Icc a b)) :
    0 < normSq (radauMeasure μ a) (monic (radauMeasure μ a)) n ∧
      ∃ ξ ∈ Icc a b, (∫ x, f x ∂μ) -
          ∑ i, interpWeight μ (radauNode μ a n) i * f (radauNode μ a n i) =
        iteratedDerivWithin (2 * n + 1) f (Icc a b) ξ / (2 * n + 1)! *
          normSq (radauMeasure μ a) (monic (radauMeasure μ a)) n := by
  have hμa := isOrthogonalityMeasure_radauMeasure hμ a
  have ha : ∀ᵐ x ∂μ, a ≤ x := hab.mono fun _ hx ↦ hx.1
  have hlt := hμ.zeros_mem_Ioo hab 1 0
  have hle : a ≤ b := (hlt.1.trans hlt.2).le
  have := hμ.isFiniteMeasure
  refine ⟨hμa.normSq_pos (monic_ne_zero _ n), ?_⟩
  -- the node `a` is simple and the interior nodes are double
  let m : Fin (n + 1) → ℕ := Fin.cons 1 fun _ ↦ 2
  have hN : ∑ i, m i = 2 * n + 1 := by simp [m, Fin.sum_univ_succ]; ring
  have hW (x : ℝ) : ∏ i, (x - radauNode μ a n i) ^ m i =
      (x - a) * ((monic (radauMeasure μ a) n).eval x * (monic (radauMeasure μ a) n).eval x) := by
    simp [m, Fin.prod_univ_succ, hμa.monic_eq_prod_zeros n, eval_prod, Finset.prod_mul_distrib, sq]
  have h := exists_quadrature_remainder_of_exact (v := radauNode μ a n) (m := m)
    (w := interpWeight μ (radauNode μ a n)) (f := f) hle hab
    (Fin.cases (by simpa using hle)
      fun i ↦ by simpa using Ioo_subset_Icc_self (zeros_radauMeasure_mem_Ioo hμ hab n i))
    (Fin.cases (by simp [m]) fun i ↦ by simp [m])
    (fun q hq ↦ integral_eval_eq_sum_interpWeight_radauNode_mul hμ ha (by omega))
    (.inl <| ha.mono fun x hx ↦ by
      simpa only [hW, Pi.zero_apply] using mul_nonneg (sub_nonneg.2 hx) (mul_self_nonneg _))
    (by rwa [hN])
  simpa only [hN, hW, ← pairing_radauMeasure ha, ← normSq_def] using h

/-- **The error of the Lobatto rule** (Gautschi, (1.4.24)). Let `μ` be an orthogonality measure
concentrated on `[a, b]`, and let `γ` be the squared norm of the `n`-th monic orthogonal polynomial
of the Lobatto measure `lobattoMeasure μ a b`. Then `γ > 0`, and for `f` of class `C^{2n+2}` on
`[a, b]` the error of the `(n + 2)`-point Lobatto rule is `-(f⁽²ⁿ⁺²⁾(ξ) / (2n+2)! * γ)` for some
`ξ ∈ [a, b]`. -/
theorem exists_lobatto_remainder (hμ : IsOrthogonalityMeasure μ) (hab : ∀ᵐ x ∂μ, x ∈ Icc a b)
    (n : ℕ) (hf : ContDiffOn ℝ (2 * n + 2 : ℕ) f (Icc a b)) :
    0 < normSq (lobattoMeasure μ a b) (monic (lobattoMeasure μ a b)) n ∧
      ∃ ξ ∈ Icc a b, (∫ x, f x ∂μ) -
          ∑ i, interpWeight μ (lobattoNode μ a b n) i * f (lobattoNode μ a b n i) =
        -(iteratedDerivWithin (2 * n + 2) f (Icc a b) ξ / (2 * n + 2)! *
          normSq (lobattoMeasure μ a b) (monic (lobattoMeasure μ a b)) n) := by
  have hμab := isOrthogonalityMeasure_lobattoMeasure hμ a b
  have hlt := hμ.zeros_mem_Ioo hab 1 0
  have hle : a ≤ b := (hlt.1.trans hlt.2).le
  have := hμ.isFiniteMeasure
  refine ⟨hμab.normSq_pos (monic_ne_zero _ n), ?_⟩
  -- the nodes `a` and `b` are simple and the interior nodes are double
  let m : Fin (n + 2) → ℕ := Fin.cons 1 (Fin.snoc (fun _ ↦ 2) 1)
  have hm0 : m 0 = 1 := by simp [m]
  have hm1 (i : Fin n) : m i.castSucc.succ = 2 := by simp [m]
  have hm2 : m (Fin.last (n + 1)) = 1 := by rw [← Fin.succ_last]; simp [m]
  have hN : ∑ i, m i = 2 * n + 2 := by
    simp [Fin.sum_univ_succ (n := n + 1), Fin.sum_univ_castSucc (n := n), hm0, hm1, hm2]; ring
  have hW (x : ℝ) : ∏ i, (x - lobattoNode μ a b n i) ^ m i = -((x - a) * (b - x) *
      ((monic (lobattoMeasure μ a b) n).eval x * (monic (lobattoMeasure μ a b) n).eval x)) := by
    simp only [Fin.prod_univ_succ (n := n + 1), Fin.prod_univ_castSucc (n := n), Fin.succ_last,
      hm0, hm1, hm2, lobattoNode_zero, lobattoNode_succ_castSucc, lobattoNode_last, pow_one,
      Finset.prod_pow, hμab.monic_eq_prod_zeros n, eval_prod, eval_sub, eval_X, eval_C]
    ring
  have hv : ∀ i, lobattoNode μ a b n i ∈ Icc a b :=
    Fin.cases (by simpa using hle) <| Fin.lastCases (by simpa using hle) fun i ↦ by
      simpa using Ioo_subset_Icc_self (zeros_lobattoMeasure_mem_Ioo hμ hab n i)
  have h := exists_quadrature_remainder_of_exact (v := lobattoNode μ a b n) (m := m)
    (w := interpWeight μ (lobattoNode μ a b n)) (f := f) hle hab hv
    (Fin.cases (by simp [hm0]) <| Fin.lastCases (by simp [hm2]) fun i ↦ by simp [hm1])
    (fun q hq ↦ integral_eval_eq_sum_interpWeight_lobattoNode_mul hμ hab (by omega))
    (.inr <| hab.mono fun x hx ↦ by
      simpa only [hW, Pi.zero_apply] using neg_nonpos.2 (mul_nonneg
        (mul_nonneg (sub_nonneg.2 hx.1) (sub_nonneg.2 hx.2)) (mul_self_nonneg _)))
    (by rwa [hN])
  simpa only [hN, hW, integral_neg, ← pairing_lobattoMeasure hab, ← normSq_def, mul_neg] using h

end TauCeti.OrthogonalPolynomials

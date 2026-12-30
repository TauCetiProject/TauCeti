/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import TauCeti.RingTheory.Polynomial.Bernstein.Interval
public import TauCeti.RingTheory.Polynomial.Bernstein.Operator
import Mathlib.Analysis.Normed.Operator.Bilinear
import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.Algebra.Order.Group.Indicator
import TauCeti.Analysis.Approximation.PositiveOperators.Bernstein.Shape
import TauCeti.Data.Nat.Cast.Order.Field
import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# Bernstein polynomials diminish variation and sign changes

The Bernstein polynomial `Bₙ f = ∑_{k ≤ n} f(k/n) bₙ,ₖ` (`TauCeti.bernsteinPoly`) oscillates on
`[0, 1]` no more than `f` does, in two senses: its total variation is at most that of `f`, and,
unless it is zero, it has at most as many zeros in `(0, 1)`, counted with multiplicity, as the
sequence of samples `f(k/n)`, `0 ≤ k ≤ n`, has sign changes. For `n = 0` the only sample is `f(0)`.

The variation is bounded for Bernstein sums `∑_{k ≤ n} bₙ,ₖ(x) • c k` with coefficients in a normed
space. Such a sum is the Bézier curve with control points `c 0, …, c n`, and the bound says that it
is no longer than its control polygon.

## Main statements

* `bernsteinPolynomial.eVariationOn_sum_eval_smul_le`: a Bézier curve is no longer than its control
  polygon.
* `TauCeti.eVariationOn_eval_bernsteinPoly_le`: the variation of `Bₙ f` on `[0, 1]` is at most that
  of `f`.
* `TauCeti.countP_roots_bernsteinPoly_le`: over an ordered field, the number of zeros of `Bₙ f` in
  `(0, 1)`, counted with multiplicity in `Polynomial.roots` (so none when `Bₙ f = 0`), is at most
  the number of sign changes of the samples `f(k/n)`, `0 ≤ k ≤ n` (only `f(0)` when `n = 0`).

## References

* R. A. DeVore and G. G. Lorentz, *Constructive Approximation*, Grundlehren 303, Springer, 1993,
  Chapter 10, Theorem 3.3 (iii) and (iv), pp. 308-309.
-/

public section

open Polynomial Set

namespace bernsteinPolynomial

variable {n : ℕ}

/-- The tail `∑_{ν < k ≤ n} bₙ,ₖ` of the Bernstein basis is the Bernstein polynomial of the
indicator function of `(ν/n, ∞)`. -/
private theorem eval_bernsteinPoly_indicator_Ioi (hn : 0 < n) (ν : ℕ) (x : ℝ) :
    (TauCeti.bernsteinPoly n ((Ioi (ν / n : ℝ)).indicator 1)).eval x =
      ∑ k ∈ Finset.range (n + 1), if ν < k then (bernsteinPolynomial ℝ n k).eval x else 0 := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  rw [TauCeti.bernsteinPoly_def, eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [indicator_apply, div_lt_div_iff_of_pos_right hn', apply_ite (eval x)]

/-- For `ν < n`, the tail `∑_{ν < k ≤ n} bₙ,ₖ` of the Bernstein basis increases from `0` to `1` on
`[0, 1]`, so its variation is `1`. -/
private theorem eVariationOn_eval_bernsteinPoly_indicator_Ioi {ν : ℕ} (hν : ν < n) :
    eVariationOn (fun x ↦ (TauCeti.bernsteinPoly n ((Ioi (ν / n : ℝ)).indicator 1)).eval x)
      (Icc 0 1) = 1 := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hmono : Monotone ((Ioi (ν / n : ℝ)).indicator (1 : ℝ → ℝ)) :=
    (IsUpperSet.Ioi _).monotone_indicator monotoneOn_const fun _ _ ↦ zero_le_one
  have h := ((hmono.monotoneOn (Icc 0 1)).eval_bernsteinPoly n).eVariationOn_eq
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
  rw [inter_self] at h
  have h0 : ¬ (ν / n : ℝ) < 0 := not_lt.2 (by positivity)
  have h1 : (ν / n : ℝ) < 1 := (div_lt_one hn).2 (by exact_mod_cast hν)
  simpa [hn.ne', h0, h1] using h

/-- Summation by parts for a Bernstein sum: it is the first coefficient plus the differences of
consecutive coefficients weighted by the tails of the Bernstein basis. -/
private theorem sum_eval_smul_eq {E : Type*} [AddCommGroup E] [Module ℝ E] (hn : 0 < n)
    (c : ℕ → E) (x : ℝ) :
    ∑ k ∈ Finset.range (n + 1), (bernsteinPolynomial ℝ n k).eval x • c k =
      c 0 + ∑ ν ∈ Finset.range n,
        (TauCeti.bernsteinPoly n ((Ioi (ν / n : ℝ)).indicator 1)).eval x • (c (ν + 1) - c ν) := by
  have hone : ∑ k ∈ Finset.range (n + 1), (bernsteinPolynomial ℝ n k).eval x = 1 := by
    rw [← eval_finsetSum, bernsteinPolynomial.sum, eval_one]
  have hc : ∀ k ∈ Finset.range (n + 1), c k =
      c 0 + ∑ ν ∈ Finset.range n, if ν < k then c (ν + 1) - c ν else 0 := fun k hk ↦ by
    rw [Finset.sum_range_ite_lt _ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)),
      Finset.sum_range_sub, add_sub_cancel]
  rw [Finset.sum_congr rfl fun k hk ↦ congrArg _ (hc k hk)]
  simp only [eval_bernsteinPoly_indicator_Ioi hn, smul_add, Finset.sum_add_distrib,
    ← Finset.sum_smul, hone, one_smul, Finset.smul_sum]
  rw [Finset.sum_comm]
  simp only [Finset.sum_smul, smul_ite, ite_smul, zero_smul, smul_zero]

/-- **A Bézier curve is no longer than its control polygon.** The variation on `[0, 1]` of a
Bernstein sum `x ↦ ∑_{k ≤ n} bₙ,ₖ(x) • c k` with coefficients in a normed space is at most the sum
of the distances of consecutive coefficients. -/
theorem eVariationOn_sum_eval_smul_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) (c : ℕ → E) :
    eVariationOn (fun x ↦ ∑ k ∈ Finset.range (n + 1), (bernsteinPolynomial ℝ n k).eval x • c k)
      (Icc 0 1) ≤ ∑ k ∈ Finset.range n, edist (c (k + 1)) (c k) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [bernsteinPolynomial, eVariationOn.constant_on, Set.subsingleton_singleton]
  set T : ℕ → ℝ → ℝ := fun ν x ↦
    (TauCeti.bernsteinPoly n ((Ioi (ν / n : ℝ)).indicator 1)).eval x with hT
  have hconst : eVariationOn (fun _ : ℝ ↦ c 0) (Icc 0 1) = 0 :=
    eVariationOn.constant_on (by simp)
  have hsum : (fun x ↦ ∑ k ∈ Finset.range (n + 1), (bernsteinPolynomial ℝ n k).eval x • c k) =
      (fun _ ↦ c 0) + ∑ ν ∈ Finset.range n,
        ContinuousLinearMap.toSpanSingleton ℝ (c (ν + 1) - c ν) ∘ T ν := by
    funext x
    simp [sum_eval_smul_eq hn, hT]
  rw [hsum]
  refine eVariationOn.add_le.trans ?_
  rw [hconst, zero_add]
  refine (eVariationOn.finsetSum_le _ _).trans (Finset.sum_le_sum fun ν hν ↦ ?_)
  refine ((ContinuousLinearMap.lipschitzWith _).lipschitzOnWith.comp_eVariationOn_le
    (mapsTo_univ _ _)).trans_eq ?_
  rw [hT, eVariationOn_eval_bernsteinPoly_indicator_Ioi (Finset.mem_range.1 hν), mul_one,
    ContinuousLinearMap.nnNorm_toSpanSingleton, eDist_eq_eNorm_sub, eNorm_eq_nnNorm]

end bernsteinPolynomial

namespace TauCeti

/-- **Bernstein operators diminish variation**: the variation of `Bₙ f` on `[0, 1]` is at most that
of `f`. -/
theorem eVariationOn_eval_bernsteinPoly_le (n : ℕ) (f : ℝ → ℝ) :
    eVariationOn (fun x ↦ (bernsteinPoly n f).eval x) (Icc 0 1) ≤ eVariationOn f (Icc 0 1) := by
  have h := bernsteinPolynomial.eVariationOn_sum_eval_smul_le n fun k ↦ f (k / n)
  simp only [smul_eq_mul, mul_comm _ (f _)] at h
  simp only [bernsteinPoly_def, eval_finsetSum, eval_mul, eval_C]
  exact h.trans <| eVariationOn.sum_le_of_monotoneOn_Iic (u := fun k : ℕ ↦ (k / n : ℝ))
    (fun i _ j _ hij ↦ by dsimp only; gcongr) fun i hi ↦ Nat.cast_div_mem_Icc hi

/-- **Bernstein operators diminish zeros**: over an ordered field, the number of zeros of `Bₙ f` in
`(0, 1)`, counted with multiplicity in `Polynomial.roots`, is at most the number of sign changes of
the samples `f(k/n)`, `0 ≤ k ≤ n`, which are the single value `f(0)` when `n = 0`. The count is zero
when `Bₙ f = 0`, whose multiset of roots is empty. -/
theorem countP_roots_bernsteinPoly_le {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (n : ℕ) (f : K → K) :
    (bernsteinPoly n f).roots.countP (fun x ↦ 0 < x ∧ x < 1) ≤
      ((List.range (n + 1)).map fun k : ℕ ↦ f (k / n)).signVariations := by
  simpa [bernsteinPoly_def] using
    TauCeti.Polynomial.countP_roots_sum_bernsteinBasis_le n 0 1 fun k : ℕ ↦ f (k / n)

end TauCeti

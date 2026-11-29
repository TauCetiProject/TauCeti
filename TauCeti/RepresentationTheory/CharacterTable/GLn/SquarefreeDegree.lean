/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.PrimeToChar
public import Mathlib.RingTheory.Polynomial.Radical

import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.FieldSimp

/-!
# The degree weight of a squarefree Green label

Green's degree formula for a squarefree label of `GLᵣ(𝔽_q)` has numerator
`∏_{i=1}^r (q^i - 1)` and a factor `q^d - 1` in the denominator for each irreducible factor
of degree `d`. Squaring this formula and dividing by the order of `GLᵣ(𝔽_q)` gives the
weight of its central idempotent at the identity. We bound this numerical quotient below
by `(1 - r/q)/q^r`, independently of the factorization type.

The degree formula is from J. A. Green, *The characters of the finite general linear groups*,
Trans. Amer. Math. Soc. 80 (1955). The use of the lower bound for good-label projections is
from `New.re_coeff_one_sub_sum_tupleIdem_le` in `New/Spanning/MainTerm/BadTypes.lean` of
lsernau/grh-lean (`72fead1`).
-/

public section

open Finset UniqueFactorizationMonoid

namespace Polynomial

/-- The contribution of the Green degree formula for a squarefree label to the identity
coefficient is at least `(1 - r/q)/q^r`, where `r` is its degree and `q = |K|`. The numerical
inequality holds for any polynomial, counting each distinct monic irreducible factor once
and using Mathlib's empty factor set at zero. -/
theorem le_normalized_sq_greenDegree {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (p : K[X]) :
    let q : ℝ := Fintype.card K
    let r := p.natDegree
    (1 - r / q) / q ^ r ≤
      ((∏ i ∈ range r, (q ^ (i + 1) - 1)) /
        (∏ f ∈ primeFactors p, (q ^ f.natDegree - 1))) ^ 2 /
          (Nat.card (GL (Fin r) K) : ℝ) := by
  dsimp only
  set q : ℝ := (Fintype.card K : ℝ)
  set r := p.natDegree
  set S := primeFactors p
  have hq : 1 < q := Nat.one_lt_cast.mpr Fintype.one_lt_card
  have hqinv : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq
  have hdensity : 1 - r / q ≤ TauCeti.qPochhammer q⁻¹ q⁻¹ r := by
    rw [TauCeti.qPochhammer_self]
    calc
      _ ≤ (1 - q⁻¹) ^ r := by
        simpa only [← sub_eq_add_neg, mul_neg, div_eq_mul_inv] using
          (one_add_mul_le_pow (a := -q⁻¹) (by linarith) r)
      _ = ∏ _ ∈ range r, (1 - q⁻¹) := by rw [prod_const, card_range]
      _ ≤ _ := prod_le_prod₀ (fun _ _ ↦ sub_nonneg.mpr hqinv.le) fun i _ ↦ by
        rw [pow_succ']
        exact sub_le_sub_left (mul_le_of_le_one_right (by positivity)
          (pow_le_one₀ (by positivity) hqinv.le)) _
  have hnum : 0 ≤ TauCeti.qPochhammer q⁻¹ q⁻¹ r := by
    rw [TauCeti.qPochhammer_self]
    exact prod_nonneg fun _ _ ↦ sub_nonneg.mpr (pow_le_one₀ (by positivity) hqinv.le)
  have hdegrees (f : K[X]) (hf : f ∈ S) : 0 < f.natDegree :=
    (irreducible_of_normalized_factor f (mem_primeFactors.mp hf)).natDegree_pos
  have hsum : (∑ f ∈ S, f.natDegree) ≤ r := by
    have hr := natDegree_radical_le (a := p)
    rw [radical] at hr
    exact (natDegree_prod S id (fun f hf ↦ ne_zero_of_natDegree_gt (hdegrees f hf))).symm ▸ hr
  let D := ∏ f ∈ S, (q ^ f.natDegree - 1)
  have hfactor (f : K[X]) (hf : f ∈ S) : 0 < q ^ f.natDegree - 1 :=
    sub_pos.mpr (one_lt_pow₀ hq (hdegrees f hf).ne')
  have hD : 0 < D := prod_pos hfactor
  have hDle : D ≤ q ^ r := calc
    D ≤ ∏ f ∈ S, q ^ f.natDegree :=
      prod_le_prod₀ (fun f hf ↦ (hfactor f hf).le) (fun _ _ ↦ sub_le_self _ zero_le_one)
    _ ≤ _ := by rw [prod_pow_eq_pow_sum]; exact pow_le_pow_right₀ hq.le hsum
  rw [div_pow, div_right_comm, TauCeti.sq_prod_range_pow_sub_one_div_card_GL ℝ K]
  calc
    _ ≤ TauCeti.qPochhammer q⁻¹ q⁻¹ r / q ^ r := div_le_div_of_nonneg_right hdensity (by positivity)
    _ = (q ^ r * TauCeti.qPochhammer q⁻¹ q⁻¹ r) / (q ^ r) ^ 2 := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hD)
      (pow_le_pow_left₀ hD.le hDle 2)

end Polynomial

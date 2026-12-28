/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.ReducedExponential
public import TauCeti.LinearAlgebra.Matrix.PrincipalMinorProd

import Mathlib.Analysis.SpecialFunctions.Exponential
import TauCeti.Algebra.BigOperators.Intervals
import TauCeti.Analysis.Matrix.WeightCommutatorSum
import TauCeti.LinearAlgebra.Matrix.Trace.WeightSum

/-!
# Products of principal minors of the reduced exponential

Let `Z` be a small element of the Lie algebra of the unitary group of the signature `ε`, let `ĝ`
be its reduced exponential for a numbering `o` (`Matrix.reducedExp`), and let `k` be unitary and
block diagonal for `ε`. A principal minor of `kᴴ * ĝ * k` on an initial segment of `o` is known to
be the exponential of a trace plus a Gaussian term, up to a small error. This file multiplies these
expansions over the superlevel sets of an integral weight `v` for which larger entries come first
in the order `o`:

`m_v(kᴴ ĝ k) = exp (∑ i, v i * Z i i + q(Z) / 4 + R)`,
where `q(X) = ∑ i j, |v i - v j| * ‖X i j‖ ^ 2`.

If `‖Z‖ ≤ δ ≤ 1 / 20`, the error satisfies `‖R‖ ≤ 10⁵ δ (q(Z) + q(k))`. This bound is of third
order in `Z` and the entries of `k` that `q` sees jointly, but only of first order in `Z` for
fixed `k`.

## Main results

* `Matrix.exists_principalMinorProd_conjTranspose_mul_reducedExp_mul_eq_exp`: the expansion, with
  an explicit bound on `R`.

## References

* P. Nelson, A. Venkatesh, *The orbit method and analysis of automorphic forms*, Acta Math. 226
  (2021), for coherent states and the asymptotics of matrix coefficients near the identity.
* The shorter formal proof of the Riemann hypothesis for Dirichlet `L`-functions,
  <https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh>
  (Apache 2.0, Copyright 2026 Anthropic, PBC): the expansion is a step of
  `New.DiscreteSeries.exists_norm_dsCoeff_div_cexp_sub_le` in
  `src/New/Appendix/DiscreteSeries/GaussianShape.lean`.
-/

public section

open scoped Matrix.Norms.Frobenius
open Finset

namespace Matrix

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [LT α] [DecidableLT α]

/-- For a weight `v` with values in `[a, b]`, where `a ≤ 0 ≤ b`, the traces of `Z` against the
projections onto the sets `{i | t ≤ v i}`, for `a < t ≤ b`, corrected by the full trace for `t ≤ 0`,
add up to the trace of `Z` against `v`. -/
private theorem sum_Ioc_trace_diagonal_ite_mul_sub {a b : ℤ} (ha0 : a ≤ 0) (hb0 : 0 ≤ b)
    {v : ι → ℤ} (hv : ∀ i, a ≤ v i ∧ v i ≤ b) (Z : Matrix ι ι ℂ) :
    ∑ t ∈ Ioc a b, ((diagonal (fun i ↦ if t ≤ v i then (1 : ℂ) else 0) * Z).trace -
      if t ≤ 0 then Z.trace else 0) = (diagonal (fun i ↦ (v i : ℂ)) * Z).trace := by
  have hcorr : ∑ t ∈ Ioc a b, (if t ≤ 0 then Z.trace else 0) = -(a : ℂ) * Z.trace := by
    have h := sum_Ioc_ite_le_eq_sub (R := ℂ) ha0 hb0
    rw [Int.cast_zero, zero_sub] at h
    rw [← h, sum_mul]
    simp only [ite_mul, one_mul, zero_mul]
  rw [sum_sub_distrib, TauCeti.sum_Ioc_trace_diagonal_ite_mul_eq_trace_sub hv Z, hcorr]
  ring

/-- **Products of principal minors of the conjugates of the reduced exponential.** Let `o` be an
injective numbering of the indices and `v` an integral weight with `o i < o j` whenever
`v j < v i`. Let `Z` lie in the Lie algebra of the unitary group of the signs `ε`, with Frobenius
norm `‖Z‖ ≤ δ ≤ 1 / 20`, and let `k` be unitary and block diagonal for `ε`. Then the product of
principal minors of weight `v` of `kᴴ ĝ k`, for the reduced exponential `ĝ` of `Z`
(`Matrix.reducedExp`), is `exp (∑ i, v i * Z i i + q(Z) / 4 + R)` with
`‖R‖ ≤ 10⁵ δ (q(Z) + q(k))`, where `q(X) = ∑ i j, |v i - v j| * ‖X i j‖ ^ 2`. -/
theorem exists_principalMinorProd_conjTranspose_mul_reducedExp_mul_eq_exp
    [Std.Asymm ((· < ·) : α → α → Prop)] [Std.Trichotomous ((· < ·) : α → α → Prop)]
    {ε : ι → ℤˣ} {o : ι → α} (ho : o.Injective) {v : ι → ℤ} (hv : ∀ i j, v j < v i → o i < o j)
    {Z : Matrix ι ι ℂ}
    (hZ : Zᴴ * diagonal (fun i ↦ (ε i : ℂ)) + diagonal (fun i ↦ (ε i : ℂ)) * Z = 0)
    {δ : ℝ} (hδ : δ ≤ 1 / 20) (hZδ : ‖Z‖ ≤ δ) {k : Matrix ι ι ℂ} (hk : k ∈ unitaryGroup ι ℂ)
    (hkε : compactPart ε k = k) :
    ∃ R : ℂ, (kᴴ * Z.reducedExp ε o * k).principalMinorProd v =
        Complex.exp ((diagonal (fun i ↦ (v i : ℂ)) * Z).trace +
          (((∑ i, ∑ j, (|v i - v j| : ℝ) * ‖Z i j‖ ^ 2) / 4 : ℝ) : ℂ) + R) ∧
      ‖R‖ ≤ 10 ^ 5 * δ * ((∑ i, ∑ j, (|v i - v j| : ℝ) * ‖Z i j‖ ^ 2) +
        ∑ i, ∑ j, (|v i - v j| : ℝ) * ‖k i j‖ ^ 2) := by
  -- The weight has values in a symmetric interval `[-N, N]`.
  let N : ℕ := univ.sup fun i ↦ (v i).natAbs
  have hN (i) : -(N : ℤ) ≤ v i ∧ v i ≤ N := by
    have : (v i).natAbs ≤ N := le_sup (f := fun i ↦ (v i).natAbs) (mem_univ i)
    omega
  -- The determinant of `kᴴ ĝ k` is `exp (tr Z)`.
  have hdet : (kᴴ * Z.reducedExp ε o * k).det = Complex.exp Z.trace := by
    have hkk : kᴴ.det * k.det = 1 := by
      rw [← det_mul, ← star_eq_conjTranspose, mem_unitaryGroup_iff'.1 hk, det_one]
    rw [det_mul, det_mul, det_reducedExp, mul_right_comm, hkk, one_mul, ← Complex.exp_eq_exp_ℂ]
  -- The expansion of the minor on each superlevel set of `v`.
  have hminor (t : ℤ) := exists_principalMinor_conjTranspose_mul_reducedExp_mul_eq_exp ho
    (s := {i | t ≤ v i}) (fun i hi j hj ↦ hv i j (by simp at hi hj; omega)) hZ hδ hZδ hk hkε
  simp only [mem_filter, mem_univ, true_and] at hminor
  choose R hR hRle using hminor
  refine ⟨∑ t ∈ Ioc (-(N : ℤ)) N, R t, ?_, ?_⟩
  · -- Multiply the expansions and add up the exponents.
    rw [principalMinorProd_eq_prod_Ioc_of_le (by rw [hdet]; exact Complex.exp_ne_zero _)
      (by omega) (by omega) (fun i ↦ (hN i).1) (fun i ↦ (hN i).2),
      ← sum_Ioc_trace_diagonal_ite_mul_sub (by omega) (by omega) hN Z,
      ← sum_Ioc_frobenius_norm_lie_diagonal_ite_sq_eq_sum_abs_sub_mul hN Z, sum_div,
      Complex.ofReal_sum, ← sum_add_distrib, ← sum_add_distrib, Complex.exp_sum]
    refine prod_congr rfl fun t _ ↦ ?_
    have hite : (if t ≤ 0 then (kᴴ * Z.reducedExp ε o * k).det else 1) =
        Complex.exp (if t ≤ 0 then Z.trace else 0) := by
      split_ifs <;> simp [hdet]
    rw [hR, hite, ← Complex.exp_sub]
    ring_nf
  · -- Add up the error bounds.
    rw [← sum_Ioc_frobenius_norm_lie_diagonal_ite_sq_eq_sum_abs_sub_mul hN Z,
      ← sum_Ioc_frobenius_norm_lie_diagonal_ite_sq_eq_sum_abs_sub_mul hN k, ← sum_add_distrib,
      mul_sum]
    exact norm_sum_le_of_le _ fun t _ ↦ hRle t

end Matrix

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import TauCeti.Analysis.Matrix.LiebConcavity
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import TauCeti.Analysis.Matrix.Exponential.Trace
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.SpecialFunctions.Exponential

/-!
# The Golden–Thompson inequality

For Hermitian matrices `A` and `B`, the **Golden–Thompson inequality** states

`Tr exp (A + B) ≤ Tr (exp A * exp B)`.

When `A` and `B` commute, `exp (A + B) = exp A * exp B` and this is an equality; in general the
exponential of a sum is not the product of the exponentials, but its trace is still dominated by
the trace of that product. Writing `B = log M` for the positive definite `M = exp B`, the
inequality reads `Tr exp (H + log M) ≤ Tr (exp H * M)` for Hermitian `H`.

We deduce this second form from **Lieb's concavity theorem**: the map
`f(M) = Tr exp (H + log M)` is concave on the positive definite matrices, so it lies below its
tangent line at the identity. Along the segment `M_t = (1 - t) 1 + t M`, concavity gives
`(1 - t) f(1) + t f(M) ≤ f(M_t)`. Since `log x ≤ x - 1`, the operator inequality
`log M_t ≤ M_t - 1 = t (M - 1)` holds, and the trace exponential is monotone in the Loewner
order, so `f(M_t) ≤ g(t)` for `g(t) = Tr exp (H + t (M - 1))`. As `f(1) = g(0)`, this gives
`f(M) ≤ g(0) + (g(t) - g(0)) / t` for every `0 < t < 1`, and letting `t → 0⁺` yields
`f(M) ≤ g(0) + g'(0)`. The derivative of the trace exponential is
`d/dt Tr exp (H + t K) = Tr (exp (H + t K) * K)`, so `g(0) + g'(0) = Tr (exp H * M)`.

The derivative formula holds for all square matrices `H`, `K`, Hermitian or not: the Fréchet
derivative of the exponential at `X` inserts the direction `K` in every position of each power
`X ^ m` of its series, and the trace of each insertion `X ^ (m - i) * K * X ^ i` equals
`Tr (X ^ m * K)` by cyclicity, so the trace of the derivative is the trace of the series of
`exp X * K`.

## Main results

* `Matrix.hasDerivAt_trace_exp_add_smul`: `d/dt Tr exp (H + t K) = Tr (exp (H + t K) * K)` for
  all square matrices `H` and `K` over `ℝ` or `ℂ`.
* `Matrix.IsHermitian.re_trace_exp_add_cfc_log_le`: `Tr exp (H + log M) ≤ Tr (exp H * M)` for a
  Hermitian `H` and a positive definite `M`.
* `Matrix.IsHermitian.re_trace_exp_add_le_re_trace_exp_mul_exp`: **the Golden–Thompson
  inequality** `Tr exp (A + B) ≤ Tr (exp A * exp B)` for Hermitian `A` and `B`.

All three inequalities compare real parts of traces, as in the rest of the trace-exponential
API, and are stated for complex matrices because Lieb's theorem
`Matrix.IsHermitian.concaveOn_re_trace_exp_add_cfc_log` is.

## References

* S. Golden, *Lower bounds for the Helmholtz function*, Physical Review **137** (1965),
  B1127–B1128.
* C. J. Thompson, *Inequality with applications in statistical mechanics*, Journal of
  Mathematical Physics **6** (1965), 1812–1813.
* R. Bhatia, *Matrix Analysis*, Graduate Texts in Mathematics **169**, Springer (1997),
  Section IX.3.
-/

public section

noncomputable section

open NormedSpace Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Nat

namespace Matrix

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]

/-- **The derivative of the trace exponential.** For square matrices `H` and `K`, the trace of
`exp (H + t K)` has derivative `Tr (exp (H + t K) * K)` in the real variable `t`. The matrices
need not commute or be Hermitian. -/
theorem hasDerivAt_trace_exp_add_smul (H K : Matrix n n 𝕜) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (exp (H + t • K)).trace) (exp (H + s • K) * K).trace s := by
  let : NormedAlgebra ℝ (Matrix n n 𝕜) := Matrix.l2OpNormedAlgebraReal
  set X := H + s • K
  have hline : HasDerivAt (fun t : ℝ ↦ H + t • K) K s := by
    simpa using ((hasDerivAt_id s).smul_const K).const_add H
  have hexp := (TauCeti.hasFDerivAt_exp (𝕂 := ℝ) X).comp_hasDerivAt s hline
  have htr := (traceLinearMap n ℝ 𝕜).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s hexp
  refine htr.congr_deriv ?_
  -- Compare the trace of the derivative series with the trace of the series of `exp X * K`.
  simp only [LinearMap.coe_toContinuousLinearMap', traceLinearMap_apply]
  have hder : HasSum (fun m : ℕ ↦ (TauCeti.expFDerivTerm ℝ X m K).trace)
      (TauCeti.expFDeriv ℝ X K).trace := by
    rw [TauCeti.expFDeriv_apply]
    exact (TauCeti.summable_expFDerivTerm_apply X K).hasSum.matrix_trace
  have hexpK : HasSum (fun m : ℕ ↦ ((m !⁻¹ : ℝ) • X ^ m * K).trace) (exp X * K).trace :=
    ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) X).mul_right K).matrix_trace
  refine hder.unique (hexpK.congr_fun fun m ↦ ?_)
  -- Each insertion `X ^ (m - i) * K * X ^ i` has trace `Tr (X ^ m * K)`.
  have hcyc (i : ℕ) (hi : i ∈ Finset.range (m + 1)) :
      (X ^ (m - i) * K * X ^ i).trace = (X ^ m * K).trace := by
    rw [trace_mul_comm, ← mul_assoc, ← pow_add,
      Nat.add_sub_cancel' (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))]
  rw [TauCeti.expFDerivTerm_apply, trace_smul, trace_sum, Finset.sum_congr rfl hcyc,
    Finset.sum_const, Finset.card_range, smul_mul_assoc, trace_smul,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  congr 1
  rw [Nat.factorial_succ, Nat.cast_mul]
  field_simp

/-- **The Golden–Thompson inequality**, logarithmic form. For a Hermitian matrix `H` and a
positive definite matrix `M`, `Tr exp (H + log M) ≤ Tr (exp H * M)`. This is the tangent-line
bound at the identity for the concave function `M ↦ Tr exp (H + log M)` of Lieb's theorem. -/
theorem IsHermitian.re_trace_exp_add_cfc_log_le {H M : Matrix n n ℂ} (hH : H.IsHermitian)
    (hM : M.PosDef) :
    RCLike.re (NormedSpace.exp (H + cfc Real.log M)).trace ≤
      RCLike.re (NormedSpace.exp H * M).trace := by
  set K := M - 1
  set g : ℝ → ℝ := fun t ↦ RCLike.re (NormedSpace.exp (H + t • K)).trace
  have hg : HasDerivAt g (RCLike.re (NormedSpace.exp H * K).trace) 0 := by
    simpa [g, Function.comp_def] using Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0
      (hasDerivAt_trace_exp_add_smul H K 0)
  have hlim : Tendsto (fun t : ℝ ↦ g 0 + t⁻¹ • (g (0 + t) - g 0)) (𝓝[>] 0)
      (𝓝 (g 0 + RCLike.re (NormedSpace.exp H * K).trace)) :=
    tendsto_const_nhds.add hg.tendsto_slope_zero_right
  refine (ge_of_tendsto hlim ?_).trans_eq ?_
  · filter_upwards [Ioo_mem_nhdsGT one_pos] with t ⟨ht₀, ht₁⟩
    -- Concavity of Lieb's function along the segment from `1` to `M`.
    have hconc := hH.concaveOn_re_trace_exp_add_cfc_log
    have hMt : ((1 - t) • (1 : Matrix n n ℂ) + t • M).PosDef :=
      hconc.1 PosDef.one hM (sub_nonneg.2 ht₁.le) ht₀.le (sub_add_cancel 1 t)
    have hseg := hconc.2 PosDef.one hM (sub_nonneg.2 ht₁.le) ht₀.le (sub_add_cancel 1 t)
    simp only [smul_eq_mul] at hseg
    -- `log M_t ≤ M_t - 1 = t K` in the Loewner order, since `log x ≤ x - 1` for `x > 0`.
    set Mt := (1 - t) • (1 : Matrix n n ℂ) + t • M
    have hpos (x : ℝ) (hx : x ∈ spectrum ℝ Mt) : 0 < x := by
      obtain ⟨i, rfl⟩ := hMt.isHermitian.spectrum_real_eq_range_eigenvalues ▸ hx
      exact hMt.eigenvalues_pos i
    have hlog : cfc Real.log Mt ≤ t • K := by
      have hK : Mt - 1 = t • K := by simp only [Mt, K]; module
      calc cfc Real.log Mt ≤ cfc (fun x : ℝ ↦ x + -1) Mt :=
            cfc_mono (fun x hx ↦ (Real.log_le_sub_one_of_pos (hpos x hx)).trans_eq
              (sub_eq_add_neg x 1))
              (Real.continuousOn_log.mono fun x hx ↦ (hpos x hx).ne')
        _ = t • K := by
            rw [cfc_add_const (-1) (fun x : ℝ ↦ x) Mt, cfc_id' ℝ Mt, map_neg, map_one,
              ← sub_eq_add_neg, hK]
    have hle : RCLike.re (NormedSpace.exp (H + cfc Real.log Mt)).trace ≤ g t :=
      IsHermitian.re_trace_exp_le_of_le (hH.add (cfc_predicate Real.log Mt).isHermitian)
        (add_le_add_right hlog H)
    have hone :
        RCLike.re (NormedSpace.exp (H + cfc Real.log (1 : Matrix n n ℂ))).trace = g 0 := by
      simp only [g, zero_smul, add_zero]
      rw [show cfc Real.log (1 : Matrix n n ℂ) = 0 from CFC.log_one, add_zero]
    rw [hone] at hseg
    rw [zero_add, smul_eq_mul, ← div_eq_inv_mul]
    have : RCLike.re (NormedSpace.exp (H + cfc Real.log M)).trace - g 0 ≤ (g t - g 0) / t := by
      rw [le_div_iff₀ ht₀]
      nlinarith
    linarith
  · simp only [g, K, zero_smul, add_zero, mul_sub, mul_one, trace_sub, map_sub]
    ring

/-- **The Golden–Thompson inequality.** For Hermitian matrices `A` and `B`,
`Tr exp (A + B) ≤ Tr (exp A * exp B)`, with equality when `A` and `B` commute. -/
theorem IsHermitian.re_trace_exp_add_le_re_trace_exp_mul_exp {A B : Matrix n n ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    RCLike.re (NormedSpace.exp (A + B)).trace ≤
      RCLike.re (NormedSpace.exp A * NormedSpace.exp B).trace := by
  simpa only [hB.cfc_log_exp] using hA.re_trace_exp_add_cfc_log_le hB.posDef_exp

end Matrix

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OrthogonalPolynomials.GaussQuadrature
public import TauCeti.Analysis.Polynomial.BestApproximation
import TauCeti.NumericalAnalysis.Quadrature.Steklov

/-!
# Quadrature errors and best polynomial approximation

Let `μ` be a finite measure carried by `[a, b]`. A quadrature rule with nodes in `[a, b]` that is
exact on the polynomials of degree at most `m` has, on every function `f` continuous on `[a, b]`,
an error controlled by the error `E_m(f)` of best uniform approximation of `f` on `[a, b]` by
polynomials of degree at most `m` (`TauCeti.bestApproxError`): subtracting a best approximation
changes neither side of the rule's error, and the remainder is small at the nodes and almost
everywhere. With nonnegative weights the constant is `2 μ(ℝ)`, whatever the number of nodes. The
`n`-point Gauss rule, `n ≥ 1`, has positive weights and is exact up to degree `2 n - 1`, so its
error is at most `2 μ(ℝ) E_{2n-1}(f)`.

## Main results

* `TauCeti.abs_integral_sub_sum_le_bestApproxError`: a rule exact up to degree `m`, with weights
  of any sign, has error at most `(∑ i, |w i| + μ(ℝ)) E_m(f)`.
* `TauCeti.abs_integral_sub_sum_le_bestApproxError_of_nonneg`: for nonnegative weights the error is
  at most `2 μ(ℝ) E_m(f)`.
* `TauCeti.OrthogonalPolynomials.IsOrthogonalityMeasure.abs_integral_sub_gauss_le`: the error of
  the `n`-point Gauss rule is at most `2 μ(ℝ) E_{2n-1}(f)`.

## References

* W. Gautschi, *Numerical Analysis*, 2nd ed., Birkhäuser, 2012, §3.2.3(c), pp. 175–176.
-/

public section

open MeasureTheory Polynomial Set

namespace TauCeti

section Rule

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {a b : ℝ} {m : ℕ} {κ : Type*} [Fintype κ]
  {w x : κ → ℝ} {f : ℝ → ℝ}

/-- Let `μ` be a finite measure carried by `[a, b]`. A quadrature rule with nodes in `[a, b]` that
integrates every polynomial of degree at most `m` exactly has error at most
`(∑ i, |w i| + μ(ℝ)) E_m(f)` on every function `f` continuous on `[a, b]`, where `E_m(f)` is the
error of best uniform approximation of `f` on `[a, b]` by polynomials of degree at most `m`. -/
theorem abs_integral_sub_sum_le_bestApproxError (hμ : ∀ᵐ t ∂μ, t ∈ Icc a b)
    (hx : ∀ i, x i ∈ Icc a b)
    (hexact : ∀ q : ℝ[X], q.natDegree ≤ m → ∫ t, q.eval t ∂μ = ∑ i, w i * q.eval (x i))
    (hf : ContinuousOn f (Icc a b)) :
    |(∫ t, f t ∂μ) - ∑ i, w i * f (x i)| ≤
      (∑ i, |w i| + μ.real univ) *
        bestApproxError a b m ⟨(Icc a b).domRestrict f, hf.domRestrict⟩ := by
  have hint {u : ℝ → ℝ} (hu : ContinuousOn u (Icc a b)) : Integrable u μ :=
    Measure.restrict_eq_self_of_ae_mem hμ ▸ hu.integrableOn_compact isCompact_Icc
  obtain ⟨p, hp, hpf⟩ := exists_norm_sub_eq_bestApproxError (n := m)
    ⟨(Icc a b).domRestrict f, hf.domRestrict⟩
  have hfp (t : ℝ) (ht : t ∈ Icc a b) : ‖f t - p.eval t‖ ≤
      bestApproxError a b m ⟨(Icc a b).domRestrict f, hf.domRestrict⟩ := by
    rw [← hpf, ← dist_eq_norm, ← dist_eq_norm]
    exact ContinuousMap.dist_apply_le_dist (f := ⟨(Icc a b).domRestrict f, hf.domRestrict⟩)
      (g := p.toContinuousMapOn (Icc a b)) ⟨t, ht⟩
  have h := norm_sum_smul_sub_integral_le (w := w) hμ hx (hint hf)
    (hint p.continuous.continuousOn) hfp
  simpa only [smul_eq_mul, ← hexact p hp, sub_self, norm_zero, add_zero, Real.norm_eq_abs,
    abs_sub_comm (∑ i, w i * f (x i))] using h

/-- Let `μ` be a finite measure carried by `[a, b]`. A quadrature rule with nonnegative weights and
nodes in `[a, b]` that integrates every polynomial of degree at most `m` exactly has error at most
`2 μ(ℝ) E_m(f)` on every function `f` continuous on `[a, b]`, where `E_m(f)` is the error of best
uniform approximation of `f` on `[a, b]` by polynomials of degree at most `m`. -/
theorem abs_integral_sub_sum_le_bestApproxError_of_nonneg (hμ : ∀ᵐ t ∂μ, t ∈ Icc a b)
    (hx : ∀ i, x i ∈ Icc a b) (hw : ∀ i, 0 ≤ w i)
    (hexact : ∀ q : ℝ[X], q.natDegree ≤ m → ∫ t, q.eval t ∂μ = ∑ i, w i * q.eval (x i))
    (hf : ContinuousOn f (Icc a b)) :
    |(∫ t, f t ∂μ) - ∑ i, w i * f (x i)| ≤
      2 * μ.real univ * bestApproxError a b m ⟨(Icc a b).domRestrict f, hf.domRestrict⟩ := by
  have hsum : ∑ i, |w i| = μ.real univ := by
    simpa [abs_of_nonneg (hw _)] using (hexact 1 (by simp)).symm
  simpa only [hsum, ← two_mul] using abs_integral_sub_sum_le_bestApproxError hμ hx hexact hf

end Rule

/-- **The Gauss rule is near-best.** Let `μ` be an orthogonality measure carried by `[a, b]` and
`n ≥ 1`. On every function `f` continuous on `[a, b]`, the error of the `n`-point Gauss rule of `μ`
is at most `2 μ(ℝ) E_{2n-1}(f)`, where `E_{2n-1}(f)` is the error of best uniform approximation of
`f` on `[a, b]` by polynomials of degree at most `2 n - 1`. -/
theorem OrthogonalPolynomials.IsOrthogonalityMeasure.abs_integral_sub_gauss_le {μ : Measure ℝ}
    (hμ : IsOrthogonalityMeasure μ) {a b : ℝ} (hab : ∀ᵐ x ∂μ, x ∈ Icc a b) {n : ℕ} (hn : 1 ≤ n)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) :
    |(∫ x, f x ∂μ) - ∑ i, christoffelNumber μ n i * f (zeros μ n i)| ≤
      2 * μ.real univ *
        bestApproxError a b (2 * n - 1) ⟨(Icc a b).domRestrict f, hf.domRestrict⟩ :=
  have := hμ.isFiniteMeasure
  abs_integral_sub_sum_le_bestApproxError_of_nonneg hab
    (fun i ↦ Ioo_subset_Icc_self (hμ.zeros_mem_Ioo hab n i))
    (fun i ↦ (hμ.christoffelNumber_pos n i).le)
    (fun _ hq ↦ hμ.integral_eq_sum_christoffelNumber (by omega)) hf

end TauCeti

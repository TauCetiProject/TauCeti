/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Tactic.ComputeDegree
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.Calculus.IteratedFDeriv.Lp
import TauCeti.Analysis.Calculus.IteratedFDeriv.InverseEstimate
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn

/-!
# The inverse inequality between the uniform and `L²` norms of polynomials

On a nondegenerate compact interval `[a, b]`, the values of a real polynomial of degree less
than `n` are bounded by its `L²` norm: there is a constant `C`, depending only on `n`, with
`p(t)² ≤ C / (b - a) ∫ₐᵇ p²` for every `t ∈ [a, b]`
(`Polynomial.exists_sq_eval_le_mul_integral_sq`). On the unit interval this is the case
`m = l = 0` of the inverse estimate on finite-dimensional spaces of analytic functions
(`TauCeti.exists_eLpNorm_iteratedFDeriv_le_mul_eLpNorm_iteratedFDeriv`), comparing the `L^∞` and
`L²` norms; the affine change of variables `s ↦ a + (b - a) s` gives the factor `(b - a)⁻¹`.

Such inverse inequalities turn `L²` estimates for polynomial approximations, for instance
energy estimates for discontinuous Galerkin time steps, into pointwise estimates.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace Polynomial

/-- The inverse inequality on the unit interval: the squared values of a real polynomial of
degree less than `n` on `[0, 1]` are bounded by a constant, depending only on `n`, times the
integral of its square. -/
private theorem exists_sq_eval_le_mul_integral_sq_unitInterval (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ degreeLT ℝ n, ∀ t ∈ Icc (0 : ℝ) 1,
      p.eval t ^ 2 ≤ C * ∫ s in (0 : ℝ)..1, p.eval s ^ 2 := by
  -- The functions `s ↦ p(s)` with `p` of degree less than `n` form a finite-dimensional space
  -- of analytic functions, on which the `L^∞` norm is bounded by the `L²` norm.
  have : FiniteDimensional ℝ (degreeLT ℝ n) := (degreeLTEquiv ℝ n).symm.finiteDimensional
  let V : Submodule ℝ (ℝ → ℝ) := (degreeLT ℝ n).map (LinearMap.pi fun s : ℝ ↦ leval s)
  have hcoe (p : ℝ[X]) : (LinearMap.pi fun s : ℝ ↦ leval s) p = p.eval := rfl
  have hV : ∀ v ∈ V, AnalyticOnNhd ℝ v univ := by
    rintro _ ⟨p, -, rfl⟩
    simpa only [hcoe, ← coe_aeval_eq_eval] using analyticOnNhd_id.aeval_polynomial (𝕜 := ℝ) p
  obtain ⟨C, hC⟩ := TauCeti.exists_eLpNorm_iteratedFDeriv_le_mul_eLpNorm_iteratedFDeriv hV
    (m := 0) (l := 0) le_rfl (p := 2) (q := ∞) one_le_two le_top (μ := volume)
    (S := Ioc (0 : ℝ) 1) (by simp)
    (ν := volume) (T := Ioc (0 : ℝ) 1) (Metric.isBounded_Ioc 0 1) (by simp)
  refine ⟨(C : ℝ) ^ 2, sq_nonneg _, fun p hp t ht ↦ ?_⟩
  set μ := volume.restrict (Ioc (0 : ℝ) 1)
  have hnorm : eLpNorm p.eval ∞ μ ≤ C * eLpNorm p.eval 2 μ := by
    simpa only [TauCeti.eLpNorm_iteratedFDeriv_zero, hcoe] using hC _ ⟨p, hp, rfl⟩
  have ht' : t ∈ closure (interior (Ioc (0 : ℝ) 1)) := by
    rwa [interior_Ioc, closure_Ioo zero_ne_one]
  have hpoint : ‖p.eval t‖ₑ ≤ eLpNorm p.eval ∞ μ :=
    p.continuous.continuousWithinAt.eNorm_le_eLpNorm_top_restrict_of_mem_closure_interior ht'
  have hmem : MemLp p.eval 2 μ := p.continuous.memLp_restrict_Ioc 2
  have hval : |p.eval t| ≤ C * (eLpNorm p.eval 2 μ).toReal := by
    simpa only [toReal_eNorm, ENNReal.toReal_mul, ENNReal.coe_toReal, Real.norm_eq_abs] using
      ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hmem.eLpNorm_ne_top)
        (hpoint.trans hnorm)
  calc
    p.eval t ^ 2 = |p.eval t| ^ 2 := (sq_abs _).symm
    _ ≤ (C * (eLpNorm p.eval 2 μ).toReal) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hval 2
    _ = _ := by
      rw [mul_pow, ← integral_norm_sq_eq_toReal_eLpNorm_sq hmem.aestronglyMeasurable,
        intervalIntegral.integral_of_le zero_le_one]
      simp only [Real.norm_eq_abs, sq_abs, μ]

/-- **Inverse inequality.** There is a constant `C`, depending only on `n`, such that on every
compact interval `[a, b]` with `a < b` the squared values of a real polynomial of degree less
than `n` are bounded by `C / (b - a)` times the integral of its square over the interval. -/
theorem exists_sq_eval_le_mul_integral_sq (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a b : ℝ}, a < b → ∀ p ∈ degreeLT ℝ n, ∀ t ∈ Icc a b,
      p.eval t ^ 2 ≤ C / (b - a) * ∫ s in a..b, p.eval s ^ 2 := by
  obtain ⟨K, hK, hunit⟩ := exists_sq_eval_le_mul_integral_sq_unitInterval n
  refine ⟨K, hK, fun {a b} hab p hp t ht ↦ ?_⟩
  have hba : 0 < b - a := sub_pos.2 hab
  -- Pull `p` back to the unit interval along `s ↦ a + (b - a) s`.
  set q := p.comp (C a + C (b - a) * X)
  have hqe (s : ℝ) : q.eval s = p.eval (a + (b - a) * s) := by simp [q]
  have hq : q ∈ degreeLT ℝ n := by
    rcases eq_or_ne p 0 with rfl | hp0
    · simp [q]
    have hpn : p.natDegree < n := (natDegree_lt_iff_degree_lt hp0).2 (mem_degreeLT.1 hp)
    have hlin : (C a + C (b - a) * X).natDegree ≤ 1 := by compute_degree
    refine mem_degreeLT.2 (degree_le_natDegree.trans_lt ?_)
    exact_mod_cast (natDegree_comp_le.trans (Nat.mul_le_mul le_rfl hlin)).trans_lt
      (by simpa using hpn)
  have hs : (t - a) / (b - a) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.2 ht.1) hba.le, (div_le_one hba).2 (by linarith [ht.2])⟩
  have hint : ∫ s in (0 : ℝ)..1, q.eval s ^ 2 = (b - a)⁻¹ * ∫ s in a..b, p.eval s ^ 2 := by
    simp only [hqe]
    rw [intervalIntegral.integral_comp_add_mul (fun s ↦ p.eval s ^ 2) hba.ne' a]
    simp
  have h := hunit q hq _ hs
  rw [hqe, hint, show a + (b - a) * ((t - a) / (b - a)) = t by field_simp; ring] at h
  rwa [div_eq_mul_inv, mul_assoc]

end Polynomial

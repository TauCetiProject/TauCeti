/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Density of the exponentials in `L¹(0, ∞)`

The functions `u ↦ e^{-βu}` with `β > 0` span a dense subspace of the real space
`L¹(0, ∞)`; already the exponents `β = 1, 2, 3, …` suffice.

The proof follows W. Arendt, C. Batty, M. Hieber and F. Neubrander, *Vector-valued Laplace
Transforms and Cauchy Problems*, 2nd ed., Birkhäuser, 2011, Lemma 1.7.1: under the substitution
`x = e^{-u}`, a continuous compactly supported `g` becomes `u ↦ e^{-u} ψ(e^{-u})` with `ψ`
continuous on `[0, 1]`, and a uniform polynomial approximation `p` of `ψ` (Weierstrass) gives
`|g(u) - e^{-u} p(e^{-u})| ≤ ε e^{-u}`, where `e^{-u} p(e^{-u})` is a combination of the
`e^{-(n+1)u}`. Compactly supported continuous functions are dense in `L¹`.

## Main results

* `TauCeti.topologicalClosure_span_exp_neg_natCast_add_one_mul_eq_top`: the span of the
  functions `u ↦ e^{-(n+1)u}`, `n : ℕ`, is dense in `L¹(0, ∞)`.
* `TauCeti.topologicalClosure_span_exp_neg_mul_eq_top`: the span of the functions
  `u ↦ e^{-βu}`, `β > 0`, is dense in `L¹(0, ∞)`.
-/

public section

open MeasureTheory Filter Set Topology Polynomial
open scoped ENNReal

namespace TauCeti

/-- Every function `u ↦ e^{-u} p(e^{-u})` with `p` a real polynomial is, almost everywhere on
`(0, ∞)`, an element of the span of the classes of the `u ↦ e^{-(n+1)u}`, `n : ℕ`. -/
private theorem exists_mem_span_exp_neg_ae_eq_eval (p : ℝ[X]) :
    ∃ H ∈ Submodule.span ℝ {g : Lp ℝ 1 (volume.restrict (Ioi (0 : ℝ))) | ∃ n : ℕ,
      (g : ℝ → ℝ) =ᵐ[volume.restrict (Ioi 0)] fun u ↦ Real.exp (-(n + 1) * u)},
      (H : ℝ → ℝ) =ᵐ[volume.restrict (Ioi 0)]
        fun u ↦ Real.exp (-u) * p.eval (Real.exp (-u)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨H₁, hH₁, h₁⟩ := hp
    obtain ⟨H₂, hH₂, h₂⟩ := hq
    refine ⟨H₁ + H₂, add_mem hH₁ hH₂, ?_⟩
    filter_upwards [Lp.coeFn_add H₁ H₂, h₁, h₂] with u hu hu₁ hu₂
    simp only [hu, Pi.add_apply, hu₁, hu₂, eval_add, mul_add]
  | monomial n c =>
    have hi : Integrable (fun u : ℝ ↦ Real.exp (-(n + 1) * u)) (volume.restrict (Ioi 0)) :=
      exp_neg_integrableOn_Ioi 0 n.cast_add_one_pos
    refine ⟨c • hi.toL1 _, Submodule.smul_mem _ c (Submodule.subset_span ⟨n, hi.coeFn_toL1⟩), ?_⟩
    filter_upwards [Lp.coeFn_smul c (hi.toL1 _), hi.coeFn_toL1] with u hu hu'
    rw [hu, Pi.smul_apply, hu', eval_monomial, smul_eq_mul, ← Real.exp_natCast_mul,
      mul_left_comm, ← Real.exp_add]
    congr 2
    ring

/-- For `g` with compact support and continuous, the function `x ↦ g(-log x) / x` is
continuous: it vanishes near `0`, where `-log x` leaves the support of `g`. -/
private theorem continuous_comp_neg_log_mul_inv {g : ℝ → ℝ} (hg : Continuous g)
    (hgc : HasCompactSupport g) : Continuous fun x ↦ g (-Real.log x) * x⁻¹ := by
  obtain ⟨R, hR⟩ := hgc.isCompact.bddAbove
  refine continuous_iff_continuousAt.2 fun x ↦ ?_
  rcases eq_or_ne x 0 with rfl | hx
  · refine (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (0 : ℝ)) 0).congr (eventually_of_mem
      (Metric.ball_mem_nhds 0 (Real.exp_pos (-R))) fun y hy ↦ ?_)
    rcases eq_or_ne y 0 with rfl | hy₀
    · simp
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hy
    have hlog : R < -Real.log y := by
      rw [← Real.log_abs, lt_neg, Real.log_lt_iff_lt_exp (abs_pos.2 hy₀)]
      exact hy
    -- beta-reduce both sides of the pointwise equation
    dsimp only
    rw [image_eq_zero_of_notMem_tsupport fun h ↦ (hR h).not_gt hlog, zero_mul]
  · exact (hg.continuousAt.comp (Real.continuousAt_log hx).neg).mul (continuousAt_inv₀ hx)

/-- **Density of the exponentials** (Arendt–Batty–Hieber–Neubrander, Lemma 1.7.1). The functions
`u ↦ e^{-(n+1)u}`, `n : ℕ`, span a dense subspace of `L¹(0, ∞)`. -/
theorem topologicalClosure_span_exp_neg_natCast_add_one_mul_eq_top :
    (Submodule.span ℝ {g : Lp ℝ 1 (volume.restrict (Ioi (0 : ℝ))) | ∃ n : ℕ,
      (g : ℝ → ℝ) =ᵐ[volume.restrict (Ioi 0)] fun u ↦ Real.exp (-(n + 1) * u)}).topologicalClosure =
      ⊤ := by
  refine Submodule.eq_top_iff'.2 fun f ↦ ?_
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨g, hgc, hfg, hg, -⟩ := (L1.integrable_coeFn f).exists_hasCompactSupport_lintegral_sub_le
    (ENNReal.ofReal_pos.2 (half_pos hε)).ne'
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 _
    (continuous_comp_neg_log_mul_inv hg hgc).continuousOn (ε / 4) (by positivity)
  obtain ⟨H, hH, hHp⟩ := exists_mem_span_exp_neg_ae_eq_eval p
  refine ⟨H, hH, edist_lt_ofReal.1 ?_⟩
  have hpt : ∀ᵐ u ∂volume.restrict (Ioi 0),
      ‖f u - H u‖ₑ ≤ ‖f u - g u‖ₑ + ENNReal.ofReal (ε / 4 * Real.exp (-u)) := by
    filter_upwards [hHp, ae_restrict_mem measurableSet_Ioi] with u hu hu₀
    rw [← sub_add_sub_cancel (f u) (g u) (H u)]
    refine (eNorm_add_le _ _).trans (add_le_add le_rfl ?_)
    have hx : Real.exp (-u) ∈ Icc (0 : ℝ) 1 :=
      ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (neg_nonpos.2 (le_of_lt hu₀))⟩
    have hgu : g u = Real.exp (-u) * (g (-Real.log (Real.exp (-u))) * (Real.exp (-u))⁻¹) := by
      rw [Real.log_exp, neg_neg, mul_left_comm, mul_inv_cancel₀ (Real.exp_pos _).ne', mul_one]
    rw [hu, hgu, ← mul_sub, Real.eNorm_eq_ofReal_abs, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_sub_comm, mul_comm]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hp _ hx).le (Real.exp_pos _).le)
  have hi : Integrable (fun u : ℝ ↦ ε / 4 * Real.exp (-u)) (volume.restrict (Ioi 0)) := by
    simpa using (exp_neg_integrableOn_Ioi 0 one_pos).const_mul (ε / 4)
  have hexp : ∫⁻ u in Ioi 0, ENNReal.ofReal (ε / 4 * Real.exp (-u)) = ENNReal.ofReal (ε / 4) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun u ↦ by positivity),
      integral_const_mul, integral_exp_neg_Ioi_zero, mul_one]
  calc edist f H = ∫⁻ u in Ioi 0, ‖f u - H u‖ₑ := by
        rw [Lp.edist_def, eLpNorm_one_eq_lintegral_eNorm
          ((Lp.aestronglyMeasurable f).sub (Lp.aestronglyMeasurable H))]
        simp only [Pi.sub_apply]
    _ ≤ (∫⁻ u in Ioi 0, ‖f u - g u‖ₑ) + ∫⁻ u in Ioi 0, ENNReal.ofReal (ε / 4 * Real.exp (-u)) :=
        (lintegral_mono_ae hpt).trans_eq
          (lintegral_add_right _ (by fun_prop : Measurable fun u : ℝ ↦
            ENNReal.ofReal (ε / 4 * Real.exp (-u))))
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 4) := add_le_add hfg hexp.le
    _ < ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        exact (ENNReal.ofReal_lt_ofReal_iff hε).2 (by linarith)

/-- **Density of the exponentials** (Arendt–Batty–Hieber–Neubrander, Lemma 1.7.1). The functions
`u ↦ e^{-βu}`, `β > 0`, span a dense subspace of `L¹(0, ∞)`. -/
theorem topologicalClosure_span_exp_neg_mul_eq_top :
    (Submodule.span ℝ {g : Lp ℝ 1 (volume.restrict (Ioi (0 : ℝ))) | ∃ β : ℝ, 0 < β ∧
      (g : ℝ → ℝ) =ᵐ[volume.restrict (Ioi 0)] fun u ↦ Real.exp (-β * u)}).topologicalClosure =
      ⊤ :=
  top_le_iff.1 <| topologicalClosure_span_exp_neg_natCast_add_one_mul_eq_top.ge.trans <|
    Submodule.topologicalClosure_mono <| Submodule.span_mono fun _ ⟨n, hn⟩ ↦
      ⟨n + 1, n.cast_add_one_pos, by exact_mod_cast hn⟩

end TauCeti

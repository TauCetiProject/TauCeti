/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.WeightedEval.Map
public import Mathlib.Analysis.Normed.Field.Basic
import TauCeti.Analysis.Analytic.MultiIndex.Coeff

/-!
# Uniqueness of weighted power series near zero

Weighted evaluation is a sum over ordinary multi-indices. If the terms are
absolutely summable near zero and the sum vanishes there, every coefficient
of the formal power series is zero.
-/

public section

open Topology Filter TauCeti.Huber
open scoped NNReal

variable {k : ℕ}

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]

/-- An absolutely convergent multivariate series whose values vanish in a
neighbourhood of zero is zero as a formal power series. -/
theorem MvPowerSeries.eq_zero_of_weightedEval_eventuallyEq_zero
    {f : MvPowerSeries (Fin k) 𝕜}
    (hs : ∀ᶠ z in 𝓝 (0 : Fin k → 𝕜),
      Summable fun d ↦ ‖weightedEvalTerm (RingHom.id 𝕜) z f d‖)
    (hz : (fun z ↦ weightedEval (RingHom.id 𝕜) z f) =ᶠ[𝓝 0] 0) : f = 0 := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hs
  obtain ⟨x, hx, hxε⟩ := NormedField.exists_norm_lt 𝕜 hε
  have hxB : (fun _ : Fin k ↦ x) ∈ Metric.ball (0 : Fin k → 𝕜) ε := by
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hε]
    exact fun _ ↦ hxε
  let e := Finsupp.equivFunOnFinite (α := Fin k) (M := ℕ)
  let c := fun a : Fin k → ℕ ↦ coeff (e.symm a) f
  have hterm (a : Fin k → ℕ) :
      ‖weightedEvalTerm (RingHom.id 𝕜) (fun _ ↦ x) f (e.symm a)‖ =
        ‖c a‖ * ‖x‖ ^ (∑ i, a i) := by
    simp only [weightedEvalTerm_def, RingHom.id_apply, c, e, Finsupp.coe_equivFunOnFinite_symm,
      Finset.prod_pow_eq_pow_sum, norm_mul, norm_pow]
  have hx' : 0 < ‖x‖₊ := by simpa only [← NNReal.coe_pos, coe_nnNorm] using hx
  have hc : Summable fun a ↦ ‖c a‖ * (‖x‖₊ : ℝ) ^ (∑ i, a i) := by
    simp only [coe_nnNorm]
    exact (summable_congr hterm).mp (e.symm.summable_iff.mpr (hball hxB))
  have h0 : (fun z : Fin k → 𝕜 ↦ ∑' a : Fin k → ℕ, (∏ i, z i ^ a i) • c a)
      =ᶠ[𝓝 0] 0 := by
    filter_upwards [hz] with z h
    simpa only [weightedEval_eq_tsum_prod_pow_smul, RingHom.id_apply, c, e] using h
  apply MvPowerSeries.ext
  intro d
  rw [map_zero]
  simpa only [c, Equiv.symm_apply_apply] using
    TauCeti.eq_zero_of_tsum_prod_pow_smul_eventuallyEq_zero (r := ‖x‖₊) hx' hc h0 (e d)

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Adjoint.Uniform.Continuity
public import TauCeti.Analysis.Pseudodifferential.Lp.BesselPotentialSpace
import TauCeti.Analysis.Pseudodifferential.Lp.SymbolContinuity

/-!
# The truncated adjoint expansion on `H^{s,p}`

Let `V` and `W` be complex Hilbert spaces, `1 < p < ∞` and `s` real. For a uniform symbol `a` of
order `m` on `ℝⁿ` with values in `V →L[ℂ] W`, the adjoint symbol has the expansion
`a* = ∑_{k < N} a_k + R_N(a)`
(`TauCeti.UniformSymbol.adjoint_eq_sum_adjointTerm_add_adjointRemainder`).
This file shows that, for Schwartz functions `u`, the `H^{s - (m - N),p}` norm of the error
`Op(a*) u - ∑_{k < N} Op(a_k) u` is at most a constant times finitely many seminorms of `a` times
the `H^{s,p}` norm of `u`.

## Main results

* `TauCeti.UniformSymbol.exists_norm_toBesselPotentialSpaceCLM_quantizeCLM_adjoint_sub_sum_le`:
  the estimate of `Op(a*) - ∑_{k < N} Op(a_k)` from `H^{s,p}` to `H^{s - (m - N),p}` on Schwartz
  functions.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Theorems 18.1.7 and
  18.1.13.
* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture I, (2.3).
-/

public section

noncomputable section

open scoped ENNReal NNReal SchwartzMap

namespace TauCeti

namespace UniformSymbol

variable {n : ℕ} {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] {m : ℝ}

/-- **The truncated adjoint expansion on `H^{s,p}`.** Let `1 < p < ∞` and let `s` be real. For every
`N` and every Schwartz function `u`, the `H^{s - (m - N),p}` norm of the error
`Op(a*) u - ∑_{k < N} Op(a_k) u` is at most a constant times finitely many seminorms of the uniform
symbol `a` of order `m` times the `H^{s,p}` norm of `u`. -/
theorem exists_norm_toBesselPotentialSpaceCLM_quantizeCLM_adjoint_sub_sum_le {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞) (s : ℝ) (N : ℕ) :
    ∃ (t : Finset (List (Fin n) × List (Fin n))) (C : ℝ≥0), ∀ (a : UniformSymbol n V W m)
      (u : 𝓢(CoordinateSpace n, W)),
      ‖SchwartzMap.toBesselPotentialSpaceCLM (s - (m - N)) p
          (quantizeCLM n W V m (adjoint a) u -
            ∑ k ∈ Finset.range N, quantizeCLM n W V (m - k) (adjointTerm k a) u)‖ ≤
        C * t.sup (seminormFamily n V W m) a * ‖SchwartzMap.toBesselPotentialSpaceCLM s p u‖ := by
  obtain ⟨t', C', h'⟩ := exists_norm_quantizeUniformBesselPotentialSpace_le (n := n) (V := W)
    (W := V) (m := m - N) s hp hp_top
  have hb : Seminorm.IsBounded (seminormFamily n V W m) (seminormFamily n W V (m - N))
      ((adjointRemainder N : UniformSymbol n V W m →L⋆[ℂ] UniformSymbol n W V (m - N)) :
        UniformSymbol n V W m →ₗ⋆[ℂ] UniformSymbol n W V (m - N)) :=
    Seminorm.IsBounded.of_real fun i ↦ by
      obtain ⟨t, C, h⟩ := exists_seminorm_adjointRemainder_le (V := V) (W := W) (m := m) N i.1 i.2
      exact ⟨t, C, fun a ↦ by rw [seminormFamily_apply, ContinuousLinearMap.coe_coe]; exact h a⟩
  obtain ⟨C, t, h⟩ := Seminorm.isBounded_sup hb t'
  refine ⟨t, C' * C, fun a u ↦ ?_⟩
  have ha := h a
  simp only [Seminorm.comp_apply, smul_apply, NNReal.smul_def,
    ContinuousLinearMap.coe_coe, smul_eq_mul] at ha
  have hu := congr($(quantizeCLM_adjoint_sub_sum N a) u)
  rw [sub_apply, sum_apply] at hu
  rw [hu, quantizeCLM_apply,
    ← Symbol.quantizeUniformBesselPotentialSpace_toBesselPotentialSpaceCLM _ s hp hp_top u]
  refine ContinuousLinearMap.le_of_opNorm_le _ ((h' (adjointRemainder N a)).trans ?_) _
  rw [NNReal.coe_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left ha C'.coe_nonneg

end UniformSymbol

end TauCeti

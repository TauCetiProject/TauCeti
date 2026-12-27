/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Composition.Uniform.Continuity
public import TauCeti.Analysis.Pseudodifferential.Lp.BesselPotentialSpace
import TauCeti.Analysis.LocallyConvex.Multilinear
import TauCeti.Analysis.Pseudodifferential.Lp.SymbolContinuity

/-!
# The truncated composition expansion on `H^{s,p}`

Let `V`, `W` and `U` be complex Hilbert spaces, `1 < p < ∞` and `s` real. For uniform symbols `a` of
order `m'` with values in `W →L[ℂ] U` and `b` of order `m` with values in `V →L[ℂ] W`, the symbol of
`Op(a) ∘ Op(b)` has the expansion `a # b = ∑_{k < N} sharpTerm k a b + R_N(a, b)`
(`TauCeti.UniformSymbol.sharp_eq_sum_sharpTerm_add_sharpRemainder`). This file shows that the error
`Op(a) Op(b) u - ∑_{k < N} Op(sharpTerm k a b) u` of the truncated expansion gains `N` derivatives
over `Op(a) Op(b) u`: its `H^{s - (m' + m - N),p}` norm is at most a constant times finitely many
seminorms of `a` times finitely many seminorms of `b` times the `H^{s,p}` norm of the Schwartz
function `u`. In particular the truncated expansion approximates `Op(a) ∘ Op(b)` uniformly for `a`
and `b` in bounded sets of symbols.

## Main results

* `TauCeti.UniformSymbol.exists_norm_toBesselPotentialSpaceCLM_quantizeCLM_comp_sub_sum_le`: the
  estimate of `Op(a) ∘ Op(b) - ∑_{k < N} Op(sharpTerm k a b)` from `H^{s,p}` to
  `H^{s - (m' + m - N),p}` on Schwartz functions.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Theorems 18.1.8 and
  18.1.13.
* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture I,
  (2.5)–(2.7).
-/

public section

noncomputable section

open scoped ENNReal NNReal SchwartzMap

namespace TauCeti

namespace UniformSymbol

variable {n : ℕ} {V W U : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U] {m m' : ℝ}

/-- **The truncated composition expansion on `H^{s,p}`.** Let `1 < p < ∞` and let `s` be real. For
every `N` and every Schwartz function `u`, the `H^{s - (m' + m - N),p}` norm of the error
`Op(a) Op(b) u - ∑_{k < N} Op(sharpTerm k a b) u` is at most a constant times finitely many
seminorms of the uniform symbol `a` of order `m'` times finitely many seminorms of the uniform
symbol `b` of order `m` times the `H^{s,p}` norm of `u`. -/
theorem exists_norm_toBesselPotentialSpaceCLM_quantizeCLM_comp_sub_sum_le {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞) (s : ℝ) (N : ℕ) :
    ∃ (t t' : Finset (List (Fin n) × List (Fin n))) (C : ℝ≥0), ∀ (a : UniformSymbol n W U m')
      (b : UniformSymbol n V W m) (u : 𝓢(CoordinateSpace n, V)),
      ‖SchwartzMap.toBesselPotentialSpaceCLM (s - (m' + m - N)) p
          (quantizeCLM n W U m' a (quantizeCLM n V W m b u) -
            ∑ k ∈ Finset.range N, quantizeCLM n V U (m' + m - k) (sharpTerm k a b) u)‖ ≤
        C * t.sup (seminormFamily n W U m') a * t'.sup (seminormFamily n V W m) b *
          ‖SchwartzMap.toBesselPotentialSpaceCLM s p u‖ := by
  obtain ⟨r, C₁, h₁⟩ := exists_norm_quantizeUniformBesselPotentialSpace_le
    (n := n) (V := V) (W := U) (m := m' + m - N) s hp hp_top
  obtain ⟨t, t', C₂, h₂⟩ := exists_bilinearMap_seminorm_bound _ _ withSeminorms withSeminorms
    (r.sup (seminormFamily n V U (m' + m - N))) (withSeminorms.continuous_finsetSup_seminorm r)
    (ContinuousLinearMap.coeLM ℂ ∘ₗ
      (sharpRemainder (n := n) (V := V) (W := W) (U := U) (m := m) (m' := m') N).toLinearMap)
    (continuous_sharpRemainder N)
  refine ⟨t, t', C₁ * C₂, fun a b u ↦ ?_⟩
  have hu := congr($(quantizeCLM_comp_sub_sum N a b) u)
  rw [sub_apply, sum_apply, ContinuousLinearMap.comp_apply] at hu
  rw [hu, quantizeCLM_apply,
    ← Symbol.quantizeUniformBesselPotentialSpace_toBesselPotentialSpaceCLM _ s hp hp_top u]
  refine ContinuousLinearMap.le_of_opNorm_le _ ((h₁ _).trans ?_) _
  calc C₁ * r.sup (seminormFamily n V U (m' + m - N)) (sharpRemainder N a b)
      ≤ C₁ * (C₂ * t.sup (seminormFamily n W U m') a * t'.sup (seminormFamily n V W m) b) := by
        gcongr
        exact h₂ a b
    _ = _ := by push_cast; ring

end UniformSymbol

end TauCeti

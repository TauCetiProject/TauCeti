/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.ContinuousMap.CompactConvergence.Dense
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Integrals against a compactly supported weight and uniform approximation on compact sets

Let `ψ` be an integrable real function with compact support. If every member `g` of a family `S`
of real functions satisfies `∫ g ψ = 0` (with `g ψ` integrable), then so does every function `f`
approximated by `S` uniformly on compact sets: on the compact support `K` of `ψ`,
`|∫ f ψ| = |∫ (f - g) ψ| ≤ ε ∫ |ψ|` when `|f - g| < ε` on `K` (and `∫ f ψ = 0` by convention when
`f ψ` is not integrable).

## Main results

* `TauCeti.integral_mul_eq_zero_of_mem_closureOnCompacts`: an integral identity `∫ g ψ = 0` passes
  from a family `S` to the functions in `closureOnCompacts S`.
-/

public section

open MeasureTheory

namespace TauCeti

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] {μ : Measure X}

/-- Let `ψ` be integrable with compact support. If `∫ g ψ = 0` for every `g ∈ S`, with `g ψ`
integrable, then `∫ f ψ = 0` for every `f` approximated by `S` uniformly on compact sets. -/
theorem integral_mul_eq_zero_of_mem_closureOnCompacts {S : Set (X → ℝ)} {ψ : X → ℝ}
    (hψ : Integrable ψ μ) (hψc : HasCompactSupport ψ)
    (hS : ∀ g ∈ S, Integrable (fun x => g x * ψ x) μ ∧ ∫ x, g x * ψ x ∂μ = 0) {f : X → ℝ}
    (hf : f ∈ closureOnCompacts S) : ∫ x, f x * ψ x ∂μ = 0 := by
  by_cases hfψ : Integrable (fun x => f x * ψ x) μ
  swap
  · exact integral_undef hfψ
  by_contra hne
  set I := ∫ x, f x * ψ x ∂μ
  set N := ∫ x, ‖ψ x‖ ∂μ
  have : 0 ≤ N := integral_nonneg fun _ => norm_nonneg _
  have hε : 0 < |I| / (N + 1) := div_pos (abs_pos.mpr hne) (by positivity)
  obtain ⟨g, hg, hfg⟩ := mem_closureOnCompacts_iff.mp hf hψc hε
  obtain ⟨hgψ, hg0⟩ := hS g hg
  -- `I = ∫ (f - g) ψ`, and `|f - g| < ε` on the support of `ψ`
  have hI : I = ∫ x, (f x - g x) * ψ x ∂μ := by
    simp_rw [sub_mul]
    rw [integral_sub hfψ hgψ, hg0, sub_zero]
  have hbound : ‖∫ x, (f x - g x) * ψ x ∂μ‖ ≤ ∫ x, |I| / (N + 1) * ‖ψ x‖ ∂μ := by
    refine norm_integral_le_of_norm_le (hψ.norm.const_mul _) (Filter.Eventually.of_forall
      fun x => ?_)
    rw [norm_mul]
    by_cases hx : x ∈ tsupport ψ
    · exact mul_le_mul_of_nonneg_right (by simpa [Real.dist_eq] using (hfg x hx).le)
        (norm_nonneg _)
    · simp [image_eq_zero_of_notMem_tsupport hx]
  rw [← hI, integral_const_mul, Real.norm_eq_abs] at hbound
  have : |I| / (N + 1) * N < |I| := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [abs_pos.mpr hne]
  linarith

end TauCeti

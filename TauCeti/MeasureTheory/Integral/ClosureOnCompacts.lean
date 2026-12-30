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

Let `ψ` be an integrable vector-valued function with compact support. If every member `g` of
a family `S` satisfies `∫ g • ψ = 0` (with `g • ψ` integrable), then so does every function `f`
approximated by `S` uniformly on compact sets: on the compact support `K` of `ψ`,
`‖∫ f • ψ‖ = ‖∫ (f - g) • ψ‖ ≤ ε ∫ ‖ψ‖` when `‖f - g‖ < ε` on `K`.
If `f • ψ` is not integrable, its integral is zero by convention.

## Main results

* `MeasureTheory.Integrable.integral_smul_eq_zero_of_mem_closureOnCompacts`:
  an integral identity `∫ g • ψ = 0` passes from `S` to the functions in `closureOnCompacts S`.
-/

public section

open MeasureTheory

namespace TauCeti

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] {μ : Measure X}

/-- Let `ψ` be integrable with compact support. If `∫ g • ψ = 0` for every `g ∈ S`, with `g • ψ`
integrable, then `∫ f • ψ = 0` for every `f` approximated by `S` uniformly on compact sets. -/
theorem _root_.MeasureTheory.Integrable.integral_smul_eq_zero_of_mem_closureOnCompacts
    {𝕜 : Type*} [NontriviallyNormedField 𝕜] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedSpace 𝕜 F] {S : Set (X → 𝕜)} {ψ : X → F}
    (hψ : Integrable ψ μ) (hψc : HasCompactSupport ψ)
    (hS : ∀ g ∈ S, Integrable (fun x => g x • ψ x) μ ∧ ∫ x, g x • ψ x ∂μ = 0) {f : X → 𝕜}
    (hf : f ∈ closureOnCompacts S) : ∫ x, f x • ψ x ∂μ = 0 := by
  by_cases hfψ : Integrable (fun x => f x • ψ x) μ
  swap
  · exact integral_undef hfψ
  by_contra hne
  set I := ∫ x, f x • ψ x ∂μ
  set N := ∫ x, ‖ψ x‖ ∂μ
  have : 0 ≤ N := integral_nonneg fun _ => norm_nonneg _
  have hε : 0 < ‖I‖ / (N + 1) := div_pos (norm_pos_iff.mpr hne) (by positivity)
  obtain ⟨g, hg, hfg⟩ := mem_closureOnCompacts_iff.mp hf hψc hε
  obtain ⟨hgψ, hg0⟩ := hS g hg
  -- `I = ∫ (f - g) • ψ`, and `‖f - g‖ < ε` on the support of `ψ`
  have hI : I = ∫ x, (f x - g x) • ψ x ∂μ := by
    simp_rw [sub_smul]
    rw [integral_sub hfψ hgψ, hg0, sub_zero]
  have hbound : ‖∫ x, (f x - g x) • ψ x ∂μ‖ ≤ ∫ x, ‖I‖ / (N + 1) * ‖ψ x‖ ∂μ := by
    refine norm_integral_le_of_norm_le (hψ.norm.const_mul _) (Filter.Eventually.of_forall
      fun x => ?_)
    rw [norm_smul]
    by_cases hx : x ∈ tsupport ψ
    · exact mul_le_mul_of_nonneg_right (by simpa [dist_eq_norm] using (hfg x hx).le)
        (norm_nonneg _)
    · simp [image_eq_zero_of_notMem_tsupport hx]
  rw [← hI, integral_const_mul] at hbound
  have : ‖I‖ / (N + 1) * N < ‖I‖ := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [norm_pos_iff.mpr hne]
  linarith

end TauCeti

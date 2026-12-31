/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.ContinuousMap.CompactConvergence.Dense
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Integral.Bochner.Convergence

/-!
# Integrals against a compactly supported weight and uniform approximation on compact sets

Let `ψ` be an integrable vector-valued function with compact support. If every member `g` of
a family `S` satisfies `∫ g • ψ = 0` with `g • ψ` a.e. strongly measurable, then so does
every function `f` approximated by `S` uniformly on compact sets. On the compact support `K` of `ψ`,
`‖∫ f • ψ‖ ≤ ε ∫ ‖ψ‖` when `dist (f x) (g x) < ε` on `K`.
If `f • ψ` is not integrable, its integral is zero by convention.

## Main results

* `MeasureTheory.Integrable.integral_smul_eq_zero_of_mem_closureOnCompacts`:
  an integral identity `∫ g • ψ = 0` passes from `S` to the functions in `closureOnCompacts S`.
-/

public section

open Filter MeasureTheory

namespace TauCeti

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] {μ : Measure X}

/-- Let `ψ` be integrable with compact support. If `∫ g • ψ = 0` for every `g ∈ S`, with `g • ψ`
a.e. strongly measurable, then `∫ f • ψ = 0` for every `f` approximated by `S` uniformly on
compact sets. -/
theorem _root_.MeasureTheory.Integrable.integral_smul_eq_zero_of_mem_closureOnCompacts
    {𝕜 : Type*} [PseudoMetricSpace 𝕜] [Zero 𝕜] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [SMul 𝕜 F] [IsBoundedSMul 𝕜 F] {S : Set (X → 𝕜)} {ψ : X → F}
    (hψ : Integrable ψ μ) (hψc : HasCompactSupport ψ)
    (hS : ∀ g ∈ S, AEStronglyMeasurable (fun x => g x • ψ x) μ ∧
      ∫ x, g x • ψ x ∂μ = 0) {f : X → 𝕜}
    (hf : f ∈ closureOnCompacts S) : ∫ x, f x • ψ x ∂μ = 0 := by
  by_cases hfψ : Integrable (fun x => f x • ψ x) μ
  swap
  · exact integral_undef hfψ
  obtain ⟨ε, -, hε, hlim⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose g hg hdist using fun n => mem_closureOnCompacts_iff.mp hf hψc (hε n)
  -- Cutting off outside the support gives uniform convergence on the whole space.
  let cut (k : X → 𝕜) := (tsupport ψ).indicator k
  have hu : TendstoUniformly (fun n => cut (g n)) (cut f) atTop := by
    refine Metric.tendstoUniformly_iff.mpr fun δ hδ => ?_
    filter_upwards [hlim.eventually (gt_mem_nhds hδ)] with n hn x
    by_cases hx : x ∈ tsupport ψ
    · simpa [cut, hx] using (hdist n x hx).trans hn
    · simp [cut, hx, hδ]
  have hcut (k : X → 𝕜) (x : X) : cut k x • ψ x = k x • ψ x := by
    by_cases hx : x ∈ tsupport ψ
    · simp [cut, hx]
    · refine dist_le_zero.mp ((dist_pair_smul _ _ _).trans ?_)
      rw [image_eq_zero_of_notMem_tsupport hx, dist_self, mul_zero]
  have ht := hu.tendsto_integral_smul_of_integrable (μ := μ) (w := ψ)
  simp_rw [hcut] at ht
  specialize ht (Eventually.of_forall fun n => (hS _ (hg n)).1) hψ hfψ
  simp_rw [fun n => (hS _ (hg n)).2] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

end TauCeti

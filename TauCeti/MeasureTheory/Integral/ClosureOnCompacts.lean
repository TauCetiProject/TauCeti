/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.ContinuousMap.CompactConvergence.Dense
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import TauCeti.MeasureTheory.Integral.Bochner.Convergence

/-!
# Integrals against a compactly supported weight and uniform approximation on compact sets

Let `ψ` be an integrable vector-valued function with compact support. If every member `g` of
a family `S` satisfies `∫ g • ψ = 0` with `g • ψ` a.e. strongly measurable, then so does
every function `f` approximated by `S` uniformly on compact sets. On the compact support `K` of `ψ`,
`‖∫ f • ψ‖ ≤ ε ∫ ‖ψ‖` when `dist (f x) (g x) < ε` on `K`.
If `f • ψ` is not integrable, its integral is zero by convention.

Conversely, integrals against a fixed integrable weight `a`, not necessarily compactly supported,
pass to limits of uniformly bounded continuous functions converging uniformly on compact sets,
on a weakly locally compact R₁ space with a regular measure. There compactly supported continuous
weights are dense in `L¹`, and the uniform bound controls the error of replacing `a` by such a
weight.

## Main results

* `MeasureTheory.Integrable.integral_smul_eq_zero_of_mem_closureOnCompacts`:
  an integral identity `∫ g • ψ = 0` passes from `S` to the functions in `closureOnCompacts S`.
* `TauCeti.tendsto_integral_mul_of_tendsto_of_norm_le`: for uniformly bounded continuous
  functions `F i → f` in the compact-open topology, `∫ a * F i → ∫ a * f` for every integrable
  `a`.
-/

public section

open Filter MeasureTheory
open scoped Topology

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

/-- Integrals against an integrable weight `a` pass to limits, in the compact-open topology, of
continuous functions eventually bounded by a common constant: if `F i → f` in `C(X, 𝕜)` and
eventually `‖F i x‖ ≤ C` for all `x`, then `∫ a * F i → ∫ a * f`, on a weakly locally compact R₁
space with a regular measure. -/
theorem tendsto_integral_mul_of_tendsto_of_norm_le {ι 𝕜 : Type*} [R1Space X]
    [WeaklyLocallyCompactSpace X] [BorelSpace X] [μ.Regular] [NormedRing 𝕜] [NormedSpace ℝ 𝕜]
    [SecondCountableTopologyEither X 𝕜] {l : Filter ι} {F : ι → C(X, 𝕜)} {f : C(X, 𝕜)}
    (hF : Tendsto F l (𝓝 f)) {C : ℝ} (hC : ∀ᶠ i in l, ∀ x, ‖F i x‖ ≤ C) {a : X → 𝕜}
    (ha : Integrable a μ) :
    Tendsto (fun i ↦ ∫ x, a x * F i x ∂μ) l (𝓝 (∫ x, a x * f x ∂μ)) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  have hf (x : X) : ‖f x‖ ≤ C :=
    le_of_tendsto ((continuous_norm.comp (continuous_eval_const x)).tendsto f |>.comp hF)
      (hC.mono fun i hi ↦ hi x)
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · simp [Subsingleton.elim μ 0]
  -- Replacing the weight `a` by a weight `b` changes the integral by at most `C ∫ ‖a - b‖`.
  have hcmp {b : X → 𝕜} (hb : Integrable b μ) {h : X → 𝕜} (hh : Continuous h)
      (hhC : ∀ x, ‖h x‖ ≤ C) :
      ‖∫ x, a x * h x ∂μ - ∫ x, b x * h x ∂μ‖ ≤ C * ∫ x, ‖a x - b x‖ ∂μ := by
    have hi {c : X → 𝕜} (hc : Integrable c μ) : Integrable (fun x ↦ c x * h x) μ :=
      hc.mul_bdd hh.aestronglyMeasurable (.of_forall hhC)
    rw [← integral_sub (hi ha) (hi hb), ← integral_const_mul]
    refine norm_integral_le_of_norm_le ((ha.sub hb).norm.const_mul C) (.of_forall fun x ↦ ?_)
    rw [← sub_mul, mul_comm C]
    exact (norm_mul_le _ _).trans (by gcongr; exact hhC x)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hf x₀)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨b, hbc, hab, hbcont, hbi⟩ :=
    ha.exists_hasCompactSupport_integral_sub_le (ε := ε / (3 * (C + 1))) (by positivity)
  -- For the compactly supported weight `b`, uniform convergence on its support suffices.
  have hlim := MeasureTheory.tendsto_integral_smul_of_tendstoUniformlyOn (μ := μ)
    hbcont.continuousOn hbc (.of_forall fun i ↦ (F i).continuous.continuousOn)
    (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp hF _ hbc.isCompact)
  simp only [smul_eq_mul] at hlim
  filter_upwards [Metric.tendsto_nhds.mp hlim (ε / 3) (by positivity), hC] with i hi hiC
  have hCε : C * ∫ x, ‖a x - b x‖ ∂μ ≤ ε / 3 :=
    calc C * ∫ x, ‖a x - b x‖ ∂μ ≤ (C + 1) * (ε / (3 * (C + 1))) := by gcongr; linarith
      _ = ε / 3 := by field_simp
  have h₁ := (hcmp hbi (F i).continuous hiC).trans hCε
  have h₂ := (hcmp hbi f.continuous hf).trans hCε
  rw [norm_sub_rev] at h₂
  rw [dist_eq_norm] at hi ⊢
  linarith [norm_sub_le_norm_sub_add_norm_sub (∫ x, a x * F i x ∂μ) (∫ x, b x * F i x ∂μ)
    (∫ x, a x * f x ∂μ), norm_sub_le_norm_sub_add_norm_sub (∫ x, b x * F i x ∂μ)
    (∫ x, b x * f x ∂μ) (∫ x, a x * f x ∂μ)]

end TauCeti

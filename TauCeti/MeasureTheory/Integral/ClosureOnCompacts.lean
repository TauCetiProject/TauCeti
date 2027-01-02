/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.ContinuousMap.CompactConvergence.Dense
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Regular
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Integral.Bochner.Convergence

/-!
# Integrals and uniform approximation on compact sets

Let `ψ` be an integrable vector-valued function with compact support. If every member `g` of
a family `S` satisfies `∫ g • ψ = 0` with `g • ψ` a.e. strongly measurable, then so does
every function `f` approximated by `S` uniformly on compact sets. On the compact support `K` of `ψ`,
`‖∫ f • ψ‖ ≤ ε ∫ ‖ψ‖` when `dist (f x) (g x) < ε` on `K`.
If `f • ψ` is not integrable, its integral is zero by convention.

For uniformly bounded families the weight need not have compact support: integrals against a fixed
integrable weight `a` pass to limits of uniformly bounded continuous functions `X → E` converging
uniformly on compact sets, when `X` is an R₁ space, its measure is inner regular for compact sets on
sets of finite measure, and `X` or `E` is second countable. All but a small part of `∫ ‖a‖` is
carried by a compact set, on which the convergence is uniform, and the uniform bound controls the
rest.

## Main results

* `MeasureTheory.Integrable.integral_smul_eq_zero_of_mem_closureOnCompacts`:
  an integral identity `∫ g • ψ = 0` passes from `S` to the functions in `closureOnCompacts S`.
* `MeasureTheory.Integrable.exists_isCompact_isClosed_setIntegral_compl_norm_lt`: an integrable
  `a` has `∫_{Kᶜ} ‖a‖ < ε` for some closed compact `K`.
* `TauCeti.tendsto_integral_smul_of_tendsto_of_norm_le`: for uniformly bounded continuous
  functions `F i → f` in the compact-open topology, `∫ a • F i → ∫ a • f` for every integrable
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

/-- The integral of an integrable function is concentrated on a compact set, up to an arbitrarily
small error: for a measure inner regular for compact sets on sets of finite measure, every
integrable `a` has `∫_{Kᶜ} ‖a‖ < ε` for some closed compact `K`. -/
theorem _root_.MeasureTheory.Integrable.exists_isCompact_isClosed_setIntegral_compl_norm_lt
    {E : Type*} [NormedAddCommGroup E] [R1Space X] [BorelSpace X] [μ.InnerRegularCompactLTTop]
    {a : X → E} (ha : Integrable a μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ K, IsCompact K ∧ IsClosed K ∧ ∫ x in Kᶜ, ‖a x‖ ∂μ < ε := by
  have hε2 : ENNReal.ofReal (ε / 2) ≠ 0 := by simpa using hε
  -- Cut off first to a set `s` of finite measure, then to a compact `K ⊆ s`.
  obtain ⟨s, hs, hμs, hsa⟩ :=
    (memLp_one_iff_integrable.2 ha).exists_eLpNorm_indicator_compl_lt ENNReal.one_ne_top hε2
  obtain ⟨δ, hδ, hδa⟩ := exists_pos_setLIntegral_lt_of_measure_lt ha.2.ne hε2
  obtain ⟨K, -, hK, hKc, hKδ⟩ := hs.exists_isCompact_isClosed_sdiff_lt hμs.ne hδ.ne'
  refine ⟨K, hK, hKc, ?_⟩
  rw [eLpNorm_one_eq_lintegral_eNorm (ha.aestronglyMeasurable.indicator hs.compl)] at hsa
  simp_rw [eNorm_indicator_eq_indicator_eNorm] at hsa
  rw [lintegral_indicator hs.compl] at hsa
  rw [← ENNReal.ofReal_lt_ofReal_iff hε, ofReal_integral_norm_eq_lintegral_eNorm ha.restrict]
  calc ∫⁻ x in Kᶜ, ‖a x‖ₑ ∂μ ≤ ∫⁻ x in sᶜ ∪ s \ K, ‖a x‖ₑ ∂μ :=
        lintegral_mono_set fun x hx ↦ by by_cases hxs : x ∈ s <;> simp_all
    _ ≤ ∫⁻ x in sᶜ, ‖a x‖ₑ ∂μ + ∫⁻ x in s \ K, ‖a x‖ₑ ∂μ := lintegral_union_le _ _ _
    _ < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := ENNReal.add_lt_add hsa (hδa _ hKδ)
    _ = ENNReal.ofReal ε := by rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

/-- Integrals against an integrable weight `a` pass to limits, in the compact-open topology, of
continuous functions eventually bounded by a common constant: if `F i → f` in `C(X, E)` and
eventually `‖F i x‖ ≤ C` for all `x`, then `∫ a • F i → ∫ a • f`. Here `X` is an R₁ space whose
measure is inner regular for compact sets on sets of finite measure, as regular and inner regular
measures are, and `X` or `E` is second countable. -/
theorem tendsto_integral_smul_of_tendsto_of_norm_le {ι 𝕜 E : Type*} [R1Space X] [BorelSpace X]
    [μ.InnerRegularCompactLTTop] [NormedRing 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Module 𝕜 E] [IsBoundedSMul 𝕜 E] [SecondCountableTopologyEither X E] {l : Filter ι}
    {F : ι → C(X, E)} {f : C(X, E)} (hF : Tendsto F l (𝓝 f)) {C : ℝ}
    (hC : ∀ᶠ i in l, ∀ x, ‖F i x‖ ≤ C) {a : X → 𝕜} (ha : Integrable a μ) :
    Tendsto (fun i ↦ ∫ x, a x • F i x ∂μ) l (𝓝 (∫ x, a x • f x ∂μ)) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  have hf (x : X) : ‖f x‖ ≤ C :=
    le_of_tendsto ((continuous_norm.comp (continuous_eval_const x)).tendsto f |>.comp hF)
      (hC.mono fun i hi ↦ hi x)
  have hi {g : C(X, E)} (hg : ∀ x, ‖g x‖ ≤ C) : Integrable (fun x ↦ a x • g x) μ :=
    ha.smul_bdd C g.continuous.aestronglyMeasurable (.of_forall hg)
  rw [Metric.tendsto_nhds]
  intro ε hε
  -- Off a compact `K` carrying most of `a` use the uniform bound, on `K` uniform convergence.
  obtain ⟨K, hK, hKc, hKa⟩ := ha.exists_isCompact_isClosed_setIntegral_compl_norm_lt
    (ε := ε / (2 * (2 * |C| + 1))) (by positivity)
  set A := ∫ x in K, ‖a x‖ ∂μ
  have : 0 ≤ A := integral_nonneg fun _ ↦ norm_nonneg _
  filter_upwards [hC, Metric.tendstoUniformlyOn_iff.mp
    (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp hF K hK)
    (ε / (2 * (A + 1))) (by positivity)] with i hiC hiK
  have h₁ : ‖∫ x in K, a x • (F i x - f x) ∂μ‖ ≤ A * (ε / (2 * (A + 1))) :=
    norm_integral_smul_le ha.restrict <| ae_restrict_of_forall_mem hKc.measurableSet fun x hx ↦ by
      simpa [dist_eq_norm, norm_sub_rev] using (hiK x hx).le
  have h₂ : ‖∫ x in Kᶜ, a x • (F i x - f x) ∂μ‖ ≤ (∫ x in Kᶜ, ‖a x‖ ∂μ) * (2 * |C|) :=
    norm_integral_smul_le ha.restrict <| .of_forall fun x ↦
      (norm_sub_le _ _).trans (by linarith [hiC x, hf x, le_abs_self C])
  have h₃ : A * (ε / (2 * (A + 1))) < ε / 2 := by
    rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) two_pos]
    nlinarith
  have h₄ : (∫ x in Kᶜ, ‖a x‖ ∂μ) * (2 * |C|) ≤ ε / 2 :=
    calc _ ≤ ε / (2 * (2 * |C| + 1)) * (2 * |C| + 1) := by gcongr; linarith
      _ = ε / 2 := by field_simp
  have hsub : Integrable (fun x ↦ a x • (F i x - f x)) μ := by
    simpa only [smul_sub, Pi.sub_def] using (hi hiC).sub (hi hf)
  rw [dist_eq_norm, ← integral_sub (hi hiC) (hi hf)]
  simp_rw [← smul_sub]
  rw [← integral_add_compl hKc.measurableSet hsub]
  linarith [norm_add_le (∫ x in K, a x • (F i x - f x) ∂μ) (∫ x in Kᶜ, a x • (F i x - f x) ∂μ)]

end TauCeti

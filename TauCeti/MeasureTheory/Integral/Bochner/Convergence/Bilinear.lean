/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Uniform limits of integrals of a variable bilinear form

Let `B` be a continuous family of bilinear forms on a topological space with a measure finite on
compact sets. If continuous maps `f n`, which vanish off a fixed compact set, and `g n` converge
uniformly, then the integrals `∫ B(f n, g n)` converge to the integral of the limits
(`TauCeti.MeasureTheory.tendsto_integral_bilinear_of_tendstoUniformly`). For one varying map and a
scalar weight see `TauCeti.MeasureTheory.tendsto_integral_smul_of_tendstoUniformlyOn`.
-/

public section

open MeasureTheory Filter Set
open scoped Topology

namespace TauCeti.MeasureTheory

/-- **Integrals of a variable bilinear form pass to uniform limits.** Let `B` be a continuous family
of bilinear forms, and let the continuous maps `f n`, which vanish off a fixed compact set, and
`g n` converge uniformly to `f₀` and `g₀`. Then `∫ B(f n, g n) → ∫ B(f₀, g₀)`. -/
theorem tendsto_integral_bilinear_of_tendstoUniformly {X α F G H : Type*} [TopologicalSpace X]
    [T2Space X] [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasureOnCompacts μ] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
    [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H] [SecondCountableTopologyEither X H]
    {l : Filter α} [l.IsCountablyGenerated] {B : X → F →L[ℝ] G →L[ℝ] H} (hB : Continuous B)
    {f : α → X → F} {g : α → X → G} {f₀ : X → F} {g₀ : X → G} {K : Set X} (hK : IsCompact K)
    (hf : ∀ n, Continuous (f n)) (hg : ∀ n, Continuous (g n)) (hf0 : ∀ n, ∀ x ∉ K, f n x = 0)
    (hlf : TendstoUniformly f f₀ l) (hlg : TendstoUniformly g g₀ l) :
    Tendsto (fun n ↦ ∫ x, B x (f n x) (g n x) ∂μ) l (𝓝 (∫ x, B x (f₀ x) (g₀ x) ∂μ)) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  obtain ⟨CB, hCB⟩ := hK.exists_bound_of_continuousOn (f := B) hB.continuousOn
  obtain ⟨Cf, hCf⟩ := hK.exists_bound_of_continuousOn
    (hlf.continuous (.of_forall hf)).continuousOn
  obtain ⟨Cg, hCg⟩ := hK.exists_bound_of_continuousOn
    (hlg.continuous (.of_forall hg)).continuousOn
  have hnear {k : α → X → ℝ} {k₀ : X → ℝ} (h : TendstoUniformly k k₀ l) :
      ∀ᶠ n in l, ∀ x, k n x ≤ k₀ x + 1 := by
    filter_upwards [Metric.tendstoUniformly_iff.1 h 1 one_pos] with n hn x
    have h1 := hn x
    rw [Real.dist_eq, abs_lt] at h1
    linarith
  refine tendsto_integral_filter_of_dominated_convergence
    (K.indicator fun _ ↦ CB * (Cf + 1) * (Cg + 1))
    (.of_forall fun n ↦ ((hB.clm_apply (hf n)).clm_apply (hg n)).aestronglyMeasurable) ?_
    ((integrableOn_const hK.measure_lt_top.ne).integrable_indicator hK.measurableSet)
    (.of_forall fun x ↦ ?_)
  · filter_upwards [hnear (uniformContinuous_norm.comp_tendstoUniformly hlf),
      hnear (uniformContinuous_norm.comp_tendstoUniformly hlg)] with n h1 h2
    refine .of_forall fun x ↦ ?_
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx]
      have hCB0 := (norm_nonneg _).trans (hCB x hx)
      have h1' : ‖f n x‖ ≤ Cf + 1 := (h1 x).trans (add_le_add_left (hCf x hx) 1)
      have h2' : ‖g n x‖ ≤ Cg + 1 := (h2 x).trans (add_le_add_left (hCg x hx) 1)
      calc ‖B x (f n x) (g n x)‖ ≤ ‖B x‖ * ‖f n x‖ * ‖g n x‖ := (B x).le_opNorm₂ _ _
        _ ≤ CB * (Cf + 1) * (Cg + 1) := by
          have := (norm_nonneg _).trans h1'
          gcongr
          exact hCB x hx
    · simp [hx, hf0 n x hx]
  · have hc : Continuous fun z : F × G ↦ B x z.1 z.2 := by fun_prop
    exact (hc.tendsto (f₀ x, g₀ x)).comp ((hlf.tendsto_at x).prodMk_nhds (hlg.tendsto_at x))

end TauCeti.MeasureTheory

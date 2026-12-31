/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Integral.Bochner.Convergence
import TauCeti.Topology.UniformSpace.UniformConvergence.Comp

/-!
# Uniform limits of integrals of a variable bilinear form

Let `B` be a family of bilinear forms which is continuous on a compact set `K`. If maps `f n` and
`g n`, eventually continuous on `K`, converge uniformly on `K`, then the integrals of `B(f n, g n)`
over `K` converge to the integral of the limits
(`IsCompact.tendsto_setIntegral_bilinear_of_tendstoUniformlyOn`). The same holds for the integrals
over the whole space if the `f n` and their limit vanish off `K`
(`IsCompact.tendsto_integral_bilinear_of_tendstoUniformlyOn`). The convergence may be along any
filter. For one varying map and a scalar weight see
`TauCeti.MeasureTheory.tendsto_integral_smul_of_tendstoUniformlyOn`.
-/

public section

open MeasureTheory Filter Set
open scoped Topology

variable {X α F G H : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {μ : Measure X} [IsFiniteMeasureOnCompacts μ] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H] {l : Filter α}
  {B : X → F →L[ℝ] G →L[ℝ] H} {f : α → X → F} {g : α → X → G} {f₀ : X → F} {g₀ : X → G} {K : Set X}

/-- **Set integrals of a variable bilinear form pass to uniform limits.** Let `B` be a family of
bilinear forms which is continuous on a compact measurable set `K`, and let the maps `f n` and
`g n`, eventually continuous on `K`, converge uniformly on `K` to `f₀` and `g₀`. Then
`∫ x in K, B(f n, g n) → ∫ x in K, B(f₀, g₀)`. -/
theorem IsCompact.tendsto_setIntegral_bilinear_of_tendstoUniformlyOn (hK : IsCompact K)
    (hKm : MeasurableSet K) (hB : ContinuousOn B K) (hf : ∀ᶠ n in l, ContinuousOn (f n) K)
    (hg : ∀ᶠ n in l, ContinuousOn (g n) K) (hlf : TendstoUniformlyOn f f₀ l K)
    (hlg : TendstoUniformlyOn g g₀ l K) :
    Tendsto (fun n ↦ ∫ x in K, B x (f n x) (g n x) ∂μ) l (𝓝 (∫ x in K, B x (f₀ x) (g₀ x) ∂μ)) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  have hf₀ := hlf.continuousOn hf.frequently
  have hg₀ := hlg.continuousOn hg.frequently
  refine TendstoUniformlyOn.tendsto_setIntegral_of_continuousOn hK hKm
    (hf.mp (hg.mono fun n hgn hfn ↦ (hB.clm_apply hfn).clm_apply hgn)) ?_
  exact (hK.image_of_continuousOn (hB.prodMk (hf₀.prodMk hg₀))).comp_tendstoUniformlyOn
    (g := fun z : (F →L[ℝ] G →L[ℝ] H) × F × G ↦ z.1 z.2.1 z.2.2)
    (fun _ _ ↦ (by fun_prop : Continuous _).continuousAt)
    ((TauCeti.tendstoUniformlyOn_const B l K).prodMk_same (hlf.prodMk_same hlg))

/-- **Integrals of a variable bilinear form pass to uniform limits.** Let `B` be a family of
bilinear forms which is continuous on a compact measurable set `K`, and let the maps `f n` and
`g n`, eventually continuous on `K`, converge uniformly on `K` to `f₀` and `g₀`. If `f₀` and
eventually the `f n` vanish off `K`, then `∫ B(f n, g n) → ∫ B(f₀, g₀)`. -/
theorem IsCompact.tendsto_integral_bilinear_of_tendstoUniformlyOn (hK : IsCompact K)
    (hKm : MeasurableSet K) (hB : ContinuousOn B K) (hf : ∀ᶠ n in l, ContinuousOn (f n) K)
    (hg : ∀ᶠ n in l, ContinuousOn (g n) K) (hf0 : ∀ᶠ n in l, ∀ x ∉ K, f n x = 0)
    (hf₀ : ∀ x ∉ K, f₀ x = 0) (hlf : TendstoUniformlyOn f f₀ l K)
    (hlg : TendstoUniformlyOn g g₀ l K) :
    Tendsto (fun n ↦ ∫ x, B x (f n x) (g n x) ∂μ) l (𝓝 (∫ x, B x (f₀ x) (g₀ x) ∂μ)) := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) fun x hx ↦ by simp [hf₀ x hx]]
  refine (hK.tendsto_setIntegral_bilinear_of_tendstoUniformlyOn hKm hB hf hg hlf hlg).congr' ?_
  filter_upwards [hf0] with n hn
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by simp [hn x hx]

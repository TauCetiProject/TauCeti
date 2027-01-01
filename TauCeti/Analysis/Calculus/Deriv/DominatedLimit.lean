/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.FDeriv.Comp

/-!
# Derivatives of limits under dominated convergence of the derivatives

Let `f i : ℝ → F` be curves in a normed space, and let `l` be a nontrivial countably generated
filter on the indices. Suppose that on one common neighborhood of `t`, for eventually all `i` along
`l`, the curve `f i` has derivative `f' i`, bounded by one constant `B`. If near `t` the curves
converge pointwise along `l` to `y`, and the derivatives to a function `g` that is continuous at
`t`, then `y` is differentiable at `t` with derivative `g t`
(`Filter.Eventually.hasDerivAt_of_norm_le_of_tendsto`). For filters that are not countably generated
this is false.

In a Banach space each curve is the integral of its derivative, `f i s - f i t = ∫ₜˢ f' i`. By
dominated convergence these integrals converge to `∫ₜˢ g`, so `y s - y t = ∫ₜˢ g`, and the
fundamental theorem of calculus differentiates the right side. An incomplete space is embedded in
its completion. Unlike Mathlib's `hasDerivAt_of_tendstoUniformlyOnFilter` and its variants, the
derivatives need not converge uniformly on any set. This is the form in which the derivative passes
to the limit along a subsequence of solutions of `x' = X_n(t, x)` extracted by the Arzelà–Ascoli
theorem: the fields along the solutions converge pointwise, and boundedly, to the limit field along
the limit curve. It is also the form that applies when `f i` and `f' i` are integrals that converge
by dominated convergence.
-/

public section

open Set Filter Topology MeasureTheory

namespace TauCeti

variable {ι F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {l : Filter ι} [l.NeBot]
  {f f' : ι → ℝ → F} {y g : ℝ → F}

private theorem hasDerivAt_of_norm_le_of_tendsto_aux [CompleteSpace F] [l.IsCountablyGenerated]
    {t B : ℝ} (hf : ∀ᶠ p in l ×ˢ 𝓝 t, HasDerivAt (f p.1) (f' p.1 p.2) p.2)
    (hbound : ∀ᶠ p in l ×ˢ 𝓝 t, ‖f' p.1 p.2‖ ≤ B)
    (hfy : ∀ᶠ s in 𝓝 t, Tendsto (f · s) l (𝓝 (y s)))
    (hf'g : ∀ᶠ s in 𝓝 t, Tendsto (f' · s) l (𝓝 (g s))) (hg : ContinuousAt g t) :
    HasDerivAt y (g t) t := by
  -- All the hypotheses hold on a ball around `t`, for eventually all `i`.
  obtain ⟨p, hp, q, hq, hpq⟩ := eventually_prod_iff.1 (hf.and hbound)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hq.and (hfy.and hf'g))
  have hsub {s : ℝ} (hs : s ∈ Metric.ball t ε) : uIcc t s ⊆ Metric.ball t ε :=
    (convex_ball t ε).ordConnected.uIcc_subset (Metric.mem_ball_self hε) hs
  have hderiv {i : ι} (hi : p i) {s : ℝ} (hs : s ∈ Metric.ball t ε) : deriv (f i) s = f' i s :=
    (hpq hi (hball s hs).1).1.deriv
  have hlim {s : ℝ} (hs : s ∈ Metric.ball t ε) : Tendsto (fun i ↦ deriv (f i) s) l (𝓝 (g s)) :=
    (hball s hs).2.2.congr' (hp.mono fun i hi ↦ (hderiv hi hs).symm)
  have hnorm {i : ι} (hi : p i) {s : ℝ} (hs : s ∈ Metric.ball t ε) : ‖deriv (f i) s‖ ≤ B :=
    hderiv hi hs ▸ (hpq hi (hball s hs).1).2
  -- The limit is the integral of `g`: pass to the limit in `f i s - f i t = ∫ₜˢ f' i`.
  have hint {s : ℝ} (hs : s ∈ Metric.ball t ε) : y s - y t = ∫ τ in t..s, g τ := by
    have hsub' : uIoc t s ⊆ Metric.ball t ε := uIoc_subset_uIcc.trans (hsub hs)
    have h₁ : Tendsto (fun i ↦ ∫ τ in t..s, deriv (f i) τ) l (𝓝 (∫ τ in t..s, g τ)) :=
      intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ B)
        (.of_forall fun i ↦ (stronglyMeasurable_deriv (f i)).aestronglyMeasurable)
        (hp.mono fun i hi ↦ ae_of_all _ fun τ hτ ↦ hnorm hi (hsub' hτ)) intervalIntegrable_const
        (ae_of_all _ fun τ hτ ↦ hlim (hsub' hτ))
    refine tendsto_nhds_unique (((hball s hs).2.1.sub
      (hball t (Metric.mem_ball_self hε)).2.1).congr' (hp.mono fun i hi ↦ ?_)) h₁
    refine (intervalIntegral.integral_deriv_eq_sub (fun τ hτ ↦
      (hpq hi (hball τ (hsub hs hτ)).1).1.differentiableAt) ?_).symm
    exact intervalIntegrable_const.mono_fun' (stronglyMeasurable_deriv (f i)).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_uIoc).2 (ae_of_all _ fun τ hτ ↦ hnorm hi (hsub' hτ)))
  -- Differentiate `y s = y t + ∫ₜˢ g`.
  have hgm : StronglyMeasurableAtFilter g (𝓝 t) := ⟨Metric.ball t ε, Metric.ball_mem_nhds t hε,
    aestronglyMeasurable_of_tendsto_ae l
      (fun i ↦ (stronglyMeasurable_deriv (f i)).aestronglyMeasurable)
      ((ae_restrict_iff' measurableSet_ball).2 (ae_of_all _ fun τ hτ ↦ hlim hτ))⟩
  exact ((intervalIntegral.integral_hasDerivAt_right .refl hgm hg).const_add
    (y t)).congr_of_eventuallyEq <| eventually_of_mem (Metric.ball_mem_nhds t hε) fun s hs ↦
      eq_add_of_sub_eq' (hint hs)

/-- **A pointwise limit of curves whose derivatives converge boundedly.** Let `l` be a
nontrivial countably generated filter. Suppose that on one common neighborhood of `t`, for
eventually all `i` along `l`, the curve `f i` has derivative `f' i`, bounded by one constant `B`. If
at every point near `t` the curves converge along `l` to `y` and the derivatives to `g`, and `g` is
continuous at `t`, then `y` has derivative `g t` at `t`. -/
theorem _root_.Filter.Eventually.hasDerivAt_of_norm_le_of_tendsto [l.IsCountablyGenerated] {t B : ℝ}
    (hf : ∀ᶠ p in l ×ˢ 𝓝 t, HasDerivAt (f p.1) (f' p.1 p.2) p.2)
    (hbound : ∀ᶠ p in l ×ˢ 𝓝 t, ‖f' p.1 p.2‖ ≤ B)
    (hfy : ∀ᶠ s in 𝓝 t, Tendsto (f · s) l (𝓝 (y s)))
    (hf'g : ∀ᶠ s in 𝓝 t, Tendsto (f' · s) l (𝓝 (g s))) (hg : ContinuousAt g t) :
    HasDerivAt y (g t) t := by
  -- Embed `F` isometrically in its completion.
  let L : F →ₗᵢ[ℝ] UniformSpace.Completion F := UniformSpace.Completion.toComplₗᵢ
  have h := hasDerivAt_of_norm_le_of_tendsto_aux (f := fun i s ↦ L (f i s))
    (f' := fun i s ↦ L (f' i s)) (y := fun s ↦ L (y s)) (g := fun s ↦ L (g s))
    (hf.mono fun p hp ↦ L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt p.2 hp)
    (hbound.mono fun p hp ↦ (L.norm_map _).trans_le hp)
    (hfy.mono fun s hs ↦ (L.continuous.tendsto _).comp hs)
    (hf'g.mono fun s hs ↦ (L.continuous.tendsto _).comp hs) (L.continuous.continuousAt.comp hg)
  refine (L.toContinuousLinearMap.hasFDerivAt_comp_left_iff_of_isEmbedding
    L.isometry.isEmbedding).1 ?_
  rw [ContinuousLinearMap.comp_toSpanSingleton]
  exact h.hasFDerivAt

end TauCeti

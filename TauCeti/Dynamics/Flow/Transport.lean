/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Integral.Prod
public import TauCeti.Dynamics.Flow.Interval
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Transport along a measure-preserving flow

Let `φ` be a flow on `[a, b]` of a time-dependent vector field `v` on `E` (`TauCeti.IsFlowOn`),
whose time maps preserve a measure `μ`, and let `ω` be carried along by the flow:
`ω t (φ t x) = ω a x`, so that `ω t = ω a ∘ (φ t)⁻¹`. Then `ω` is a weak solution of the transport
equation `∂ₜω + v · ∇ω = 0` on `[a, b)` with initial value `ω a`: for every `C¹` test function
`ψ` on `ℝ × E` with compact support in `(-∞, b) × E`,

`∫_{t > a} ∫ (∂ₜψ + v · ∇ψ)(t, x) ω(t, x) dμ(x) dt = -∫ ψ(a, x) ω(a, x) dμ(x)`,

where `∂ₜψ + v · ∇ψ` at `(t, x)` is `fderiv ℝ ψ (t, x) (1, v t x)`. Thus Lagrangian solutions of
the transport equation by a measure-preserving flow, such as the flow of a divergence-free field
for Lebesgue measure, are solutions in the sense of distributions. No differentiability of `v` or
of `ω` is assumed: `v` need only be continuous, and `ω a` integrable. This is the form in which
the vorticity of Yudovich's solutions of the two-dimensional Euler equations is transported by
the flow of its velocity.

For a nonnegative density and test functions supported in `(a, b) × E`, the Lagrangian form of
this identity is the statement that the pushforwards of a finite measure along the trajectories
solve the continuity equation (`TauCeti.isContinuityEquation_map`,
`TauCeti.IsFlowOn.isContinuityEquation_map`). Here the density may change sign or take values in
a Banach space, as a vorticity does, and the identity keeps the term at the initial time `a`,
which carries the initial value.

## Main declarations

* `IsIntegralCurveOn.integral_fderiv_eq_sub`: the fundamental theorem of calculus for a function
  of time and space along an integral curve.
* `TauCeti.IsFlowOn.integral_integral_fderiv_comp_smul_eq_neg_integral`: the weak transport
  equation in Lagrangian coordinates, for any flow and any s-finite measure.
* `TauCeti.IsFlowOn.integral_integral_fderiv_smul_eq_neg_integral`: the weak transport equation
  for a density carried along by a measure-preserving flow.

## References

* L. Ambrosio, G. Crippa, *Continuity equations and ODE flows with non-smooth velocity*,
  Proc. Roy. Soc. Edinburgh Sect. A 144 (2014), 1191–1244 (Lagrangian and distributional
  solutions of the transport equation).
* A. J. Majda, A. L. Bertozzi, *Vorticity and Incompressible Flow*, Cambridge University Press,
  2002, Chapter 8, §8.2 (the particle-trajectory form of Yudovich's solutions).
-/

public section

open Function MeasureTheory Set

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [CompleteSpace F] {v : ℝ → E → E} {a b : ℝ}

/-- **The fundamental theorem of calculus along an integral curve.** If `γ` is an integral curve
of `v` on `[a, b]` with `t ↦ v t (γ t)` continuous there, and `ψ` is a `C¹` function of time and
space, then `∫ₐᵇ (∂ₜψ + v · ∇ψ)(t, γ t) dt = ψ (b, γ b) - ψ (a, γ a)`, where `∂ₜψ + v · ∇ψ` at
`(t, γ t)` is `fderiv ℝ ψ (t, γ t) (1, v t (γ t))`. -/
theorem IsIntegralCurveOn.integral_fderiv_eq_sub {γ : ℝ → E} {ψ : ℝ × E → F}
    (hγ : IsIntegralCurveOn γ v (Icc a b)) (hab : a ≤ b) (hψ : ContDiff ℝ 1 ψ)
    (hv : ContinuousOn (fun t ↦ v t (γ t)) (Icc a b)) :
    ∫ t in a..b, fderiv ℝ ψ (t, γ t) (1, v t (γ t)) = ψ (b, γ b) - ψ (a, γ a) := by
  have hd (t : ℝ) (ht : t ∈ Icc a b) : HasDerivWithinAt (fun s ↦ ψ (s, γ s))
      (fderiv ℝ ψ (t, γ t) (1, v t (γ t))) (Icc a b) t :=
    (hψ.differentiable one_ne_zero (t, γ t)).hasFDerivAt.comp_hasDerivWithinAt t
      ((hasDerivWithinAt_id t _).prodMk (hγ t ht))
  have hc : ContinuousOn (fun t ↦ fderiv ℝ ψ (t, γ t) (1, v t (γ t))) (Icc a b) :=
    ((hψ.continuous_fderiv one_ne_zero).comp_continuousOn
      (continuousOn_id.prodMk hγ.continuousOn)).clm_apply (continuousOn_const.prodMk hv)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (fun t ht ↦ (hd t ht).continuousWithinAt)
    (fun t ht ↦ (hd t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
    (hc.intervalIntegrable_of_Icc hab)

namespace TauCeti

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [SFinite μ] {φ : ℝ → E → E}
  {ψ : ℝ × E → ℝ}

namespace IsFlowOn

/-- **The weak transport equation in Lagrangian coordinates.** Let `φ` be a flow of `v` on
`[a, b]`, with `v` and `φ` jointly continuous on `[a, b] × E`, and let `ω₀` be integrable. Then for
every `C¹` test function `ψ` on `ℝ × E` with compact support in `(-∞, b) × E`,

`∫_{a < t ≤ b} ∫ (∂ₜψ + v · ∇ψ)(t, φ t x) • ω₀ x dμ dt = -∫ ψ (a, x) • ω₀ x dμ`,

where `∂ₜψ + v · ∇ψ` is `fderiv ℝ ψ (t, y) (1, v t y)`. No measure preservation is needed. -/
theorem integral_integral_fderiv_comp_smul_eq_neg_integral (hφ : IsFlowOn v φ a b)
    (hv : ContinuousOn (uncurry v) (Icc a b ×ˢ univ))
    (hφc : ContinuousOn (uncurry φ) (Icc a b ×ˢ univ)) {ω₀ : E → F} (hω₀ : Integrable ω₀ μ)
    (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) (hψb : tsupport ψ ⊆ Iio b ×ˢ univ) :
    ∫ t in Ioc a b, ∫ x, fderiv ℝ ψ (t, φ t x) (1, v t (φ t x)) • ω₀ x ∂μ =
      -∫ x, ψ (a, x) • ω₀ x ∂μ := by
  have hnot (t : ℝ) (ht : b ≤ t) (x : E) : (t, x) ∉ tsupport ψ := fun h ↦ (hψb h).1.not_ge ht
  rcases lt_or_ge b a with hba | hab
  · simp [Ioc_eq_empty_of_le hba.le, image_eq_zero_of_notMem_tsupport (hnot a hba.le _)]
  -- `G p` is `(∂ₜψ + v · ∇ψ)(p)`, and `Φ` maps `(t, x)` to `(t, φ t x)`.
  set G : ℝ × E → ℝ := fun p ↦ fderiv ℝ ψ p (1, v p.1 p.2)
  set Φ : ℝ × E → ℝ × E := fun p ↦ (p.1, φ p.1 p.2)
  have hΦmaps : MapsTo Φ (Icc a b ×ˢ univ) (Icc a b ×ˢ univ) := fun p hp ↦ ⟨hp.1, mem_univ _⟩
  have hG : ContinuousOn G (Icc a b ×ˢ univ) :=
    ((hψ.continuous_fderiv one_ne_zero).comp_continuousOn continuousOn_id).clm_apply
      (continuousOn_const.prodMk hv)
  have hGΦ : ContinuousOn (G ∘ Φ) (Icc a b ×ˢ univ) :=
    hG.comp (continuousOn_fst.prodMk hφc) hΦmaps
  -- `G` is bounded on `[a, b] × E`, as it vanishes outside the compact support of `ψ`.
  obtain ⟨C, hC⟩ : ∃ C, ∀ p ∈ Icc a b ×ˢ (univ : Set E), ‖G p‖ ≤ C := by
    obtain ⟨C, hC⟩ := (hψc.isCompact.inter_left (isClosed_Icc.prod isClosed_univ))
      |>.exists_bound_of_continuousOn (hG.mono inter_subset_left)
    refine ⟨max C 0, fun p hp ↦ ?_⟩
    by_cases hps : p ∈ tsupport ψ
    · exact (hC p ⟨hp, hps⟩).trans (le_max_left _ _)
    · simp [G, fderiv_of_notMem_tsupport ℝ hps]
  -- So the integrand is integrable on `(a, b] × E`, and Fubini's theorem applies.
  have hprod :
      (volume.restrict (Ioc a b)).prod μ = (volume.prod μ).restrict (Ioc a b ×ˢ univ) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hint : Integrable (fun p : ℝ × E ↦ G (Φ p) • ω₀ p.2)
      ((volume.restrict (Ioc a b)).prod μ) := by
    refine Integrable.mono' ((integrable_const C).mul_prod hω₀.norm) ?_ ?_
    · rw [hprod]
      exact ((hGΦ.mono (prod_mono Ioc_subset_Icc_self subset_rfl)).aestronglyMeasurable
        (measurableSet_Ioc.prod MeasurableSet.univ)).smul
        (hprod ▸ hω₀.aestronglyMeasurable.comp_snd)
    · rw [hprod]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)] with p hp
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right
        (hC _ (hΦmaps (prod_mono Ioc_subset_Icc_self subset_rfl hp))) (norm_nonneg _)
  rw [integral_integral_swap hint, ← integral_neg]
  -- Along each trajectory, the time integral is `ψ (b, φ b x) - ψ (a, x) = -ψ (a, x)`.
  congr 1 with x
  rw [integral_smul_const, ← intervalIntegral.integral_of_le hab,
    (hφ.isIntegralCurveOn x).integral_fderiv_eq_sub hab hψ
      (hv.comp (continuousOn_id.prodMk (hφ.isIntegralCurveOn x).continuousOn)
        fun t ht ↦ ⟨ht, mem_univ _⟩),
    image_eq_zero_of_notMem_tsupport (hnot b le_rfl _), hφ.initial, zero_sub, neg_smul]

/-- **A density carried by a measure-preserving flow solves the transport equation weakly.** Let
`φ` be a flow of `v` on `[a, b]`, with `v` and `φ` jointly continuous on `[a, b] × E`, whose time
maps are measurable embeddings preserving `μ`, and let `ω t (φ t x) = ω a x` for `t ∈ [a, b]`, with
`ω a` integrable. Then for every `C¹` test function `ψ` on `ℝ × E` with compact support in
`(-∞, b) × E`,

`∫_{t > a} ∫ (∂ₜψ + v · ∇ψ)(t, x) • ω t x dμ dt = -∫ ψ (a, x) • ω a x dμ`,

where `∂ₜψ + v · ∇ψ` is `fderiv ℝ ψ (t, x) (1, v t x)`. -/
theorem integral_integral_fderiv_smul_eq_neg_integral (hφ : IsFlowOn v φ a b)
    (hv : ContinuousOn (uncurry v) (Icc a b ×ˢ univ))
    (hφc : ContinuousOn (uncurry φ) (Icc a b ×ˢ univ))
    (hmp : ∀ t ∈ Icc a b, MeasurePreserving (φ t) μ μ)
    (hme : ∀ t ∈ Icc a b, MeasurableEmbedding (φ t)) {ω : ℝ → E → F}
    (hω : ∀ t ∈ Icc a b, ∀ x, ω t (φ t x) = ω a x) (hωa : Integrable (ω a) μ)
    (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) (hψb : tsupport ψ ⊆ Iio b ×ˢ univ) :
    ∫ t in Ioi a, ∫ x, fderiv ℝ ψ (t, x) (1, v t x) • ω t x ∂μ =
      -∫ x, ψ (a, x) • ω a x ∂μ := by
  -- After time `b` the derivative of `ψ` vanishes, so only `(a, b]` contributes.
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
    fun t ht ↦ ?_, ← hφ.integral_integral_fderiv_comp_smul_eq_neg_integral hv hφc hωa hψ hψc hψb]
  · -- On `(a, b]`, change variables by the measure-preserving time map `φ t`.
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    rw [← (hmp t (Ioc_subset_Icc_self ht)).integral_comp (hme t (Ioc_subset_Icc_self ht))]
    simp only [hω t (Ioc_subset_Icc_self ht)]
  · have hbt : b ≤ t := (not_le.1 fun h ↦ ht.2 ⟨ht.1, h⟩).le
    have hnot (x : E) : (t, x) ∉ tsupport ψ := fun h ↦ (hψb h).1.not_ge hbt
    simp [fderiv_of_notMem_tsupport ℝ (hnot _)]

end IsFlowOn

end TauCeti

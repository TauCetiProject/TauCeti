/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Relative.Basic

/-!
# The relative volume of two Riemannian metrics

Let `g` and `g'` be two Riemannian metrics on a manifold `M`, and let
`J = Bundle.ContMDiffRiemannianMetric.relativeVolumeDensity g g'` be the relative volume
density, so that `dV_{g'} = J dV_g`. The *relative volume* of `g'` with respect to `g` is

`V(g, g') = ∫ (J - 1) dV_g`.

On a compact manifold it is `Vol(g') - Vol(g)`. The integrand vanishes wherever `g'` agrees
with `g`, so the relative volume also makes sense for variations with compact support on
a noncompact manifold, where the total volumes may be infinite. The manifold `M` may have boundary
and corners, and no orientation is used.

Its dependence on a family of metrics is in
`TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Relative.Family`, the case of the metrics
induced by a family of immersions in
`TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Relative.Pullback`, and the case of a variation
with fixed compact support on a noncompact manifold in
`TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Relative.CompactSupport`.

## Main definitions

* `Bundle.ContMDiffRiemannianMetric.relativeVolume`: the relative volume `∫ (J - 1) dV_g`.

## Main results

* `Bundle.ContMDiffRiemannianMetric.contMDiffAt_relativeVolume_integrand`: the integrand
  `J(g₀, g_t) - 1` of the relative volume of a family of metrics is jointly `C^k` in `(t, x)`.
* `Bundle.ContMDiffRiemannianMetric.relativeVolume_eq_sub_of_measure_ne_top` and
  `Bundle.ContMDiffRiemannianMetric.relativeVolume_eq_sub_of_isCompact`: the relative volume is
  the difference of the two volumes of a set outside which the density is one, if the set has
  finite volume for both metrics, in particular if it is compact.
* `Bundle.ContMDiffRiemannianMetric.relativeVolume_eq_sub`: on a compact manifold the relative
  volume is the difference of the total volumes.
* `Bundle.ContMDiffRiemannianMetric.relativeVolume_add_relativeVolume`: on a compact manifold,
  relative volumes add up along a chain of metrics.
-/

public section

open Bundle MeasureTheory Set Function TauCeti
open scoped Manifold ContDiff Topology

noncomputable section

namespace Bundle.ContMDiffRiemannianMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {n n' : ℕ∞ω}

section RelativeVolume

variable [LindelofSpace M]

/-- The **relative volume** of a Riemannian metric `g'` with respect to a Riemannian metric `g`:
the integral `∫ (J - 1) dV_g` of the relative volume density `J` of `g'` with respect to `g`,
minus one, against the Riemannian volume of `g`. -/
def relativeVolume
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    (g' : ContMDiffRiemannianMetric I n' E (fun x : M ↦ TangentSpace I x)) : ℝ :=
  ∫ x, (relativeVolumeDensity g g' x.ofWithMetric - 1) ∂riemannianVolume I (WithMetric g)

variable (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
  (g' : ContMDiffRiemannianMetric I n' E (fun x : M ↦ TangentSpace I x))

/-- The definition of the relative volume. -/
theorem relativeVolume_def :
    relativeVolume g g' =
      ∫ x, (relativeVolumeDensity g g' x.ofWithMetric - 1) ∂riemannianVolume I (WithMetric g) :=
  (rfl)

/-- The relative volume of a metric with respect to itself is zero. -/
@[simp]
theorem relativeVolume_self : relativeVolume g g = 0 := by
  simp [relativeVolume_def]

/-- If the relative volume density is one outside a set of finite volume for both metrics, the
relative volume is the difference of the two volumes of that set. The set need not be
measurable. -/
theorem relativeVolume_eq_sub_of_measure_ne_top {S : Set M}
    (h : riemannianVolume I (WithMetric g) (WithMetric.ofWithMetric ⁻¹' S) ≠ ⊤)
    (h' : riemannianVolume I (WithMetric g') (WithMetric.ofWithMetric ⁻¹' S) ≠ ⊤)
    (hJ : ∀ x ∉ S, relativeVolumeDensity g g' x = 1) :
    relativeVolume g g' =
      (riemannianVolume I (WithMetric g')).real (WithMetric.ofWithMetric ⁻¹' S) -
        (riemannianVolume I (WithMetric g)).real (WithMetric.ofWithMetric ⁻¹' S) := by
  have hmeas : AEStronglyMeasurable (fun x : WithMetric g ↦
      relativeVolumeDensity g g' x.ofWithMetric)
      ((riemannianVolume I (WithMetric g)).restrict (WithMetric.ofWithMetric ⁻¹' S)) :=
    ((continuous_relativeVolumeDensity g g').comp
      WithMetric.continuous_ofWithMetric).aestronglyMeasurable
  have hnonneg := ae_of_all ((riemannianVolume I (WithMetric g)).restrict
    (WithMetric.ofWithMetric ⁻¹' S)) fun x ↦ relativeVolumeDensity_nonneg g g' x.ofWithMetric
  rw [riemannianVolume_eq_setLIntegral_relativeVolumeDensity g g'] at h'
  rw [relativeVolume_def, ← setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := WithMetric.ofWithMetric ⁻¹' S) fun x hx ↦ sub_eq_zero.mpr (hJ x.ofWithMetric hx),
    integral_sub ⟨hmeas, (hasFiniteIntegral_iff_ofReal hnonneg).2 h'.lt_top⟩
      (integrableOn_const h), setIntegral_const, smul_eq_mul, mul_one,
    integral_eq_lintegral_of_nonneg_ae hnonneg hmeas,
    ← riemannianVolume_eq_setLIntegral_relativeVolumeDensity, ← measureReal_def]

/-- If the relative volume density is one outside a compact set, the relative volume is the
difference of the two volumes of that set. -/
theorem relativeVolume_eq_sub_of_isCompact {K : Set M} (hK : IsCompact K)
    (hJ : ∀ x ∉ K, relativeVolumeDensity g g' x = 1) :
    relativeVolume g g' =
      (riemannianVolume I (WithMetric g')).real (WithMetric.ofWithMetric ⁻¹' K) -
        (riemannianVolume I (WithMetric g)).real (WithMetric.ofWithMetric ⁻¹' K) :=
  relativeVolume_eq_sub_of_measure_ne_top g g'
    ((WithMetric.isCompact_preimage_ofWithMetric g).mpr hK).measure_lt_top.ne
    ((WithMetric.isCompact_preimage_ofWithMetric g').mpr hK).measure_lt_top.ne hJ

end RelativeVolume

section Integrand

variable {g₀ : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)}
  {g : ℝ → ContMDiffRiemannianMetric I n' E (fun x : M ↦ TangentSpace I x)} {t₀ : ℝ}

/-- **Joint regularity of the relative-volume integrand.** The integrand
`(t, x) ↦ J(g₀, g_t)(x) - 1` of the relative volume of a family of metrics `g_t` with respect to
a fixed metric `g₀`, on the copy of `M` carrying `g₀`, is `C^k` at `(t₀, x)` when the inner
products of `g₀` are `C^k` at `x` and those of `g_t` are `C^k` jointly in `(t, x)` at `(t₀, x)`. -/
theorem contMDiffAt_relativeVolume_integrand {k : ℕ∞ω} [IsManifold I (k + 1) M]
    {x : WithMetric g₀}
    (hg₀ : ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) k
      (fun x : M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) x (g₀.inner x))
      x.ofWithMetric)
    (hg : ContMDiffAt (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) k
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) p.2
        ((g p.1).inner p.2)) (t₀, x.ofWithMetric)) :
    ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) k
      (uncurry fun (t : ℝ) (y : WithMetric g₀) ↦
        relativeVolumeDensity g₀ (g t) y.ofWithMetric - 1) (t₀, x) :=
  ((contMDiffAt_uncurry_relativeVolumeDensity hg₀ hg).comp (t₀, x) (contMDiffAt_fst.prodMk
      ((WithMetric.contMDiff_ofWithMetric (g := g₀)).contMDiffAt.comp _ contMDiffAt_snd))).sub
    contMDiffAt_const

end Integrand

section CompactSpace

variable [CompactSpace M] (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
  (g' : ContMDiffRiemannianMetric I n' E (fun x : M ↦ TangentSpace I x))

/-- **The relative volume on a compact manifold.** On a compact manifold, the relative volume of
`g'` with respect to `g` is the difference `Vol(g') - Vol(g)` of the total volumes. -/
theorem relativeVolume_eq_sub :
    relativeVolume g g' =
      riemannianTotalVolume I (WithMetric g') - riemannianTotalVolume I (WithMetric g) := by
  simpa only [preimage_univ, riemannianTotalVolume_def] using
    relativeVolume_eq_sub_of_isCompact g g' isCompact_univ fun x hx ↦ absurd (mem_univ x) hx

variable {n'' : ℕ∞ω} (g'' : ContMDiffRiemannianMetric I n'' E (fun x : M ↦ TangentSpace I x))

/-- On a compact manifold, relative volumes add up along a chain of three metrics. -/
theorem relativeVolume_add_relativeVolume :
    relativeVolume g g' + relativeVolume g' g'' = relativeVolume g g'' := by
  rw [relativeVolume_eq_sub, relativeVolume_eq_sub, relativeVolume_eq_sub]
  ring

end CompactSpace

end Bundle.ContMDiffRiemannianMetric

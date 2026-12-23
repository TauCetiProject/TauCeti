/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ContMDiff.ParametricIntegral.Deriv
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Relative.Volume
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Family
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Integral.Bochner.Set

/-!
# The relative volume of a compactly supported variation of a metric

On a manifold `M` that need not be compact, let `g_t` be a family of metrics that agrees with a
fixed metric `g₀` outside one compact set `K`, for all `t` near `t₀`. The relative density
`J(g₀, g_t)` is then `1` off `K`, so the relative volume `V(t) = ∫ (J(g₀, g_t) - 1) dV_{g₀}` is
finite without `M` having finite volume, and it is `C^k` in `t` at `t₀` when the inner products of
`g₀` are `C^k` at the points of `K` and those of `g_t` are `C^k` jointly in `(t, x)` at the points
`(t₀, x)` with `x ∈ K` (`Bundle.ContMDiffRiemannianMetric.contDiffAt_relativeVolume_of_isCompact`).
This is the noncompact case of the relative-volume functional, whose compact case is
`Bundle.ContMDiffRiemannianMetric.contDiffAt_relativeVolume`.

Its first two derivatives at `t₀` are computed by differentiation under the integral sign:

`V'(t₀) = ∫ ∂_t J(g₀, g_t) dV_{g₀}` and `V''(t₀) = ∫ ∂_t² J(g₀, g_t) dV_{g₀}`,

the derivatives of `J` being taken at `t = t₀`. The integrands vanish outside `K`.

## Main results

* `Bundle.ContMDiffRiemannianMetric.relativeVolume_eq_sub_of_isCompact`: the relative volume
  is the difference of the two volumes of a compact set outside which the density is one.

* `Bundle.ContMDiffRiemannianMetric.continuousOn_integral_riemannianVolume_of_isCompact`:
  continuity of compactly supported integrals against an evolving volume.
* `TauCeti.IsSmoothMetricFamilyOn.continuousOn_riemannianTotalVolume`: continuity of total volume
  along a smooth metric family on a compact manifold.
* `TauCeti.IsSmoothMetricFamilyOn.contMDiffOn_relativeVolumeDensity`: joint regularity of the
  density of a smooth metric family relative to a fixed reference metric.
* `TauCeti.IsSmoothMetricFamilyOn.continuousOn_setIntegral_riemannianVolume` and
  `TauCeti.IsSmoothMetricFamilyOn.continuousOn_riemannianVolume_real`: continuity of integrals
  and volume over a fixed measurable subset of a compact set.
* `Bundle.ContMDiffRiemannianMetric.contDiffAt_relativeVolume_of_isCompact`: the relative volume
  of a compactly supported variation of a metric is `C^k`.
* `Bundle.ContMDiffRiemannianMetric.hasDerivAt_relativeVolume_of_isCompact` and
  `Bundle.ContMDiffRiemannianMetric.hasDerivAt_deriv_relativeVolume_of_isCompact`: its first two
  derivatives. They are the noncompact counterparts of
  `Bundle.ContMDiffRiemannianMetric.hasDerivAt_relativeVolume` and
  `Bundle.ContMDiffRiemannianMetric.hasDerivAt_deriv_relativeVolume`, with the density and the
  volume taken relative to the fixed metric `g₀` instead of `g t₀`; the formulas agree when
  `g₀ = g t₀`.
-/

public section

open Bundle MeasureTheory Set Function TauCeti Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Bundle.ContMDiffRiemannianMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {n n' : ℕ∞ω} [LindelofSpace M]
  {g₀ : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)}
  {g : ℝ → ContMDiffRiemannianMetric I n' E (fun x : M ↦ TangentSpace I x)} {t₀ : ℝ}
  {K : Set M}

/-- If the relative volume density is one outside a compact set, the relative volume is the
difference of the two volumes of that set. -/
theorem relativeVolume_eq_sub_of_isCompact [T2Space M] [MeasurableSpace M] [BorelSpace M]
    (g₀ : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    (g₁ : ContMDiffRiemannianMetric I n' E (fun x : M ↦ TangentSpace I x))
    (hK : IsCompact K) (hJ : ∀ x ∉ K, relativeVolumeDensity g₀ g₁ x = 1) :
    relativeVolume g₀ g₁ =
      (riemannianVolume I (WithMetric g₁)).real (WithMetric.ofWithMetric ⁻¹' K) -
        (riemannianVolume I (WithMetric g₀)).real (WithMetric.ofWithMetric ⁻¹' K) := by
  let K₀ : Set (WithMetric g₀) := WithMetric.ofWithMetric ⁻¹' K
  let μ₀ := riemannianVolume I (WithMetric g₀)
  let F (x : WithMetric g₀) := relativeVolumeDensity g₀ g₁ x.ofWithMetric
  have hK₀ : IsCompact K₀ := (WithMetric.isCompact_preimage_ofWithMetric g₀).mpr hK
  have hF : IntegrableOn F K₀ μ₀ := ContinuousOn.integrableOn_compact hK₀
    ((g₀.continuous_relativeVolumeDensity g₁).comp WithMetric.continuous_ofWithMetric).continuousOn
  have hzero (x : WithMetric g₀) (hx : x ∉ K₀) : F x - 1 = 0 :=
    sub_eq_zero.mpr (hJ x.ofWithMetric hx)
  rw [relativeVolume_def, ← setIntegral_eq_integral_of_forall_compl_eq_zero hzero,
    riemannianVolume_real_eq_setIntegral_relativeVolumeDensity g₀ g₁ hK.measurableSet]
  change ∫ x in K₀, (F x - 1) ∂μ₀ = (∫ x in K₀, F x ∂μ₀) - μ₀.real K₀
  have h₁ : IntegrableOn (fun _ : WithMetric g₀ ↦ (1 : ℝ)) K₀ μ₀ :=
    integrableOn_const hK₀.measure_lt_top.ne
  simp [integral_sub hF h₁, measureReal_def]

/-- Compactly supported integration against an evolving Riemannian volume is continuous
when the integrand weighted by the relative volume density is jointly continuous. -/
theorem continuousOn_integral_riemannianVolume_of_isCompact
    (g₀ : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    {P : Type*} [TopologicalSpace P]
    {g : P → ContMDiffRiemannianMetric I n' E (fun x : M ↦ TangentSpace I x)}
    {u : P → M → ℝ} {s : Set P} (hK : IsCompact K)
    (hweighted : ContinuousOn (fun p : P × M ↦
      relativeVolumeDensity g₀ (g p.1) p.2 * u p.1 p.2) (s ×ˢ univ))
    (hzero : ∀ t ∈ s, ∀ x ∉ K, u t x = 0) :
    ContinuousOn (fun t ↦ ∫ x, u t x.ofWithMetric ∂riemannianVolume I (WithMetric (g t))) s := by
  let F (t : P) (x : WithMetric g₀) :=
    relativeVolumeDensity g₀ (g t) x.ofWithMetric * u t x.ofWithMetric
  let K₀ : Set (WithMetric g₀) := WithMetric.ofWithMetric ⁻¹' K
  have hK₀ : IsCompact K₀ := (WithMetric.isCompact_preimage_ofWithMetric g₀).mpr hK
  have hp : Continuous (fun p : P × WithMetric g₀ ↦ (p.1, p.2.ofWithMetric)) :=
    continuous_fst.prodMk (WithMetric.continuous_ofWithMetric.comp continuous_snd)
  have hF : ContinuousOn (uncurry F) (s ×ˢ univ) :=
    hweighted.comp hp.continuousOn (fun _ hx ↦ ⟨hx.1, mem_univ _⟩)
  have hc := continuousOn_integral_of_compact_support
    (μ := riemannianVolume I (WithMetric g₀)) hK₀ hF
    (fun t x ht hx ↦ by simp only [F, hzero t ht x.ofWithMetric hx, mul_zero])
  apply hc.congr
  intro t _
  simpa only [F, smul_eq_mul] using
    integral_riemannianVolume_eq_integral_relativeVolumeDensity_smul g₀ (g t) (u t)

omit [LindelofSpace M] in
/-- The integrand `J(g₀, g_t) - 1` of the relative volume vanishes outside `K` for `t` near `t₀`
when `g_t = g₀` outside `K` for `t` near `t₀`. -/
theorem eventually_relativeVolume_integrand_eq_zero
    (hgK : ∀ᶠ t in 𝓝 t₀, ∀ x ∉ K, (g t).inner x = g₀.inner x) :
    ∀ᶠ t in 𝓝 t₀, ∀ a ∉ (WithMetric.ofWithMetric ⁻¹' K : Set (WithMetric g₀)),
      relativeVolumeDensity g₀ (g t) a.ofWithMetric - 1 = 0 := by
  filter_upwards [hgK] with t ht a ha
  rw [relativeVolumeDensity_congr g₀ (g t) (g₁ := g₀) (g₂ := g₀) rfl (ht _ ha),
    relativeVolumeDensity_self, sub_self]

/-- **Regularity of the relative volume of a compactly supported variation.** Let `K` be a compact
subset of a manifold `M`, not necessarily compact, and `g_t` a family of metrics with
`g_t = g₀` outside `K` for all `t` near `t₀`. If the inner products of `g₀` are `C^k` at the points
of `K`, and those of `g_t` are `C^k` jointly in `(t, x)` at the points `(t₀, x)` with `x ∈ K`, then
the relative volume `t ↦ ∫ (J(g₀, g_t) - 1) dV_{g₀}` is `C^k` at `t₀`. -/
theorem contDiffAt_relativeVolume_of_isCompact [T2Space M] {k : ℕ∞} [IsManifold I (k + 1) M]
    (hK : IsCompact K)
    (hg₀ : ∀ x ∈ K, ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) k
      (fun x : M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) x (g₀.inner x)) x)
    (hg : ∀ x ∈ K, ContMDiffAt (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) k
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) p.2
        ((g p.1).inner p.2)) (t₀, x))
    (hgK : ∀ᶠ t in 𝓝 t₀, ∀ x ∉ K, (g t).inner x = g₀.inner x) :
    ContDiffAt ℝ k (fun t ↦ relativeVolume g₀ (g t)) t₀ := by
  have : IsManifold I k M := IsManifold.of_le (n := (k : ℕ∞ω) + 1) le_self_add
  simp only [relativeVolume_def]
  have hK' := (WithMetric.isCompact_preimage_ofWithMetric g₀).2 hK
  exact (hK'.contMDiffAt_parametric_integral (I := 𝓘(ℝ)) (J := I) hK'.measure_lt_top.ne
    (fun a ha ↦ contMDiffAt_relativeVolume_integrand (hg₀ _ ha) (hg _ ha))
    (eventually_relativeVolume_integrand_eq_zero hgK)).contDiffAt

/-- **The first variation of the relative volume of a compactly supported variation.** Let `K` be
a compact subset of a manifold `M`, not necessarily compact, and `g_t` a family of metrics with
`g_t = g₀` outside `K` for all `t` near `t₀`. If the inner products of `g₀` are `C¹` at the points
of `K`, and those of `g_t` are `C¹` jointly in `(t, x)` at the points `(t₀, x)` with `x ∈ K`, then
the relative volume `t ↦ ∫ (J(g₀, g_t) - 1) dV_{g₀}` has derivative `∫ ∂_t J(g₀, g_t) dV_{g₀}`
at `t₀`. -/
theorem hasDerivAt_relativeVolume_of_isCompact [T2Space M] [IsManifold I 2 M] (hK : IsCompact K)
    (hg₀ : ∀ x ∈ K, ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 1
      (fun x : M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) x (g₀.inner x)) x)
    (hg : ∀ x ∈ K, ContMDiffAt (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 1
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) p.2
        ((g p.1).inner p.2)) (t₀, x))
    (hgK : ∀ᶠ t in 𝓝 t₀, ∀ x ∉ K, (g t).inner x = g₀.inner x) :
    HasDerivAt (fun t ↦ relativeVolume g₀ (g t))
      (∫ x, deriv (fun s ↦ relativeVolumeDensity g₀ (g s) x.ofWithMetric) t₀
        ∂riemannianVolume I (WithMetric g₀)) t₀ := by
  have : IsManifold I (1 + 1) M := by rw [one_add_one_eq_two]; infer_instance
  have hK' := (WithMetric.isCompact_preimage_ofWithMetric g₀).2 hK
  simpa only [relativeVolume_def, deriv_sub_const] using
    hK'.hasDerivAt_parametric_integral (J := I) hK'.measurableSet hK'.measure_lt_top.ne
      (fun a ha ↦ contMDiffAt_relativeVolume_integrand (hg₀ _ ha) (hg _ ha))
      (eventually_relativeVolume_integrand_eq_zero hgK)

/-- **The second variation of the relative volume of a compactly supported variation.** Let `K` be
a compact subset of a manifold `M`, not necessarily compact, and `g_t` a family of metrics with
`g_t = g₀` outside `K` for all `t` near `t₀`. If the inner products of `g₀` are `C²` at the points
of `K`, and those of `g_t` are `C²` jointly in `(t, x)` at the points `(t₀, x)` with `x ∈ K`, then
the derivative of the relative volume `t ↦ ∫ (J(g₀, g_t) - 1) dV_{g₀}` has derivative
`∫ ∂_t² J(g₀, g_t) dV_{g₀}` at `t₀`. -/
theorem hasDerivAt_deriv_relativeVolume_of_isCompact [T2Space M] [IsManifold I 3 M]
    (hK : IsCompact K)
    (hg₀ : ∀ x ∈ K, ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 2
      (fun x : M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) x (g₀.inner x)) x)
    (hg : ∀ x ∈ K, ContMDiffAt (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 2
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) p.2
        ((g p.1).inner p.2)) (t₀, x))
    (hgK : ∀ᶠ t in 𝓝 t₀, ∀ x ∉ K, (g t).inner x = g₀.inner x) :
    HasDerivAt (deriv fun t ↦ relativeVolume g₀ (g t))
      (∫ x, deriv (fun s ↦ deriv (fun r ↦ relativeVolumeDensity g₀ (g r) x.ofWithMetric) s) t₀
        ∂riemannianVolume I (WithMetric g₀)) t₀ := by
  have : IsManifold I (2 + 1) M := IsManifold.of_le (n := 3) (by norm_num)
  have : IsManifold I 2 M := IsManifold.of_le (n := 3) (by norm_num)
  have hK' := (WithMetric.isCompact_preimage_ofWithMetric g₀).2 hK
  simpa only [relativeVolume_def, deriv_sub_const] using
    hK'.hasDerivAt_deriv_parametric_integral (J := I) hK'.measurableSet hK'.measure_lt_top.ne
      (fun a ha ↦ contMDiffAt_relativeVolume_integrand (hg₀ _ ha) (hg _ ha))
      (eventually_relativeVolume_integrand_eq_zero hgK)

end Bundle.ContMDiffRiemannianMetric

namespace TauCeti

open Bundle.ContMDiffRiemannianMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)} {J : Set ℝ}

/-- The relative volume density of a smooth metric family with respect to a fixed metric is
jointly `C¹` in time and space on the family's time set. -/
theorem IsSmoothMetricFamilyOn.contMDiffOn_relativeVolumeDensity
    (hg : IsSmoothMetricFamilyOn g J)
    (g₀ : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)) :
    ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) 1
      (fun p : ℝ × M ↦ relativeVolumeDensity g₀ (g p.1) p.2) (J ×ˢ univ) := by
  have : IsManifold I (1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  rintro ⟨t, x⟩ htx
  exact contMDiffWithinAt_relativeVolumeDensity (b := Prod.snd)
    (fun _ : ℝ × M ↦ g₀) (fun p : ℝ × M ↦ g p.1)
    (((g₀.contMDiff x).of_le (by simp)).comp (t, x) contMDiffAt_snd).contMDiffWithinAt
    ((hg.contMDiffOn _ htx).of_le (by simp))

section FixedSet

variable [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] {S K : Set M}

/-- An integrand jointly continuous on the time set times a measurable compact set has a
continuous integral over any fixed measurable subset against a smooth family of volumes. -/
theorem IsSmoothMetricFamilyOn.continuousOn_setIntegral_riemannianVolume
    (hg : IsSmoothMetricFamilyOn g J) {u : ℝ → M → ℝ}
    (hS : MeasurableSet S) (hK : IsCompact K) (hKm : MeasurableSet K) (hSK : S ⊆ K)
    (hu : ContinuousOn (uncurry u) (J ×ˢ K)) :
    ContinuousOn (fun t ↦ ∫ x in WithMetric.ofWithMetric ⁻¹' S, u t x.ofWithMetric
      ∂riemannianVolume I (WithMetric (g t))) J := by
  let g₀ := g 0
  let f (t : ℝ) (x : WithMetric g₀) := relativeVolumeDensity g₀ (g t) x.ofWithMetric *
    u t x.ofWithMetric
  have hρ := (hg.contMDiffOn_relativeVolumeDensity g₀).continuousOn
  have hmap : Continuous (fun p : ℝ × WithMetric g₀ ↦ (p.1, p.2.ofWithMetric)) :=
    continuous_fst.prodMk (WithMetric.continuous_ofWithMetric.comp continuous_snd)
  have hf : ContinuousOn (uncurry f) (J ×ˢ (WithMetric.ofWithMetric ⁻¹' K)) :=
    ((hρ.mono (prod_mono_right (subset_univ K))).mul hu).comp hmap.continuousOn
      (fun _ hp ↦ ⟨hp.1, hp.2⟩)
  have hm := (WithMetric.measurableEmbedding_ofWithMetric g₀).measurable
  have hK₀ := (WithMetric.isCompact_preimage_ofWithMetric g₀).2 hK
  apply (continuousOn_setIntegral_of_isCompact_of_subset
    (μ := riemannianVolume I (WithMetric g₀)) hK₀ (hKm.preimage hm) (preimage_mono hSK) hf).congr
  intro t _
  have hSₜ := hS.preimage (WithMetric.measurableEmbedding_ofWithMetric (g t)).measurable
  dsimp only
  rw [← integral_indicator hSₜ, ← integral_indicator (hS.preimage hm)]
  have hind (r : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
      (x : WithMetric r) :
      (WithMetric.ofWithMetric ⁻¹' S).indicator (fun y ↦ u t y.ofWithMetric) x =
        S.indicator (u t) x.ofWithMetric :=
    Set.indicator_comp_right (s := S) (WithMetric.ofWithMetric : WithMetric r → M)
  calc
    _ = ∫ x : WithMetric (g t), S.indicator (u t) x.ofWithMetric
        ∂riemannianVolume I (WithMetric (g t)) := integral_congr_ae (ae_of_all _ (hind (g t)))
    _ = ∫ x : WithMetric g₀, relativeVolumeDensity g₀ (g t) x.ofWithMetric •
          S.indicator (u t) x.ofWithMetric ∂riemannianVolume I (WithMetric g₀) :=
      integral_riemannianVolume_eq_integral_relativeVolumeDensity_smul g₀ (g t) (S.indicator (u t))
    _ = _ := integral_congr_ae <| ae_of_all _ fun x ↦ by
      simp only [f, Set.indicator_mul_right, hind, smul_eq_mul]

/-- The real volume of a fixed measurable subset of a measurable compact set varies
continuously along a smooth family of metrics. -/
theorem IsSmoothMetricFamilyOn.continuousOn_riemannianVolume_real
    (hg : IsSmoothMetricFamilyOn g J) (hS : MeasurableSet S) (hK : IsCompact K)
    (hKm : MeasurableSet K) (hSK : S ⊆ K) : ContinuousOn (fun t ↦
      (riemannianVolume I (WithMetric (g t))).real (WithMetric.ofWithMetric ⁻¹' S)) J := by
  simpa only [integral_const, smul_eq_mul, mul_one, measureReal_def,
    Measure.restrict_apply_univ] using
    hg.continuousOn_setIntegral_riemannianVolume (u := fun _ _ ↦ 1)
      hS hK hKm hSK continuousOn_const

end FixedSet

/-- Total Riemannian volume varies continuously along a smooth family of metrics on a
compact manifold. -/
theorem IsSmoothMetricFamilyOn.continuousOn_riemannianTotalVolume [CompactSpace M]
    (h : IsSmoothMetricFamilyOn g J) :
    ContinuousOn (fun q ↦ riemannianTotalVolume I (WithMetric (g q))) J := by
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  simpa only [riemannianTotalVolume_def, preimage_univ] using
    h.continuousOn_riemannianVolume_real MeasurableSet.univ isCompact_univ
      MeasurableSet.univ subset_rfl

end TauCeti

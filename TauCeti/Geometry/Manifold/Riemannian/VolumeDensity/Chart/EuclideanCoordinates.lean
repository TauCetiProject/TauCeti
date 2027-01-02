/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ExtChartAt.Euclidean.Coordinates
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.ChangeOfVariables
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import TauCeti.Geometry.Manifold.MFDeriv.IsInvertible
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Null
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Riemannian volume in basis-adapted Euclidean coordinates

In the Euclidean coordinates of `TauCeti.Manifold.chartInvMap`, the Riemannian volume is Lebesgue
measure weighted by the chart volume density. The change of variables transports almost-everywhere
equalities and controls the norm of a pulled-back function wherever the density is bounded below.
The function `TauCeti.chartWeighted` includes the density in the coordinate reading of a function.

On a manifold without boundary, a measurable subset of a chart source is parametrized through
`TauCeti.Manifold.chartInvMap` by a subset of a Euclidean space, with its volume as an integral of
the Riemannian Jacobian (`TauCeti.exists_euclidean_parametrization_of_subset_chart`).

The coordinate integrals and norm comparison are adapted from
[TauCetiProject/TauCeti#40536](https://github.com/TauCetiProject/TauCeti/pull/40536).
-/

public section

open Bundle Filter MeasureTheory Module Set TopologicalSpace
open TauCeti.Manifold
open scoped ContDiff ENNReal Manifold NNReal Topology

noncomputable section

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

section ChartFields

variable [IsManifold I 1 M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- The reading `ρ (g ∘ ψ)` in the coordinates at `p` of a function `g` on `M`, weighted by the
chart volume density `ρ`, where `ψ` is the inverse chart. Integrals against the Riemannian volume
become Lebesgue integrals of such readings. -/
def chartWeighted (p : M) (g : M → ℝ) (y : EuclideanSpace ℝ (Fin (finrank ℝ E))) : ℝ :=
  chartVolumeDensity (I := I) p (chartInvMap (I := I) p y) * g (chartInvMap (I := I) p y)

/-- Unfolding lemma for `chartWeighted`. -/
@[simp]
theorem chartWeighted_apply (p : M) (g : M → ℝ) (y : EuclideanSpace ℝ (Fin (finrank ℝ E))) :
    chartWeighted (I := I) p g y =
      chartVolumeDensity (I := I) p (chartInvMap (I := I) p y) * g (chartInvMap (I := I) p y) :=
  (rfl)

/-- Function-level unfolding lemma for `chartWeighted`. -/
theorem chartWeighted_def (p : M) (g : M → ℝ) :
    chartWeighted (I := I) p g =
      fun y ↦ chartVolumeDensity (I := I) p (chartInvMap (I := I) p y) *
        g (chartInvMap (I := I) p y) :=
  (rfl)

/-- The density-weighted chart reading preserves addition. -/
theorem chartWeighted_add (p : M) (f g : M → ℝ) :
    chartWeighted (I := I) p (f + g) =
      chartWeighted (I := I) p f + chartWeighted (I := I) p g := by
  funext y
  simp only [chartWeighted_apply, Pi.add_apply, mul_add]

/-- In the chart reading of a product, the first factor carries the density and the second
factor is composed with the inverse chart. -/
theorem chartWeighted_mul (p : M) (f g : M → ℝ) :
    chartWeighted (I := I) p (f * g) =
      chartWeighted (I := I) p f * (g ∘ chartInvMap (I := I) p) := by
  funext y
  simp only [chartWeighted_apply, Pi.mul_apply, Function.comp_apply, mul_assoc]

/-- Bounds on the chart density and on a function at the inverse chart point multiply to bound
its density-weighted coordinate value. -/
theorem norm_chartWeighted_le_mul (p : M) {g : M → ℝ}
    {y : EuclideanSpace ℝ (Fin (finrank ℝ E))} {D C : ℝ}
    (hρ : ‖chartVolumeDensity (I := I) p (chartInvMap (I := I) p y)‖ ≤ D)
    (hg : ‖g (chartInvMap (I := I) p y)‖ ≤ C) : ‖chartWeighted (I := I) p g y‖ ≤ D * C := by
  rw [chartWeighted_apply, norm_mul]
  exact mul_le_mul hρ hg (norm_nonneg _) ((norm_nonneg _).trans hρ)

end ChartFields

section CoordIntegral

attribute [local instance] extChartAtMeasurableSpaceE extChartAtBorelSpaceE

variable [LindelofSpace M] [IsManifold I 1 M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- Integrating a vector-valued function over a chart set is integration over the Euclidean domain
of its coordinate reading multiplied by the chart volume density. -/
theorem setIntegral_chartSet_riemannianVolume_eq_setIntegral_smul {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (p : M)
    {Ω : Opens (EuclideanSpace ℝ (Fin (finrank ℝ E)))}
    (hΩt : MapsTo (finBasis ℝ E).euclideanEquivL.symm Ω (extChartAt I p).target) (h : M → F) :
    ∫ x in chartSet (I := I) p Ω, h x ∂riemannianVolume I M =
      ∫ y in (Ω : Set _), chartVolumeDensity (I := I) p (chartInvMap (I := I) p y) •
        h (chartInvMap (I := I) p y) := by
  let ΩE : Set E := (finBasis ℝ E).euclideanEquivL.symm '' (Ω : Set _)
  have hUsub : chartSet (I := I) p Ω ⊆ (chartAt H p).source :=
    extChartAt_source (I := I) p ▸ chartSet_subset_source p Ω
  have hUmeas : MeasurableSet (chartSet (I := I) p Ω) := (isOpen_chartSet p Ω).measurableSet
  have himg : extChartAt I p '' chartSet (I := I) p Ω = ΩE := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨_, (mem_chartSet_iff.1 hx).2, (finBasis ℝ E).euclideanEquivL.symm_apply_apply _⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨_, chartInvMap_mem_chartSet hΩt hy, extChartAt_chartInvMap (hΩt hy)⟩
  rw [setIntegral_riemannianVolume_of_subset hUsub hUmeas, himg]
  have hpre : (finBasis ℝ E).euclideanEquivL.symm ⁻¹' ΩE = (Ω : Set _) :=
    (finBasis ℝ E).euclideanEquivL.symm.injective.preimage_image _
  have hemb := (finBasis ℝ E).euclideanEquivL.symm.toHomeomorph.measurableEmbedding
  have hmp := (finBasis ℝ E).measurePreserving_euclideanEquivL_symm.restrict_preimage_emb hemb ΩE
  rw [← hpre]
  simp only [chartInvMap_apply]
  exact (hmp.integral_comp hemb fun z ↦
    chartVolumeDensity (I := I) p ((extChartAt I p).symm z) •
      h ((extChartAt I p).symm z)).symm

/-- A vector-valued function on `M` vanishing outside `chartSet p Ω` integrates over `M` to the
integral over the Euclidean domain `Ω` of its coordinate reading multiplied by the chart volume
density. -/
theorem integral_riemannianVolume_eq_setIntegral_smul {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (p : M)
    {Ω : Opens (EuclideanSpace ℝ (Fin (finrank ℝ E)))}
    (hΩt : MapsTo (finBasis ℝ E).euclideanEquivL.symm Ω (extChartAt I p).target)
    {h : M → F} (hsupp : ∀ x, x ∉ chartSet (I := I) p Ω → h x = 0) :
    ∫ x, h x ∂riemannianVolume I M =
      ∫ y in (Ω : Set _), chartVolumeDensity (I := I) p (chartInvMap (I := I) p y) •
        h (chartInvMap (I := I) p y) := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp,
    setIntegral_chartSet_riemannianVolume_eq_setIntegral_smul p hΩt]

/-- Integrating a function over a chart set is integration of its density-weighted coordinate
reading over the Euclidean domain. -/
theorem setIntegral_chartSet_riemannianVolume_eq_setIntegral_chartWeighted (p : M)
    {Ω : Opens (EuclideanSpace ℝ (Fin (finrank ℝ E)))}
    (hΩt : MapsTo (finBasis ℝ E).euclideanEquivL.symm Ω (extChartAt I p).target) (h : M → ℝ) :
    ∫ x in chartSet (I := I) p Ω, h x ∂riemannianVolume I M =
      ∫ y in (Ω : Set _), chartWeighted (I := I) p h y := by
  simp only [setIntegral_chartSet_riemannianVolume_eq_setIntegral_smul p hΩt, chartWeighted_apply,
    smul_eq_mul]

/-- A real function on `M` vanishing outside `chartSet p Ω` integrates over `M` to the
density-weighted Euclidean integral over `Ω`. -/
theorem integral_riemannianVolume_eq_setIntegral_chartWeighted (p : M)
    {Ω : Opens (EuclideanSpace ℝ (Fin (finrank ℝ E)))}
    (hΩt : MapsTo (finBasis ℝ E).euclideanEquivL.symm Ω (extChartAt I p).target)
    {h : M → ℝ} (hsupp : ∀ x, x ∉ chartSet (I := I) p Ω → h x = 0) :
    ∫ x, h x ∂riemannianVolume I M =
      ∫ y in (Ω : Set _), chartWeighted (I := I) p h y := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp,
    setIntegral_chartSet_riemannianVolume_eq_setIntegral_chartWeighted p hΩt]

/-- A `riemannianVolume`-null subset of `chartSet p Ω` corresponds to a Lebesgue null subset of
`Ω`. -/
theorem ae_eq_restrict_chartSet_iff {G : Type*} (p : M)
    {Ω : Opens (EuclideanSpace ℝ (Fin (finrank ℝ E)))}
    (hΩt : MapsTo (finBasis ℝ E).euclideanEquivL.symm Ω (extChartAt I p).target)
    {u g : M → G} :
    u =ᵐ[(riemannianVolume I M).restrict (chartSet (I := I) p Ω)] g ↔
      (fun y ↦ u (chartInvMap (I := I) p y)) =ᵐ[volume.restrict (Ω : Set _)]
        fun y ↦ g (chartInvMap (I := I) p y) := by
  rw [EventuallyEq, EventuallyEq, ae_restrict_iff' (isOpen_chartSet p Ω).measurableSet,
    ae_restrict_iff' Ω.isOpen.measurableSet, MeasureTheory.ae_iff, MeasureTheory.ae_iff]
  simp only [Classical.not_imp]
  let S : Set M := {x | x ∈ chartSet (I := I) p Ω ∧ u x ≠ g x}
  let T : Set (EuclideanSpace ℝ (Fin (finrank ℝ E))) :=
    {y | y ∈ (Ω : Set _) ∧ u (chartInvMap (I := I) p y) ≠ g (chartInvMap (I := I) p y)}
  have hSsub : S ⊆ (extChartAt I p).source := fun _ hx ↦ chartSet_subset_source p Ω hx.1
  rw [riemannianVolume_eq_zero_iff_image_of_subset hSsub (Module.finBasis ℝ E).addHaar]
  have himg : (finBasis ℝ E).euclideanEquivL.symm '' T = extChartAt I p '' S := by
    ext z
    constructor
    · rintro ⟨y, ⟨hyΩ, hne⟩, rfl⟩
      exact ⟨chartInvMap (I := I) p y, ⟨chartInvMap_mem_chartSet hΩt hyΩ, hne⟩,
        extChartAt_chartInvMap (hΩt hyΩ)⟩
    · rintro ⟨x, ⟨hx, hne⟩, rfl⟩
      obtain ⟨hxs, hxΩ⟩ := mem_chartSet_iff.1 hx
      exact ⟨(finBasis ℝ E).euclideanEquivL (extChartAt I p x),
        ⟨hxΩ, by rwa [chartInvMap_euclideanEquivL_extChartAt hxs]⟩,
        (finBasis ℝ E).euclideanEquivL.symm_apply_apply _⟩
  have hvol : volume T = (finBasis ℝ E).addHaar ((finBasis ℝ E).euclideanEquivL.symm '' T) := by
    have hemb := (finBasis ℝ E).euclideanEquivL.symm.toHomeomorph.measurableEmbedding
    have hpre : (finBasis ℝ E).euclideanEquivL.symm ⁻¹'
        ((finBasis ℝ E).euclideanEquivL.symm '' T) = T :=
      (finBasis ℝ E).euclideanEquivL.symm.injective.preimage_image T
    rw [← (finBasis ℝ E).measurePreserving_euclideanEquivL_symm.measure_preimage_emb hemb, hpre]
  rw [← himg, hvol]

/-- If the chart density is at least `m > 0` on `Ω`, then `chartInvMap p` agrees almost everywhere
on `Ω` with a measurable map pushing Lebesgue measure on `Ω` forward to at most `m⁻¹` times the
Riemannian volume. -/
private theorem exists_measurable_map_le_smul_ae_eq_chartInvMap (p : M)
    {Ω : Opens (EuclideanSpace ℝ (Fin (finrank ℝ E)))}
    (hΩt : MapsTo (finBasis ℝ E).euclideanEquivL.symm Ω (extChartAt I p).target)
    {m : ℝ} (hm : 0 < m)
    (hρ : ∀ y ∈ Ω, m ≤ chartVolumeDensity (I := I) p (chartInvMap (I := I) p y)) :
    ∃ ψ : EuclideanSpace ℝ (Fin (finrank ℝ E)) → M, Measurable ψ ∧
      (volume.restrict (Ω : Set _)).map ψ ≤ ENNReal.ofReal m⁻¹ • riemannianVolume I M ∧
      ψ =ᵐ[volume.restrict (Ω : Set _)] chartInvMap (I := I) p := by
  classical
  let ΩE : Set E := (finBasis ℝ E).euclideanEquivL.symm '' (Ω : Set _)
  have hΩEo : IsOpen ΩE := (finBasis ℝ E).euclideanEquivL.symm.toHomeomorph.isOpenMap _ Ω.isOpen
  have hΩEt : ΩE ⊆ (extChartAt I p).target := by
    rintro _ ⟨y, hy, rfl⟩
    exact hΩt hy
  let ψ₀ : E → M := ΩE.piecewise (extChartAt I p).symm fun _ ↦ p
  have hψ₀m : Measurable ψ₀ :=
    ContinuousOn.measurable_piecewise ((continuousOn_extChartAt_symm p).mono hΩEt)
      continuousOn_const hΩEo.measurableSet
  let ψ : EuclideanSpace ℝ (Fin (finrank ℝ E)) → M := ψ₀ ∘ (finBasis ℝ E).euclideanEquivL.symm
  have hψm : Measurable ψ := hψ₀m.comp (finBasis ℝ E).euclideanEquivL.symm.continuous.measurable
  have hmap : (volume.restrict (Ω : Set _)).map ψ ≤
      ENNReal.ofReal m⁻¹ • riemannianVolume I M := by
    refine Measure.le_iff.2 fun s hs ↦ ?_
    rw [Measure.map_apply hψm hs, smul_apply, smul_eq_mul, ← lintegral_indicator_one hs,
      ← lintegral_indicator_one (hψm hs)]
    have hemb := (finBasis ℝ E).euclideanEquivL.symm.toHomeomorph.measurableEmbedding
    have hpre : (finBasis ℝ E).euclideanEquivL.symm ⁻¹' ΩE = (Ω : Set _) :=
      (finBasis ℝ E).euclideanEquivL.symm.injective.preimage_image _
    have hmp := (finBasis ℝ E).measurePreserving_euclideanEquivL_symm.restrict_preimage_emb hemb ΩE
    calc ∫⁻ y, (ψ ⁻¹' s).indicator 1 y ∂volume.restrict (Ω : Set _)
        = ∫⁻ y, (ψ₀ ⁻¹' s).indicator 1 ((finBasis ℝ E).euclideanEquivL.symm y)
            ∂volume.restrict ((finBasis ℝ E).euclideanEquivL.symm ⁻¹' ΩE) := by
          rw [hpre]
          refine lintegral_congr fun y ↦ ?_
          simp only [ψ, indicator_apply, mem_preimage, Function.comp_apply, Pi.one_apply]
      _ = ∫⁻ z in ΩE, (ψ₀ ⁻¹' s).indicator 1 z ∂(Module.finBasis ℝ E).addHaar :=
          hmp.lintegral_comp_emb hemb _
      _ = ∫⁻ z in ΩE, s.indicator 1 ((extChartAt I p).symm z)
            ∂(Module.finBasis ℝ E).addHaar := by
          refine setLIntegral_congr_fun hΩEo.measurableSet fun z hz ↦ ?_
          have hzψ : ψ₀ z = (extChartAt I p).symm z := piecewise_eq_of_mem _ _ _ hz
          simp only [indicator_apply, mem_preimage, hzψ, Pi.one_apply]
      _ ≤ ENNReal.ofReal m⁻¹ * ∫⁻ x, s.indicator 1 x ∂riemannianVolume I M := by
          refine setLIntegral_comp_extChartAt_symm_le_mul_lintegral p hΩEo hΩEt hm ?_ _
          rintro _ ⟨y, hy, rfl⟩
          simpa only [chartInvMap_apply] using hρ y hy
  refine ⟨ψ, hψm, hmap, ?_⟩
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with y hy
  have hmemE : (finBasis ℝ E).euclideanEquivL.symm y ∈ ΩE := ⟨y, hy, rfl⟩
  simp only [Function.comp_apply, ψ, ψ₀, chartInvMap_apply, piecewise_eq_of_mem _ _ _ hmemE]

/-- If the chart density is at least `m > 0` on `Ω`, precomposition with `chartInvMap p` multiplies
`Lʳ` norms by at most `m^(-1/r)`: `‖f ∘ chartInvMap p‖_{Lʳ(Ω)} ≤ m^(-1/r) ‖f‖_{Lʳ(M)}`. -/
theorem eLpNorm_comp_chartInvMap_le {G : Type*} [TopologicalSpace G] [ContinuousENorm G] (p : M)
    {Ω : Opens (EuclideanSpace ℝ (Fin (finrank ℝ E)))}
    (hΩt : MapsTo (finBasis ℝ E).euclideanEquivL.symm Ω (extChartAt I p).target)
    {m : ℝ} (hm : 0 < m)
    (hρ : ∀ y ∈ Ω, m ≤ chartVolumeDensity (I := I) p (chartInvMap (I := I) p y))
    (r : ℝ≥0∞) (f : M → G) :
    eLpNorm (fun y ↦ f (chartInvMap (I := I) p y)) r (volume.restrict (Ω : Set _)) ≤
      ENNReal.ofReal m⁻¹ ^ (1 / r).toReal * eLpNorm f r (riemannianVolume I M) := by
  obtain ⟨ψ, hψm, hmap, hψ⟩ := exists_measurable_map_le_smul_ae_eq_chartInvMap p hΩt hm hρ
  exact (eLpNorm_congr_ae (hψ.fun_comp f)).symm.trans_le
    (eLpNorm_comp_le_of_map_le_smul hψm.aemeasurable hmap r)

/-- Precomposition with `chartInvMap p` maps `Lʳ(M)` into `Lʳ(Ω)` whenever the chart density is
bounded below on `Ω`. -/
theorem memLp_comp_chartInvMap {G : Type*} [TopologicalSpace G] [ContinuousENorm G] (p : M)
    {Ω : Opens (EuclideanSpace ℝ (Fin (finrank ℝ E)))}
    (hΩt : MapsTo (finBasis ℝ E).euclideanEquivL.symm Ω (extChartAt I p).target)
    {m : ℝ} (hm : 0 < m)
    (hρ : ∀ y ∈ Ω, m ≤ chartVolumeDensity (I := I) p (chartInvMap (I := I) p y))
    {r : ℝ≥0∞} {f : M → G} (hf : MemLp f r (riemannianVolume I M)) :
    MemLp (fun y ↦ f (chartInvMap (I := I) p y)) r (volume.restrict (Ω : Set _)) := by
  obtain ⟨ψ, hψm, hmap, hψ⟩ := exists_measurable_map_le_smul_ae_eq_chartInvMap p hΩt hm hρ
  exact ((hf.of_measure_le_smul ENNReal.ofReal_ne_top hmap).comp_of_map
    hψm.aemeasurable).ae_eq (hψ.fun_comp f)

/-- If the chart density is at least `m > 0` on `Ω`, then the `L²(Ω)` norm of `f ∘ chartInvMap p`
is at most `√m⁻¹` times the `L²(M)` norm of `f`. -/
theorem norm_le_sqrt_inv_mul_of_ae_eq_comp_chartInvMap {G : Type*} [NormedAddCommGroup G] (p : M)
    {Ω : Opens (EuclideanSpace ℝ (Fin (finrank ℝ E)))}
    (hΩt : MapsTo (finBasis ℝ E).euclideanEquivL.symm Ω (extChartAt I p).target)
    {m : ℝ} (hm : 0 < m)
    (hρ : ∀ y ∈ Ω, m ≤ chartVolumeDensity (I := I) p (chartInvMap (I := I) p y)) {f : M → G}
    {v : Lp G 2 (volume.restrict (Ω : Set _))} {F : Lp G 2 (riemannianVolume I M)}
    (hv : v =ᵐ[volume.restrict (Ω : Set _)] fun y ↦ f (chartInvMap (I := I) p y))
    (hF : F =ᵐ[riemannianVolume I M] f) : ‖v‖ ≤ √m⁻¹ * ‖F‖ := by
  have h := eLpNorm_comp_chartInvMap_le p hΩt hm hρ 2 f
  rw [← eLpNorm_congr_ae hv, ← eLpNorm_congr_ae hF] at h
  simpa [Lp.norm_def, ← ENNReal.toReal_rpow, hm.le, Real.sqrt_eq_rpow] using
    ENNReal.toReal_mono (by finiteness) h

/-- **Parametrization of a chart domain by a Euclidean space.** A measurable subset `u` of a chart
source of a manifold without boundary is the image of a measurable set `s ⊆ ℝ^m`, `m = dim M`, under
the inverse chart map `TauCeti.Manifold.chartInvMap`, which is injective on `s`, and `C¹` with
invertible differential on an open set `O ⊇ s`. The Riemannian volume of `u` is the integral over
`s` of the Jacobian of this map. -/
theorem exists_euclidean_parametrization_of_subset_chart [I.Boundaryless] {α : M} {u : Set M}
    (hu : MeasurableSet u) (huα : u ⊆ (chartAt H α).source) :
    ∃ O s : Set (EuclideanSpace ℝ (Fin (finrank ℝ E))),
      IsOpen O ∧ MeasurableSet s ∧ s ⊆ O ∧
      ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ E))) I 1
        (chartInvMap (I := I) α) O ∧
      (∀ y ∈ O, (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ E))) I
        (chartInvMap (I := I) α) y).IsInvertible) ∧
      InjOn (chartInvMap (I := I) α) s ∧ chartInvMap (I := I) α '' s = u ∧
      riemannianVolume I M u = ∫⁻ y in s, ENNReal.ofReal (riemannianJacobian (I := I)
        (EuclideanSpace.basisFun (Fin (finrank ℝ E)) ℝ).toBasis
        (chartInvMap (I := I) α) y) := by
  -- `chartInvMap α = e⁻¹ ∘ L` and `s = L⁻¹ (e '' u)`, where `e` is the chart at `α` and `L` is the
  -- linear isomorphism from the Euclidean space given by a basis of `E`.
  let P := EuclideanSpace ℝ (Fin (finrank ℝ E))
  let L : P ≃L[ℝ] E := (finBasis ℝ E).euclideanEquivL.symm
  let e := extChartAt I α
  let g : P → M := chartInvMap (I := I) α
  have hg : g = e.symm ∘ L := funext (chartInvMap_apply α)
  let O : Set P := L ⁻¹' e.target
  let s : Set P := L ⁻¹' (e '' u)
  have hue : u ⊆ e.source := by rwa [extChartAt_source]
  have hsO : s ⊆ O := by
    rintro y ⟨z, hz, hzy⟩
    exact mem_preimage.2 (hzy ▸ e.map_source (hue hz))
  have hs : MeasurableSet s := (hu.image_extChartAt α hue).preimage L.continuous.measurable
  have hgs : g '' s = u := by
    rw [hg, image_comp, image_preimage_eq _ L.surjective]
    exact e.symm_image_image_of_subset_source hue
  have hginj : InjOn g s := by
    rw [hg]
    exact fun y hy y' hy' h ↦ L.injective (e.symm.injOn (hsO hy) (hsO hy') h)
  have hgD (y : P) (hy : y ∈ O) : (mfderiv 𝓘(ℝ, P) I g y).IsInvertible := by
    rw [hg]
    refine isInvertible_mfderiv_comp (isInvertible_mfderiv_extChartAt_symm hy) ?_
    rw [L.hasFDerivAt.hasMFDerivAt.mfderiv]
    exact ⟨L, rfl⟩
  let b := EuclideanSpace.basisFun (Fin (finrank ℝ E)) ℝ
  have hvol := b.toBasis.setLIntegral_riemannianVolume_image_of_injOn (I := I) (by simp) hs hginj
    (fun y hy ↦ mdifferentiableAt_of_isInvertible_mfderiv (hgD y (hsO hy))) (fun _ ↦ 1)
  simp only [lintegral_one, Measure.restrict_apply_univ, mul_one, b.addHaar_eq_volume, hgs] at hvol
  exact ⟨O, s, (isOpen_extChartAt_target α).preimage L.continuous, hs, hsO,
    contMDiffOn_chartInvMap α fun _ hy ↦ hy, hgD, hginj, hgs, hvol⟩

end CoordIntegral

section Coefficients

variable [IsManifold I 1 M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- The chart volume density read in coordinates is continuous on any set mapped into the chart
target. -/
theorem continuousOn_chartVolumeDensity_chartInvMap (p : M)
    {K : Set (EuclideanSpace ℝ (Fin (finrank ℝ E)))}
    (hKt : MapsTo (finBasis ℝ E).euclideanEquivL.symm K (extChartAt I p).target) :
    ContinuousOn (fun y ↦ chartVolumeDensity (I := I) p (chartInvMap (I := I) p y)) K := by
  simpa only [chartInvMap_apply, Function.comp_def] using
    (continuousOn_chartVolumeDensity_extChartAt_symm p).comp
      (finBasis ℝ E).euclideanEquivL.symm.continuous.continuousOn hKt

/-- Continuity of the density-weighted coordinate reading `chartWeighted p g` for a continuous
Riemannian metric and a function `g` continuous on `chartInvMap p '' s`. -/
theorem continuousOn_chartWeighted (p : M)
    {s : Set (EuclideanSpace ℝ (Fin (finrank ℝ E)))}
    (hs : MapsTo (finBasis ℝ E).euclideanEquivL.symm s (extChartAt I p).target)
    {g : M → ℝ} (hg : ContinuousOn g (chartInvMap (I := I) p '' s)) :
    ContinuousOn (chartWeighted (I := I) p g) s := by
  rw [chartWeighted_def]
  exact (continuousOn_chartVolumeDensity_chartInvMap p hs).mul
    (hg.comp (continuousOn_chartInvMap p hs) (mapsTo_image _ _))

/-- On a chart domain with a positive lower density bound and a finite upper density bound,
the density-weighted coordinate reading of an `Lʳ` function lies in `Lʳ` for every exponent. -/
theorem memLp_chartWeighted [LindelofSpace M] [MeasurableSpace M] [BorelSpace M] (p : M)
    {Ω : Opens (EuclideanSpace ℝ (Fin (finrank ℝ E)))}
    (hΩt : MapsTo (finBasis ℝ E).euclideanEquivL.symm Ω (extChartAt I p).target)
    {m D : ℝ} (hm : 0 < m)
    (hmin : ∀ y ∈ Ω, m ≤ chartVolumeDensity (I := I) p (chartInvMap (I := I) p y))
    (hmax : ∀ y ∈ Ω, ‖chartVolumeDensity (I := I) p (chartInvMap (I := I) p y)‖ ≤ D)
    {r : ℝ≥0∞} {f : M → ℝ} (hf : MemLp f r (riemannianVolume I M)) :
    MemLp (chartWeighted (I := I) p f) r (volume.restrict (Ω : Set _)) := by
  have hcoord := memLp_comp_chartInvMap p hΩt hm hmin hf
  refine hcoord.of_le_mul ?_ ((ae_restrict_mem Ω.isOpen.measurableSet).mono fun y hy ↦
    norm_chartWeighted_le_mul p (hmax y hy) le_rfl)
  rw [chartWeighted_def]
  exact ((continuousOn_chartVolumeDensity_chartInvMap p hΩt).aestronglyMeasurable
    Ω.isOpen.measurableSet).mul hcoord.aestronglyMeasurable

/-- If `Ω` is contained in a compact set of coordinates in the chart target, then the coordinate
reading on `Ω` of a function which is in `Lʳ` on `chartSet p Ω` is in `Lʳ`. -/
theorem memLp_comp_chartInvMap_of_isCompact [LindelofSpace M] [MeasurableSpace M] [BorelSpace M]
    {G : Type*} [NormedAddCommGroup G] (p : M) {Ω : Opens (EuclideanSpace ℝ (Fin (finrank ℝ E)))}
    {K : Set (EuclideanSpace ℝ (Fin (finrank ℝ E)))} (hK : IsCompact K) (hΩK : (Ω : Set _) ⊆ K)
    (hKt : MapsTo (finBasis ℝ E).euclideanEquivL.symm K (extChartAt I p).target) {r : ℝ≥0∞}
    {f : M → G} (hf : MemLp f r ((riemannianVolume I M).restrict (chartSet (I := I) p Ω))) :
    MemLp (fun y ↦ f (chartInvMap (I := I) p y)) r (volume.restrict (Ω : Set _)) := by
  have hΩt : MapsTo (finBasis ℝ E).euclideanEquivL.symm Ω (extChartAt I p).target :=
    hKt.mono_left hΩK
  obtain ⟨m, hm, hmρ⟩ := hK.exists_forall_le' (continuousOn_chartVolumeDensity_chartInvMap p hKt)
    fun y hy ↦ chartVolumeDensity_pos p (mapsTo_chartInvMap_baseSet p hKt hy)
  have hmem := memLp_comp_chartInvMap p hΩt hm (fun y hy ↦ hmρ y (hΩK hy))
    ((memLp_indicator_iff_restrict (isOpen_chartSet p Ω).measurableSet.nullMeasurableSet).2 hf)
  refine hmem.ae_eq ?_
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with y hy
  exact indicator_of_mem (chartInvMap_mem_chartSet hΩt hy) f

/-- If `Ω` is contained in a compact set of coordinates in the chart target, then the coordinate
reading on `Ω` of a function which is integrable on `chartSet p Ω` is integrable. -/
theorem integrableOn_comp_chartInvMap [LindelofSpace M] [MeasurableSpace M] [BorelSpace M]
    {G : Type*} [NormedAddCommGroup G] (p : M) {Ω : Opens (EuclideanSpace ℝ (Fin (finrank ℝ E)))}
    {K : Set (EuclideanSpace ℝ (Fin (finrank ℝ E)))} (hK : IsCompact K) (hΩK : (Ω : Set _) ⊆ K)
    (hKt : MapsTo (finBasis ℝ E).euclideanEquivL.symm K (extChartAt I p).target) {f : M → G}
    (hf : IntegrableOn f (chartSet (I := I) p Ω) (riemannianVolume I M)) :
    IntegrableOn (fun y ↦ f (chartInvMap (I := I) p y)) Ω :=
  memLp_one_iff_integrable.1
    (memLp_comp_chartInvMap_of_isCompact p hK hΩK hKt (memLp_one_iff_integrable.2 hf))

end Coefficients

section ContDiffCoefficients

variable [IsManifold I 1 M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {k : ℕ∞ω} [IsManifold I (k + 1) M]
  [IsContMDiffRiemannianBundle I k E (fun x : M ↦ TangentSpace I x)]

/-- The chart volume density is `Cᵏ` in coordinates when the Riemannian metric is `Cᵏ`. -/
theorem contDiffOn_chartVolumeDensity_chartInvMap (p : M)
    {s : Set (EuclideanSpace ℝ (Fin (finrank ℝ E)))}
    (hs : MapsTo (finBasis ℝ E).euclideanEquivL.symm s (extChartAt I p).target) :
    ContDiffOn ℝ k (fun y ↦ chartVolumeDensity (I := I) p (chartInvMap (I := I) p y)) s := by
  have : IsManifold I k M := IsManifold.of_le (n := k + 1) le_self_add
  exact ((contMDiffOn_chartVolumeDensity (I := I) p).comp
    (contMDiffOn_chartInvMap p hs) (mapsTo_chartInvMap_baseSet p hs)).contDiffOn

/-- The density-weighted coordinate reading `chartWeighted p g` is `Cᵏ` when the Riemannian metric
is `Cᵏ` and `g` is `Cᵏ` on `chartInvMap p '' s`. -/
theorem contDiffOn_chartWeighted (p : M)
    {s : Set (EuclideanSpace ℝ (Fin (finrank ℝ E)))}
    (hs : MapsTo (finBasis ℝ E).euclideanEquivL.symm s (extChartAt I p).target)
    {g : M → ℝ} (hg : ContMDiffOn I 𝓘(ℝ) k g (chartInvMap (I := I) p '' s)) :
    ContDiffOn ℝ k (chartWeighted (I := I) p g) s := by
  have : IsManifold I k M := IsManifold.of_le (n := k + 1) le_self_add
  rw [chartWeighted_def]
  exact (contDiffOn_chartVolumeDensity_chartInvMap p hs).mul
    (hg.comp (contMDiffOn_chartInvMap p hs) (mapsTo_image _ _)).contDiffOn

end ContDiffCoefficients

end TauCeti

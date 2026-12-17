/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.StandardCap.Metric
public import TauCeti.Geometry.Manifold.Riemannian.Conformal
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.InnerProductSpace
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Isometry
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Rescale
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Restriction
import TauCeti.Geometry.Manifold.Riemannian.WarpedProd.Volume

/-!
# Riemannian volume of a standard cap

In polar coordinates the cap volume is the radial Lebesgue measure times round
sphere volume, with density `f(r)^n`. The polar parametrization carries this
measure to the volume of the smooth cap off its tip. A radial shell is measured
by integrating this density over its radii, and a cylindrical slab has volume
proportional to its axial length.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Chapter 15.
* [LeanEval Poincaré submissions](https://github.com/frenzymath/lean-eval-submissions).
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture).
-/

public noncomputable section

open Bundle MeasureTheory Metric Module Set
open TauCeti.Manifold.Cone
open scoped ContDiff InnerProductSpace Manifold

namespace TauCeti.IsStandardCapProfile

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {n : ℕ} [Fact (finrank ℝ V = n + 1)] {f : ℝ → ℝ} (hf : IsStandardCapProfile f)

local notation "P" => radiusDomain × sphere (0 : V) 1
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 n)
local notation "φ" => parametrization ((↑) : sphere (0 : V) 1 → V)
local notation "sphereVolume" => riemannianVolume (𝓡 n) (sphere (0 : V) 1) univ

/-- In polar coordinates, cap volume has density `f(r)^n` relative to the radial and sphere
product measures. -/
theorem riemannianVolume_puncturedMetric :
    letI : RiemannianBundle (fun p : P ↦ TangentSpace J p) :=
      ⟨(hf.puncturedMetric V).toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle (ℝ × EuclideanSpace ℝ (Fin n))
        (fun p : P ↦ TangentSpace J p) :=
      instIsContinuousRiemannianBundle (hf.puncturedMetric V).toContinuousRiemannianMetric
    riemannianVolume J P =
      (((volume : Measure ℝ).comap (Subtype.val : radiusDomain → ℝ)).prod
        (riemannianVolume (𝓡 n) (sphere (0 : V) 1))).withDensity
        (fun p ↦ ENNReal.ofReal (f p.1 ^ n)) := by
  let g := (riemannianMetricVectorSpace ℝ).ofLE (m := ∞) le_top
  have h := (g.restrictOpenTangentSpace radiusDomain).riemannianVolume_warpedProdTangentSpace
    ((sphereRoundMetric (E := V) (n := n)).ofLE (m := ∞) le_top)
    (fun r ↦ f r) (hf.contDiff.contMDiff.comp contMDiff_subtypeVal)
    (fun r ↦ (hf.apply_pos (coe_radiusDomain_pos r)).ne')
  rw [g.riemannianVolume_restrictOpenTangentSpace radiusDomain] at h
  have hreal := riemannianVolume_riemannianMetricVectorSpace_ofLE (E := ℝ) (k := ∞) le_top
  have hsphere := (sphereRoundMetric (E := V) (n := n)).riemannianVolume_ofLE (m := ∞) le_top
  rw [hf.puncturedMetric_def]
  simpa only [hreal, hsphere, finrank_euclideanSpace_fin,
    abs_of_pos (hf.apply_pos (coe_radiusDomain_pos _))] using h

/-- The polar parametrization pushes punctured-cap volume to the smooth cap volume restricted
to the complement of the tip. -/
theorem map_riemannianVolume_puncturedMetric :
    letI : RiemannianBundle (fun p : P ↦ TangentSpace J p) :=
      ⟨(hf.puncturedMetric V).toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle (ℝ × EuclideanSpace ℝ (Fin n))
        (fun p : P ↦ TangentSpace J p) :=
      instIsContinuousRiemannianBundle (hf.puncturedMetric V).toContinuousRiemannianMetric
    letI : RiemannianBundle (fun x : V ↦ TangentSpace 𝓘(ℝ, V) x) :=
      ⟨(hf.metric V).toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle V (fun x : V ↦ TangentSpace 𝓘(ℝ, V) x) :=
      instIsContinuousRiemannianBundle (hf.metric V).toContinuousRiemannianMetric
    (riemannianVolume J P).map φ = (riemannianVolume 𝓘(ℝ, V) V).restrict {0}ᶜ := by
  let _ : RiemannianBundle (fun p : P ↦ TangentSpace J p) :=
    ⟨(hf.puncturedMetric V).toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle (ℝ × EuclideanSpace ℝ (Fin n))
      (fun p : P ↦ TangentSpace J p) :=
    instIsContinuousRiemannianBundle (hf.puncturedMetric V).toContinuousRiemannianMetric
  let _ : RiemannianBundle (fun x : V ↦ TangentSpace 𝓘(ℝ, V) x) :=
    ⟨(hf.metric V).toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle V (fun x : V ↦ TangentSpace 𝓘(ℝ, V) x) :=
    instIsContinuousRiemannianBundle (hf.metric V).toContinuousRiemannianMetric
  rw [← range_parametrization_coe_sphere]
  refine riemannianVolume_map_eq_restrict_range_of_inner_mfderiv (I := J) (I' := 𝓘(ℝ, V))
    parametrization_coe_sphere_injective
    (fun p u v ↦ hf.metric_inner_mfderiv_coneParametrization p u v) ?_
  rw [Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self]
  exact (Nat.add_comm 1 n).trans (Fact.out : finrank ℝ V = n + 1).symm

/-- Integrating the punctured cap density over a radial set leaves the round sphere factor. -/
private theorem riemannianVolume_puncturedMetric_apply_prod_univ
    {t : Set radiusDomain} (ht : MeasurableSet t) :
    letI : RiemannianBundle (fun p : P ↦ TangentSpace J p) :=
      ⟨(hf.puncturedMetric V).toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle (ℝ × EuclideanSpace ℝ (Fin n))
        (fun p : P ↦ TangentSpace J p) :=
      instIsContinuousRiemannianBundle (hf.puncturedMetric V).toContinuousRiemannianMetric
    riemannianVolume J P (t ×ˢ univ) =
      (∫⁻ r : radiusDomain in t, ENNReal.ofReal (f r ^ n)
        ∂(volume : Measure ℝ).comap Subtype.val) * sphereVolume := by
  have hp : Measurable (fun r : radiusDomain ↦ ENNReal.ofReal (f r ^ n)) :=
    ((hf.contDiff.continuous.comp continuous_subtypeVal).pow n).measurable.ennreal_ofReal
  rw [hf.riemannianVolume_puncturedMetric (V := V) (n := n),
    withDensity_apply _ (ht.prod MeasurableSet.univ)]
  rw [← Measure.prod_restrict, Measure.restrict_univ]
  rw [lintegral_prod (fun p : P ↦ ENNReal.ofReal (f p.1 ^ n))
    (hp.comp measurable_fst).aemeasurable]
  simp only [lintegral_const]
  exact lintegral_mul_const _ hp

/-- The volume of a measurable shell of positive radii is the radial integral of `f(r)^n`
times the volume of the unit sphere. -/
theorem riemannianVolume_setOf_norm_mem {s : Set ℝ} (hs : MeasurableSet s) (hpos : s ⊆ Ioi 0) :
    letI : RiemannianBundle (fun x : V ↦ TangentSpace 𝓘(ℝ, V) x) :=
      ⟨(hf.metric V).toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle V (fun x : V ↦ TangentSpace 𝓘(ℝ, V) x) :=
      instIsContinuousRiemannianBundle (hf.metric V).toContinuousRiemannianMetric
    riemannianVolume 𝓘(ℝ, V) V {x | ‖x‖ ∈ s} =
      (∫⁻ r in s, ENNReal.ofReal (f r ^ n)) * sphereVolume := by
  let _ : RiemannianBundle (fun x : V ↦ TangentSpace 𝓘(ℝ, V) x) :=
    ⟨(hf.metric V).toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle V (fun x : V ↦ TangentSpace 𝓘(ℝ, V) x) :=
    instIsContinuousRiemannianBundle (hf.metric V).toContinuousRiemannianMetric
  let U : Set V := {x | ‖x‖ ∈ s}
  have hU : MeasurableSet U := hs.preimage continuous_norm.measurable
  have hsub : U ⊆ ({0} : Set V)ᶜ := by
    intro x hx
    exact mem_compl_singleton_iff.mpr (norm_ne_zero_iff.mp (hpos hx).ne')
  have hφ : Measurable (φ : P → V) :=
    (contMDiff_parametrization (I := 𝓡 n) (k := 0) contMDiff_coe_sphere).continuous.measurable
  have hproduct : φ ⁻¹' U = (Subtype.val ⁻¹' s : Set radiusDomain) ×ˢ univ := by
    ext p
    simp [U, norm_parametrization_coe_sphere]
  have hpush := congrArg (fun μ : Measure V ↦ μ U)
    (hf.map_riemannianVolume_puncturedMetric (V := V) (n := n))
  rw [Measure.map_apply hφ hU, Measure.restrict_apply hU, inter_eq_left.mpr hsub, hproduct] at hpush
  have hrad :
      (∫⁻ r : radiusDomain in Subtype.val ⁻¹' s, ENNReal.ofReal (f r ^ n)
        ∂(volume : Measure ℝ).comap Subtype.val) =
        ∫⁻ r in s, ENNReal.ofReal (f r ^ n) := by
    have hcoe := setLIntegral_subtype (μ := (volume : Measure ℝ))
      radiusDomain.isOpen.measurableSet (Subtype.val ⁻¹' s)
      (fun r ↦ ENNReal.ofReal (f r ^ n))
    have hpos' : s ⊆ (radiusDomain : Set ℝ) := fun _ hr ↦ mem_radiusDomain.mpr (hpos hr)
    rw [Subtype.image_preimage_coe, inter_eq_right.mpr hpos'] at hcoe
    exact hcoe
  rw [← hpush, hf.riemannianVolume_puncturedMetric_apply_prod_univ
    (hs.preimage measurable_subtypeVal), hrad]

/-- In the cylindrical part of the cap, the volume of a slab of positive radii is its axial
length times the volume of the round cross-section of radius `√2`. -/
theorem riemannianVolume_setOf_norm_mem_Ioc {a b : ℝ} (ha : 0 ≤ a)
    (hplateau : ∀ r ∈ Ioc a b, f r = Real.sqrt 2) :
    letI : RiemannianBundle (fun x : V ↦ TangentSpace 𝓘(ℝ, V) x) :=
      ⟨(hf.metric V).toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle V (fun x : V ↦ TangentSpace 𝓘(ℝ, V) x) :=
      instIsContinuousRiemannianBundle (hf.metric V).toContinuousRiemannianMetric
    riemannianVolume 𝓘(ℝ, V) V {x | ‖x‖ ∈ Ioc a b} =
      ENNReal.ofReal (Real.sqrt 2 ^ n) * ENNReal.ofReal (b - a) * sphereVolume := by
  rw [hf.riemannianVolume_setOf_norm_mem (V := V) (n := n) measurableSet_Ioc
    (fun _ hr ↦ ha.trans_lt hr.1)]
  rw [setLIntegral_congr_fun measurableSet_Ioc (g := fun _ ↦ ENNReal.ofReal (Real.sqrt 2 ^ n))
    (fun r hr ↦ by rw [hplateau r hr]), lintegral_const, Measure.restrict_apply_univ,
    Real.volume_Ioc]

/-- Dilating the cylindrical slab metric by length scale `c` multiplies its volume by
`c^(n+1)`. In dimension three this gives the cubic scale in surgery volume accounting. -/
theorem riemannianVolume_rescale_const_sq_setOf_norm_mem_Ioc {a b c : ℝ} (hc : 0 < c) (ha : 0 ≤ a)
    (hplateau : ∀ r ∈ Ioc a b, f r = Real.sqrt 2) :
    riemannianVolume 𝓘(ℝ, V)
      (WithMetric ((hf.metric V).rescale (fun _ ↦ c ^ 2) contMDiff_const
        (fun _ ↦ sq_pos_of_pos hc))) {x | ‖x.ofWithMetric‖ ∈ Ioc a b} =
      ENNReal.ofReal (c ^ (n + 1)) *
        (ENNReal.ofReal (Real.sqrt 2 ^ n) * ENNReal.ofReal (b - a) * sphereVolume) := by
  let g := hf.metric V
  have hp := WithMetric.measurePreserving_ofWithMetric g
  have hset : MeasurableSet {x : V | ‖x‖ ∈ Ioc a b} :=
    measurableSet_Ioc.preimage continuous_norm.measurable
  have h := congrArg (fun μ : Measure V ↦ μ {x | ‖x‖ ∈ Ioc a b}) hp.map_eq
  rw [Measure.map_apply hp.measurable hset, hf.riemannianVolume_setOf_norm_mem_Ioc
    (V := V) (n := n) ha hplateau] at h
  let g' := g.rescale (fun _ ↦ c ^ 2) contMDiff_const (fun _ ↦ sq_pos_of_pos hc)
  have hpre : (fun x : WithMetric g ↦ WithMetric.toWithMetric g' x.ofWithMetric) ⁻¹'
      {x | ‖x.ofWithMetric‖ ∈ Ioc a b} = {x | ‖x.ofWithMetric‖ ∈ Ioc a b} := by
    ext x
    exact Iff.of_eq (congrArg (fun y : V ↦ ‖y‖ ∈ Ioc a b)
      (WithMetric.ofWithMetric_toWithMetric g' x.ofWithMetric))
  rw [g.riemannianVolume_rescale_const_sq_apply hc, (Fact.out : finrank ℝ V = n + 1), hpre]
  exact congrArg (ENNReal.ofReal (c ^ (n + 1)) * ·) h

end TauCeti.IsStandardCapProfile

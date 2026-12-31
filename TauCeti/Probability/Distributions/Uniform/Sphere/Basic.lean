/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.Normalize.Measurable
public import TauCeti.Geometry.Euclidean.Volume.Sphere
public import TauCeti.MeasureTheory.Constructions.HaarToSphere
public import TauCeti.MeasureTheory.Measure.Support
public import TauCeti.Probability.Distributions.Chi.Gaussian
public import TauCeti.Probability.Distributions.Gaussian.Density
public import Mathlib.Probability.Moments.MGFAnalytic
import TauCeti.Analysis.Normed.MulAction
import TauCeti.MeasureTheory.Measure.Prod.WithDensity

/-!
# The uniform law on the unit sphere

On a finite-dimensional real inner product space `E` of dimension `d ≥ 1`, the uniform law
`uniformSphereMeasure E` on the unit sphere is Mathlib's polar-coordinate surface measure
`volume.toSphere` normalized to total mass one. The surface measure has total mass
`2 π ^ (d / 2) / Γ (d / 2)` (`TauCeti.toSphere_volume_apply_univ`). In dimension zero the sphere
is empty and there is no probability law on it.

The uniform law is invariant under linear isometries, so its embedded mean vanishes. It is also
the law of the direction of a standard Gaussian vector, and that direction is independent of the
Gaussian radius, which has the chi law with `d` degrees of freedom. More generally, the joint
law of direction and radius of any measure with a radial density against Lebesgue measure
is the product of the uniform law and the radius law; for a probability measure this says the
direction is uniform and independent of the radius. The direction is read through
`TauCeti.sphereDirection e`, which sends a nonzero vector `x` to `‖x‖⁻¹ • x` and the origin to an
assigned point `e` of the sphere; the origin is a null set for these laws, so the results hold
for every choice of `e`.

The radial factorization comes from the polar-coordinate formula
`TauCeti.lintegral_eq_lintegral_prod_toSphere`, which is Mathlib's
`MeasureTheory.Measure.measurePreserving_homeomorphUnitSphereProd` read on integrals.

## Main definitions

* `TauCeti.Probability.uniformSphereMeasure`: the uniform law on the unit sphere.

## Main results

* `TauCeti.Probability.support_uniformSphereMeasure`: the uniform sphere law has full support.
* `Continuous.integrable_uniformSphereMeasure`: continuous functions are integrable on the
  sphere.
* `LinearIsometryEquiv.map_uniformSphereMeasure`: invariance under linear isometric
  equivalences, and `LinearIsometryEquiv.integral_comp_uniformSphereMeasure`, the corresponding
  change of variables for integrals.
* `TauCeti.Probability.integral_coe_uniformSphereMeasure`: the embedded mean is zero.
* `TauCeti.Probability.map_sphereDirection_prod_norm_withDensity`: the joint law of direction
  and radius of a radial density is the product of the uniform law and the radius law.
* `TauCeti.Probability.stdGaussian_map_sphereDirection_prod_norm`: the direction and radius of a
  standard Gaussian vector are independent, uniform on the sphere and chi distributed.
* `MeasureTheory.AEStronglyMeasurable.uniformSphereMeasure_of_posHomog`: a positively
  homogeneous map that is a.e. strongly measurable for the standard Gaussian is so on the sphere.
* `TauCeti.Probability.stdGaussian_eq_uniformSphereMeasure_of_smul_mem`: the standard Gaussian
  measure of a cone is the uniform measure of its trace on the sphere.
* `ProbabilityTheory.HasLaw.sphereDirection_stdGaussian`,
  `ProbabilityTheory.HasLaw.indepFun_sphereDirection_norm_stdGaussian`: the same statements for a
  random vector with standard Gaussian law.

## References

* R. J. Muirhead, *Aspects of Multivariate Statistical Theory*, Wiley, 1982, section 1.5.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Set
open scoped ENNReal InnerProductSpace

namespace TauCeti.Probability

section UniformSphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

variable (E) in
/-- The uniform law on the unit sphere of a finite-dimensional real inner product space: the
surface measure `volume.toSphere` divided by its total mass. It is a probability measure in every
positive dimension; in dimension zero the sphere is empty. -/
def uniformSphereMeasure : Measure (sphere (0 : E) 1) :=
  ((volume : Measure E).toSphere univ)⁻¹ • (volume : Measure E).toSphere

variable (E) in
/-- The uniform law on the sphere is the normalized surface measure. -/
theorem uniformSphereMeasure_def :
    uniformSphereMeasure E =
      ((volume : Measure E).toSphere univ)⁻¹ • (volume : Measure E).toSphere := by
  rw [uniformSphereMeasure]

/-- In dimension zero the unit sphere is empty, so its uniform measure is zero. -/
@[simp]
theorem uniformSphereMeasure_of_subsingleton [Subsingleton E] :
    uniformSphereMeasure E = 0 := by
  exact Subsingleton.elim _ _

/-- The uniform law of a set of the sphere is its surface measure divided by the surface area
`2 π ^ (d / 2) / Γ (d / 2)` of the sphere. -/
theorem uniformSphereMeasure_apply (s : Set (sphere (0 : E) 1)) :
    uniformSphereMeasure E s = (volume : Measure E).toSphere s /
      ENNReal.ofReal (2 * Real.pi ^ ((Module.finrank ℝ E : ℝ) / 2) /
        Real.Gamma ((Module.finrank ℝ E : ℝ) / 2)) := by
  rw [uniformSphereMeasure_def, _root_.smul_apply, smul_eq_mul, toSphere_volume_apply_univ,
    ENNReal.div_eq_inv_mul]

/-- In every positive dimension the uniform law on the sphere is a probability measure. -/
instance isProbabilityMeasure_uniformSphereMeasure [Nontrivial E] :
    IsProbabilityMeasure (uniformSphereMeasure E) where
  measure_univ := by
    rw [uniformSphereMeasure_def, _root_.smul_apply, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (Measure.measure_univ_ne_zero.2 (Measure.toSphere_ne_zero _))
      (measure_ne_top _ _)

/-- The uniform sphere measure is a probability measure exactly in positive dimension. -/
@[simp]
theorem isProbabilityMeasure_uniformSphereMeasure_iff :
    IsProbabilityMeasure (uniformSphereMeasure E) ↔ 0 < Module.finrank ℝ E := by
  constructor
  · intro h
    by_contra hdim
    let _ : Subsingleton E := Module.finrank_zero_iff.mp (Nat.eq_zero_of_not_pos hdim)
    simpa using h.measure_univ
  · intro hdim
    let _ : Nontrivial E := Module.nontrivial_of_finrank_pos hdim
    infer_instance

/-- The uniform sphere measure has full topological support. In dimension zero both the sphere
and its universal set are empty. -/
@[simp]
theorem support_uniformSphereMeasure :
    (uniformSphereMeasure E).support = Set.univ := by
  rcases subsingleton_or_nontrivial E with hE | _
  · rw [uniformSphereMeasure_of_subsingleton, Measure.support_zero]
    exact Set.eq_univ_iff_forall.mpr fun x ↦ isEmptyElim x
  · rw [uniformSphereMeasure_def,
      Measure.support_smul_measure _ _ (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))]
    exact Measure.support_eq_univ

/-- The uniform law on the sphere charges every nonempty open subset of the sphere. -/
instance isOpenPosMeasure_uniformSphereMeasure : (uniformSphereMeasure E).IsOpenPosMeasure := by
  rw [uniformSphereMeasure_def]
  exact Measure.isOpenPosMeasure_smul _ (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))

instance isFiniteMeasure_uniformSphereMeasure : IsFiniteMeasure (uniformSphereMeasure E) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · rw [uniformSphereMeasure_of_subsingleton]
    infer_instance
  · infer_instance

/-- A continuous function on `E`, restricted to the unit sphere, is integrable for the uniform
law on the sphere. -/
theorem _root_.Continuous.integrable_uniformSphereMeasure {G : Type*} [NormedAddCommGroup G]
    {g : E → G} (hg : Continuous g) :
    Integrable (fun x : sphere (0 : E) 1 ↦ g x) (uniformSphereMeasure E) :=
  (hg.comp continuous_subtypeVal).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- The exponential of every real linear observable of a uniform sphere point is integrable. -/
theorem integrable_exp_inner_uniformSphereMeasure (η : E) :
    Integrable (fun x : sphere (0 : E) 1 ↦ Real.exp ⟪η, (x : E)⟫_ℝ) (uniformSphereMeasure E) := by
  refine Integrable.of_bound (by fun_prop) (Real.exp ‖η‖) (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
  simpa using real_inner_le_norm η (x : E)

/-- The exponential moment of a linear observable is positive in positive dimension. -/
theorem integral_exp_inner_uniformSphereMeasure_pos [Nontrivial E] (η : E) :
    0 < ∫ x : sphere (0 : E) 1, Real.exp ⟪η, (x : E)⟫_ℝ ∂uniformSphereMeasure E :=
  integral_exp_pos (integrable_exp_inner_uniformSphereMeasure η)

/-- Every linear observable is exponentially integrable for the uniform sphere law. -/
@[simp]
theorem integrableExpSet_inner_uniformSphereMeasure (θ : E) :
    integrableExpSet (fun x : sphere (0 : E) 1 ↦ ⟪θ, (x : E)⟫_ℝ) (uniformSphereMeasure E) =
      univ := by
  ext t
  simpa only [integrableExpSet, mem_ofPred_eq, mem_univ, iff_true, real_inner_smul_left] using
    integrable_exp_inner_uniformSphereMeasure (t • θ)

/-- The cumulant generating function of a linear observable under the uniform sphere law is
analytic on all of `ℝ`. -/
theorem analyticOnNhd_cgf_inner_uniformSphereMeasure (θ : E) :
    AnalyticOnNhd ℝ (cgf (fun x : sphere (0 : E) 1 ↦ ⟪θ, (x : E)⟫_ℝ) (uniformSphereMeasure E))
      univ := by
  simpa [integrableExpSet_inner_uniformSphereMeasure] using
    analyticOnNhd_cgf (X := fun x : sphere (0 : E) 1 ↦ ⟪θ, (x : E)⟫_ℝ) (μ := uniformSphereMeasure E)

end UniformSphere

end TauCeti.Probability

namespace LinearIsometryEquiv

open TauCeti TauCeti.Probability

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

/-- **Isometry invariance of the uniform sphere law.** A linear isometric equivalence, restricted
to the unit spheres, carries the uniform law on the sphere of `E` to the uniform law on the
sphere of `F`. With `F = E` this is invariance under orthogonal transformations. -/
theorem map_uniformSphereMeasure (f : E ≃ₗᵢ[ℝ] F) :
    (uniformSphereMeasure E).map (Subtype.map f fun x hx ↦ by simpa using hx) =
      uniformSphereMeasure F := by
  rw [uniformSphereMeasure_def, uniformSphereMeasure_def, Measure.map_smul, f.map_toSphere,
    f.measurePreserving.map_eq, toSphere_volume_apply_univ, toSphere_volume_apply_univ,
    f.toLinearEquiv.finrank_eq]
  exact (f.continuous.measurable.subtype_map _).aemeasurable

/-- **Change of variables on the sphere under a linear isometry.** Integrating `g ∘ f` against
the uniform law on the sphere of `E` is integrating `g` against the uniform law on the sphere
of `F`. No integrability or measurability of `g` is needed. -/
theorem integral_comp_uniformSphereMeasure {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : E ≃ₗᵢ[ℝ] F) (g : F → G) :
    ∫ x : sphere (0 : E) 1, g (f x) ∂uniformSphereMeasure E =
      ∫ y : sphere (0 : F) 1, g y ∂uniformSphereMeasure F := by
  let e : sphere (0 : E) 1 ≃ᵐ sphere (0 : F) 1 :=
    (f.toHomeomorph.subtype fun x ↦ by simp).toMeasurableEquiv
  -- The measurable equivalence `e` is `f` restricted to the spheres, by construction.
  have he : (⇑e : sphere (0 : E) 1 → sphere (0 : F) 1) =
      Subtype.map f fun x hx ↦ by simpa using hx := (rfl)
  rw [← f.map_uniformSphereMeasure, ← he, integral_map_equiv, he]
  simp only [Subtype.map_coe]

end LinearIsometryEquiv

namespace TauCeti.Probability

section Mean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The uniform law on the sphere has embedded mean zero. -/
theorem integral_coe_uniformSphereMeasure :
    ∫ x, (x : E) ∂uniformSphereMeasure E = 0 := by
  rw [uniformSphereMeasure_def, integral_smul_measure, Measure.integral_coe_toSphere, smul_zero]

end Mean

section Radial

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Polar factorization of a radial law.** If a measure has a density against Lebesgue measure
depending only on the norm, measurable or not, then the joint law of its direction and its radius is
the product of the uniform law on the sphere and the law of the radius. For a probability measure
this says that the direction is uniform on the sphere and independent of the radius; for a finite
measure the direction marginal is the uniform law scaled by the total mass. The assigned direction
`e` of the origin is irrelevant since the origin is a null set. -/
theorem map_sphereDirection_prod_norm_withDensity (e : sphere (0 : E) 1) (φ : ℝ → ℝ≥0∞) :
    ((volume : Measure E).withDensity fun x ↦ φ ‖x‖).map (fun x ↦ (sphereDirection e x, ‖x‖)) =
      (uniformSphereMeasure E).prod
        (((volume : Measure E).withDensity fun x ↦ φ ‖x‖).map (‖·‖)) := by
  have : Nontrivial E := ⟨⟨e, 0, ne_zero_of_mem_sphere one_ne_zero e⟩⟩
  set ν := (volume : Measure E).withDensity fun x ↦ φ ‖x‖
  set σ := (volume : Measure E).toSphere
  have hΦ : Measurable fun x : E ↦ (sphereDirection e x, ‖x‖) :=
    (measurable_sphereDirection e).prodMk measurable_norm
  -- In polar coordinates the joint law is the product of the surface measure and a radial measure.
  set ρ := ((Measure.volumeIoiPow (Module.finrank ℝ E - 1)).withDensity fun r ↦ φ r).map
    ((↑) : Ioi (0 : ℝ) → ℝ)
  have hjoint : ν.map (fun x ↦ (sphereDirection e x, ‖x‖)) = σ.prod ρ := by
    have hc : Measurable (Prod.map id (↑) : sphere (0 : E) 1 × Ioi (0 : ℝ) → _ × ℝ) :=
      measurable_id.prodMap measurable_subtypeVal
    ext s hs
    rw [← Measure.map_id (μ := σ), Measure.map_prod_map _ _ measurable_id measurable_subtypeVal,
      Measure.prod_withDensity_right_non_measurable, Measure.map_apply hc hs,
      withDensity_apply _ (hc hs), ← lintegral_indicator (hc hs), Measure.map_apply hΦ hs,
      withDensity_apply _ (hΦ hs), ← lintegral_indicator (hΦ hs),
      lintegral_eq_lintegral_prod_toSphere]
    refine lintegral_congr fun p ↦ ?_
    have hp : 0 < (p.2 : ℝ) := p.2.property
    have hnp := norm_smul_of_mem_sphere hp.le p.1
    exact indicator_eq_indicator (by
      rw [mem_preimage, mem_preimage, sphereDirection_smul_of_pos e hp, hnp]; rfl) (by rw [hnp])
  have hnorm : ν.map (‖·‖) = σ univ • ρ := by
    rw [← Measure.map_snd_prod, ← hjoint, Measure.map_map measurable_snd hΦ]
    rfl
  rw [hjoint, hnorm, uniformSphereMeasure_def, Measure.prod_smul_left, Measure.prod_smul_right,
    smul_smul, ENNReal.inv_mul_cancel (Measure.measure_univ_ne_zero.2 (Measure.toSphere_ne_zero _))
      (measure_ne_top _ _), one_smul]

/-- **The direction of a standard Gaussian vector is uniform and independent of its radius.**
The pair of the direction and the norm of a standard Gaussian vector has the product of the
uniform law on the sphere and the chi law with `d` degrees of freedom. -/
theorem stdGaussian_map_sphereDirection_prod_norm (e : sphere (0 : E) 1) :
    (stdGaussian E).map (fun x ↦ (sphereDirection e x, ‖x‖)) =
      (uniformSphereMeasure E).prod (chiMeasure (Module.finrank ℝ E) 1) := by
  set d := Module.finrank ℝ E
  set φ : ℝ → ℝ≥0∞ := fun r ↦
    ENNReal.ofReal ((2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-r ^ 2 / 2))
  have hG : stdGaussian E = (volume : Measure E).withDensity fun x ↦ φ ‖x‖ :=
    stdGaussian_eq_withDensity_norm E
  rw [← stdGaussian_map_norm E, hG]
  exact map_sphereDirection_prod_norm_withDensity e φ

/-- **The direction of a standard Gaussian vector is uniform on the sphere.** -/
theorem stdGaussian_map_sphereDirection (e : sphere (0 : E) 1) :
    (stdGaussian E).map (sphereDirection e) = uniformSphereMeasure E := by
  have := isProbabilityMeasure_chiMeasure (Nat.cast_nonneg (Module.finrank ℝ E)) one_pos
  have h := congrArg (Measure.map Prod.fst) (stdGaussian_map_sphereDirection_prod_norm e)
  rwa [Measure.map_map measurable_fst
    ((measurable_sphereDirection e).prodMk measurable_norm), Measure.map_fst_prod,
    measure_univ, one_smul] at h

/-- If a positively `1`-homogeneous map is a.e. strongly measurable for the standard Gaussian, then
its restriction to the unit sphere is a.e. strongly measurable for the uniform law. In dimension
zero the uniform law is zero. -/
theorem _root_.MeasureTheory.AEStronglyMeasurable.uniformSphereMeasure_of_posHomog
    {G : Type*} [TopologicalSpace G] [MulAction ℝ G] [ContinuousConstSMul ℝ G] {f : E → G}
    (hf : AEStronglyMeasurable f (stdGaussian E))
    (hf_homog : ∀ {r : ℝ}, 0 < r → ∀ x : E, f (r • x) = r • f x) :
    AEStronglyMeasurable (fun u : sphere (0 : E) 1 ↦ f u) (uniformSphereMeasure E) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · rw [uniformSphereMeasure_of_subsingleton]
    exact aestronglyMeasurable_zero_measure _
  have hd : (0 : ℝ) < Module.finrank ℝ E := Nat.cast_pos.2 Module.finrank_pos
  have : IsProbabilityMeasure (chiMeasure (Module.finrank ℝ E) 1) :=
    isProbabilityMeasure_chiMeasure hd.le one_pos
  obtain ⟨e⟩ : Nonempty (sphere (0 : E) 1) :=
    (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  have hmap : ((uniformSphereMeasure E).prod (chiMeasure (Module.finrank ℝ E) 1)).map
      (fun z ↦ z.2 • (z.1 : E)) = stdGaussian E := by
    rw [← stdGaussian_map_sphereDirection_prod_norm e, Measure.map_map (by fun_prop)
      ((measurable_sphereDirection e).prodMk measurable_norm)]
    simp [Function.comp_def, norm_smul_sphereDirection]
  -- By polar factorization, `f` is a.e. strongly measurable on almost every sphere around the
  -- origin, and homogeneity moves one such sphere to the unit sphere.
  rw [← hmap] at hf
  have hslice := (hf.comp_measurable (by fun_prop)).prodMk_right
  obtain ⟨r, hr, hr0⟩ := (hslice.and (ae_pos_chiMeasure hd)).exists
  refine (hr.const_smul r⁻¹).congr (.of_forall fun u ↦ ?_)
  simp [hf_homog hr0, hr0.ne']

/-- **The standard Gaussian measure of a cone.** In a nontrivial space, a measurable set `s`
closed under multiplication by positive scalars has standard Gaussian measure equal to the
uniform measure of its trace on the unit sphere. -/
theorem stdGaussian_eq_uniformSphereMeasure_of_smul_mem [Nontrivial E] {s : Set E}
    (hs : MeasurableSet s) (hsmul : ∀ x ∈ s, ∀ c : ℝ, 0 < c → c • x ∈ s) :
    stdGaussian E s = uniformSphereMeasure E ((↑) ⁻¹' s) := by
  obtain ⟨e⟩ : Nonempty (sphere (0 : E) 1) :=
    (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  have h₀ : stdGaussian E {0} = 0 := by
    rw [stdGaussian_eq_withDensity_norm E]
    exact withDensity_absolutelyContinuous _ _ (measure_singleton 0)
  -- Away from the origin, `x` lies in the cone exactly when its direction does.
  have hpre : sphereDirection e ⁻¹' ((↑) ⁻¹' s) \ {0} = s \ {0} := by
    ext x
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
    have hdir : (sphereDirection e x : E) = ‖x‖⁻¹ • x :=
      ((inv_smul_eq_iff₀ hx'.ne').2 (norm_smul_sphereDirection e x).symm).symm
    simp only [mem_sdiff, mem_preimage, mem_singleton_iff, hx, not_false_eq_true, and_true, hdir]
    exact ⟨fun h ↦ by simpa [smul_smul, hx'.ne'] using hsmul _ h ‖x‖ hx',
      fun h ↦ hsmul x h _ (inv_pos.2 hx')⟩
  calc stdGaussian E s = stdGaussian E (sphereDirection e ⁻¹' ((↑) ⁻¹' s)) := by
        rw [← measure_sdiff_null h₀, ← hpre, measure_sdiff_null h₀]
    _ = uniformSphereMeasure E ((↑) ⁻¹' s) := by
        rw [← Measure.map_apply (measurable_sphereDirection e)
          (hs.preimage measurable_subtypeVal), stdGaussian_map_sphereDirection]

end Radial

end TauCeti.Probability

namespace ProbabilityTheory

open TauCeti TauCeti.Probability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → E}

/-- The direction of a random vector with standard Gaussian law is uniform on the sphere. -/
theorem HasLaw.sphereDirection_stdGaussian (hX : HasLaw X (stdGaussian E) P)
    (e : sphere (0 : E) 1) :
    HasLaw (fun ω ↦ sphereDirection e (X ω)) (uniformSphereMeasure E) P :=
  HasLaw.comp ⟨(measurable_sphereDirection e).aemeasurable, stdGaussian_map_sphereDirection e⟩ hX

/-- The direction of a random vector with standard Gaussian law is independent of its norm. -/
theorem HasLaw.indepFun_sphereDirection_norm_stdGaussian (hX : HasLaw X (stdGaussian E) P)
    (e : sphere (0 : E) 1) :
    IndepFun (fun ω ↦ sphereDirection e (X ω)) (fun ω ↦ ‖X ω‖) P := by
  have := hX.isProbabilityMeasure
  refine (indepFun_iff_hasLaw_prodMk_prod (hX.sphereDirection_stdGaussian e)
    hX.norm_stdGaussian).2 ?_
  exact HasLaw.comp ⟨((measurable_sphereDirection e).prodMk measurable_norm).aemeasurable,
    stdGaussian_map_sphereDirection_prod_norm e⟩ hX

end ProbabilityTheory

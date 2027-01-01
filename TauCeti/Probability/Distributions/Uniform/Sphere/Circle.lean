/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Group.Circle
public import Mathlib.MeasureTheory.Integral.CircleAverage
public import TauCeti.Geometry.Euclidean.Circle
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import Mathlib.Analysis.Complex.Isometry
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Uniform angles and uniform planar directions

The cosine-sine parametrization `circleSphereHomeomorph` identifies the additive circle
with the unit sphere in the Euclidean plane. It carries normalized Haar measure to
`uniformSphereMeasure`, so a uniform angle gives exactly a uniform planar direction.
The intermediate complex-circle identity follows from uniqueness of Haar probability
and the rotation invariance of the uniform sphere law.

Consequently, spherical averages against `uniformSphereMeasure ℂ` equal normalized angular
integrals over any period `[a, a + 2 * π]`
(`TauCeti.Probability.integral_uniformSphereMeasure_complex`), Mathlib's `Real.circleAverage f 0 1`
(`TauCeti.Probability.integral_uniformSphereMeasure_complex_eq_circleAverage`), and for even
functions on `S¹` the half-period average over `[a, a + π]`
(`TauCeti.Probability.integral_uniformSphereMeasure_complex_of_even`). Transport via
`Complex.isometryOfOrthonormal` gives the same angular formula in any two-dimensional real inner
product space with an orthonormal basis
(`TauCeti.Probability.integral_uniformSphereMeasure_orthonormalBasis`) and in
`EuclideanSpace ℝ (Fin 2)` (`TauCeti.Probability.integral_uniformSphereMeasure_fin_two`).

The construction uses Mathlib's `AddCircle.homeomorphCircle'`, the real orthonormal basis
`Complex.orthonormalBasisOneI`, and `LinearIsometryEquiv.map_uniformSphereMeasure`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Set Real AddCircle
open scoped EuclideanSpace InnerProductSpace

namespace TauCeti.Probability

local instance factTwoPiPosUniformCircle : Fact (0 < 2 * π) := ⟨two_pi_pos⟩

/-- On the complex unit circle, the uniform sphere law is multiplicative Haar measure. -/
instance isHaarMeasure_uniformSphereMeasure_complex :
    Measure.IsHaarMeasure (uniformSphereMeasure ℂ) := by
  have : Measure.IsMulLeftInvariant (uniformSphereMeasure ℂ) := ⟨fun z ↦ by
    have h := (rotation z).map_uniformSphereMeasure
    convert h using 1
    exact congrArg (fun f : sphere (0 : ℂ) 1 → sphere (0 : ℂ) 1 ↦
      (uniformSphereMeasure ℂ).map f) (funext fun x ↦ Subtype.ext (rotation_apply z x).symm)⟩
  exact Measure.isHaarMeasure_of_isCompact_nonempty_interior _ univ isCompact_univ
    (by simp) (by simp) (by simp)

/-- Exponentiating a uniform angle gives the normalized surface law on the complex circle. -/
theorem map_homeomorphCircle'_haarAddCircle :
    haarAddCircle.map (AddCircle.homeomorphCircle' : AddCircle (2 * π) → sphere (0 : ℂ) 1) =
      uniformSphereMeasure ℂ := by
  let h : AddCircle (2 * π) ≃ₜ sphere (0 : ℂ) 1 := AddCircle.homeomorphCircle'
  let ν := (uniformSphereMeasure ℂ).map h.symm
  have hadd (a b : AddCircle (2 * π)) : h (a + b) = h a * h b :=
    Real.Angle.toCircle_add a b
  have : IsProbabilityMeasure ν := inferInstance
  have : Measure.IsAddLeftInvariant ν := ⟨fun a ↦ by
    have heq : (a + ·) ∘ h.symm = h.symm ∘ (h a * ·) := by
      funext z
      apply h.injective
      simp only [Function.comp_apply, hadd, h.apply_symm_apply]
    dsimp only [ν]
    rw [Measure.map_map (measurable_const_add a) h.symm.measurable, heq,
      ← Measure.map_map h.symm.measurable (measurable_const_mul (h a)), map_mul_left_eq_self]⟩
  have : Measure.IsAddHaarMeasure ν :=
    Measure.isAddHaarMeasure_of_isCompact_nonempty_interior _ univ isCompact_univ
      (by simp) (by simp) (by simp)
  have hν : ν = haarAddCircle := Measure.isAddHaarMeasure_eq_of_isProbabilityMeasure _ _
  rw [← hν]
  exact MeasurableEquiv.map_map_symm h.toMeasurableEquiv

/-- The cosine-sine map carries Haar probability to the uniform planar sphere law. -/
theorem map_circleSphereHomeomorph_haarAddCircle :
    haarAddCircle.map circleSphereHomeomorph = uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)) := by
  let h : AddCircle (2 * π) ≃ₜ sphere (0 : ℂ) 1 := AddCircle.homeomorphCircle'
  let g : sphere (0 : ℂ) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    EuclideanSpace.sphereHomeomorphCircle.symm
  have hfun : (circleSphereHomeomorph : AddCircle (2 * π) →
      sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) = g ∘ h := by
    funext t
    apply Subtype.ext
    exact (coe_circleSphereHomeomorph t).trans
      (EuclideanSpace.coe_sphereHomeomorphCircle_symm_apply (h t)).symm
  rw [hfun, ← Measure.map_map g.measurable h.measurable]
  have hh : haarAddCircle.map h = uniformSphereMeasure ℂ := map_homeomorphCircle'_haarAddCircle
  rw [hh]
  convert Complex.orthonormalBasisOneI.repr.map_uniformSphereMeasure using 1
  congr 1
  funext x
  exact Subtype.ext (EuclideanSpace.coe_sphereHomeomorphCircle_symm_apply x)

/-- **Spherical average on the complex unit circle.** For any normed space `G`, any function
`f : ℂ → G`, and any base angle `a : ℝ`, the average of `f` against `uniformSphereMeasure ℂ` is
the normalized angular integral over `[a, a + 2 * π]`. No measurability or integrability
hypothesis is needed on `f`. -/
theorem integral_uniformSphereMeasure_complex {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : ℂ → G) (a : ℝ) :
    ∫ u : sphere (0 : ℂ) 1, f u ∂uniformSphereMeasure ℂ =
      (2 * π)⁻¹ • ∫ θ in a..a + 2 * π, f (Complex.exp (θ * Complex.I)) := by
  let h : AddCircle (2 * π) ≃ₜ sphere (0 : ℂ) 1 := AddCircle.homeomorphCircle'
  have hh : haarAddCircle.map h = uniformSphereMeasure ℂ := map_homeomorphCircle'_haarAddCircle
  rw [← hh]
  change ∫ u, f u ∂haarAddCircle.map h.toMeasurableEquiv = _
  rw [integral_map_equiv h.toMeasurableEquiv, AddCircle.integral_haarAddCircle,
    ← AddCircle.intervalIntegral_preimage (2 * π) a]
  congr 1

/-- The uniform spherical average of a function `f : ℂ → G` over the complex unit circle equals
Mathlib's `Real.circleAverage f 0 1`. -/
theorem integral_uniformSphereMeasure_complex_eq_circleAverage {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] (f : ℂ → G) :
    ∫ u : sphere (0 : ℂ) 1, f u ∂uniformSphereMeasure ℂ = Real.circleAverage f 0 1 := by
  rw [integral_uniformSphereMeasure_complex f 0, zero_add, Real.circleAverage_def]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  simp [circleMap]

/-- **Half-period spherical average for even functions on `S¹`.** If `f : ℂ → G` is even on the unit
circle, then its average against `uniformSphereMeasure ℂ` is the normalized angular integral over
any half-period `[a, a + π]`. -/
theorem integral_uniformSphereMeasure_complex_of_even {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {f : ℂ → G} (hf : ∀ z ∈ sphere (0 : ℂ) 1, f (-z) = f z) (a : ℝ) :
    ∫ u : sphere (0 : ℂ) 1, f u ∂uniformSphereMeasure ℂ =
      π⁻¹ • ∫ θ in a..a + π, f (Complex.exp (θ * Complex.I)) := by
  have hper : Function.Periodic (fun θ : ℝ ↦ f (Complex.exp (θ * Complex.I))) π := fun θ ↦ by
    have hmem : Complex.exp (θ * Complex.I) ∈ sphere (0 : ℂ) 1 := by
      simp [Complex.norm_exp_ofReal_mul_I]
    have hexp : Complex.exp (((θ + π : ℝ) : ℂ) * Complex.I) = -Complex.exp (θ * Complex.I) := by
      rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
    exact (congrArg f hexp).trans (hf _ hmem)
  have h2 := hper.intervalIntegral_add_zsmul_eq' 2 a
  rw [zsmul_eq_mul, ← Int.cast_smul_eq_zsmul ℝ, Int.cast_ofNat] at h2
  rw [integral_uniformSphereMeasure_complex f a, h2, smul_smul]
  congr 1
  field_simp [pi_ne_zero]

/-- **Spherical average in any two-dimensional Euclidean plane.** Given an orthonormal basis `b`
of a two-dimensional real inner product space `E`, the average of `f : E → G` against
`uniformSphereMeasure E` is the angular integral over `[a, a + 2 * π]` along
`θ ↦ cos θ • b 0 + sin θ • b 1`. -/
theorem integral_uniformSphereMeasure_orthonormalBasis {E G : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (b : OrthonormalBasis (Fin 2) ℝ E) (f : E → G)
    (a : ℝ) :
    ∫ u : sphere (0 : E) 1, f u ∂uniformSphereMeasure E =
      (2 * π)⁻¹ • ∫ θ in a..a + 2 * π, f (cos θ • b 0 + sin θ • b 1) := by
  let Φ : ℂ ≃ₗᵢ[ℝ] E := Complex.isometryOfOrthonormal b
  rw [← Φ.integral_comp_uniformSphereMeasure f,
    integral_uniformSphereMeasure_complex (fun z ↦ f (Φ z)) a]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  simp only [Φ, Complex.isometryOfOrthonormal_apply, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]

/-- **Spherical average in `ℝ²`.** The average of `f : EuclideanSpace ℝ (Fin 2) → G` against
`uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))` is the normalized angular integral along
`θ ↦ !₂[cos θ, sin θ]` over `[a, a + 2 * π]`. -/
theorem integral_uniformSphereMeasure_fin_two {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : EuclideanSpace ℝ (Fin 2) → G) (a : ℝ) :
    ∫ u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, f u
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)) =
      (2 * π)⁻¹ • ∫ θ in a..a + 2 * π, f !₂[cos θ, sin θ] := by
  rw [integral_uniformSphereMeasure_orthonormalBasis (EuclideanSpace.basisFun (Fin 2) ℝ) f a]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  congr 1
  ext i
  fin_cases i <;> simp

end TauCeti.Probability

namespace ProbabilityTheory

open TauCeti TauCeti.Probability

local instance factTwoPiPosUniformCircle : Fact (0 < 2 * π) := ⟨two_pi_pos⟩

/-- A uniform random angle gives a uniform planar unit vector under cosine and sine. -/
theorem HasLaw.circleSphereHomeomorph_haarAddCircle {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → AddCircle (2 * π)} (hX : HasLaw X haarAddCircle P) :
    HasLaw (fun ω ↦ circleSphereHomeomorph (X ω))
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))) P := by
  rw [← map_circleSphereHomeomorph_haarAddCircle]
  exact (hasLaw_map circleSphereHomeomorph.measurable.aemeasurable).comp hX

end ProbabilityTheory

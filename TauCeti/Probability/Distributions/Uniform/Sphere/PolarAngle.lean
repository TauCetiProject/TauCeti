/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate
import TauCeti.Probability.Distributions.Beta.Symmetric

/-!
# The polar-angle density of the uniform sphere law

On any real inner product space of dimension `n ≥ 2`, the inner product `⟪η, x⟫` of a uniform
point `x` with a unit vector `η` has the density `c_n (1 - t²)^{(n-3)/2}` on `(-1, 1)`, with
`c_n = Γ(n/2) / (√π Γ((n - 1)/2))` (`TauCeti.Probability.polarConstant`).

## Main results

* `TauCeti.Probability.polarConstant_pos`: `c_n > 0` for `n ≥ 2`.
* `TauCeti.Probability.integral_inner_uniformSphereMeasure`: the polar-angle density,
  `∫ f(⟪η, x⟫) dσ(x) = c_n • ∫_{-1}^{1} (1 - t²)^{(n-3)/2} • f(t) dt`.

## References

* N. Ja. Vilenkin and A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 2,
  Kluwer, 1993, §9.1.9, p. 22.
* A. Wawrzyńczyk, *Group Representations and Special Functions*, Reidel, 1984, (9.1.3), p. 323.

The polar-angle density is adapted from lean-SFVK (https://github.com/bjbraams/lean-SFVK),
`SFVK/Spheres/SphereMeasure.lean`; `polarConstant` and `polarConstant_three` are adapted from
`SFVK/Spheres/Basic/Sphere.lean` of lean-SFVK.
-/

public section

noncomputable section

open MeasureTheory Metric Set
open scoped InnerProductSpace Real

namespace TauCeti.Probability

/-- The constant `c_n = Γ(n/2) / (√π Γ((n - 1)/2))` of the density `c_n (1 - t²)^{(n-3)/2}` of
`⟪η, x⟫` for a uniform point `x` of `S^{n-1}` and a unit vector `η`. -/
def polarConstant (n : ℕ) : ℝ := Real.Gamma ((n : ℝ) / 2) / (√π * Real.Gamma (((n : ℝ) - 1) / 2))

/-- The defining formula of `polarConstant`. -/
theorem polarConstant_def (n : ℕ) :
    polarConstant n = Real.Gamma ((n : ℝ) / 2) / (√π * Real.Gamma (((n : ℝ) - 1) / 2)) :=
  (rfl)

/-- `c_n` is the reciprocal of the Beta function `B(1/2, (n - 1)/2)`. -/
theorem polarConstant_eq_inv_beta (n : ℕ) :
    polarConstant n = (ProbabilityTheory.beta (1 / 2) (((n : ℝ) - 1) / 2))⁻¹ := by
  rw [polarConstant_def, ProbabilityTheory.beta, Real.Gamma_one_half_eq, inv_div]
  congr 2
  ring

/-- `c_n` is positive for `n ≥ 2`. -/
theorem polarConstant_pos {n : ℕ} (hn : 2 ≤ n) : 0 < polarConstant n := by
  have : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rw [polarConstant_eq_inv_beta]
  exact inv_pos.mpr (ProbabilityTheory.beta_pos one_half_pos (by linarith))

/-- `c_2 = 1/π`: the inner product with a fixed unit vector of a uniform point of the circle has
the arcsine density `1 / (π √(1 - t²))`. -/
@[simp]
theorem polarConstant_two : polarConstant 2 = π⁻¹ := by
  rw [polarConstant_def]
  push_cast
  norm_num [Real.Gamma_one_half_eq, ← sq, Real.pi_pos.le]

/-- `c_3 = 1/2`: by Archimedes, the inner product with a fixed unit vector of a uniform point of
`S²` is uniform on `(-1, 1)`. -/
@[simp]
theorem polarConstant_three : polarConstant 3 = 2⁻¹ := by
  have : √π ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  have h : (3 : ℝ) / 2 = 1 / 2 + 1 := by norm_num
  rw [polarConstant_def]
  push_cast
  rw [h, Real.Gamma_add_one (by norm_num)]
  norm_num [Real.Gamma_one_half_eq]
  field_simp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **The polar-angle density.** For a real inner product space of dimension `n ≥ 2`, a unit
vector `η` and `f` valued in a real normed space and a.e.-strongly measurable on `(-1, 1)`,
`∫ f(⟪η, x⟫) dσ(x) = c_n • ∫_{-1}^{1} (1 - t²)^{(n-3)/2} • f(t) dt`, where `σ` is the uniform
law on the unit sphere (Vilenkin–Klimyk, §9.1.9). -/
theorem integral_inner_uniformSphereMeasure (hn : 2 ≤ Module.finrank ℝ E) {η : E} (hη : ‖η‖ = 1)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} (hf : AEStronglyMeasurable f (volume.restrict (Ioo (-1) 1))) :
    ∫ x : sphere (0 : E) 1, f ⟪η, (x : E)⟫_ℝ ∂uniformSphereMeasure E =
      polarConstant (Module.finrank ℝ E) •
        ∫ t in Ioo (-1 : ℝ) 1, (1 - t ^ 2) ^ (((Module.finrank ℝ E : ℝ) - 3) / 2) • f t := by
  set n := Module.finrank ℝ E
  set a : ℝ := ((n : ℝ) - 1) / 2
  let W (t : ℝ) := (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2)
  let d := (Ioo (-1 : ℝ) 1).indicator fun t ↦
    ENNReal.ofReal (W t / ProbabilityTheory.beta (1 / 2) a)
  have hshape : a - 1 = ((n : ℝ) - 3) / 2 := by ring
  -- the law of `⟪η, x⟫` has the density `d`
  have hmap : (uniformSphereMeasure E).map (fun x : sphere (0 : E) 1 ↦ ⟪η, (x : E)⟫_ℝ) =
      volume.withDensity d := by
    rw [map_inner_uniformSphereMeasure hn η, hη]
    simp only [one_mul]
    rw [TauCeti.Probability.betaMeasure_map_centered_eq_withDensity, hshape]
  have hmeas : Measurable fun x : sphere (0 : E) 1 ↦ ⟪η, (x : E)⟫_ℝ :=
    (continuous_const.inner continuous_subtypeVal).measurable
  have hd : Measurable d := by
    refine Measurable.indicator ?_ measurableSet_Ioo
    fun_prop
  have hac : volume.withDensity d ≪ volume.restrict (Ioo (-1 : ℝ) 1) := by
    rw [withDensity_indicator measurableSet_Ioo]
    exact withDensity_absolutelyContinuous _ _
  have hfinite : ∀ᵐ t ∂(volume : Measure ℝ), d t < ⊤ :=
    Filter.Eventually.of_forall fun t ↦ by by_cases ht : t ∈ Ioo (-1 : ℝ) 1 <;> simp [d, ht]
  have hβ : 0 < ProbabilityTheory.beta (1 / 2) a := by
    have := polarConstant_pos hn
    rwa [polarConstant_eq_inv_beta, inv_pos] at this
  calc
    _ = ∫ t, f t ∂volume.withDensity d := by
      rw [← hmap]
      exact (integral_map hmeas.aemeasurable (hmap ▸ hf.mono_ac hac)).symm
    _ = ∫ t, (Ioo (-1 : ℝ) 1).indicator
          (fun t ↦ (ProbabilityTheory.beta (1 / 2) a)⁻¹ • (W t • f t)) t := by
      rw [integral_withDensity_eq_integral_toReal_smul hd hfinite]
      refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
      by_cases ht : t ∈ Ioo (-1 : ℝ) 1
      · have hbase : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
        simp only [d]
        rw [indicator_of_mem ht, indicator_of_mem ht,
          ENNReal.toReal_ofReal (div_nonneg (Real.rpow_nonneg hbase _) hβ.le),
          smul_smul, div_eq_mul_inv, mul_comm]
      · simp [d, ht]
    _ = _ := by
      rw [integral_indicator measurableSet_Ioo, integral_smul, polarConstant_eq_inv_beta]

end TauCeti.Probability

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomSums.CoefficientLaw
import Mathlib.Probability.ProductMeasure
import TauCeti.MeasureTheory.Function.LpSeminorm.SMul

/-!
# Random norms of Gaussian sums over product index sets

For independent standard Gaussian coefficients `g_{ij}`, the row sums `∑ j, a j * g_{ij}` are
independent and each has the law of a single coefficient multiplied by the Euclidean norm of `a`
(`MeasureTheory.Measure.IsStandardGaussianLaw.map_pi_sum_mul`). Consequently the random norm of
the array `a j • x i` indexed by `ι × κ` is the Euclidean norm of `a` times the random norm of
`x`. This separation of the two indices is special to Gaussian coefficients. For instance, it
compares the type and cotype constants of two spaces through rank-one operator families.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §8.6.a, proof of 8.6.3, pp. 236–237.
-/

public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace MeasureTheory.Measure

variable {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] {ν : Measure 𝕜}

/-- For independent standard Gaussian coefficients indexed by `ι × κ`, the random norm of the
array `a j • x i` is the Euclidean norm of `a` times the random norm of `x`, at every moment. -/
theorem IsStandardGaussianLaw.lawNorm_prod_smul {ι κ E : Type*} [Fintype ι] [Fintype κ]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] (hν : IsStandardGaussianLaw ν) (s : ℝ≥0∞)
    (x : ι → E) (a : κ → 𝕜) :
    lawNorm ν s (fun ij : ι × κ ↦ a ij.2 • x ij.1) =
      ENNReal.ofReal ‖WithLp.toLp 2 a‖ * lawNorm ν s x := by
  have := hν.isProbabilityMeasure
  set c : 𝕜 := (‖WithLp.toLp 2 a‖ : 𝕜)
  let Φ : (ι → 𝕜) → E := fun w ↦ ∑ i, w i • x i
  let R : (ι → κ → 𝕜) → ι → 𝕜 := fun w i ↦ ∑ j, a j * w i j
  have hΦ : Continuous Φ := by fun_prop
  -- The random sum is `Φ` applied to the row sums `R` of the curried coefficients.
  have hsum : (fun z : ι × κ → 𝕜 ↦ ∑ ij, z ij • a ij.2 • x ij.1) =
      Φ ∘ R ∘ MeasurableEquiv.curry ι κ 𝕜 := by
    funext z
    simp [Φ, R, Fintype.sum_prod_type, Finset.sum_smul, smul_smul, mul_comm]
  have hcurry : (Measure.pi fun _ : ι × κ ↦ ν).map (MeasurableEquiv.curry ι κ 𝕜) =
      Measure.pi fun _ : ι ↦ Measure.pi fun _ : κ ↦ ν := by
    simpa only [Measure.infinitePi_eq_pi] using
      Measure.infinitePi_map_curry (fun (_ : ι) (_ : κ) ↦ ν)
  -- The row sums are independent, each with the law of `c` times one coefficient.
  have hR : (Measure.pi fun _ : ι ↦ Measure.pi fun _ : κ ↦ ν).map R =
      (Measure.pi fun _ : ι ↦ ν).map fun w i ↦ c * w i := by
    have h1 := Measure.pi_map_pi (μ := fun _ : ι ↦ Measure.pi fun _ : κ ↦ ν)
      (f := fun (_ : ι) (v : κ → 𝕜) ↦ ∑ j, a j * v j) fun _ ↦
        (Continuous.measurable (by fun_prop)).aemeasurable
    have h2 := Measure.pi_map_pi (μ := fun _ : ι ↦ ν) (f := fun (_ : ι) (w : 𝕜) ↦ c * w)
      fun _ ↦ by fun_prop
    rw [hν.map_pi_sum_mul] at h1
    exact h1.trans h2.symm
  -- Transport the coefficients along `R ∘ curry`, then pull out the scalar `c`.
  have hmap : (Measure.pi fun _ : ι × κ ↦ ν).map (R ∘ MeasurableEquiv.curry ι κ 𝕜) =
      (Measure.pi fun _ : ι ↦ ν).map fun w i ↦ c * w i := by
    rw [← Measure.map_map (by fun_prop) (by fun_prop), hcurry, hR]
  have hc : Measurable fun (w : ι → 𝕜) i ↦ c * w i := Continuous.measurable (by fun_prop)
  have hscale : Φ ∘ (fun w i ↦ c * w i) = c • Φ := by
    funext w
    simp [Φ, Finset.smul_sum, smul_smul]
  calc lawNorm ν s (fun ij : ι × κ ↦ a ij.2 • x ij.1)
      = eLpNorm Φ s ((Measure.pi fun _ : ι × κ ↦ ν).map (R ∘ MeasurableEquiv.curry ι κ 𝕜)) := by
        rw [lawNorm_def, hsum, eLpNorm_map_measure hΦ.aestronglyMeasurable (by fun_prop)]
    _ = eLpNorm (c • Φ) s (Measure.pi fun _ : ι ↦ ν) := by
        rw [hmap, eLpNorm_map_measure hΦ.aestronglyMeasurable hc.aemeasurable, hscale]
    _ = ENNReal.ofReal ‖WithLp.toLp 2 a‖ * lawNorm ν s x := by
        rw [eLpNorm_const_smul', lawNorm_def]
        simp [c, Φ]

end MeasureTheory.Measure

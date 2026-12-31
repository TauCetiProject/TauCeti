/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Card
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.RandomPolynomial.ZeroGram
import TauCeti.MeasureTheory.Measure.Haar.EuclideanSpace
import TauCeti.Probability.RandomPolynomial.CommonZeros

/-!
# The Edelman–Kostlan formula

Let `a` be a centred Gaussian vector with covariance matrix `S`, and let `φ i` be differentiable
real functions. The mean number of zeros of the random linear combination `t ↦ ∑ i, a i * φ i t` in
a Borel set `B` on which its variance `q(v,v)` is positive is the integral over `B` of the zero
intensity

`Matrix.zeroIntensity S φ t = (q(v,v) q(w,w) - q(v,w)²)^{1/2} / (π q(v,v))`,

where `v` and `w` are the vectors of values and of derivatives at `t` and `q(x,y) = x ⬝ᵥ S *ᵥ y`.
The number of zeros is counted without multiplicity.

This is the case of one function of one variable of the formula for the common zeros of a system,
`Matrix.PosSemidef.lintegral_encard_commonZeros_eq`. It needs no regularity beyond
differentiability, and `S` may be singular.

## Main results

* `TauCeti.lintegral_encard_zeros_eq`: the Edelman–Kostlan formula.
* `Matrix.PosSemidef.lintegral_encard_zeros_eq_setLIntegral_speed`: its geometric form, in which
  the mean number of zeros is `1/π` times the integral of the speed of the curve `v / |v|` on the
  unit sphere of `q`.

## References

* A. Edelman and E. Kostlan, *How many zeros of a random polynomial are real?*, Bull. Amer. Math.
  Soc. 32 (1995), 1–37, Theorem 3.1. The proof there is by integral geometry.
-/

public section

open Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace TauCeti

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [Fintype ι] [DecidableEq ι]
  {S : Matrix ι ι ℝ} {a : Ω → EuclideanSpace ℝ ι}

/-- **The Edelman–Kostlan formula.** Let `a` be a centred Gaussian coefficient vector with
covariance `S`, which may be singular, and let the functions `φ i` be differentiable on the open set
`U`. If the variance `q(v(t), v(t))` of `∑ i, a i * φ i t` is positive at every point of the Borel
set `B ⊆ U`, then the expected number of zeros in `B` of `t ↦ ∑ i, a i * φ i t` is the integral over
`B` of the zero intensity `Matrix.zeroIntensity S φ`. Both sides may be infinite.

The variance is positive wherever the Gram expression `Matrix.zeroGram S φ` is, by
`Matrix.PosSemidef.dotProduct_mulVec_pos_of_zeroGram_pos`. The hypothesis cannot be dropped: a point
of `B` where all `φ i` vanish is a zero for every value of `a`, but it does not contribute to the
integral. -/
theorem lintegral_encard_zeros_eq (hS : S.PosSemidef)
    (ha : HasLaw a (multivariateGaussian 0 S) P) {φ : ι → ℝ → ℝ} {U B : Set ℝ} (hU : IsOpen U)
    (hφ : ∀ i, DifferentiableOn ℝ (φ i) U) (hB : MeasurableSet B) (hBU : B ⊆ U)
    (hq : ∀ t ∈ B, 0 < (φ · t) ⬝ᵥ S *ᵥ (φ · t)) :
    ∫⁻ ω, {t ∈ B | ∑ i, a ω i * φ i t = 0}.encard ∂P =
      ∫⁻ t in B, ENNReal.ofReal (S.zeroIntensity φ t) := by
  have := ha.hasGaussianLaw.isProbabilityMeasure
  -- the coordinate identifies `ℝ¹` with `ℝ`
  let e : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] ℝ := PiLp.equivOfUnique 2 ℝ fun _ : Fin 1 ↦ ℝ
  have he_apply (x : EuclideanSpace ℝ (Fin 1)) : e x = x default := PiLp.equivOfUnique_apply ..
  have he : MeasurePreserving e := by
    have he_coe : ⇑e = EuclideanSpace.proj (𝕜 := ℝ) (default : Fin 1) := by
      ext x
      rw [he_apply, EuclideanSpace.coe_proj]
    rw [he_coe]
    exact volume_preserving_euclideanSpace_proj default
  have h := hS.lintegral_encard_commonZeros_eq (A := fun _ : Fin 1 ↦ a) (fun _ ↦ ha)
    .of_subsingleton (φ := fun i x ↦ φ i (e x)) (hU.preimage e.continuous)
    (fun i ↦ (hφ i).comp e.differentiable.differentiableOn (mapsTo_preimage e U))
    (e.continuous.measurable hB) (preimage_mono hBU) fun t ht ↦ hq (e t) ht
  have hcount (ω : Ω) :
      {t ∈ e ⁻¹' B | ∀ _ : Fin 1, ∑ i, a ω i * φ i (e t) = 0}.encard =
        {t ∈ B | ∑ i, a ω i * φ i t = 0}.encard := by
    rw [← encard_preimage_of_bijective e.bijective]
    simp
  simp_rw [hcount] at h
  rw [h, ← he.setLIntegral_comp_preimage_emb e.toHomeomorph.measurableEmbedding]
  simp only [he_apply]
  exact lintegral_congr fun t ↦ congrArg _ (hS.commonZeroIntensity_comp_apply_default φ t)

/-- **The Edelman–Kostlan formula, geometric form.** Under the hypotheses of
`TauCeti.lintegral_encard_zeros_eq`, the expected number of zeros in `B` of `t ↦ ∑ i, a i * φ i t`
is `1/π` times the integral over `B` of the speed of the curve `v / |v|` on the unit sphere of the
form `q(x, y) = x ⬝ᵥ S *ᵥ y`, where `v(t) = (φ i t)ᵢ` and `|x| = √(q(x, x))`. -/
theorem _root_.Matrix.PosSemidef.lintegral_encard_zeros_eq_setLIntegral_speed (hS : S.PosSemidef)
    (ha : HasLaw a (multivariateGaussian 0 S) P) {φ : ι → ℝ → ℝ} {U B : Set ℝ} (hU : IsOpen U)
    (hφ : ∀ i, DifferentiableOn ℝ (φ i) U) (hB : MeasurableSet B) (hBU : B ⊆ U)
    (hq : ∀ t ∈ B, 0 < (φ · t) ⬝ᵥ S *ᵥ (φ · t)) :
    ∫⁻ ω, {t ∈ B | ∑ i, a ω i * φ i t = 0}.encard ∂P =
      ∫⁻ t in B, ENNReal.ofReal
        (√((fun i ↦ deriv (fun s ↦ (√((φ · s) ⬝ᵥ S *ᵥ (φ · s)))⁻¹ * φ i s) t) ⬝ᵥ
          S *ᵥ (fun i ↦ deriv (fun s ↦ (√((φ · s) ⬝ᵥ S *ᵥ (φ · s)))⁻¹ * φ i s) t)) / Real.pi) := by
  rw [lintegral_encard_zeros_eq hS ha hU hφ hB hBU hq]
  exact setLIntegral_congr_fun hB fun t ht ↦ by
    rw [hS.isHermitian.zeroIntensity_eq_sqrt_deriv_normalized_div_pi
      (fun i ↦ (hφ i).differentiableAt (hU.mem_nhds (hBU ht))) (hq t ht)]

end TauCeti

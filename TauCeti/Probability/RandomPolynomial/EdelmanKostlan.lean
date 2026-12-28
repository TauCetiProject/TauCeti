/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Card
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.RandomPolynomial.ZeroGram
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.MeasureTheory.MeasurableSpace.Projection
import TauCeti.Probability.Distributions.Gaussian.Conditional.CoordinateResidual
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.RandomField.Excursion.KacRice.IndependentLevel

/-!
# The Edelman–Kostlan formula

Let `a` be a centred Gaussian vector with covariance matrix `S`, and let `φ i` be differentiable
real functions. The mean number of zeros of the random linear combination `t ↦ ∑ i, a i * φ i t` in
a Borel set `B` on which its variance `q(v,v)` is positive is the integral over `B` of the zero
intensity

`Matrix.zeroIntensity S φ t = (q(v,v) q(w,w) - q(v,w)²)^{1/2} / (π q(v,v))`,

where `v` and `w` are the vectors of values and of derivatives at `t` and `q(x,y) = x ⬝ᵥ S *ᵥ y`.
The number of zeros is counted without multiplicity.

The proof does not condition on the value of the random function. Near a point where the value has
nonzero covariance with some coefficient `a k`, all functions can be rescaled so that this
covariance is constant. The random function is then the sum of `a k` and a function of the residual
of `a` on `a k` (`Matrix.gaussianCoordResidual`), which is independent of `a k`, and the
Kac–Rice formula at an independent level
(`TauCeti.lintegral_encard_zeros_add_eq_of_hasLaw_gaussianReal`) applies. This needs no regularity
beyond differentiability, and `S` may be singular.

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

open Function Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix RealInnerProductSpace Topology

namespace TauCeti

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [Fintype ι] {S : Matrix ι ι ℝ}
  {a : Ω → EuclideanSpace ℝ ι}

private theorem mulVec_mul_add_mul_apply (S : Matrix ι ι ℝ) (c d : ℝ) (y z : ι → ℝ) (k : ι) :
    (S *ᵥ fun i ↦ c * y i + d * z i) k = c * (S *ᵥ y) k + d * (S *ᵥ z) k := by
  have h : (fun i ↦ c * y i + d * z i) = c • y + d • z := by ext i; simp
  simp [h, Matrix.mulVec_add, Matrix.mulVec_smul]

private theorem measurable_mulVec_apply (S : Matrix ι ι ℝ) {φ : ι → ℝ → ℝ}
    (hφm : ∀ i, Measurable (φ i)) (k : ι) : Measurable fun t ↦ (S *ᵥ (φ · t)) k := by
  simp only [Matrix.mulVec_apply_eq_sum]
  exact Finset.measurable_sum _ fun i _ ↦ (hφm i).const_mul _

private theorem measurable_uncurry_sum_mul {φ : ι → ℝ → ℝ} (hφm : ∀ i, Measurable (φ i)) :
    Measurable (uncurry fun (t : ℝ) (x : EuclideanSpace ℝ ι) ↦ ∑ i, x i * φ i t) := by
  refine Finset.measurable_sum _ fun i _ ↦ ?_
  exact ((EuclideanSpace.proj i).measurable.comp measurable_snd).mul ((hφm i).comp measurable_fst)

variable [DecidableEq ι]

/-- The formula when the covariance of the value of the random function with the coefficient `a k`
is constant on `B` and equal to `Var (a k) = S k k`. Then the random function is `a k` plus a
function of the residual, which is independent of `a k`. -/
private theorem lintegral_encard_zeros_eq_of_mulVec_eq (hS : S.PosSemidef)
    (ha : HasLaw a (multivariateGaussian 0 S) P) {k : ι} (hk : S k k ≠ 0) {φ : ι → ℝ → ℝ}
    (hφm : ∀ i, Measurable (φ i)) {B : Set ℝ} (hB : MeasurableSet B)
    (hφ : ∀ t ∈ B, ∀ i, DifferentiableAt ℝ (φ i) t)
    (hφk : ∀ t ∈ B, (S *ᵥ (φ · t)) k = S k k)
    (hφk' : ∀ t ∈ B, (S *ᵥ (fun i ↦ deriv (φ i) t)) k = 0) :
    ∫⁻ ω, {t ∈ B | ∑ i, a ω i * φ i t = 0}.encard ∂P =
      ∫⁻ t in B, ENNReal.ofReal (S.zeroIntensity φ t) := by
  have hk0 : 0 ≤ S k k := hS.diag_nonneg
  have hv : (S k k).toNNReal ≠ 0 := (Real.toNNReal_pos.2 (hk0.lt_of_ne' hk)).ne'
  have hη : HasLaw (fun ω ↦ a ω k) (gaussianReal 0 (S k k).toNNReal) P := by
    simpa using
      (measurePreserving_eval_multivariateGaussian (μ := 0) hS (i := k)).fun_comp_hasLaw ha
  set G : ℝ → EuclideanSpace ℝ ι → ℝ := fun t x ↦ ∑ i, x i * φ i t
  have hG : Measurable (uncurry G) := measurable_uncurry_sum_mul hφm
  have hderiv {t : ℝ} (ht : t ∈ B) (x : EuclideanSpace ℝ ι) :
      HasDerivAt (fun s ↦ G s x) (∑ i, x i * deriv (φ i) t) t :=
    HasDerivAt.fun_sum fun i _ ↦ (hφ t ht i).hasDerivAt.const_mul _
  have hset (ω : Ω) : {t ∈ B | ∑ i, a ω i * φ i t = 0} =
      {t ∈ B | a ω k + G t (gaussianCoordResidual S k (a ω)) = 0} := by
    ext t
    refine and_congr_right fun ht ↦ ?_
    simp only [G]
    rw [hS.isHermitian.isSymm.sum_gaussianCoordResidual_mul, hφk t ht, inv_mul_cancel₀ hk, mul_one,
      add_sub_cancel]
  simp_rw [hset]
  rw [lintegral_encard_zeros_add_eq_of_hasLaw_gaussianReal
    (X := fun ω ↦ gaussianCoordResidual S k (a ω)) hv hη
    ((gaussianCoordResidual S k).continuous.measurable.comp_aemeasurable ha.aemeasurable)
    (ha.indepFun_gaussianCoordResidual k) hG hB
    (.of_forall fun x t ht ↦ (hderiv ht x).differentiableAt)]
  · refine setLIntegral_congr_fun hB fun t ht ↦ ?_
    have hvar (y : ι → ℝ) : Var[fun ω ↦ ∑ i, gaussianCoordResidual S k (a ω) i * y i; P] =
        y ⬝ᵥ S *ᵥ y - (S *ᵥ y) k * (S *ᵥ y) k / S k k := by
      rw [← ha.covariance_sum_gaussianCoordResidual_mul hS, covariance_self
        (ha.hasGaussianLaw_sum_gaussianCoordResidual_mul k y y).fst.aemeasurable]
    simp only [(hderiv ht _).deriv]
    simp only [G]
    rw [hvar, hvar, ha.covariance_sum_gaussianCoordResidual_mul hS, hφk t ht, hφk' t ht,
      Real.coe_toNNReal _ hk0, Matrix.zeroIntensity_def, Matrix.zeroGram_def, mul_self_div_self,
      add_sub_cancel]
    simp
  · refine ae_restrict_of_forall_mem hB fun t ht ↦ ?_
    simp only [(hderiv ht _).deriv]
    exact ha.hasGaussianLaw_sum_gaussianCoordResidual_mul k _ _
  · exact .of_forall fun t ↦
      (ha.integral_sum_gaussianCoordResidual_mul k (φ · t)).trans (by simp)
  · refine ae_restrict_of_forall_mem hB fun t ht ↦ ?_
    simp only [(hderiv ht _).deriv]
    exact (ha.integral_sum_gaussianCoordResidual_mul k fun i ↦ deriv (φ i) t).trans (by simp)

/-- The formula when the covariance `(S v(t))ₖ` of the value of the random function with a fixed
coefficient `a k` does not vanish on `B`. Dividing all functions by it changes neither the zeros nor
the zero intensity, and makes this covariance constant. -/
private theorem lintegral_encard_zeros_eq_of_mulVec_ne_zero (hS : S.PosSemidef)
    (ha : HasLaw a (multivariateGaussian 0 S) P) {φ : ι → ℝ → ℝ}
    (hφm : ∀ i, Measurable (φ i)) {B : Set ℝ} (hB : MeasurableSet B)
    (hφ : ∀ t ∈ B, ∀ i, DifferentiableAt ℝ (φ i) t) (k : ι)
    (hk : ∀ t ∈ B, (S *ᵥ (φ · t)) k ≠ 0) :
    ∫⁻ ω, {t ∈ B | ∑ i, a ω i * φ i t = 0}.encard ∂P =
      ∫⁻ t in B, ENNReal.ofReal (S.zeroIntensity φ t) := by
  obtain rfl | ⟨t₀, ht₀⟩ := B.eq_empty_or_nonempty
  · simp
  have hkk : S k k ≠ 0 := fun h0 ↦ hk t₀ ht₀ <| by
    have h := hS.normSq_star_dotProduct_mulVec_le (Pi.single k 1) (φ · t₀)
    exact mul_self_eq_zero.1 (le_antisymm (by simpa [h0] using h) (mul_self_nonneg _))
  set g : ℝ → ℝ := fun t ↦ (S *ᵥ (φ · t)) k
  have hg {t : ℝ} (ht : t ∈ B) :
      HasDerivAt g ((S *ᵥ (fun i ↦ deriv (φ i) t)) k) t := by
    simp only [g, Matrix.mulVec_apply_eq_sum]
    exact HasDerivAt.fun_sum fun i _ ↦ (hφ t ht i).hasDerivAt.const_mul _
  have hgm : Measurable g := measurable_mulVec_apply S hφm k
  have hc {t : ℝ} (ht : t ∈ B) := ((hg ht).fun_inv (hk t ht)).const_mul (S k k)
  have hψ := lintegral_encard_zeros_eq_of_mulVec_eq hS ha hkk
    (φ := fun i s ↦ S k k * (g s)⁻¹ * φ i s) (fun i ↦ (hgm.inv.const_mul _).mul (hφm i)) hB
    (fun t ht i ↦ (hc ht).differentiableAt.mul (hφ t ht i)) ?_ ?_
  · have hzero (ω : Ω) : {t ∈ B | ∑ i, a ω i * (S k k * (g t)⁻¹ * φ i t) = 0} =
        {t ∈ B | ∑ i, a ω i * φ i t = 0} := by
      ext t
      refine and_congr_right fun ht ↦ ?_
      simp_rw [mul_left_comm (a ω _), ← Finset.mul_sum]
      exact mul_eq_zero_iff_left (mul_ne_zero hkk (inv_ne_zero (hk t ht)))
    simp_rw [hzero] at hψ
    rw [hψ]
    exact setLIntegral_congr_fun hB fun t ht ↦ by
      rw [hS.isHermitian.zeroIntensity_mul (hc ht).differentiableAt
        (mul_ne_zero hkk (inv_ne_zero (hk t ht))) (hφ t ht)]
  · intro t ht
    have h : (fun i ↦ S k k * (g t)⁻¹ * φ i t) = (S k k * (g t)⁻¹) • (φ · t) := by ext i; simp
    rw [h, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    exact inv_mul_cancel_right₀ (hk t ht) _
  · intro t ht
    simp only [((hc ht).fun_mul (hφ t ht _).hasDerivAt).deriv]
    rw [mulVec_mul_add_mul_apply]
    have : (S *ᵥ (φ · t)) k ≠ 0 := hk t ht
    simp only [g]
    field_simp
    ring

/-- The formula for Borel functions, when at every point of `B` the value of the random function has
nonzero covariance with a coefficient indexed by the finite set `s`. Both sides are additive in `B`,
so `B` can be cut according to the first such coefficient. -/
private theorem lintegral_encard_zeros_eq_of_measurable (hS : S.PosSemidef)
    (ha : HasLaw a (multivariateGaussian 0 S) P) {φ : ι → ℝ → ℝ}
    (hφm : ∀ i, Measurable (φ i)) (s : Finset ι) {B : Set ℝ} (hB : MeasurableSet B)
    (hφ : ∀ t ∈ B, ∀ i, DifferentiableAt ℝ (φ i) t)
    (hs : ∀ t ∈ B, ∃ k ∈ s, (S *ᵥ (φ · t)) k ≠ 0) :
    ∫⁻ ω, {t ∈ B | ∑ i, a ω i * φ i t = 0}.encard ∂P =
      ∫⁻ t in B, ENNReal.ofReal (S.zeroIntensity φ t) := by
  induction s using Finset.cons_induction generalizing B with
  | empty =>
    obtain rfl : B = ∅ := eq_empty_of_forall_notMem fun t ht ↦ by simpa using hs t ht
    simp
  | cons k s hks ih =>
    have := ha.hasGaussianLaw.isProbabilityMeasure
    set W : Set ℝ := {t | (S *ᵥ (φ · t)) k ≠ 0}
    have hW : MeasurableSet W := (measurableSet_singleton (0 : ℝ)).compl.preimage
      (measurable_mulVec_apply S hφm k)
    have hcount (ω : Ω) : ({t ∈ B | ∑ i, a ω i * φ i t = 0}.encard : ℝ≥0∞) =
        {t ∈ B ∩ W | ∑ i, a ω i * φ i t = 0}.encard +
          {t ∈ B \ W | ∑ i, a ω i * φ i t = 0}.encard := by
      rw [← encard_sdiff_add_encard_inter {t ∈ B | ∑ i, a ω i * φ i t = 0} W, add_comm,
        ENat.toENNReal_add]
      congr 3 <;> ext t <;> simp only [mem_inter_iff, mem_sdiff, mem_ofPred_eq] <;> tauto
    have hmeas : AEMeasurable
        (fun ω ↦ ({t ∈ B ∩ W | ∑ i, a ω i * φ i t = 0}.encard : ℝ≥0∞)) P := by
      refine AEMeasurable.comp_aemeasurable (f := a)
        (g := fun x ↦ ({t ∈ B ∩ W | ∑ i, x i * φ i t = 0}.encard : ℝ≥0∞)) ?_ ha.aemeasurable
      exact MeasurableSet.aemeasurable_encard_section
        (s := {q : ℝ × EuclideanSpace ℝ ι | q.1 ∈ B ∩ W ∧ ∑ i, q.2 i * φ i q.1 = 0})
        ((measurable_fst (hB.inter hW)).inter (measurableSet_eq_fun (measurable_uncurry_sum_mul hφm)
          measurable_const))
    simp_rw [hcount]
    rw [lintegral_add_left' hmeas, ← lintegral_inter_add_sdiff _ B hW,
      lintegral_encard_zeros_eq_of_mulVec_ne_zero hS ha hφm (hB.inter hW)
        (fun t ht ↦ hφ t ht.1) k fun t ht ↦ ht.2,
      ih (hB.diff hW) (fun t ht ↦ hφ t ht.1) fun t ht ↦ ?_]
    obtain ⟨j, hj, hjt⟩ := hs t ht.1
    obtain rfl | hj := Finset.mem_cons.1 hj
    · exact absurd hjt ht.2
    · exact ⟨j, hj, hjt⟩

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
  -- Extending the functions by zero outside `U` makes them Borel, and changes nothing near `B`.
  have hψ {t : ℝ} (ht : t ∈ B) (i : ι) : U.indicator (φ i) =ᶠ[𝓝 t] φ i :=
    (eqOn_indicator (s := U)).eventuallyEq_of_mem (hU.mem_nhds (hBU ht))
  have h := lintegral_encard_zeros_eq_of_measurable hS ha (φ := fun i ↦ U.indicator (φ i))
    (fun i ↦ ?_) Finset.univ hB (fun t ht i ↦ (hψ ht i).differentiableAt_iff.2
      ((hφ i).differentiableAt (hU.mem_nhds (hBU ht)))) fun t ht ↦ ?_
  · have hset (ω : Ω) : {t ∈ B | ∑ i, a ω i * U.indicator (φ i) t = 0} =
        {t ∈ B | ∑ i, a ω i * φ i t = 0} := by
      ext t
      exact and_congr_right fun ht ↦ by simp [hBU ht]
    simp_rw [hset] at h
    rw [h]
    exact setLIntegral_congr_fun hB fun t ht ↦ by rw [S.zeroIntensity_congr (hψ ht)]
  · classical
    rw [← piecewise_eq_indicator]
    exact (hφ i).continuousOn.measurable_piecewise continuousOn_const hU.measurableSet
  · by_contra! h0
    refine (hq t ht).ne' (Finset.sum_eq_zero fun i _ ↦ ?_)
    have := h0 i (Finset.mem_univ i)
    simp only [indicator_of_mem (hBU ht)] at this
    simp [this]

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

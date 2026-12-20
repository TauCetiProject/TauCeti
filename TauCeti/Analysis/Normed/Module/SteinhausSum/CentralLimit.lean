/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.GaussianSum.ComplexCovariance
public import TauCeti.Analysis.Normed.Module.SteinhausSum.Lp
import Mathlib.Probability.CentralLimitTheorem
import TauCeti.MeasureTheory.Measure.FiniteMeasure.UniformIntegrable
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
import TauCeti.Probability.Distributions.Steinhaus.Moment
import TauCeti.Probability.Independence.InfinitePi

/-!
# Circular Gaussian sums as limits of phase block sums

Replace each coefficient of a finite family `x : ι → E` in a complex normed space by a block of
`n` independent uniform phases divided by `√n`. The resulting phase sum
`∑ i, (n ^ (-1/2) ∑ l < n, r_{i,l}) x i` is the phase sum of the family
`(i, l) ↦ n ^ (-1/2) • x i` indexed by `ι × Fin n`. Written in real coordinates, a uniform phase
times `√2` has independent centred coordinates of variance one, so by the multivariate central
limit theorem the normalized blocks converge in distribution to a standard circular Gaussian
vector. Kahane's inequality for phases bounds a higher moment of the block sums uniformly in `n`.
Hence every positive finite moment of the block sums converges to the corresponding moment of the
circular Gaussian sum `∑ i, γᵢ x i`, where the `γᵢ` are independent standard circular Gaussians.

Consequently every moment comparison that holds for all finite phase sums in a fixed complex
normed space holds with the same constant for all finite circular Gaussian sums in that space.

## Main results

* `TauCeti.IndependentPhases.tendsto_eLpNorm_sum_smul_inv_sqrt_smul`: for any realization of
  independent phases `r (i, l)`, the `p`-th moment of the block sum
  `∑ (i, l) : ι × Fin n, r (i, l) • n ^ (-1/2) • x i` tends to the `p`-th moment of the circular
  Gaussian sum of `x`, for every `0 < p < ∞`.
* `TauCeti.eLpNorm_complexGaussianSum_le_mul_of_steinhausMoment_le`: a comparison
  `U_q(y) ≤ C U_p(y)` of Steinhaus moments for all finite families in `E` gives the same
  comparison for all finite circular Gaussian sums in `E`.

## Implementation notes

The phases are realized as the images in `Circle` of the coordinates of a countable product of
copies of the Haar probability measure of `AddCircle 1`. Rotation invariance of each phase gives
its real second moments. Mathlib's multivariate central limit theorem
`ProbabilityTheory.tendstoInDistribution_inv_sqrt_smul_sum_stdGaussian` is applied to the rows
`(√2 Re r_{i,l}, √2 Im r_{i,l})ᵢ` in `EuclideanSpace ℝ (ι ⊕ ι)`, and the real Gaussian sum of
`TauCeti.circularRealFamily x` evaluated at the normalized row sums is the phase block sum. The
identity `TauCeti.identDistrib_complexGaussianSum_real` identifies the limit with the circular
Gaussian sum. Kahane's inequality for phases
`TauCeti.IndependentPhases.eLpNorm_sum_smul_le_mul_eLpNorm_sum_smul`, together with the exact
second moment of phase sums in a Hilbert space, gives the uniform moment bound needed by
`TauCeti.tendsto_lintegral_of_rpow_bound`. The realization identity
`TauCeti.IndependentPhases.eLpNorm_sum_smul_eq_ofReal_steinhausMoment` transfers the result to
every other realization of the phases. The argument follows the real-sign version in
`TauCeti.Analysis.Normed.Module.GaussianSum.CentralLimit`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*, Springer,
  2017, §6.2, pp. 23–26.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal Topology

namespace TauCeti

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-! ### Real second moments of one phase -/

section OnePhase

variable {κ : Type*} {r : κ → Ω → Circle}

/-- The quarter turn of the circle. -/
private theorem coe_quarterTurn_mul (z : Circle) :
    ((Circle.exp (Real.pi / 2) * z : Circle) : ℂ) = Complex.I * z := by
  rw [Circle.coe_mul, Circle.coe_exp, Complex.ofReal_div, Complex.ofReal_ofNat,
    Complex.exp_pi_div_two_mul_I]

/-- A continuous real function of one phase is in every `Lᵖ`. -/
private theorem IndependentPhases.memLp_comp (hr : IndependentPhases μ r) (k : κ)
    {f : Circle → ℝ} (hf : Continuous f) (q : ℝ≥0∞) : MemLp (fun ω ↦ f (r k ω)) q μ := by
  have := hr.independent.isProbabilityMeasure
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound (hf.measurable.comp (hr.measurable k)).aestronglyMeasurable C
    (.of_forall fun ω ↦ hC _ (Set.mem_univ _))

/-- Rotating one phase by the quarter turn does not change the integral of a continuous real
function of it. -/
private theorem IndependentPhases.integral_comp_quarterTurn_mul (hr : IndependentPhases μ r)
    (k : κ) {f : Circle → ℝ} (hf : Continuous f) :
    ∫ ω, f (Circle.exp (Real.pi / 2) * r k ω) ∂μ = ∫ ω, f (r k ω) ∂μ := by
  have hk := hr.measurable k
  have h := congrArg (fun m : Measure Circle ↦ ∫ z, f z ∂m)
    (hr.map_mul k (Circle.exp (Real.pi / 2)))
  rwa [integral_map (hk.const_mul (Circle.exp (Real.pi / 2))).aemeasurable hf.aestronglyMeasurable,
    integral_map hk.aemeasurable hf.aestronglyMeasurable] at h

private theorem IndependentPhases.integral_re_eq_zero (hr : IndependentPhases μ r) (k : κ) :
    ∫ ω, (r k ω : ℂ).re ∂μ = 0 := by
  have h₁ := hr.integral_comp_quarterTurn_mul k (f := fun z : Circle ↦ (z : ℂ).re) (by fun_prop)
  have h₂ := hr.integral_comp_quarterTurn_mul k (f := fun z : Circle ↦ (z : ℂ).im) (by fun_prop)
  simp only [coe_quarterTurn_mul, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    zero_mul, one_mul, zero_sub, zero_add, integral_neg] at h₁ h₂
  linarith

private theorem IndependentPhases.integral_im_eq_zero (hr : IndependentPhases μ r) (k : κ) :
    ∫ ω, (r k ω : ℂ).im ∂μ = 0 := by
  have h := hr.integral_comp_quarterTurn_mul k (f := fun z : Circle ↦ (z : ℂ).im) (by fun_prop)
  simp only [coe_quarterTurn_mul, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul,
    zero_add] at h
  rw [← h, hr.integral_re_eq_zero k]

private theorem IndependentPhases.integral_re_mul_im_eq_zero (hr : IndependentPhases μ r)
    (k : κ) : ∫ ω, (r k ω : ℂ).re * (r k ω : ℂ).im ∂μ = 0 := by
  have h := hr.integral_comp_quarterTurn_mul k
    (f := fun z : Circle ↦ (z : ℂ).re * (z : ℂ).im) (by fun_prop)
  simp only [coe_quarterTurn_mul, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    zero_mul, one_mul, zero_sub, zero_add, neg_mul, integral_neg] at h
  have hc : ∫ ω, (r k ω : ℂ).im * (r k ω : ℂ).re ∂μ = ∫ ω, (r k ω : ℂ).re * (r k ω : ℂ).im ∂μ :=
    integral_congr_ae (.of_forall fun ω ↦ mul_comm _ _)
  linarith

private theorem IndependentPhases.integral_re_sq (hr : IndependentPhases μ r) (k : κ) :
    ∫ ω, (r k ω : ℂ).re ^ 2 ∂μ = 1 / 2 := by
  have := hr.independent.isProbabilityMeasure
  have h := hr.integral_comp_quarterTurn_mul k (f := fun z : Circle ↦ (z : ℂ).re ^ 2)
    (by fun_prop)
  simp only [coe_quarterTurn_mul, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul,
    zero_sub, neg_sq] at h
  have hsum : ∫ ω, ((r k ω : ℂ).re ^ 2 + (r k ω : ℂ).im ^ 2) ∂μ = 1 := by
    have h1 (ω : Ω) : (r k ω : ℂ).re ^ 2 + (r k ω : ℂ).im ^ 2 = 1 := by
      have := Circle.normSq_coe (r k ω)
      rw [Complex.normSq_apply] at this
      nlinarith
    simp [h1]
  rw [integral_add ((hr.memLp_comp k (f := fun z : Circle ↦ (z : ℂ).re ^ 2) (by fun_prop) 1)
    |>.integrable le_rfl) ((hr.memLp_comp k (f := fun z : Circle ↦ (z : ℂ).im ^ 2)
    (by fun_prop) 1).integrable le_rfl)] at hsum
  linarith

private theorem IndependentPhases.integral_im_sq (hr : IndependentPhases μ r) (k : κ) :
    ∫ ω, (r k ω : ℂ).im ^ 2 ∂μ = 1 / 2 := by
  have h := hr.integral_comp_quarterTurn_mul k (f := fun z : Circle ↦ (z : ℂ).re ^ 2)
    (by fun_prop)
  simp only [coe_quarterTurn_mul, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul,
    zero_sub, neg_sq] at h
  rw [h, hr.integral_re_sq k]

end OnePhase

/-! ### Real coordinates of phases -/

section RealCoordinates

variable {ι : Type*}

/-- The real coordinates `√2 Re z` and `√2 Im z` of a phase `z`, indexed by the two summands of
`ι ⊕ ι`. -/
private def realCoord : ι ⊕ ι → Circle → ℝ :=
  Sum.elim (fun _ z ↦ √2 * (z : ℂ).re) (fun _ z ↦ √2 * (z : ℂ).im)

/-- The phase that a real coordinate in `ι ⊕ ι` reads. -/
private def coordIndex : ι ⊕ ι → ι :=
  Sum.elim id id

/-- A family of phases written in real coordinates. -/
private def realify (u : ι → Circle) : EuclideanSpace ℝ (ι ⊕ ι) :=
  WithLp.toLp 2 fun a ↦ realCoord a (u (coordIndex a))

private theorem continuous_realCoord (a : ι ⊕ ι) : Continuous (realCoord a) := by
  rcases a with i | i <;> simp only [realCoord, Sum.elim_inl, Sum.elim_inr] <;> fun_prop

private theorem continuous_realify : Continuous (realify (ι := ι)) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun a ↦
    (continuous_realCoord a).comp (continuous_apply _))

/-- The real Gaussian sum of `circularRealFamily x` at a family of phases in real coordinates is
the phase sum of `x`. -/
private theorem gaussianSumCLM_circularRealFamily_realify [Fintype ι] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] (x : ι → E) (u : ι → Circle) :
    gaussianSumCLM (circularRealFamily x) (realify u) = ∑ i, (u i : ℂ) • x i := by
  have hs (t : ℝ) (v : E) : (√2 * t) • ((√2)⁻¹ • v) = t • v := by
    rw [smul_smul, mul_comm √2, mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
  have hz (z : ℂ) (v : E) : z • v = z.re • v + z.im • (Complex.I • v) := by
    conv_lhs => rw [← Complex.re_add_im z]
    rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
  simp only [gaussianSumCLM_apply, realify, Fintype.sum_sum_type, circularRealFamily_apply_inl,
    circularRealFamily_apply_inr, realCoord, coordIndex, Sum.elim_inl, Sum.elim_inr, id, hs,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ (hz _ _).symm

/-- Real coordinates of independent phases are in every `Lᵖ`. -/
private theorem IndependentPhases.memLp_realCoord {r : ι → Ω → Circle}
    (hr : IndependentPhases μ r) (a : ι ⊕ ι) (q : ℝ≥0∞) :
    MemLp (fun ω ↦ realCoord a (r (coordIndex a) ω)) q μ :=
  hr.memLp_comp _ (continuous_realCoord a) q

/-- Real coordinates of independent phases are centred. -/
private theorem IndependentPhases.integral_realCoord {r : ι → Ω → Circle}
    (hr : IndependentPhases μ r) (a : ι ⊕ ι) :
    ∫ ω, realCoord a (r (coordIndex a) ω) ∂μ = 0 := by
  rcases a with i | i <;>
    simp [realCoord, coordIndex, integral_const_mul, hr.integral_re_eq_zero,
      hr.integral_im_eq_zero]

/-- Real coordinates of independent phases have identity covariance. -/
private theorem IndependentPhases.covariance_realCoord [DecidableEq ι] {r : ι → Ω → Circle}
    (hr : IndependentPhases μ r) (a b : ι ⊕ ι) :
    cov[fun ω ↦ realCoord a (r (coordIndex a) ω), fun ω ↦ realCoord b (r (coordIndex b) ω); μ] =
      (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) a b := by
  have := hr.independent.isProbabilityMeasure
  by_cases hab : coordIndex a = coordIndex b
  · rw [covariance_eq_sub (hr.memLp_realCoord a 2) (hr.memLp_realCoord b 2),
      hr.integral_realCoord a, zero_mul, sub_zero]
    have h2 : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt zero_le_two
    rcases a with i | i <;> rcases b with j | j <;>
      simp only [coordIndex, Sum.elim_inl, Sum.elim_inr, id] at hab <;> subst hab <;>
      simp only [realCoord, coordIndex, Sum.elim_inl, Sum.elim_inr, id, Pi.mul_apply,
        Matrix.one_apply, reduceCtorEq, ↓reduceIte]
    · simp_rw [show ∀ t : ℝ, √2 * t * (√2 * t) = 2 * t ^ 2 from fun t ↦ by
        linear_combination t ^ 2 * h2]
      rw [integral_const_mul, hr.integral_re_sq]
      norm_num
    · simp_rw [show ∀ s t : ℝ, √2 * s * (√2 * t) = 2 * (s * t) from fun s t ↦ by
        linear_combination s * t * h2]
      rw [integral_const_mul, hr.integral_re_mul_im_eq_zero, mul_zero]
    · simp_rw [show ∀ s t : ℝ, √2 * s * (√2 * t) = 2 * (t * s) from fun s t ↦ by
        linear_combination s * t * h2]
      rw [integral_const_mul, hr.integral_re_mul_im_eq_zero, mul_zero]
    · simp_rw [show ∀ t : ℝ, √2 * t * (√2 * t) = 2 * t ^ 2 from fun t ↦ by
        linear_combination t ^ 2 * h2]
      rw [integral_const_mul, hr.integral_im_sq]
      norm_num
  · have hne : a ≠ b := fun h ↦ hab (h ▸ rfl)
    rw [Matrix.one_apply_ne hne]
    exact ((hr.independent.indepFun hab).comp (continuous_realCoord a).measurable
      (continuous_realCoord b).measurable).covariance_eq_zero (hr.memLp_realCoord a 2)
      (hr.memLp_realCoord b 2)

end RealCoordinates

/-! ### A uniform moment bound for phase block sums -/

section MomentBound

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Kahane's inequality for phases and the exact second moment of phase sums in a Hilbert space
bound every moment of the phase block sums uniformly in the block length. The block sum is the
image of a phase sum in `EuclideanSpace ℂ ι` under the synthesis map `v ↦ ∑ i, v i • x i`. -/
private theorem IndependentPhases.eLpNorm_block_le {n : ℕ}
    {r : ι × Fin n → Ω → Circle} (hr : IndependentPhases μ r) (x : ι → E) {q : ℝ} :
    eLpNorm (fun ω ↦ ∑ j, (r j ω : ℂ) • ((√(n : ℝ))⁻¹ • x j.1)) (.ofReal q) μ ≤
      ((4 * kahaneConst 1 q * kahaneConst 2 1 *
        (‖(EuclideanSpace.basisFun ι ℂ).toBasis.constrL x‖₊ *
          NNReal.sqrt (Fintype.card ι)) : ℝ≥0) : ℝ≥0∞) := by
  set T := (EuclideanSpace.basisFun ι ℂ).toBasis.constrL x
  set w : ι × Fin n → EuclideanSpace ℂ ι :=
    fun j ↦ (((√(n : ℝ))⁻¹ : ℝ) : ℂ) • EuclideanSpace.basisFun ι ℂ j.1
  have hsum (ω : Ω) : ∑ j, (r j ω : ℂ) • ((√(n : ℝ))⁻¹ • x j.1) =
      T (∑ j, (r j ω : ℂ) • w j) := by
    simp only [map_sum, map_smul, w, T, ← OrthonormalBasis.coe_toBasis,
      Module.Basis.constrL_basis]
    simp only [Complex.coe_smul]
  have hw : ∑ j, ‖w j‖ ^ 2 ≤ Fintype.card ι := by
    simp only [w, norm_smul, (EuclideanSpace.basisFun ι ℂ).orthonormal.1, mul_one,
      Complex.norm_real, norm_inv, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt (Nat.cast_nonneg n),
      Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_mul]
    rcases n.eq_zero_or_pos with rfl | hn
    · simp
    · rw [mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
  calc eLpNorm (fun ω ↦ ∑ j, (r j ω : ℂ) • ((√(n : ℝ))⁻¹ • x j.1)) (.ofReal q) μ
      ≤ ENNReal.ofReal (4 * kahaneConst 1 q * kahaneConst 2 1) *
          eLpNorm (fun ω ↦ ∑ j, (r j ω : ℂ) • ((√(n : ℝ))⁻¹ • x j.1)) (.ofReal 2) μ :=
        hr.eLpNorm_sum_smul_le_mul_eLpNorm_sum_smul _ two_pos le_rfl
    _ ≤ ENNReal.ofReal (4 * kahaneConst 1 q * kahaneConst 2 1) *
          (ENNReal.ofReal ‖T‖ * eLpNorm (fun ω ↦ ∑ j, (r j ω : ℂ) • w j) 2 μ) := by
        gcongr
        rw [ENNReal.ofReal_ofNat]
        refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul ?_
          (.of_forall fun ω ↦ (hsum ω).symm ▸ T.le_opNorm _) 2
        exact Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦
          ((Circle.measurable_coe.comp (hr.measurable j)).aestronglyMeasurable).smul_const _
    _ ≤ ENNReal.ofReal (4 * kahaneConst 1 q * kahaneConst 2 1) *
          (ENNReal.ofReal ‖T‖ * ENNReal.ofReal √(Fintype.card ι)) := by
        rw [hr.eLpNorm_sum_smul_two_eq w]
        gcongr
    _ = _ := by
        rw [← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_coe_nnreal]
        congr 1
        simp [Real.coe_sqrt]

end MomentBound

/-! ### An independent array of phases -/

section Array

variable {ι : Type*}

/-- The law of an array `ω l i`, `l : ℕ`, `i : ι`, of independent uniform points of
`AddCircle 1`. -/
private abbrev phaseArray (ι : Type*) : Measure (ℕ → ι → AddCircle (1 : ℝ)) :=
  Measure.infinitePi fun _ ↦ Measure.infinitePi fun _ ↦ (volume : Measure (AddCircle (1 : ℝ)))

/-- The image in `Circle` of a uniform point of `AddCircle 1` has a rotation invariant law. -/
private theorem map_mul_toCircle (a : Circle) :
    (volume : Measure (AddCircle (1 : ℝ))).map (fun z ↦ a * z.toCircle) =
      (volume : Measure (AddCircle (1 : ℝ))).map AddCircle.toCircle := by
  have he := measurePreserving_eval (fun _ : Unit ↦ (volume : Measure (AddCircle (1 : ℝ)))) ()
  rw [← he.map_eq, Measure.map_map (by fun_prop) he.measurable,
    Measure.map_map (by fun_prop) he.measurable]
  exact (independentPhases_addCircle (ι := Unit)).map_mul () a

private theorem map_eval_phaseArray (l : ℕ) (i : ι) :
    (phaseArray ι).map (fun ω ↦ ω l i) = (volume : Measure (AddCircle (1 : ℝ))) :=
  calc (phaseArray ι).map (fun ω ↦ ω l i)
      = ((phaseArray ι).map fun ω ↦ ω l).map fun u ↦ u i :=
        (Measure.map_map (measurable_pi_apply i) (measurable_pi_apply l)).symm
    _ = volume := by rw [Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]

/-- The entries of the array, as points of `Circle`, are independent phases. -/
private theorem independentPhases_phaseArray :
    IndependentPhases (phaseArray ι) (fun (j : ι × ℕ) ω ↦ (ω j.2 j.1).toCircle) where
  measurable j := by fun_prop
  independent := (iIndepFun_uncurry_infinitePi'
    (X := fun (_ : ℕ) (_ : ι) (z : AddCircle (1 : ℝ)) ↦ z.toCircle)
    (fun _ _ ↦ volume) fun _ _ ↦ by fun_prop).precomp Prod.swap_injective
  map_mul j a :=
    calc (phaseArray ι).map (fun ω ↦ a * (ω j.2 j.1).toCircle)
        = ((phaseArray ι).map fun ω ↦ ω j.2 j.1).map (fun z ↦ a * z.toCircle) :=
          (Measure.map_map (g := fun z : AddCircle (1 : ℝ) ↦ a * z.toCircle)
            (f := fun ω : ℕ → ι → AddCircle (1 : ℝ) ↦ ω j.2 j.1) (by fun_prop) (by fun_prop)).symm
      _ = ((phaseArray ι).map fun ω ↦ ω j.2 j.1).map AddCircle.toCircle := by
          rw [map_eval_phaseArray, map_mul_toCircle]
      _ = (phaseArray ι).map (fun ω ↦ (ω j.2 j.1).toCircle) :=
          Measure.map_map (g := AddCircle.toCircle)
            (f := fun ω : ℕ → ι → AddCircle (1 : ℝ) ↦ ω j.2 j.1) (by fun_prop) (by fun_prop)

/-- Row `l` of the array, in real coordinates. -/
private abbrev row (l : ℕ) (ω : ℕ → ι → AddCircle (1 : ℝ)) : EuclideanSpace ℝ (ι ⊕ ι) :=
  realify fun i ↦ (ω l i).toCircle

/-- The `n`-th normalized row sum `n ^ (-1/2) ∑ l < n, row l` of the array. -/
private abbrev rowSum (n : ℕ) (ω : ℕ → ι → AddCircle (1 : ℝ)) : EuclideanSpace ℝ (ι ⊕ ι) :=
  (√(n : ℝ))⁻¹ • ∑ l ∈ range n, row l ω

private theorem measurable_realify_toCircle [Finite ι] :
    Measurable fun u : ι → AddCircle (1 : ℝ) ↦ realify fun i ↦ (u i).toCircle :=
  continuous_realify.measurable.comp (by fun_prop)

private theorem iIndepFun_row [Finite ι] : iIndepFun (row (ι := ι)) (phaseArray ι) :=
  iIndepFun_infinitePi (P := fun _ ↦ Measure.infinitePi fun _ : ι ↦ volume)
    (X := fun _ (u : ι → AddCircle (1 : ℝ)) ↦ realify fun i ↦ (u i).toCircle) fun _ ↦
      measurable_realify_toCircle

private theorem measurable_rowSum [Finite ι] (n : ℕ) : Measurable (rowSum (ι := ι) n) := by
  have := Fintype.ofFinite ι
  have (l : ℕ) : Measurable (row (ι := ι) l) :=
    measurable_realify_toCircle.comp (measurable_pi_apply l)
  fun_prop

/-- Row `0` of the array is read off the independent phases `ω 0 i`. -/
private theorem independentPhases_row_zero :
    IndependentPhases (phaseArray ι) (fun i ω ↦ (ω 0 i).toCircle) :=
  independentPhases_phaseArray.precomp (g := fun i ↦ (i, 0)) fun _ _ h ↦ (Prod.mk.inj h).1

private theorem covariance_row [DecidableEq ι] (a b : ι ⊕ ι) :
    cov[(row 0 · a), (row 0 · b); phaseArray ι] = (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) a b :=
  independentPhases_row_zero.covariance_realCoord a b

variable [Fintype ι]

private theorem integral_row : (phaseArray ι)[row 0] = 0 := by
  ext a
  rw [eval_integral_piLp (fun b ↦ (independentPhases_row_zero.memLp_realCoord b 1).integrable
    le_rfl) a]
  exact independentPhases_row_zero.integral_realCoord a

/-- The central limit theorem for the normalized row sums of the array. -/
private theorem tendstoInDistribution_rowSum :
    TendstoInDistribution rowSum atTop id (fun _ ↦ phaseArray ι)
      (stdGaussian (EuclideanSpace ℝ (ι ⊕ ι))) := by
  classical
  exact tendstoInDistribution_inv_sqrt_smul_sum_stdGaussian HasLaw.id integral_row
    covariance_row iIndepFun_row fun l ↦
      (Measure.identDistrib_eval_infinitePi (Measure.infinitePi fun _ : ι ↦ volume) l 0).comp
        measurable_realify_toCircle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The real Gaussian sum of `circularRealFamily x` at a normalized row sum is the phase sum of the
block family with the phases of the array. -/
private theorem gaussianSumCLM_rowSum (x : ι → E) (n : ℕ) (ω : ℕ → ι → AddCircle (1 : ℝ)) :
    gaussianSumCLM (circularRealFamily x) (rowSum n ω) =
      ∑ j : ι × Fin n, ((ω j.2 j.1).toCircle : ℂ) • ((√(n : ℝ))⁻¹ • x j.1) := by
  simp only [rowSum, row, map_smul, map_sum, gaussianSumCLM_circularRealFamily_realify,
    Fintype.sum_prod_type, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Fin.sum_univ_eq_sum_range (fun l ↦ (√(n : ℝ))⁻¹ • ((ω l i).toCircle : ℂ) • x i) n]
  exact Finset.sum_congr rfl fun l _ ↦ smul_comm _ _ _

/-- The `q`-th moment of the real Gaussian sum of `circularRealFamily x` under the law of a
normalized row sum is the `q`-th power of its `Lq` norm along the row sum. -/
private theorem lintegral_map_rowSum (x : ι → E) (n : ℕ) {q : ℝ} (hq : 0 < q) :
    ∫⁻ v, ‖gaussianSumCLM (circularRealFamily x) v‖ₑ ^ q ∂(phaseArray ι).map (rowSum n) =
      eLpNorm (fun ω ↦ gaussianSumCLM (circularRealFamily x) (rowSum n ω)) (.ofReal q)
        (phaseArray ι) ^ q := by
  set G := gaussianSumCLM (circularRealFamily x)
  have hmeas : Measurable fun v ↦ ‖G v‖ₑ ^ q :=
    (ENNReal.continuous_rpow_const.comp G.continuous.eNorm).measurable
  rw [lintegral_map hmeas (measurable_rowSum n), eLpNorm_eq_lintegral_rpow_eNorm_toReal
    (ENNReal.ofReal_pos.2 hq).ne' ENNReal.ofReal_ne_top
    (G.continuous.comp_aestronglyMeasurable (measurable_rowSum n).aestronglyMeasurable),
    ENNReal.toReal_ofReal hq.le, ← ENNReal.rpow_mul, one_div_mul_cancel hq.ne', ENNReal.rpow_one]

/-- The moments of the phase block sums on the array are bounded uniformly in the block length,
by Kahane's inequality for phases. -/
private theorem eLpNorm_rowSum_le (x : ι → E) (n : ℕ) (q : ℝ) :
    eLpNorm (fun ω ↦ gaussianSumCLM (circularRealFamily x) (rowSum n ω)) (.ofReal q)
        (phaseArray ι) ≤
      ((4 * kahaneConst 1 q * kahaneConst 2 1 *
        (‖(EuclideanSpace.basisFun ι ℂ).toBasis.constrL x‖₊ *
          NNReal.sqrt (Fintype.card ι)) : ℝ≥0) : ℝ≥0∞) := by
  have hn := (independentPhases_phaseArray.precomp (g := fun j : ι × Fin n ↦ (j.1, (j.2 : ℕ)))
    (Function.Injective.prodMap Function.injective_id Fin.val_injective)).eLpNorm_block_le x
    (q := q)
  exact (congrArg (eLpNorm · _ _) (funext (gaussianSumCLM_rowSum x n))).trans_le hn

/-- **Moment convergence on the array.** The moments of the real Gaussian sum of
`circularRealFamily x` at the normalized row sums converge to its moments under the standard
Gaussian measure. -/
private theorem tendsto_eLpNorm_rowSum (x : ι → E) {p : ℝ} (hp : 0 < p) :
    Tendsto (fun n ↦ eLpNorm (fun ω ↦ gaussianSumCLM (circularRealFamily x) (rowSum n ω))
        (.ofReal p) (phaseArray ι)) atTop
      (𝓝 (eLpNorm (gaussianSumCLM (circularRealFamily x)) (.ofReal p)
        (stdGaussian (EuclideanSpace ℝ (ι ⊕ ι))))) := by
  set G := gaussianSumCLM (circularRealFamily x)
  let g : EuclideanSpace ℝ (ι ⊕ ι) → ℝ≥0 := fun v ↦ ‖G v‖₊ ^ p
  have hg : Continuous g := (NNReal.continuous_rpow_const hp.le).comp G.continuous.nnNorm
  have hgp (v : EuclideanSpace ℝ (ι ⊕ ι)) : (g v : ℝ≥0∞) = ‖G v‖ₑ ^ p := by
    rw [ENNReal.coe_rpow_of_nonneg _ hp.le, ← eNorm_eq_nnNorm]
  -- The laws of the row sums converge weakly to the standard Gaussian measure.
  have hlaw := (ProbabilityMeasure.tendsto_nhds_iff_toFiniteMeasure_tendsto_nhds _).1
    (by simpa only [Measure.map_id] using (tendstoInDistribution_rowSum (ι := ι)).tendsto)
  -- The moments of order `2 p` are bounded uniformly.
  set M : ℝ≥0 := 4 * kahaneConst 1 (2 * p) * kahaneConst 2 1 *
    (‖(EuclideanSpace.basisFun ι ℂ).toBasis.constrL x‖₊ * NNReal.sqrt (Fintype.card ι))
  have hbound (n : ℕ) :
      ∫⁻ v, (g v : ℝ≥0∞) ^ (2 : ℝ) ∂(phaseArray ι).map (rowSum n) ≤ (M : ℝ≥0∞) ^ (2 * p) := by
    simp_rw [hgp, ← ENNReal.rpow_mul, mul_comm p 2]
    rw [lintegral_map_rowSum x n (by positivity)]
    exact ENNReal.rpow_le_rpow (eLpNorm_rowSum_le x n (2 * p)) (by positivity)
  have key := tendsto_lintegral_of_rpow_bound hg hlaw one_lt_two (C := M ^ (2 * p))
    (Eventually.of_forall fun n ↦ by
      simpa [ENNReal.coe_rpow_of_nonneg _ (by positivity : (0 : ℝ) ≤ 2 * p)] using hbound n)
  have hconv : Tendsto
      (fun n ↦ eLpNorm (fun ω ↦ G (rowSum n ω)) (.ofReal p) (phaseArray ι) ^ p) atTop
      (𝓝 (∫⁻ v, ‖G v‖ₑ ^ p ∂stdGaussian (EuclideanSpace ℝ (ι ⊕ ι)))) := by
    convert key using 2 with n
    · rw [← lintegral_map_rowSum x n hp]
      exact lintegral_congr fun v ↦ (hgp v).symm
    · exact lintegral_congr fun v ↦ (hgp v).symm
  -- Take `p`-th roots.
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hp).ne' ENNReal.ofReal_ne_top
    G.continuous.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le, one_div]
  refine ((ENNReal.continuous_rpow_const (y := p⁻¹)).tendsto _ |>.comp hconv).congr fun n ↦ ?_
  exact ENNReal.rpow_rpow_inv hp.ne' _

end Array

/-! ### Moment convergence and transfer of comparisons -/

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **Circular Gaussian sums as limits of phase block sums.** Let `r (i, l)`, `i : ι`, `l : ℕ`, be
independent phases. Replacing each coefficient of a finite family `x` by `n` of them divided by
`√n`, the `p`-th moment of the block sum `∑ (i, l) : ι × Fin n, r (i, l) • n ^ (-1/2) • x i` tends
to the `p`-th moment of the circular Gaussian sum of `x`, for every `0 < p < ∞`. -/
theorem IndependentPhases.tendsto_eLpNorm_sum_smul_inv_sqrt_smul {r : ι × ℕ → Ω → Circle}
    (hr : IndependentPhases μ r) (x : ι → E) {p : ℝ} (hp : 0 < p) :
    Tendsto (fun n : ℕ ↦ eLpNorm (fun ω ↦
        ∑ j : ι × Fin n, (r (j.1, j.2) ω : ℂ) • ((√(n : ℝ))⁻¹ • x j.1)) (.ofReal p) μ) atTop
      (𝓝 (eLpNorm (fun z : ι → ℂ ↦ ∑ i, z i • x i) (.ofReal p)
        (Measure.pi fun _ ↦ Probability.properComplexGaussianScalar))) := by
  classical
  borelize E
  rw [(identDistrib_complexGaussianSum_real x).eLpNorm_eq]
  refine (tendsto_eLpNorm_rowSum x hp).congr fun n ↦ ?_
  have hcast : Function.Injective fun j : ι × Fin n ↦ (j.1, (j.2 : ℕ)) :=
    Function.Injective.prodMap Function.injective_id Fin.val_injective
  let e := Fintype.equivFin (ι × Fin n)
  simp_rw [gaussianSumCLM_rowSum]
  rw [(independentPhases_phaseArray.precomp hcast).eLpNorm_sum_smul_eq_ofReal_steinhausMoment e,
    (hr.precomp hcast).eLpNorm_sum_smul_eq_ofReal_steinhausMoment e]

/-- **Phase moment comparisons transfer to circular Gaussian sums.** Let `0 < p`. If
`U_q(y) ≤ C U_p(y)` for every finite family `y` in `E`, then the `q`-th moment of every finite
circular Gaussian sum in `E` is at most `C` times its `p`-th moment. Here `U_r` is the `r`-th
Steinhaus moment `TauCeti.steinhausMoment r`. -/
theorem eLpNorm_complexGaussianSum_le_mul_of_steinhausMoment_le {p q : ℝ} (hp : 0 < p) {C : ℝ}
    (h : ∀ (n : ℕ) (y : Fin n → E), steinhausMoment q y ≤ C * steinhausMoment p y)
    (x : ι → E) :
    eLpNorm (fun z : ι → ℂ ↦ ∑ i, z i • x i) (.ofReal q)
        (Measure.pi fun _ ↦ Probability.properComplexGaussianScalar) ≤
      ENNReal.ofReal C * eLpNorm (fun z : ι → ℂ ↦ ∑ i, z i • x i) (.ofReal p)
        (Measure.pi fun _ ↦ Probability.properComplexGaussianScalar) := by
  rcases le_or_gt q 0 with hq | hq
  · rw [ENNReal.ofReal_of_nonpos hq, eLpNorm_exponent_zero
      (by fun_prop : Continuous fun z : ι → ℂ ↦ ∑ i, z i • x i).aestronglyMeasurable]
    exact zero_le
  have hA := independentPhases_phaseArray (ι := ι)
  refine le_of_tendsto_of_tendsto' (hA.tendsto_eLpNorm_sum_smul_inv_sqrt_smul x hq)
    (ENNReal.Tendsto.const_mul (hA.tendsto_eLpNorm_sum_smul_inv_sqrt_smul x hp)
      (Or.inr ENNReal.ofReal_ne_top)) fun n ↦ ?_
  have hcast : Function.Injective fun j : ι × Fin n ↦ (j.1, (j.2 : ℕ)) :=
    Function.Injective.prodMap Function.injective_id Fin.val_injective
  let e := Fintype.equivFin (ι × Fin n)
  set y : ι × Fin n → E := fun j ↦ (√(n : ℝ))⁻¹ • x j.1
  have hn := (hA.precomp hcast).eLpNorm_sum_smul_eq_ofReal_steinhausMoment e y
  simp only at hn
  rw [hn, hn]
  have hy := h _ (y ∘ e.symm)
  rcases le_or_gt 0 C with hC | hC
  · rw [← ENNReal.ofReal_mul hC]
    exact ENNReal.ofReal_le_ofReal hy
  · rw [ENNReal.ofReal_of_nonpos (hy.trans
      (mul_nonpos_of_nonpos_of_nonneg hC.le (steinhausMoment_nonneg _)))]
    exact zero_le

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.IndependentSeries.ChaosMoments.Complex
public import TauCeti.Probability.IndependentSeries.GaussianExpSquare
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.LinearAlgebra.Complex.Module
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.MeasureTheory.Function.Lp.ScalarEvaluation
import TauCeti.Order.Filter.AtTopBot.Parity
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Modulus
import TauCeti.Probability.Distributions.Gaussian.Series
import TauCeti.Probability.HasLaw
import TauCeti.Probability.Independence.Basic

/-!
# Exponential square integrability of circular Gaussian series

Let `γᵢ` be independent standard circular Gaussian variables, with second absolute moment one,
and let `xᵢ` be vectors in a complex normed space `E`. Suppose that the partial sums
`Sₙ = ∑ i < n, γᵢ xᵢ` converge in some positive finite moment to a random vector `S`. This file
determines exactly for which real `δ` the function `exp (δ ‖S‖²)` is integrable: precisely when
`δ σ² < 1`, where `σ² = sup {𝔼 |f(S)|² : ‖f‖ ≤ 1}` is the supremum over complex-linear functionals
of the second moments of the scalar projections of `S`. The finite case is
`TauCeti.integrable_exp_mul_norm_sq_complexGaussianSum_iff`, and the real analogue, with
threshold `2 δ σ² < 1`, is
`ProbabilityTheory.iIndepFun.integrable_exp_mul_norm_sq_iff_of_hasLaw_gaussianReal`.

## Main results

* `ProbabilityTheory.iIndepFun.integrable_exp_mul_norm_sq_iff_of_hasLaw_properComplexGaussianScalar`
  gives the exact integrability threshold for circular Gaussian series.

## Implementation notes

Writing `γᵢ = (gᵢ + i gᵢ') / √2` with independent real standard Gaussians `gᵢ = √2 Re γᵢ` and
`gᵢ' = √2 Im γᵢ`, each term splits as `γᵢ xᵢ = gᵢ (xᵢ / √2) + gᵢ' (i xᵢ / √2)`. Interleaving these
two real terms gives a real Gaussian series on the underlying real space of `E` whose even partial
sums are the `Sₙ`, and whose odd partial sums differ from them by a single term that tends to zero.
This real series converges to `S`, so the real threshold applies. For a real functional `φ` the
variance of `φ(S)` is the sum of the squared real coefficients; for `φ = Re f` and `φ = Im f` the
two coefficients of index `i` contribute `|f(xᵢ)|² / 2` in both cases. Hence
`𝔼 |f(S)|² = 2 𝔼 (Re f(S))²`, and since every real functional is the real part of a complex one of
the same norm, the real supremum of variances is half of `σ²`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §6.4, pp. 34–37. The exact threshold refines the exponential integrability
  of Gaussian series proved there.
-/

public section

open MeasureTheory ProbabilityTheory Filter Real
open TauCeti.Probability (partialSum partialSum_apply partialSum_succ
  aestronglyMeasurable_partialSum
  properComplexGaussianScalar map_finTwo_sqrt_two_re_im_properComplexGaussianScalar)
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory.iIndepFun

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℂ E]
  {μ : Measure Ω} {a : ℕ → Ω → ℂ} {S : Ω → E} {r : ℝ}

section Realification

/-- The real coordinates `√2 Re z` and `√2 Im z` of a complex number. -/
private noncomputable def reIm (z : ℂ) : Fin 2 → ℝ := ![√2 * z.re, √2 * z.im]

/-- The real vectors `v / √2` and `i v / √2` paired with the coordinates `reIm`. -/
private noncomputable def vecReIm (v : E) : Fin 2 → E :=
  ![(√2)⁻¹ • v, (√2)⁻¹ • (Complex.I • v)]

private theorem measurable_reIm : Measurable reIm := by
  refine measurable_pi_iff.2 fun b ↦ ?_
  fin_cases b
  · exact measurable_const.mul Complex.measurable_re
  · exact measurable_const.mul Complex.measurable_im

private theorem sum_reIm_smul_vecReIm (z : ℂ) (v : E) :
    ∑ b, reIm z b • vecReIm v b = z • v := by
  have h (t : ℝ) : √2 * t * (√2)⁻¹ = t := by field_simp
  simp only [reIm, vecReIm, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, smul_smul, h]
  exact Complex.re_smul_add_im_smul z v

/-- The interleaved real coefficients `√2 Re γ₀, √2 Im γ₀, √2 Re γ₁, …` of a complex sequence. -/
private noncomputable def realCoeff (a : ℕ → Ω → ℂ) (j : ℕ) (ω : Ω) : ℝ :=
  reIm (a (Nat.divModEquiv 2 j).1 ω) (Nat.divModEquiv 2 j).2

/-- The interleaved real vectors `x₀ / √2, i x₀ / √2, x₁ / √2, …` of a sequence in `E`. -/
private noncomputable def realVec (x : ℕ → E) (j : ℕ) : E :=
  vecReIm (x (Nat.divModEquiv 2 j).1) (Nat.divModEquiv 2 j).2

omit [MeasurableSpace Ω] in
private theorem realCoeff_smul_realVec (x : ℕ → E) (k : ℕ) (b : Fin 2) (ω : Ω) :
    realCoeff a (k * 2 + b) ω • realVec x (k * 2 + b) = reIm (a k ω) b • vecReIm (x k) b := by
  rw [← Nat.divModEquiv_symm_apply 2 (k, b)]
  simp only [realCoeff, realVec, Equiv.apply_symm_apply]

private theorem hasLaw_realCoeff (ha : ∀ i, HasLaw (a i) properComplexGaussianScalar μ) (j : ℕ) :
    HasLaw (realCoeff a j) (gaussianReal 0 1) μ := by
  have hl := (HasLaw.mk measurable_reIm.aemeasurable
    map_finTwo_sqrt_two_re_im_properComplexGaussianScalar).comp (ha (Nat.divModEquiv 2 j).1)
  exact (TauCeti.Probability.hasLaw_pi_iff.mp hl).2 (Nat.divModEquiv 2 j).2

private theorem iIndepFun_realCoeff (hi : iIndepFun a μ)
    (ha : ∀ i, HasLaw (a i) properComplexGaussianScalar μ) :
    iIndepFun (realCoeff a) μ := by
  have := hi.isProbabilityMeasure
  obtain ⟨a', ham, hae, -, hi'⟩ :=
    hi.exists_measurable_ae_eq (s := Set.univ) (fun i _ ↦ (ha i).aemeasurable) 0
  have ha' (i : ℕ) : HasLaw (a' i) properComplexGaussianScalar μ :=
    (ha i).congr (hae i trivial).symm
  have h1 : iIndepFun (fun i ω ↦ reIm (a' i ω)) μ :=
    hi'.comp (fun _ ↦ reIm) fun _ ↦ measurable_reIm
  have h2 (i : ℕ) : iIndepFun (fun b ω ↦ reIm (a' i ω) b) μ := by
    have hl := (HasLaw.mk measurable_reIm.aemeasurable
      map_finTwo_sqrt_two_re_im_properComplexGaussianScalar).comp (ha' i)
    exact (TauCeti.Probability.hasLaw_pi_iff.mp hl).1
  refine ((iIndepFun_uncurry' (X := fun i b ω ↦ reIm (a' i ω) b)
    (fun i b ↦ (measurable_pi_apply b).comp (measurable_reIm.comp (ham i))) h1 h2).precomp
      (Nat.divModEquiv 2).injective).congr fun j ↦ ?_
  filter_upwards [hae (Nat.divModEquiv 2 j).1 trivial] with ω hω
  simp only [realCoeff, hω]

omit [MeasurableSpace Ω] in
/-- The even partial sums of the interleaved real series are the partial sums of the circular
series. -/
private theorem partialSum_realCoeff_mul_two (x : ℕ → E) (n : ℕ) :
    partialSum (fun j ω ↦ realCoeff a j ω • realVec x j) (n * 2) =
      partialSum (fun i ω ↦ a i ω • x i) n := by
  funext ω
  simp only [partialSum_apply]
  rw [Nat.mul_comm n 2, Finset.sum_range_two_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simpa only [Fin.sum_univ_two, ← realCoeff_smul_realVec (a := a) x k,
    Fin.val_zero, Fin.val_one, add_zero, Nat.mul_comm 2 k] using
    sum_reIm_smul_vecReIm (a k ω) (x k)

omit [MeasurableSpace Ω] in
/-- The odd partial sums of the interleaved real series differ from the even ones by a term
dominated by the next term of the circular series. -/
private theorem norm_partialSum_realCoeff_mul_two_add_one_sub_le (x : ℕ → E) (n : ℕ) (ω : Ω) :
    ‖partialSum (fun j ω ↦ realCoeff a j ω • realVec x j) (n * 2 + 1) ω -
        partialSum (fun i ω ↦ a i ω • x i) n ω‖ ≤ ‖a n ω • x n‖ := by
  have h0 := realCoeff_smul_realVec (a := a) x n 0 ω
  simp only [Fin.val_zero, add_zero] at h0
  rw [← partialSum_realCoeff_mul_two, partialSum_succ,
    add_sub_cancel_left, h0, norm_smul, norm_smul]
  simp only [reIm, vecReIm, Matrix.cons_val_zero, norm_smul, Real.norm_eq_abs, abs_mul,
    abs_inv, abs_of_nonneg (Real.sqrt_nonneg 2)]
  have h2 : √2 * |(a n ω).re| * ((√2)⁻¹ * ‖x n‖) = |(a n ω).re| * ‖x n‖ := by
    field_simp
  rw [h2]
  exact mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm _) (norm_nonneg _)

end Realification

section Convergence

/-- The interleaved real series converges to the limit of the circular series in `L²`. -/
private theorem tendsto_eLpNorm_partialSum_realCoeff_sub (hi : iIndepFun a μ)
    (ha : ∀ i, HasLaw (a i) properComplexGaussianScalar μ) (x : ℕ → E) (hr : 0 < r)
    (hS : Tendsto (fun n ↦ eLpNorm
      (partialSum (fun i ω ↦ a i ω • x i) n - S) (.ofReal r) μ) atTop (𝓝 0)) :
    MemLp S 2 μ ∧ Tendsto (fun m ↦ eLpNorm
      (partialSum (fun j ω ↦ realCoeff a j ω • realVec x j) m - S) 2 μ) atTop (𝓝 0) := by
  obtain ⟨hS2, hconv⟩ :=
    hi.memLp_and_tendsto_eLpNorm_partialSum_sub_of_isUnitLaw_or_isStandardGaussianLaw ha
      (Or.inr Measure.isStandardGaussianLaw_properComplexGaussianScalar) x hr two_pos hS
  rw [ENNReal.ofReal_ofNat] at hS2 hconv
  refine ⟨hS2, ?_⟩
  set A := partialSum (fun i ω ↦ a i ω • x i)
  set G := partialSum (fun j ω ↦ realCoeff a j ω • realVec x j)
  have hA (n : ℕ) : AEStronglyMeasurable (A n) μ :=
    aestronglyMeasurable_partialSum fun i _ ↦
      (ha i).aemeasurable.aestronglyMeasurable.smul_const (x i)
  have hG (m : ℕ) : AEStronglyMeasurable (G m) μ :=
    aestronglyMeasurable_partialSum fun j _ ↦
      (hasLaw_realCoeff ha j).aemeasurable.aestronglyMeasurable.smul_const _
  apply TauCeti.tendsto_of_tendsto_two_mul_of_tendsto_two_mul_add_one
  · simpa only [G, A, Nat.mul_comm 2, partialSum_realCoeff_mul_two] using hconv
  -- Each odd partial sum is within one circular term of an even partial sum.
  have hbound (k : ℕ) : eLpNorm (G (2 * k + 1) - S) 2 μ ≤
      eLpNorm (A k - S) 2 μ +
        (eLpNorm (A (k + 1) - S) 2 μ + eLpNorm (A k - S) 2 μ) := by
    rw [Nat.mul_comm 2 k]
    have hT : eLpNorm (G (k * 2 + 1) - A k) 2 μ ≤
        eLpNorm ((A (k + 1) - S) - (A k - S)) 2 μ := by
      refine eLpNorm_mono ((hG (k * 2 + 1)).sub (hA k)) fun ω ↦ ?_
      have hstep : A (k + 1) ω - A k ω = a k ω • x k := by
        simp only [A, partialSum_succ, add_sub_cancel_left]
      simp only [Pi.sub_apply, sub_sub_sub_cancel_right, hstep]
      exact norm_partialSum_realCoeff_mul_two_add_one_sub_le x k ω
    calc eLpNorm (G (k * 2 + 1) - S) 2 μ
        = eLpNorm ((A k - S) + (G (k * 2 + 1) - A k)) 2 μ := by
          rw [sub_add_sub_cancel']
      _ ≤ eLpNorm (A k - S) 2 μ + eLpNorm (G (k * 2 + 1) - A k) 2 μ :=
          eLpNorm_add_le one_le_two
      _ ≤ _ := by
          gcongr
          exact hT.trans (eLpNorm_sub_le one_le_two)
  have h1 := hconv.comp (tendsto_add_atTop_nat 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ ↦ bot_le) hbound
  simpa using hconv.add (h1.add hconv)

end Convergence

section Threshold

/-- For a real functional `φ`, the variance of `φ(S)` is the sum over `i` of the squares of `φ`
at the two real vectors `xᵢ / √2` and `i xᵢ / √2`. -/
private theorem hasSum_sum_sq_vecReIm (hi : iIndepFun a μ)
    (ha : ∀ i, HasLaw (a i) properComplexGaussianScalar μ) (x : ℕ → E) (hr : 0 < r)
    (hS : Tendsto (fun n ↦ eLpNorm
      (partialSum (fun i ω ↦ a i ω • x i) n - S) (.ofReal r) μ) atTop (𝓝 0))
    (φ : StrongDual ℝ E) :
    HasSum (fun i ↦ ∑ b, φ (vecReIm (x i) b) ^ 2) (∫ ω, φ (S ω) ^ 2 ∂μ) := by
  have hm : TendstoInMeasure μ
      (fun n ω ↦ ∑ j ∈ Finset.range n, φ (realVec x j) * realCoeff a j ω) atTop
      fun ω ↦ φ (S ω) := by
    have h := (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero
      (tendsto_eLpNorm_partialSum_realCoeff_sub hi ha x hr hS).2).uniformContinuous_comp
        φ.uniformContinuous
    simpa [partialSum_apply, map_sum, mul_comm] using h
  have h := hasSum_sq_of_tendstoInMeasure_sum_mul_gaussianReal (iIndepFun_realCoeff hi ha)
    (hasLaw_realCoeff ha) _ hm
  have h' := ((Nat.divModEquiv 2).symm.hasSum_iff.2 h).prod_fiberwise fun i ↦ hasSum_fintype _
  simpa only [Function.comp_def, realVec, Equiv.apply_symm_apply] using h'

/-- **The variance of a complex projection.** For a complex functional `f`, the second moment of
`f(S)` is twice that of its real part, `𝔼 |f(S)|² = 2 𝔼 (Re f(S))²`. -/
private theorem integral_norm_sq_eq_two_mul_integral_re_sq (hi : iIndepFun a μ)
    (ha : ∀ i, HasLaw (a i) properComplexGaussianScalar μ) (x : ℕ → E) (hr : 0 < r)
    (hS : Tendsto (fun n ↦ eLpNorm
      (partialSum (fun i ω ↦ a i ω • x i) n - S) (.ofReal r) μ) atTop (𝓝 0))
    (f : StrongDual ℂ E) :
    ∫ ω, ‖f (S ω)‖ ^ 2 ∂μ = 2 * ∫ ω, (f (S ω)).re ^ 2 ∂μ := by
  have hf2 : MemLp (fun ω ↦ f (S ω)) 2 μ :=
    f.comp_memLp' (tendsto_eLpNorm_partialSum_realCoeff_sub hi ha x hr hS).1
  have hre := hasSum_sum_sq_vecReIm hi ha x hr hS (Complex.reCLM.comp (f.restrictScalars ℝ))
  have him := hasSum_sum_sq_vecReIm hi ha x hr hS (Complex.imCLM.comp (f.restrictScalars ℝ))
  -- Both real projections give the coefficient sums `∑ |f(xᵢ)|² / 2`.
  have hcoeff (i : ℕ) : ∑ b, (Complex.imCLM.comp (f.restrictScalars ℝ)) (vecReIm (x i) b) ^ 2 =
      ∑ b, (Complex.reCLM.comp (f.restrictScalars ℝ)) (vecReIm (x i) b) ^ 2 := by
    simp [vecReIm, Fin.sum_univ_two, ContinuousLinearMap.map_smul_of_tower]
    ring
  rw [funext hcoeff] at him
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    Complex.reCLM_apply, Complex.imCLM_apply] at hre him
  have heq : ∫ ω, (f (S ω)).im ^ 2 ∂μ = ∫ ω, (f (S ω)).re ^ 2 ∂μ := him.unique hre
  calc ∫ ω, ‖f (S ω)‖ ^ 2 ∂μ = ∫ ω, ((f (S ω)).re ^ 2 + (f (S ω)).im ^ 2) ∂μ := by
        congr 1
        funext ω
        rw [Complex.sq_norm, Complex.normSq_apply]
        ring
    _ = ∫ ω, (f (S ω)).re ^ 2 ∂μ + ∫ ω, (f (S ω)).im ^ 2 ∂μ :=
        integral_add hf2.re.integrable_sq hf2.im.integrable_sq
    _ = 2 * ∫ ω, (f (S ω)).re ^ 2 ∂μ := by rw [heq]; ring

end Threshold

/-- **Exact exponential square integrability of circular Gaussian series.** Let the partial sums
of `∑ i, γᵢ xᵢ`, with independent standard circular Gaussian coefficients, converge to `S` in some
positive finite moment. Then `exp (δ ‖S‖²)` is integrable exactly when `δ σ² < 1`, where
`σ² = sup {𝔼 |f(S)|² : ‖f‖ ≤ 1}` is the supremum over complex-linear functionals of the second
moments of the scalar projections of `S`. -/
theorem integrable_exp_mul_norm_sq_iff_of_hasLaw_properComplexGaussianScalar
    (hi : iIndepFun a μ) (ha : ∀ i, HasLaw (a i) properComplexGaussianScalar μ) (x : ℕ → E)
    (hr : 0 < r) (hS : Tendsto (fun n ↦ eLpNorm
      (partialSum (fun i ω ↦ a i ω • x i) n - S) (.ofReal r) μ) atTop (𝓝 0)) (δ : ℝ) :
    Integrable (fun ω ↦ exp (δ * ‖S ω‖ ^ 2)) μ ↔
      δ * (⨆ f : {f : StrongDual ℂ E // ‖f‖ ≤ 1}, ∫ ω, ‖f.val (S ω)‖ ^ 2 ∂μ) < 1 := by
  have hG := (tendsto_eLpNorm_partialSum_realCoeff_sub hi ha x hr hS).2
  rw [integrable_exp_mul_norm_sq_iff_of_hasLaw_gaussianReal (iIndepFun_realCoeff hi ha)
      (hasLaw_realCoeff ha) (realVec x) two_pos (by rwa [ENNReal.ofReal_ofNat]) δ,
    TauCeti.iSup_integral_norm_sq_eq_two_mul
      (integral_norm_sq_eq_two_mul_integral_re_sq hi ha x hr hS)]
  constructor <;> intro h <;> linarith

end ProbabilityTheory.iIndepFun

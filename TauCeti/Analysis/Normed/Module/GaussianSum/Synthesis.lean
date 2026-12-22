/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.GaussianSum.Cotype.Basic
public import TauCeti.Analysis.Normed.Module.TypeCotype.Basic
public import Mathlib.MeasureTheory.Function.SimpleFunc
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import TauCeti.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Normed.Module.GaussianSum.Comparison
import TauCeti.Analysis.Normed.Module.TypeCotype.Length
import TauCeti.Analysis.Normed.Operator.AbsolutelySumming.Gaussian
import TauCeti.Analysis.Normed.Operator.AbsolutelySumming.Pietsch
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp
import TauCeti.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.MeasureTheory.Function.LpSeminorm.Support

/-!
# Gaussian cotype and type bounds for scalar synthesis

Suppose a finite family of real square-integrable functions `f i` defines a scalar
synthesis operator `a ↦ ∑ i, a i • f i` from Euclidean space into `L²(μ)`, and write
`Sx = ∑ i, f i • x i` for its action on vectors `x i` of a real normed space `E`.
The Gaussian second moment `G₂(x) = gaussianSecondMoment x` is extremal for the two scalar
frame bounds, with the Gaussian type and cotype constants of `E` as the only cost:

* If the scalar synthesis has norm at most `A` and `E` has Gaussian cotype two with constant
  `C`, then `‖Sx‖₂ ≤ C * A * G₂(x)` (`TauCeti.HasGaussianCotype.lpNorm_sum_smul_le`).
* If `B * ‖a‖ ≤ ‖∑ i, a i • f i‖₂` for all scalar `a`, then
  `B * G₂(x) ≤ τᵍ * ‖Sx‖₂`, where `τᵍ` is the optimal Gaussian type-two constant
  `TypeCotype.tau E (gaussianReal 0 1) 2 2`
  (`TauCeti.TypeCotype.mul_gaussianSecondMoment_le_tau_mul_eLpNorm_sum_smul`).

The measure is arbitrary, and the vector space need not be complete. Each bound uses only
its own scalar frame inequality. For orthonormal or disjointly supported columns both apply.

The upper bound uses the Gaussian cotype bound for the absolutely two-summing norm
of `gaussianSumCLM x`, followed by integrated Pietsch domination. Restricting
to a sigma-finite support of the coefficient vector removes any finiteness
assumption on the original measure.

The lower bound is first proved for a simple `E`-valued function `G` taking the value `c` on a
cell of measure `m_c`. The weighted values `√m_c • c` form a finite family whose `ℓ²` norm is the
`L²` norm of `G`, and whose scalar covariance against every functional is that of `G`
(`MeasureTheory.SimpleFunc.ofReal_gaussianSecondMoment_le_tau_mul_eLpNorm`). Gaussian type and
Gaussian covariance comparison then bound every family whose covariance `G` dominates. For
general coefficients, approximate the coefficient vector in `L²` by simple functions; an error
`δ` lowers the scalar frame bound by at most `δ`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §7.1, pp. 69–71.
-/

public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace TauCeti

variable {Ω ι κ E : Type*} [MeasurableSpace Ω] [Fintype ι] [Fintype κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure Ω} {C : ℝ≥0}

private theorem integral_norm_sq_synthesis_le [SFinite μ]
    (hE : HasGaussianCotype E 2 C) {f : ι → Ω → ℝ}
    (hf : ∀ i, MemLp (f i) 2 μ) (x : ι → E) {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ a : EuclideanSpace ℝ ι,
      lpNorm (fun ω ↦ ∑ i, f i ω * a i) 2 μ ≤ A * ‖a‖) :
    (∫ ω, ‖∑ i, f i ω • x i‖ ^ 2 ∂μ) ≤
      (C * gaussianSecondMoment x) ^ 2 * A ^ 2 := by
  classical
  let F : Ω → EuclideanSpace ℝ ι := fun ω ↦ WithLp.toLp 2 (fun i ↦ f i ω)
  have hF : MemLp F 2 μ := MemLp.of_eval_piLp hf
  have hsum : (gaussianSumCLM x).summingENorm 2 ≤
      ENNReal.ofReal (C * gaussianSecondMoment x) := by
    simpa only [gaussianSumCLM_basisFun] using
      (gaussianSumCLM x).summingENorm_two_le_of_hasGaussianCotype
        (EuclideanSpace.basisFun ι ℝ) hE
  have hscalar (φ : StrongDual ℝ (EuclideanSpace ℝ ι)) (hφ : ‖φ‖ ≤ 1) :
      (∫ ω, ‖φ (F ω)‖ ^ (2 : ℝ≥0∞).toReal ∂μ) ≤ A ^ 2 := by
    let a := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm φ
    have ha : ‖a‖ ≤ 1 := by simpa only [a, LinearIsometryEquiv.norm_map] using hφ
    have heq (ω : Ω) : φ (F ω) = ∑ i, f i ω * a i := by
      rw [← (EuclideanSpace.basisFun ι ℝ).sum_repr (F ω), map_sum]
      simp [F, a, EuclideanSpace.toDual_symm_apply]
    have hm : AEStronglyMeasurable (fun ω ↦ φ (F ω)) μ :=
      (φ.comp_memLp' hF).aestronglyMeasurable
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    rw [← lpNorm_natCast_pow_eq_integral_norm_pow hm (n := 2) (by decide)]
    have hnorm : lpNorm (fun ω ↦ φ (F ω)) 2 μ ≤ A := by
      simp_rw [heq]
      exact (h a).trans ((mul_le_mul_of_nonneg_left ha hA).trans_eq (mul_one A))
    exact pow_le_pow_left₀ (lpNorm_nonneg) hnorm 2
  simpa only [gaussianSumCLM_apply, ENNReal.toReal_ofNat, Real.rpow_two] using
    (gaussianSumCLM x).integral_norm_apply_rpow_le_of_summingENorm_le (p := 2)
      (by simp) (mul_nonneg C.coe_nonneg (gaussianSecondMoment_nonneg x)) hsum hF hscalar

/-- A scalar `L²` synthesis bound gives the corresponding vector-valued bound
in a space of Gaussian cotype two. The measure can be arbitrary, the index type
can be empty, and completeness of the vector space is not required. -/
theorem HasGaussianCotype.lpNorm_sum_smul_le (hE : HasGaussianCotype E 2 C)
    {f : ι → Ω → ℝ} (hf : ∀ i, MemLp (f i) 2 μ) (x : ι → E)
    {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ a : EuclideanSpace ℝ ι,
      lpNorm (fun ω ↦ ∑ i, f i ω * a i) 2 μ ≤ A * ‖a‖) :
    lpNorm (fun ω ↦ ∑ i, f i ω • x i) 2 μ ≤ C * A * gaussianSecondMoment x := by
  classical
  let F : Ω → EuclideanSpace ℝ ι := fun ω ↦ WithLp.toLp 2 (fun i ↦ f i ω)
  have hF : MemLp F 2 μ := MemLp.of_eval_piLp hf
  obtain ⟨s, hs, hzero, hfinite⟩ := hF.aefinStronglyMeasurable (by simp) |>.exists_set_sigmaFinite
  have := hfinite
  have hzero' : ∀ᵐ ω ∂μ, ω ∉ s → ∀ i, f i ω = 0 := by
    have hzero := (ae_restrict_iff' hs.compl).mp hzero
    filter_upwards [hzero] with ω hω hωs i
    exact congrArg (fun v : EuclideanSpace ℝ ι ↦ v i) (hω hωs)
  have hscalar (a : EuclideanSpace ℝ ι) :
      lpNorm (fun ω ↦ ∑ i, f i ω * a i) 2 (μ.restrict s) =
        lpNorm (fun ω ↦ ∑ i, f i ω * a i) 2 μ := by
    rw [lpNorm, lpNorm, eLpNorm_restrict_eq_of_ae_compl_eq_zero]
    filter_upwards [hzero'] with ω hω hωs
    simp [hω hωs]
  have hbound := integral_norm_sq_synthesis_le hE (fun i ↦ (hf i).restrict s) x hA
    (fun a ↦ by rw [hscalar]; exact h a)
  rw [setIntegral_eq_integral_of_ae_compl_eq_zero] at hbound
  swap
  · filter_upwards [hzero'] with ω hω hωs
    simp [hω hωs]
  have hm := Finset.aestronglyMeasurable_fun_sum Finset.univ
    (fun i _ ↦ (hf i).aestronglyMeasurable.smul_const (x i))
  rw [lpNorm_two_eq_sqrt_integral_norm_sq hm]
  apply Real.sqrt_le_iff.mpr
  refine ⟨mul_nonneg (mul_nonneg C.coe_nonneg hA) (gaussianSecondMoment_nonneg x),
    hbound.trans_eq ?_⟩
  ring

/-- The extended-seminorm form of the Gaussian cotype synthesis estimate.
Only the upper scalar synthesis bound is needed. -/
theorem HasGaussianCotype.eLpNorm_sum_smul_le (hE : HasGaussianCotype E 2 C)
    {f : ι → Ω → ℝ} (hf : ∀ i, MemLp (f i) 2 μ) (x : ι → E) {A : ℝ≥0}
    (h : ∀ a : EuclideanSpace ℝ ι,
      eLpNorm (fun ω ↦ ∑ i, f i ω * a i) 2 μ ≤ A * ENNReal.ofReal ‖a‖) :
    eLpNorm (fun ω ↦ ∑ i, f i ω • x i) 2 μ ≤
      C * A * ENNReal.ofReal (gaussianSecondMoment x) := by
  have hF : MemLp (fun ω ↦ WithLp.toLp 2 (fun i ↦ f i ω)) 2 μ :=
    MemLp.of_eval_piLp hf
  have hS : MemLp (fun ω ↦ ∑ i, f i ω • x i) 2 μ := by
    simpa only [gaussianSumCLM_apply, Function.comp_def] using
      (gaussianSumCLM x).comp_memLp' hF
  have hreal (a : EuclideanSpace ℝ ι) :
      lpNorm (fun ω ↦ ∑ i, f i ω * a i) 2 μ ≤ A * ‖a‖ := by
    simpa only [toReal_eLpNorm, ENNReal.toReal_mul, ENNReal.coe_toReal,
      ENNReal.toReal_ofReal (norm_nonneg a)] using
      ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top) (h a)
  rw [← ofReal_lpNorm hS, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg,
    ← ENNReal.ofReal_mul (mul_nonneg C.coe_nonneg A.coe_nonneg)]
  exact ENNReal.ofReal_le_ofReal (hE.lpNorm_sum_smul_le hf x A.coe_nonneg hreal)

/-- The weighted values `√m_c • c` of a square-integrable simple function, where `m_c` is the
measure of the cell on which it takes the value `c`, compute the integral of its squared norm
after any continuous linear map. -/
private theorem integral_norm_sq_comp_simpleFunc {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (G : SimpleFunc Ω E) (hG : MemLp G 2 μ) (ψ : E →L[ℝ] F) :
    ∫ ω, ‖ψ (G ω)‖ ^ 2 ∂μ =
      ∑ c : G.range, ‖ψ (√(μ.real (G ⁻¹' {(c : E)})) • (c : E))‖ ^ 2 := by
  have hGi : Integrable G μ := (SimpleFunc.memLp_iff_integrable (by simp)).mp hG
  have hint : Integrable (G.map fun c ↦ ‖ψ c‖ ^ 2) μ := by
    simpa [SimpleFunc.coe_map, Function.comp_def] using
      (ψ.comp_memLp' hG).integrable_norm_pow two_ne_zero
  rw [Finset.sum_coe_sort G.range (fun c ↦ ‖ψ (√(μ.real (G ⁻¹' {c})) • c)‖ ^ 2)]
  calc ∫ ω, ‖ψ (G ω)‖ ^ 2 ∂μ = (G.map fun c ↦ ‖ψ c‖ ^ 2).integral μ := by
        rw [SimpleFunc.integral_eq_integral _ hint]
        simp [SimpleFunc.coe_map]
    _ = _ := by
        rw [SimpleFunc.map_integral G _ hGi (by simp)]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [map_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
          Real.sq_sqrt measureReal_nonneg, smul_eq_mul]

/-- **Gaussian type for simple functions.** If the scalar covariance of a finite family `z`
is dominated by that of a square-integrable simple function `G`, then the Gaussian second
moment of `z` is at most the optimal Gaussian type-two constant times the `L²` norm of `G`. -/
theorem _root_.MeasureTheory.SimpleFunc.ofReal_gaussianSecondMoment_le_tau_mul_eLpNorm
    (G : SimpleFunc Ω E) (hG : MemLp G 2 μ) (z : κ → E)
    (h : ∀ φ : StrongDual ℝ E, ∑ k, |φ (z k)| ^ 2 ≤ ∫ ω, |φ (G ω)| ^ 2 ∂μ) :
    ENNReal.ofReal (gaussianSecondMoment z) ≤
      TypeCotype.tau E (gaussianReal 0 1) 2 2 * eLpNorm G 2 μ := by
  let y : G.range → E := fun c ↦ √(μ.real (G ⁻¹' {(c : E)})) • (c : E)
  have hzy : gaussianSecondMoment z ≤ gaussianSecondMoment y :=
    gaussianSecondMoment_le_of_weakTwo_le z y fun φ ↦ (h φ).trans_eq <| by
      simpa only [Real.norm_eq_abs] using integral_norm_sq_comp_simpleFunc G hG φ
  have hnorm : ENNReal.ofReal ‖WithLp.toLp 2 y‖ = eLpNorm G 2 μ := by
    rw [hG.eLpNorm_two_eq_ofReal_sqrt_integral, PiLp.norm_eq_of_L2]
    simpa using congrArg (fun t ↦ ENNReal.ofReal √t)
      (integral_norm_sq_comp_simpleFunc G hG (ContinuousLinearMap.id ℝ E)).symm
  have hy := TypeCotype.typeAt_card_le_iff.mp
    (TypeCotype.typeAt_le_tau (E := E) (ν := gaussianReal 0 1) (p := 2) (s := 2)
      (Fintype.card G.range)) y
  rw [Measure.lawNorm_gaussianReal_two, hnorm] at hy
  exact (ENNReal.ofReal_le_ofReal hzy).trans hy

/-- A functional composed with the Gaussian synthesis map of `x` has norm at most the
Euclidean norm of its values on `x`. -/
private theorem enorm_comp_gaussianSumCLM_le (x : ι → E) (φ : StrongDual ℝ E) :
    ‖φ.comp (gaussianSumCLM x)‖ₑ ≤ ENNReal.ofReal ‖WithLp.toLp 2 fun i ↦ φ (x i)‖ := by
  rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
  have hv : φ.comp (gaussianSumCLM x) v = ∑ i, v i * φ (x i) := by
    simp [gaussianSumCLM_apply, map_sum, map_smul]
  rw [hv, Real.norm_eq_abs, mul_comm]
  calc |∑ i, v i * φ (x i)| = |inner ℝ v (WithLp.toLp 2 fun i ↦ φ (x i))| := by
        simp [PiLp.inner_apply, mul_comm]
    _ ≤ ‖v‖ * ‖WithLp.toLp 2 fun i ↦ φ (x i)‖ := abs_real_inner_le_norm _ _

/-- Replacing the coefficient vector `F` by a simple function at `L²` distance at most `δ`
lowers the scalar frame bound by at most `δ` and raises the vector-valued `L²` norm by at most
`‖gaussianSumCLM x‖ * δ`, so the simple case of the lower synthesis bound applies. -/
private theorem sub_mul_gaussianSecondMoment_le {F : Ω → EuclideanSpace ℝ ι}
    (x : ι → E) {B δ : ℝ≥0}
    (h : ∀ φ : StrongDual ℝ E, B * ENNReal.ofReal ‖WithLp.toLp 2 fun i ↦ φ (x i)‖ ≤
      eLpNorm (fun ω ↦ φ (gaussianSumCLM x (F ω))) 2 μ)
    (H : SimpleFunc Ω (EuclideanSpace ℝ ι)) (hH : MemLp H 2 μ)
    (hHF : eLpNorm (⇑H - F) 2 μ ≤ δ) :
    (B - δ) * ENNReal.ofReal (gaussianSecondMoment x) ≤
      TypeCotype.tau E (gaussianReal 0 1) 2 2 *
        (eLpNorm (fun ω ↦ gaussianSumCLM x (F ω)) 2 μ + ‖gaussianSumCLM x‖ₑ * δ) := by
  set L := gaussianSumCLM x
  let G := H.map L
  have hG : MemLp G 2 μ := by simpa [G, SimpleFunc.coe_map] using L.comp_memLp' hH
  have hGF : eLpNorm G 2 μ ≤ eLpNorm (fun ω ↦ L (F ω)) 2 μ + ‖L‖ₑ * δ := by
    calc eLpNorm G 2 μ = eLpNorm ((fun ω ↦ L (F ω)) + fun ω ↦ L ((⇑H - F) ω)) 2 μ := by
          congr 1
          funext ω
          simp [G]
      _ ≤ _ := (eLpNorm_add_le one_le_two).trans (by grw [L.eLpNorm_comp_le (u := ⇑H - F), hHF])
  set c : ℝ := ((B - δ : ℝ≥0) : ℝ)
  have hdom (φ : StrongDual ℝ E) : ∑ k, |φ (c • x k)| ^ 2 ≤ ∫ ω, |φ (G ω)| ^ 2 ∂μ := by
    set a := ‖WithLp.toLp 2 fun i ↦ φ (x i)‖
    have hFG : eLpNorm (fun ω ↦ φ (L (F ω))) 2 μ ≤
        eLpNorm (fun ω ↦ φ (G ω)) 2 μ + ENNReal.ofReal a * δ := by
      calc eLpNorm (fun ω ↦ φ (L (F ω))) 2 μ = eLpNorm ((fun ω ↦ φ (G ω)) +
            fun ω ↦ φ.comp L ((F - ⇑H) ω)) 2 μ := by
            congr 1
            funext ω
            simp [G]
        _ ≤ _ := (eLpNorm_add_le one_le_two).trans <| by
            grw [(φ.comp L).eLpNorm_comp_le, enorm_comp_gaussianSumCLM_le, eLpNorm_sub_comm, hHF]
    have hφG : eLpNorm (fun ω ↦ φ (G ω)) 2 μ = ENNReal.ofReal √(∫ ω, ‖φ (G ω)‖ ^ 2 ∂μ) :=
      (φ.comp_memLp' hG).eLpNorm_two_eq_ofReal_sqrt_integral
    have hca : ENNReal.ofReal (c * a) ≤ eLpNorm (fun ω ↦ φ (G ω)) 2 μ := by
      rw [ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal, ENNReal.coe_sub,
        ENNReal.sub_mul fun _ _ ↦ ENNReal.ofReal_ne_top, tsub_le_iff_right,
        mul_comm (δ : ℝ≥0∞)]
      exact (h φ).trans hFG
    rw [hφG, ENNReal.ofReal_le_ofReal_iff (Real.sqrt_nonneg _),
      Real.le_sqrt (mul_nonneg (NNReal.coe_nonneg _) (norm_nonneg _))
        (integral_nonneg fun _ ↦ sq_nonneg _)] at hca
    calc ∑ k, |φ (c • x k)| ^ 2 = (c * a) ^ 2 := by
          rw [mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
          simp [mul_pow, abs_mul, sq_abs]
      _ ≤ _ := by simpa [Real.norm_eq_abs] using hca
  have hsimple := SimpleFunc.ofReal_gaussianSecondMoment_le_tau_mul_eLpNorm G hG
    (fun k ↦ c • x k) hdom
  rw [gaussianSecondMoment_smul, abs_of_nonneg (NNReal.coe_nonneg _),
    ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal, ENNReal.coe_sub] at hsimple
  exact hsimple.trans (by gcongr)

/-- Under the lower scalar frame bound, vanishing of the vector-valued synthesis forces the
vectors to vanish. -/
private theorem eq_zero_of_eLpNorm_eq_zero {F : Ω → EuclideanSpace ℝ ι} (x : ι → E) {B : ℝ≥0}
    (hB : B ≠ 0)
    (h : ∀ φ : StrongDual ℝ E, B * ENNReal.ofReal ‖WithLp.toLp 2 fun i ↦ φ (x i)‖ ≤
      eLpNorm (fun ω ↦ φ (gaussianSumCLM x (F ω))) 2 μ)
    (h0 : eLpNorm (fun ω ↦ gaussianSumCLM x (F ω)) 2 μ = 0) : x = 0 := by
  funext i
  refine SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) fun φ ↦ ?_
  have hle := (h φ).trans (φ.eLpNorm_comp_le (u := fun ω ↦ gaussianSumCLM x (F ω)))
  rw [h0, mul_zero] at hle
  have ha : (WithLp.toLp 2 fun i ↦ φ (x i) : EuclideanSpace ℝ ι) = 0 := by
    simpa [hB] using hle
  simpa using congrArg (fun v : EuclideanSpace ℝ ι ↦ v i) ha

/-- **Gaussian type bound for scalar synthesis.** If the scalar synthesis of real
square-integrable functions `f i` satisfies the lower frame bound `B * ‖a‖ ≤ ‖∑ i, a i • f i‖₂`,
then `B * G₂(x) ≤ τᵍ * ‖∑ i, f i • x i‖₂` for every finite family `x` in a real normed space,
where `τᵍ` is its optimal Gaussian type-two constant. The measure is arbitrary, the
vector space need not be complete, and `τᵍ` may be infinite. -/
theorem TypeCotype.mul_gaussianSecondMoment_le_tau_mul_eLpNorm_sum_smul
    {f : ι → Ω → ℝ} (hf : ∀ i, MemLp (f i) 2 μ) (x : ι → E) {B : ℝ≥0}
    (h : ∀ a : EuclideanSpace ℝ ι,
      B * ENNReal.ofReal ‖a‖ ≤ eLpNorm (fun ω ↦ ∑ i, f i ω * a i) 2 μ) :
    B * ENNReal.ofReal (gaussianSecondMoment x) ≤
      TypeCotype.tau E (gaussianReal 0 1) 2 2 * eLpNorm (fun ω ↦ ∑ i, f i ω • x i) 2 μ := by
  set T := TypeCotype.tau E (gaussianReal 0 1) 2 2
  let F : Ω → EuclideanSpace ℝ ι := fun ω ↦ WithLp.toLp 2 (fun i ↦ f i ω)
  have hF : MemLp F 2 μ := MemLp.of_eval_piLp hf
  set L := gaussianSumCLM x
  have hSL : (fun ω ↦ ∑ i, f i ω • x i) = fun ω ↦ L (F ω) := by
    funext ω
    simp [L, F, gaussianSumCLM_apply]
  rw [hSL]
  set S := eLpNorm (fun ω ↦ L (F ω)) 2 μ
  have hscalar (φ : StrongDual ℝ E) :
      B * ENNReal.ofReal ‖WithLp.toLp 2 fun i ↦ φ (x i)‖ ≤ eLpNorm (fun ω ↦ φ (L (F ω))) 2 μ := by
    simpa [L, F, gaussianSumCLM_apply, map_sum, map_smul] using h (WithLp.toLp 2 fun i ↦ φ (x i))
  by_cases h0 : S = 0
  · rcases eq_or_ne B 0 with rfl | hB
    · simp
    simp [eq_zero_of_eLpNorm_eq_zero x hB hscalar h0]
  by_cases hT : T = ∞
  · rw [hT, ENNReal.top_mul h0]
    exact le_top
  -- Approximate the coefficients at `L²` distance `δ` and let `δ → 0`.
  set g := ENNReal.ofReal (gaussianSecondMoment x)
  have hM : g + T * ‖L‖ₑ ≠ ∞ := by finiteness
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  set M := (g + T * ‖L‖ₑ).toNNReal
  set δ : ℝ≥0 := ε / (M + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hδM : (δ : ℝ≥0∞) * (g + T * ‖L‖ₑ) ≤ ε := by
    rw [← ENNReal.coe_toNNReal hM, ← ENNReal.coe_mul, ENNReal.coe_le_coe]
    calc δ * M ≤ δ * (M + 1) := by gcongr; exact le_add_of_nonneg_right zero_le_one
      _ = ε := div_mul_cancel₀ _ (by positivity)
  obtain ⟨H, hHF, hH⟩ :=
    hF.exists_simpleFunc_eLpNorm_sub_lt (by simp) (ENNReal.coe_ne_zero.2 hδ.ne')
  rw [eLpNorm_sub_comm] at hHF
  calc (B : ℝ≥0∞) * g ≤ ((B - δ) + δ) * g := by gcongr; exact le_tsub_add
    _ = (B - δ) * g + δ * g := add_mul _ _ _
    _ ≤ T * (S + ‖L‖ₑ * δ) + δ * g :=
        add_le_add_left (sub_mul_gaussianSecondMoment_le x hscalar H hH hHF.le) _
    _ = T * S + δ * (g + T * ‖L‖ₑ) := by ring
    _ ≤ T * S + ε := by gcongr

end TauCeti

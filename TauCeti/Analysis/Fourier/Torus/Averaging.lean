/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Torus.FourierCoeff
public import TauCeti.Analysis.Fourier.Torus.SchwartzMultiplier
public import TauCeti.MeasureTheory.Function.Lp.Dilation
import TauCeti.Analysis.Fourier.Kronecker
import TauCeti.Analysis.Normed.Operator.Dense
import TauCeti.MeasureTheory.Integral.BoundedContinuousFunction
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.MeasureTheory.Function.Holder

/-!
# Averaging rapidly oscillating periodic functions

A continuous function on the torus, evaluated at increasingly rapid Euclidean dilations,
converges weakly to its Haar mean against every integrable window. The window can take values
in any complex Banach space. Nonconstant Fourier modes vanish by the Riemann–Lebesgue lemma;
uniform approximation by Fourier polynomials gives the result for continuous functions.

Applied to powers of pointwise norms, this gives the periodic averaging limit for continuous
Banach-valued inputs used in transferring Fourier multiplier estimates to the torus.
For measurable periodic `Lᵖ` inputs and bounded compactly supported measurable windows,
`memLp_window_smul_periodic` gives localized `Lᵖ` membership and
`tendsto_rpow_mul_lpNorm_window_smul_periodic_of_memLp` gives the normalized expanding-window
limit. The cube pushforward bound `map_coe_smul_restrict_pi_Ioc_le` controls the approximation
of the periodic norm power in `L¹`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Sections 5.2 and 5.7.
-/

public noncomputable section

open MeasureTheory Filter Set Function
open scoped Topology RealInnerProductSpace ENNReal

namespace TauCeti.UnitAddTorus

open _root_.UnitAddTorus

variable {d E : Type*} [Fintype d]
  [NormedAddCommGroup E] [NormedSpace ℂ E]

private def periodicAverage {k : EuclideanSpace ℝ d → E} (hk : Integrable k) (R : ℝ) :
    C(UnitAddTorus d, ℂ) →L[ℂ] E :=
  ((ContinuousLinearMap.lsmul ℂ ℂ).boundedContinuousFunctionIntegralCLM hk).comp
    ((BoundedContinuousFunction.compContinuousCLM ℂ ℂ
      ⟨fun x ↦ fun i ↦ ((R • x) i : UnitAddCircle),
        continuous_euclidean_coe.comp (continuous_const_smul R)⟩).comp
      (ContinuousMap.linearIsometryBoundedOfCompact
        (UnitAddTorus d) ℂ ℂ).toLinearIsometry.toContinuousLinearMap)

private theorem periodicAverage_apply {k : EuclideanSpace ℝ d → E} (hk : Integrable k)
    (R : ℝ) (g : C(UnitAddTorus d, ℂ)) :
    periodicAverage hk R g = ∫ x, g (fun i ↦ ((R • x) i : UnitAddCircle)) • k x := by
  simp [periodicAverage]

private theorem norm_periodicAverage_le {k : EuclideanSpace ℝ d → E} (hk : Integrable k)
    (R : ℝ) : ‖periodicAverage hk R‖ ≤ ∫ x, ‖k x‖ := by
  have hcomp := BoundedContinuousFunction.norm_compContinuousCLM_le_one (β := ℂ) (𝕜 := ℂ)
    (⟨fun x : EuclideanSpace ℝ d ↦ fun i ↦ ((R • x) i : UnitAddCircle),
      continuous_euclidean_coe.comp (continuous_const_smul R)⟩)
  have hnorm := (ContinuousMap.linearIsometryBoundedOfCompact
    (UnitAddTorus d) ℂ ℂ).toLinearIsometry.norm_toContinuousLinearMap_le
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  have hle := (ContinuousLinearMap.lsmul ℂ ℂ (E := E)).norm_boundedContinuousFunctionIntegralCLM_le
    hk
  calc
    _ ≤ (1 * ∫ x, ‖k x‖) * (1 * 1) := by
      gcongr
      · exact hle.trans (mul_le_mul_of_nonneg_right
          ContinuousLinearMap.opNorm_lsmul_le (integral_nonneg fun x ↦ norm_nonneg _))
      · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul hcomp hnorm
          (norm_nonneg _) zero_le_one)
    _ = _ := by ring

private theorem tendsto_periodicAverage_mFourier {k : EuclideanSpace ℝ d → E}
    (hk : Integrable k) (n : d → ℤ) :
    Tendsto (fun R : ℝ ↦ periodicAverage hk R (mFourier n)) atTop
      (𝓝 ((∫ z, mFourier n z) • ∫ x, k x)) := by
  classical
  by_cases hn : n = 0
  · subst n
    simp [periodicAverage_apply, mFourier_zero]
  have hnorm : Tendsto (fun R : ℝ ↦ ‖(-R) • latticePoint n‖) atTop atTop := by
    simp only [norm_smul, norm_neg, Real.norm_eq_abs]
    exact tendsto_abs_atTop_atTop.atTop_mul_const
      ((norm_pos_iff.mpr hn).trans_le (norm_le_norm_latticePoint n))
  have hfreq : Tendsto (fun R : ℝ ↦ (-R) • latticePoint n) atTop
      (cocompact (EuclideanSpace ℝ d)) := by
    rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    exact hnorm
  have h := (tendsto_integral_exp_inner_smul_cocompact k).comp hfreq
  have hmean : (∫ z, mFourier n z) = 0 := by simp [integral_mFourier, hn]
  rw [hmean, zero_smul]
  convert h using 1
  ext R
  rw [periodicAverage_apply]
  apply integral_congr_ae
  exact .of_forall fun x ↦ by
    dsimp only
    rw [mFourier_euclidean_apply, inner_smul_left, inner_smul_right]
    simp [Circle.smul_def]

/-- Rapid Euclidean dilations of a continuous periodic scalar function converge to its Haar
mean against every Bochner-integrable window. No decay or regularity of the window is needed. -/
theorem tendsto_integral_periodic_smul {k : EuclideanSpace ℝ d → E} (hk : Integrable k)
    (g : C(UnitAddTorus d, ℂ)) :
    Tendsto (fun R : ℝ ↦ ∫ x, g (fun i ↦ ((R • x) i : UnitAddCircle)) • k x) atTop
      (𝓝 ((∫ z, g z) • ∫ x, k x)) := by
  let A := periodicAverage hk
  let B : C(UnitAddTorus d, ℂ) →L[ℂ] E :=
    (ContinuousLinearMap.smulRight (mFourierCoeffContinuousMapCLM 0) (∫ x, k x))
  have hB (g : C(UnitAddTorus d, ℂ)) : B g = (∫ z, g z) • ∫ x, k x := by
    simp [B, mFourierCoeff_zero_eq_integral]
  have hbound (R : ℝ) : ‖A R‖ ≤ ∫ x, ‖k x‖ := norm_periodicAverage_le hk R
  let S : Submodule ℂ C(UnitAddTorus d, ℂ) :=
    { carrier := {g | Tendsto (fun R : ℝ ↦ A R g) atTop (𝓝 (B g))}
      zero_mem' := by simp
      add_mem' := fun {g h} hg hh ↦ by simpa using hg.add hh
      smul_mem' := fun c {g} hg ↦ by simpa using hg.const_smul c }
  have hspan : Submodule.span ℂ (range (mFourier (d := d))) ≤ S := by
    apply Submodule.span_le.mpr
    rintro _ ⟨n, rfl⟩
    have h := tendsto_periodicAverage_mFourier hk n
    rw [← hB] at h
    exact h
  have h : Tendsto (fun R ↦ A R g) atTop (𝓝 (B g)) :=
    ContinuousLinearMap.tendsto_apply_of_dense
      (Submodule.dense_iff_topologicalClosure_eq_top.mpr span_mFourier_closure_eq_top)
      (.of_forall hbound) (fun u hu ↦ hspan hu) g
  simpa only [A, periodicAverage_apply, hB] using h

/-- Real-valued periodic averaging against an arbitrary integrable real window. -/
theorem tendsto_integral_periodic_mul {k : EuclideanSpace ℝ d → ℝ} (hk : Integrable k)
    (g : C(UnitAddTorus d, ℝ)) :
    Tendsto (fun R : ℝ ↦ ∫ x, g (fun i ↦ ((R • x) i : UnitAddCircle)) * k x) atTop
      (𝓝 ((∫ z, g z) * ∫ x, k x)) := by
  let gc : C(UnitAddTorus d, ℂ) := ⟨fun z ↦ (g z : ℂ), by fun_prop⟩
  have hkc : Integrable (fun x ↦ (k x : ℂ)) := hk.ofReal
  have h := tendsto_integral_periodic_smul hkc gc
  simp only [gc, ContinuousMap.coe_mk, smul_eq_mul] at h
  simp_rw [← Complex.ofReal_mul, integral_complex_ofReal] at h
  simpa only [Function.comp_def, ← Complex.ofReal_mul, Complex.ofReal_re] using
    Complex.continuous_re.continuousAt.tendsto.comp h

private theorem tendsto_lpNorm_smul_of_integral_norm_rpow
    {α β 𝕜 X : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    {μ : Measure α} {ν : Measure β} {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞)
    {w : α → 𝕜} {f : β → X} {q : ℝ → α → β}
    (hw : AEStronglyMeasurable w μ) (hf : AEStronglyMeasurable f ν)
    (hmeas : ∀ᶠ R in atTop, AEStronglyMeasurable (fun x ↦ w x • f (q R x)) μ)
    (h : Tendsto (fun R ↦ ∫ x, ‖w x‖ ^ p.toReal * ‖f (q R x)‖ ^ p.toReal ∂μ) atTop
      (𝓝 ((∫ x, ‖w x‖ ^ p.toReal ∂μ) * ∫ z, ‖f z‖ ^ p.toReal ∂ν))) :
    Tendsto (fun R ↦ lpNorm (fun x ↦ w x • f (q R x)) p μ) atTop
      (𝓝 (lpNorm w p μ * lpNorm f p ν)) := by
  have hroot := (Real.continuous_rpow_const (q := p.toReal⁻¹) (by positivity)).tendsto
    ((∫ x, ‖w x‖ ^ p.toReal ∂μ) * ∫ z, ‖f z‖ ^ p.toReal ∂ν) |>.comp h
  have heq : (fun R ↦ (∫ x, ‖w x‖ ^ p.toReal * ‖f (q R x)‖ ^ p.toReal ∂μ) ^ p.toReal⁻¹)
      =ᶠ[atTop] fun R ↦ lpNorm (fun x ↦ w x • f (q R x)) p μ := by
    filter_upwards [hmeas] with R hR
    rw [lpNorm_eq_integral_norm_rpow_toReal hp0 hp hR]
    simp only [norm_smul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
  convert hroot.congr' heq using 1
  rw [lpNorm_eq_integral_norm_rpow_toReal hp0 hp hw,
    lpNorm_eq_integral_norm_rpow_toReal hp0 hp hf]
  congr 1
  exact (Real.mul_rpow (integral_nonneg fun x ↦ by positivity)
    (integral_nonneg fun x ↦ by positivity)).symm

/-- The `Lᵖ` norm of a window times a rapidly oscillating continuous periodic input tends to
the product of their `Lᵖ` norms. This holds for every finite positive exponent. -/
theorem tendsto_lpNorm_window_smul_periodic
    {𝕜 X : Type*} [NormedField 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞)
    {w : EuclideanSpace ℝ d → 𝕜} (hw : MemLp w p volume) (f : C(UnitAddTorus d, X)) :
    Tendsto (fun R : ℝ ↦ lpNorm
      (fun x ↦ w x • f (fun i ↦ ((R • x) i : UnitAddCircle))) p volume) atTop
      (𝓝 (lpNorm w p volume * lpNorm f p volume)) := by
  let g : C(UnitAddTorus d, ℝ) := ⟨fun z ↦ ‖f z‖ ^ p.toReal, by fun_prop⟩
  have h := tendsto_integral_periodic_mul (hw.integrable_norm_rpow hp0 hp) g
  apply tendsto_lpNorm_smul_of_integral_norm_rpow hp0 hp hw.aestronglyMeasurable
    f.continuous.aestronglyMeasurable
    (.of_forall fun R ↦ hw.aestronglyMeasurable.smul (f.continuous.comp
      (continuous_euclidean_coe.comp (continuous_const_smul R))).aestronglyMeasurable)
  simpa only [g, ContinuousMap.coe_mk, Function.comp_def, mul_comm] using h

private theorem tendsto_rpow_mul_lpNorm_of_tendsto
    {𝕜 X : Type*} [NormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    {p : ℝ≥0∞} {w : EuclideanSpace ℝ d → 𝕜} {f : UnitAddTorus d → X}
    (hlim : Tendsto (fun R : ℝ ↦ lpNorm
      (fun x ↦ w x • f (fun i ↦ ((R • x) i : UnitAddCircle))) p volume) atTop
      (𝓝 (lpNorm w p volume * lpNorm f p volume))) :
    Tendsto (fun ε : ℝ ↦ ε ^ ((Fintype.card d : ℝ) / p.toReal) * lpNorm
      (fun x ↦ w (ε • x) • f (fun i ↦ (x i : UnitAddCircle))) p volume) (𝓝[>] 0)
      (𝓝 (lpNorm w p volume * lpNorm f p volume)) := by
  have h := hlim.comp tendsto_inv_nhdsGT_zero
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hεpos : 0 < ε := hε
  let F : EuclideanSpace ℝ d → X :=
    fun x ↦ w (ε • x) • f (fun i ↦ (x i : UnitAddCircle))
  have heq : (fun x ↦ F (ε⁻¹ • x)) =
      (fun x ↦ w x • f (fun i ↦ ((ε⁻¹ • x) i : UnitAddCircle))) := by
    ext x
    simp only [F, smul_smul, mul_inv_cancel₀ hεpos.ne', one_smul]
  have hs := congrArg ENNReal.toReal (Measure.eLpNorm_comp_inv_smul volume F hεpos.ne' p)
  rw [heq, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    toReal_eLpNorm, toReal_eLpNorm, abs_of_pos hεpos, finrank_euclideanSpace] at hs
  exact hs

/-- The normalized periodic averaging limit for a continuous Banach-valued torus input.
For `ε ↓ 0`, multiplying by `ε^(d/p)` compensates for the expanding window `w(ε ·)`. -/
theorem tendsto_rpow_mul_lpNorm_window_smul_periodic
    {𝕜 X : Type*} [NormedField 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞)
    {w : EuclideanSpace ℝ d → 𝕜} (hw : MemLp w p volume) (f : C(UnitAddTorus d, X)) :
    Tendsto (fun ε : ℝ ↦ ε ^ ((Fintype.card d : ℝ) / p.toReal) * lpNorm
      (fun x ↦ w (ε • x) • f (fun i ↦ (x i : UnitAddCircle))) p volume) (𝓝[>] 0)
      (𝓝 (lpNorm w p volume * lpNorm f p volume)) := by
  exact tendsto_rpow_mul_lpNorm_of_tendsto
    (tendsto_lpNorm_window_smul_periodic hp0 hp hw f)

private theorem integrable_and_norm_integral_periodic_mul_le
    {k : (d → ℝ) → ℝ} {g : UnitAddTorus d → ℝ}
    {A : ℕ} {K : ℝ} (hk : AEStronglyMeasurable k volume)
    (hkb : ∀ᵐ x ∂volume, ‖k x‖ ≤ K)
    (hks : support k ⊆ univ.pi fun _ ↦ Ioc (-(A : ℝ)) A)
    (hg : Integrable g volume) {R : ℝ} (hR : 1 ≤ R) :
    Integrable (fun x ↦ k x * g (fun i ↦ ((R * x i : ℝ) : UnitAddCircle))) volume ∧
      ‖∫ x, k x * g (fun i ↦ ((R * x i : ℝ) : UnitAddCircle))‖ ≤
        K * (4 * (A : ℝ)) ^ Fintype.card d * ∫ z, ‖g z‖ := by
  let S := univ.pi fun _ : d ↦ Ioc (-(A : ℝ)) A
  let q : (d → ℝ) → UnitAddTorus d := fun x i ↦ ((R * x i : ℝ) : UnitAddCircle)
  let C := (4 * (A : ℝ)) ^ Fintype.card d
  have hC : 0 ≤ C := by positivity
  dsimp only [C] at hC
  have hK : 0 ≤ K := (norm_nonneg _).trans hkb.exists.choose_spec
  have hq : Measurable q := by fun_prop
  have hmap := map_coe_smul_restrict_pi_Ioc_le (d := d) A hR
  have hgm : Integrable g ((volume.restrict S).map q) :=
    (hg.smul_measure ENNReal.ofReal_ne_top).mono_measure hmap
  have hgc : Integrable (g ∘ q) (volume.restrict S) :=
    (integrable_map_measure hgm.aestronglyMeasurable hq.aemeasurable).mp hgm
  have hi : IntegrableOn (fun x ↦ k x * g (q x)) S :=
    hgc.bdd_mul hk.restrict (ae_restrict_of_ae hkb)
  have heq : S.indicator (fun x ↦ k x * g (q x)) = fun x ↦ k x * g (q x) :=
    Set.indicator_eq_self.2 ((Function.support_mul_subset_left _ _).trans hks)
  have hi' : Integrable (fun x ↦ k x * g (q x)) := by
    simpa only [heq] using hi.integrable_indicator
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc)
  refine ⟨hi', ?_⟩
  rw [← heq, integral_indicator (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc)]
  calc
    _ ≤ ∫ x in S, K * ‖g (q x)‖ := norm_integral_le_of_norm_le
      (hgc.norm.const_mul K) (by
        filter_upwards [ae_restrict_of_ae hkb] with x hx
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right hx (norm_nonneg _))
    _ = K * ∫ x in S, ‖g (q x)‖ := integral_const_mul _ _
    _ ≤ K * (C * ∫ z, ‖g z‖) := by
      apply mul_le_mul_of_nonneg_left _ hK
      rw [← integral_map hq.aemeasurable hgm.norm.aestronglyMeasurable]
      have hb := integral_mono_measure hmap (.of_forall fun z ↦ norm_nonneg (g z))
        (hg.norm.smul_measure ENNReal.ofReal_ne_top)
      simpa only [integral_smul_measure, ENNReal.toReal_ofReal
        hC, smul_eq_mul] using hb
    _ = _ := by ring

private def periodicL1Average {k : (d → ℝ) → ℝ}
    (hk : AEStronglyMeasurable k volume) {K : ℝ} (hkb : ∀ᵐ x ∂volume, ‖k x‖ ≤ K)
    (A : ℕ) {R : ℝ} (hR : 1 ≤ R) : Lp ℝ 1 (volume : Measure (UnitAddTorus d)) →L[ℝ] ℝ :=
  let S := univ.pi fun _ : d ↦ Ioc (-(A : ℝ)) A
  let q : (d → ℝ) → UnitAddTorus d := fun x i ↦ ((R * x i : ℝ) : UnitAddCircle)
  let hkTop := memLp_top_of_bound hk.restrict K (ae_restrict_of_ae hkb)
  ((ContinuousLinearMap.mul ℝ ℝ).lpPairing (volume.restrict S) ∞ 1 (hkTop.toLp k)).comp
    (Lp.compOfMapLeSmul ℝ (by fun_prop : Measurable q).aemeasurable
      ENNReal.ofReal_ne_top (map_coe_smul_restrict_pi_Ioc_le A hR))

private theorem periodicL1Average_apply {k : (d → ℝ) → ℝ}
    (hk : AEStronglyMeasurable k volume) {K : ℝ} (hkb : ∀ᵐ x ∂volume, ‖k x‖ ≤ K)
    {A : ℕ} (hks : support k ⊆ univ.pi fun _ ↦ Ioc (-(A : ℝ)) A)
    {R : ℝ} (hR : 1 ≤ R) (g : Lp ℝ 1 (volume : Measure (UnitAddTorus d))) :
    periodicL1Average hk hkb A hR g =
      ∫ x, k x * g (fun i ↦ ((R * x i : ℝ) : UnitAddCircle)) := by
  let S := univ.pi fun _ : d ↦ Ioc (-(A : ℝ)) A
  let q : (d → ℝ) → UnitAddTorus d := fun x i ↦ ((R * x i : ℝ) : UnitAddCircle)
  rw [periodicL1Average, ContinuousLinearMap.comp_apply, ContinuousLinearMap.lpPairing_eq_integral]
  have heq : (∫ x in S, k x * g (q x)) = ∫ x, k x * g (q x) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero
      (Function.support_subset_iff'.mp ((Function.support_mul_subset_left _ _).trans hks))
  rw [← heq]
  apply integral_congr_ae
  filter_upwards [(memLp_top_of_bound hk.restrict K (ae_restrict_of_ae hkb)).coeFn_toLp,
    Lp.coeFn_compOfMapLeSmul (𝕜 := ℝ) (by fun_prop : Measurable q).aemeasurable
      ENNReal.ofReal_ne_top (map_coe_smul_restrict_pi_Ioc_le A hR) g] with x hx hx'
  simp only [ContinuousLinearMap.mul_apply', hx, hx', Function.comp_apply]

private theorem periodicL1Average_toLp {k : (d → ℝ) → ℝ}
    (hk : AEStronglyMeasurable k volume) {K : ℝ} (hkb : ∀ᵐ x ∂volume, ‖k x‖ ≤ K)
    {A : ℕ} (hks : support k ⊆ univ.pi fun _ ↦ Ioc (-(A : ℝ)) A)
    {R : ℝ} (hR : 1 ≤ R) {g : UnitAddTorus d → ℝ} (hg : Integrable g) :
    periodicL1Average hk hkb A hR (hg.toL1 g) =
      ∫ x, k x * g (fun i ↦ ((R * x i : ℝ) : UnitAddCircle)) := by
  rw [periodicL1Average_apply hk hkb hks]
  let S := univ.pi fun _ : d ↦ Ioc (-(A : ℝ)) A
  have hqmp := QuasiMeasurePreserving.of_map_le_smul
    (by fun_prop : Measurable
      (fun x : d → ℝ ↦ fun i ↦ ((R * x i : ℝ) : UnitAddCircle))).aemeasurable
    (map_coe_smul_restrict_pi_Ioc_le (d := d) A hR)
  calc
    _ = ∫ x in S, k x * (hg.toL1 g)
        (fun i ↦ ((R * x i : ℝ) : UnitAddCircle)) :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero
        (Function.support_subset_iff'.mp ((Function.support_mul_subset_left _ _).trans hks))).symm
    _ = ∫ x in S, k x * g (fun i ↦ ((R * x i : ℝ) : UnitAddCircle)) := by
      apply integral_congr_ae
      filter_upwards [hqmp.ae_eq_comp hg.coeFn_toL1] with x hx
      simpa only [Function.comp_apply] using congrArg (k x * ·) hx
    _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero
      (Function.support_subset_iff'.mp ((Function.support_mul_subset_left _ _).trans hks))

private theorem tendsto_integral_periodic_mul_of_support_subset_cube
    {k : (d → ℝ) → ℝ} {g : UnitAddTorus d → ℝ}
    {A : ℕ} {K : ℝ} (hki : Integrable k)
    (hkb : ∀ᵐ x ∂volume, ‖k x‖ ≤ K)
    (hks : support k ⊆ univ.pi fun _ ↦ Ioc (-(A : ℝ)) A) (hg : Integrable g volume) :
    Tendsto (fun R : ℝ ↦ ∫ x, k x * g (fun i ↦ ((R * x i : ℝ) : UnitAddCircle))) atTop
      (𝓝 ((∫ x, k x) * ∫ z, g z)) := by
  let B : Lp ℝ 1 (volume : Measure (UnitAddTorus d)) →L[ℝ] ℝ :=
    (∫ x, k x) • L1.integralCLM
  let T (R : ℝ) := periodicL1Average hki.aestronglyMeasurable hkb A (le_max_left 1 R)
  have hbound : ∀ᶠ R in atTop, ‖T R‖ ≤ K * (4 * (A : ℝ)) ^ Fintype.card d := by
    apply Eventually.of_forall
    intro R
    have hK : 0 ≤ K := (norm_nonneg _).trans hkb.exists.choose_spec
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro u
    dsimp only [T]
    rw [periodicL1Average_apply hki.aestronglyMeasurable hkb hks]
    simpa only [L1.norm_eq_integral_norm] using
      (integrable_and_norm_integral_periodic_mul_le hki.aestronglyMeasurable hkb hks
        (L1.integrable_coeFn u) (le_max_left 1 R)).2
  have hB (u : Lp ℝ 1 (volume : Measure (UnitAddTorus d))) :
      B u = (∫ x, k x) * ∫ z, u z := by
    simp [B, ← L1.integral_eq, L1.integral_eq_integral]
  have hlim : Tendsto (fun R ↦ T R (hg.toL1 g)) atTop (𝓝 (B (hg.toL1 g))) :=
    ContinuousLinearMap.tendsto_apply_of_dense
      (ContinuousMap.toLp_denseRange (α := UnitAddTorus d) (E := ℝ) (μ := volume) (𝕜 := ℝ)
        (p := 1) (by simp)) hbound (fun u hu ↦ ?_) (hg.toL1 g)
  · simpa only [hB, integral_congr_ae hg.coeFn_toL1] using hlim.congr' (by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
      simp only [T, periodicL1Average_toLp hki.aestronglyMeasurable hkb hks _ hg, max_eq_right hR])
  · rcases hu with ⟨f, rfl⟩
    have hfi : Integrable f := f.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace f)
    have h := tendsto_integral_periodic_mul
      (((PiLp.volume_preserving_ofLp d).integrable_comp_emb
        (MeasurableEquiv.toLp 2 _).symm.measurableEmbedding).mpr hki) f
    simp only [Function.comp_def] at h
    rw [(PiLp.volume_preserving_ofLp d).integral_comp
      (MeasurableEquiv.toLp 2 _).symm.measurableEmbedding k,
      mul_comm (∫ z, f z)] at h
    have heq : ContinuousMap.toLp 1 volume ℝ f = hfi.toL1 f := by
      apply Lp.ext
      exact (ContinuousMap.coeFn_toLp (p := 1) volume f).trans hfi.coeFn_toL1.symm
    simp only [heq, hB, integral_congr_ae hfi.coeFn_toL1]
    apply h.congr'
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    dsimp only [T]
    rw [periodicL1Average_toLp hki.aestronglyMeasurable hkb hks _ hfi, max_eq_right hR]
    rw [← (PiLp.volume_preserving_toLp d).integral_comp
      (MeasurableEquiv.toLp 2 _).measurableEmbedding]
    simp [mul_comm]

private theorem memLp_window_smul_periodic_of_support_subset_cube
    {𝕜 X : Type*} [NormedField 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {p : ℝ≥0∞} {w : (d → ℝ) → 𝕜} {f : UnitAddTorus d → X}
    {A : ℕ} {K : ℝ} (hw : AEStronglyMeasurable w volume) (hwb : ∀ᵐ x ∂volume, ‖w x‖ ≤ K)
    (hws : support w ⊆ univ.pi fun _ ↦ Ioc (-(A : ℝ)) A)
    (hf : MemLp f p volume) {R : ℝ} (hR : 1 ≤ R) :
    MemLp (fun x ↦ w x • f (fun i ↦ ((R * x i : ℝ) : UnitAddCircle))) p volume := by
  let S := univ.pi fun _ : d ↦ Ioc (-(A : ℝ)) A
  let q : (d → ℝ) → UnitAddTorus d := fun x i ↦ ((R * x i : ℝ) : UnitAddCircle)
  have hs : MeasurableSet S := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc
  have hq : Measurable q := by fun_prop
  have hfm : MemLp f p ((volume.restrict S).map q) :=
    hf.of_measure_le_smul ENNReal.ofReal_ne_top (map_coe_smul_restrict_pi_Ioc_le A hR)
  have hfc := (memLp_map_measure_iff hfm.aestronglyMeasurable hq.aemeasurable).mp hfm
  have hprod : MemLp (fun x ↦ w x • f (q x)) p (volume.restrict S) :=
    (memLp_top_of_bound hw.restrict K (ae_restrict_of_ae hwb)).smul hfc
  have heq : S.indicator (fun x ↦ w x • f (q x)) = fun x ↦ w x • f (q x) :=
    Set.indicator_eq_self.2 ((Function.support_smul_subset_left _ _).trans hws)
  simpa only [heq] using (memLp_indicator_iff_restrict hs.nullMeasurableSet).mpr hprod

private theorem tendsto_lpNorm_window_smul_periodic_of_support_subset_cube
    {𝕜 X : Type*} [NormedField 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞)
    {w : (d → ℝ) → 𝕜} {A : ℕ} {K : ℝ} (hwb : ∀ᵐ x ∂volume, ‖w x‖ ≤ K)
    (hws : support w ⊆ univ.pi fun _ ↦ Ioc (-(A : ℝ)) A)
    (hwp : MemLp w p volume) {f : UnitAddTorus d → X} (hf : MemLp f p volume) :
    Tendsto (fun R : ℝ ↦ lpNorm
      (fun x ↦ w x • f (fun i ↦ ((R * x i : ℝ) : UnitAddCircle))) p volume) atTop
      (𝓝 (lpNorm w p volume * lpNorm f p volume)) := by
  have hpp : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hkb : ∀ᵐ x ∂volume, ‖‖w x‖ ^ p.toReal‖ ≤ K ^ p.toReal := by
    filter_upwards [hwb] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact Real.rpow_le_rpow (norm_nonneg _) hx ENNReal.toReal_nonneg
  have hks : support (fun x ↦ ‖w x‖ ^ p.toReal) ⊆ univ.pi fun _ ↦ Ioc (-(A : ℝ)) A :=
    (Function.support_comp_subset (g := fun z : 𝕜 ↦ ‖z‖ ^ p.toReal)
      (by simp [Real.zero_rpow hpp.ne']) w).trans hws
  have h := tendsto_integral_periodic_mul_of_support_subset_cube (hwp.integrable_norm_rpow hp0 hp)
    hkb hks (hf.integrable_norm_rpow hp0 hp)
  exact tendsto_lpNorm_smul_of_integral_norm_rpow hp0 hp hwp.aestronglyMeasurable
    hf.aestronglyMeasurable (by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
      exact (memLp_window_smul_periodic_of_support_subset_cube
        hwp.aestronglyMeasurable hwb hws hf hR).aestronglyMeasurable) h

private theorem exists_support_subset_cube {ι 𝕜 : Type*} [Finite ι] [NormedField 𝕜]
    {v : (ι → ℝ) → 𝕜} (hvc : HasCompactSupport v) :
    ∃ A : ℕ, support v ⊆ univ.pi fun _ : ι ↦ Ioc (-(A : ℝ)) A := by
  let := Fintype.ofFinite ι
  obtain ⟨r, hr⟩ := hvc.isCompact.isBounded.subset_closedBall 0
  obtain ⟨A, hA⟩ := exists_nat_gt r
  refine ⟨A, ?_⟩
  have hvs : support v ⊆ univ.pi fun _ : ι ↦ Ioc (-(A : ℝ)) A := by
    intro x hx
    have hxn : ‖x‖ ≤ r := by simpa using hr (subset_tsupport v hx)
    simp only [mem_univ_pi, mem_Ioc]
    intro i
    have hi : ‖x i‖ ≤ r := (norm_le_pi_norm x i).trans hxn
    rw [Real.norm_eq_abs] at hi
    constructor <;> linarith [(abs_le.mp hi).1, (abs_le.mp hi).2]
  exact hvs

/-- Rapid dilations of an integrable periodic scalar input converge to its Haar mean
against every bounded measurable compactly supported signed window on Euclidean space. -/
theorem tendsto_integral_periodic_mul_of_integrable
    {k : EuclideanSpace ℝ d → ℝ} (hk : MemLp k ∞ volume) (hkc : HasCompactSupport k)
    {g : UnitAddTorus d → ℝ} (hg : Integrable g volume) :
    Tendsto (fun R : ℝ ↦ ∫ x, k x * g (fun i ↦ ((R • x) i : UnitAddCircle))) atTop
      (𝓝 ((∫ x, k x) * ∫ z, g z)) := by
  let v : (d → ℝ) → ℝ := fun x ↦ k (WithLp.toLp 2 x)
  have hv : MemLp v ∞ volume := hk.comp_measurePreserving (PiLp.volume_preserving_toLp d)
  have hvc : HasCompactSupport v := hkc.comp_homeomorph (PiLp.homeomorph 2 (fun _ : d ↦ ℝ)).symm
  obtain ⟨A, hvs⟩ := exists_support_subset_cube hvc
  obtain ⟨K, hKb⟩ := eLpNormEssSup_lt_top_iff_isBoundedUnder.mp
    (by simpa only [eLpNorm_exponent_top hv.aestronglyMeasurable] using hv.eLpNorm_lt_top)
  have hvi : Integrable v := memLp_one_iff_integrable.mp
    (hv.mono_exponent_of_measure_support_ne_top
      (fun x hx ↦ image_eq_zero_of_notMem_tsupport hx) hvc.isCompact.measure_ne_top le_top)
  have h := tendsto_integral_periodic_mul_of_support_subset_cube hvi (K := (K : ℝ))
    (by exact_mod_cast hKb) hvs hg
  rw [(PiLp.volume_preserving_toLp d).integral_comp
    (MeasurableEquiv.toLp 2 _).measurableEmbedding k] at h
  convert h using 1
  ext R
  rw [← (PiLp.volume_preserving_toLp d).integral_comp
    (MeasurableEquiv.toLp 2 _).measurableEmbedding]
  simp only [v, PiLp.smul_apply, smul_eq_mul]

/-- A bounded compactly supported window localizes a periodic `Lᵖ` input to Euclidean
`Lᵖ` for every oscillation rate at least one, including `p = ∞`. -/
theorem memLp_window_smul_periodic
    {𝕜 X : Type*} [NormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    {p : ℝ≥0∞} {w : EuclideanSpace ℝ d → 𝕜} (hw : MemLp w ∞ volume)
    (hwc : HasCompactSupport w) {f : UnitAddTorus d → X} (hf : MemLp f p volume)
    {R : ℝ} (hR : 1 ≤ R) :
    MemLp (fun x ↦ w x • f (fun i ↦ ((R • x) i : UnitAddCircle))) p volume := by
  let v : (d → ℝ) → 𝕜 := fun x ↦ w (WithLp.toLp 2 x)
  have hv : MemLp v ∞ volume := hw.comp_measurePreserving (PiLp.volume_preserving_toLp d)
  have hvc : HasCompactSupport v := hwc.comp_homeomorph (PiLp.homeomorph 2 (fun _ : d ↦ ℝ)).symm
  obtain ⟨A, hvs⟩ := exists_support_subset_cube hvc
  obtain ⟨K, hKb⟩ := eLpNormEssSup_lt_top_iff_isBoundedUnder.mp
    (by simpa only [eLpNorm_exponent_top hv.aestronglyMeasurable] using hv.eLpNorm_lt_top)
  have h := memLp_window_smul_periodic_of_support_subset_cube hv.aestronglyMeasurable
    (K := (K : ℝ)) (by exact_mod_cast hKb) hvs hf hR
  have heq : (fun x : d → ℝ ↦ v x • f (fun i ↦ ((R * x i : ℝ) : UnitAddCircle))) =
      (fun x : EuclideanSpace ℝ d ↦ w x • f (fun i ↦ ((R • x) i : UnitAddCircle))) ∘
        (MeasurableEquiv.toLp 2 (d → ℝ)) := by
    ext x
    simp [v, PiLp.smul_apply, smul_eq_mul]
  rw [heq] at h
  have hm : volume.map (MeasurableEquiv.toLp 2 (d → ℝ)) = volume :=
    (PiLp.volume_preserving_toLp d).map_eq
  rw [← hm]
  exact (MeasurableEquiv.toLp 2 (d → ℝ)).measurableEmbedding.memLp_map_measure_iff.mpr h

/-- A bounded measurable compactly supported window times a rapidly oscillating periodic `Lᵖ`
function has norm tending to the product of the two norms. The periodic input may be merely
measurable, and every finite positive exponent is allowed. -/
theorem tendsto_lpNorm_window_smul_periodic_of_memLp
    {𝕜 X : Type*} [NormedField 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞)
    {w : EuclideanSpace ℝ d → 𝕜} (hw : MemLp w ∞ volume) (hwc : HasCompactSupport w)
    {f : UnitAddTorus d → X} (hf : MemLp f p volume) :
    Tendsto (fun R : ℝ ↦ lpNorm
      (fun x ↦ w x • f (fun i ↦ ((R • x) i : UnitAddCircle))) p volume) atTop
      (𝓝 (lpNorm w p volume * lpNorm f p volume)) := by
  let v : (d → ℝ) → 𝕜 := fun x ↦ w (WithLp.toLp 2 x)
  have hv : MemLp v ∞ volume := hw.comp_measurePreserving (PiLp.volume_preserving_toLp d)
  have hvc : HasCompactSupport v := hwc.comp_homeomorph (PiLp.homeomorph 2 (fun _ : d ↦ ℝ)).symm
  obtain ⟨K, hKb⟩ := eLpNormEssSup_lt_top_iff_isBoundedUnder.mp
    (by simpa only [eLpNorm_exponent_top hv.aestronglyMeasurable] using hv.eLpNorm_lt_top)
  obtain ⟨A, hvs⟩ := exists_support_subset_cube hvc
  have hvp : MemLp v p volume := hv.mono_exponent_of_measure_support_ne_top
    (fun x hx ↦ image_eq_zero_of_notMem_tsupport hx) hvc.isCompact.measure_ne_top le_top
  have h := tendsto_lpNorm_window_smul_periodic_of_support_subset_cube hp0 hp (K := (K : ℝ))
    (by exact_mod_cast hKb) hvs hvp hf
  have he (R : ℝ) : lpNorm
      (fun x : d → ℝ ↦ v x • f (fun i ↦ ((R * x i : ℝ) : UnitAddCircle))) p volume =
      lpNorm (fun x : EuclideanSpace ℝ d ↦
        w x • f (fun i ↦ ((R • x) i : UnitAddCircle))) p volume := by
    simp only [← toReal_eLpNorm]
    rw [← (PiLp.volume_preserving_toLp d).map_eq]
    apply congrArg ENNReal.toReal
    simpa only [v, Function.comp_def, PiLp.smul_apply, smul_eq_mul,
      MeasurableEquiv.coe_toLp, WithLp.ofLp_toLp] using
      ((MeasurableEquiv.toLp 2 (d → ℝ)).measurableEmbedding.eLpNorm_map_measure
        (g := fun x : EuclideanSpace ℝ d ↦ w x • f (fun i ↦ ((R • x) i : UnitAddCircle)))
        (μ := volume) (p := p)).symm
  have hev : lpNorm v p volume = lpNorm w p volume := by
    rw [← toReal_eLpNorm, ← toReal_eLpNorm]
    exact congrArg ENNReal.toReal (eLpNorm_comp_measurePreserving
      hw.aestronglyMeasurable (PiLp.volume_preserving_toLp d))
  simpa only [he, hev] using h

/-- As `ε` tends to zero from above, `ε^(d/p)` times the norm of the expanding
windowed periodic lift tends to the product of the Euclidean window norm and torus input norm.
The window is bounded, measurable and compactly supported. This uses the dilation argument of
`tendsto_rpow_mul_lpNorm_window_smul_periodic`, shared via the same reduction lemma. -/
theorem tendsto_rpow_mul_lpNorm_window_smul_periodic_of_memLp
    {𝕜 X : Type*} [NormedField 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞)
    {w : EuclideanSpace ℝ d → 𝕜} (hw : MemLp w ∞ volume) (hwc : HasCompactSupport w)
    {f : UnitAddTorus d → X} (hf : MemLp f p volume) :
    Tendsto (fun ε : ℝ ↦ ε ^ ((Fintype.card d : ℝ) / p.toReal) * lpNorm
      (fun x ↦ w (ε • x) • f (fun i ↦ (x i : UnitAddCircle))) p volume) (𝓝[>] 0)
      (𝓝 (lpNorm w p volume * lpNorm f p volume)) := by
  exact tendsto_rpow_mul_lpNorm_of_tendsto
    (tendsto_lpNorm_window_smul_periodic_of_memLp hp0 hp hw hwc hf)

end TauCeti.UnitAddTorus

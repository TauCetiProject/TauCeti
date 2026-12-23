/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import TauCeti.Analysis.Fourier.AddCircle
import TauCeti.Analysis.Fourier.Kronecker
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Normed.Operator.Dense
import TauCeti.MeasureTheory.Integral.ContinuousMap
import TauCeti.MeasureTheory.Measure.AddCircle
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Algebra.Polynomial.Roots

/-!
# Separating circle frequencies by powers of an integer

The curves `t ↦ (r i * N ^ i) • t` become uniformly distributed in a finite product of
unit circles as the integer `N` tends to infinity, provided every fixed integer `r i` is
nonzero. Consequently, restricting a continuous Banach-valued function to these curves
preserves its finite-exponent `Lᵖ` norm in the limit. The weights may have either sign.

This norm limit permits transfer of inequalities for adapted trigonometric polynomials
from one circle to products of circles. Different coordinate frequencies can be separated
without changing the limiting norms of either side of the inequality. The finite Fourier
synthesis version allows repeated frequencies and arbitrary coefficient index sets.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §5.4 (frequency separation in the necessity of the UMD property).
-/

public noncomputable section

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal

namespace TauCeti.UnitAddTorus

open _root_.UnitAddTorus

variable {d : ℕ} (r : Fin d → ℤ)

private def frequencyAverage (N : ℕ) : C(UnitAddTorus (Fin d), ℂ) →L[ℂ] ℂ :=
  ((ContinuousLinearMap.mul ℂ ℂ).continuousMapIntegralCLM
    (integrable_const (1 : ℂ) : Integrable (fun _ : UnitAddCircle ↦ (1 : ℂ)))).comp
      (ContinuousMap.compCLM ℂ ℂ
        ⟨fun t : UnitAddCircle ↦ fun i : Fin d ↦ (r i * (N : ℤ) ^ (i : ℕ)) • t,
          by fun_prop⟩)

private theorem frequencyAverage_apply (N : ℕ) (g : C(UnitAddTorus (Fin d), ℂ)) :
    frequencyAverage r N g = ∫ t : UnitAddCircle,
      g (fun i ↦ (r i * (N : ℤ) ^ (i : ℕ)) • t) := by
  simp [frequencyAverage]

private theorem frequencyAverage_mFourier (hr : ∀ i, r i ≠ 0) (k : Fin d → ℤ) :
    ∀ᶠ N : ℕ in atTop, frequencyAverage r N (mFourier k) = ∫ x, mFourier k x := by
  classical
  have hchar (N : ℕ) (t : UnitAddCircle) :
      mFourier k (fun i ↦ (r i * (N : ℤ) ^ (i : ℕ)) • t) =
        AddCircle.fourier (∑ i, k i * (r i * (N : ℤ) ^ (i : ℕ))) t :=
    mFourier_apply_zsmul k _ t
  simp_rw [frequencyAverage_apply, hchar]
  rw [integral_mFourier]
  simp only [TauCeti.UnitAddCircle.volume_eq_haarAddCircle,
    AddCircle.integral_fourier_haarAddCircle]
  by_cases hk : k = 0
  · simp [hk]
  have hp : Polynomial.ofFn d (fun i ↦ k i * r i) ≠ 0 := by
    intro h
    apply hk
    funext i
    have hi := congrArg (fun p : Polynomial ℤ ↦ p.coeff i) h
    simpa [hr i] using hi
  have hroot := Polynomial.eventually_eval_ne_zero_cofinite hp
  have ht : Tendsto (fun N : ℕ ↦ (N : ℤ)) atTop cofinite :=
    tendsto_natCast_atTop_atTop.mono_right atTop_le_cofinite
  filter_upwards [ht.eventually hroot] with N hN
  have he : (Polynomial.ofFn d (fun i ↦ k i * r i)).eval (N : ℤ) =
      ∑ i, k i * (r i * (N : ℤ) ^ (i : ℕ)) := by
    simp [Polynomial.ofFn_eq_sum_monomial, Polynomial.eval_finsetSum,
      Polynomial.eval_monomial, mul_assoc]
  simp only [he] at hN
  simp [hN, hk]

/-- Integer frequencies with distinct powers separate the Haar averages of continuous
functions on a product of circles. Fixed nonzero integer weights, including signs, are allowed. -/
theorem tendsto_integral_comp_mul_pow_zsmul (hr : ∀ i, r i ≠ 0)
    (g : C(UnitAddTorus (Fin d), ℂ)) :
    Tendsto (fun N : ℕ ↦ ∫ t : UnitAddCircle,
      g (fun i ↦ (r i * (N : ℤ) ^ (i : ℕ)) • t)) atTop (𝓝 (∫ x, g x)) := by
  let B : C(UnitAddTorus (Fin d), ℂ) →L[ℂ] ℂ :=
    (ContinuousLinearMap.mul ℂ ℂ).continuousMapIntegralCLM
      (integrable_const (μ := (volume : Measure (UnitAddTorus (Fin d)))) (1 : ℂ))
  have hB (g : C(UnitAddTorus (Fin d), ℂ)) : B g = ∫ x, g x := by simp [B]
  have hnorm (N : ℕ) : ‖frequencyAverage r N‖ ≤ 1 := by
    refine (frequencyAverage r N).opNorm_le_bound zero_le_one fun f ↦ ?_
    rw [frequencyAverage_apply, one_mul]
    simpa only [probReal_univ, mul_one] using
      norm_integral_le_of_norm_le_const (μ := (volume : Measure UnitAddCircle))
        (Filter.Eventually.of_forall fun t ↦
          f.norm_coe_le_norm (fun i ↦ (r i * (N : ℤ) ^ (i : ℕ)) • t))
  have hd : Dense (Submodule.span ℂ (range (mFourier (d := Fin d))) :
      Set C(UnitAddTorus (Fin d), ℂ)) :=
    Submodule.dense_iff_topologicalClosure_eq_top.mpr span_mFourier_closure_eq_top
  have hspan (f : C(UnitAddTorus (Fin d), ℂ))
      (hf : f ∈ Submodule.span ℂ (range (mFourier (d := Fin d)))) :
      Tendsto (fun N ↦ frequencyAverage r N f) atTop (𝓝 (B f)) := by
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨k, rfl⟩ := hf
      rw [hB]
      exact tendsto_const_nhds.congr' ((frequencyAverage_mFourier r hr k).mono fun _ h ↦ h.symm)
    | zero => simp
    | add f g _ _ hf hg => simpa only [map_add] using hf.add hg
    | smul c f _ hf => simpa only [map_smul] using hf.const_smul c
  simpa only [frequencyAverage_apply, hB] using
    (ContinuousLinearMap.tendsto_apply_of_dense hd (.of_forall hnorm) hspan g)

/-- Restricting a continuous function to increasingly separated circle frequencies preserves
its finite-exponent `Lᵖ` norm in the limit, for any normed additive fibre. -/
theorem tendsto_lpNorm_comp_mul_pow_zsmul {E : Type*} [NormedAddCommGroup E]
    (hr : ∀ i, r i ≠ 0) (f : C(UnitAddTorus (Fin d), E)) {p : ℝ≥0∞}
    (hp : p ≠ ∞) :
    Tendsto (fun N : ℕ ↦ lpNorm (fun t : UnitAddCircle ↦
      f (fun i ↦ (r i * (N : ℤ) ^ (i : ℕ)) • t)) p volume) atTop
      (𝓝 (lpNorm f p volume)) := by
  by_cases hp0 : p = 0
  · simp [hp0]
  let g : C(UnitAddTorus (Fin d), ℂ) :=
    ⟨fun x ↦ (‖f x‖ ^ p.toReal : ℝ), by fun_prop⟩
  have h := Complex.continuous_re.continuousAt.tendsto.comp
    (tendsto_integral_comp_mul_pow_zsmul r hr g)
  simp only [Function.comp_def, g, ContinuousMap.coe_mk, integral_complex_ofReal,
    Complex.ofReal_re] at h
  have hm (N : ℕ) : AEStronglyMeasurable (fun t : UnitAddCircle ↦
      f (fun i ↦ (r i * (N : ℤ) ^ (i : ℕ)) • t)) volume :=
    (f.continuous.comp (by fun_prop)).aestronglyMeasurable
  have hf : AEStronglyMeasurable f volume := f.continuous.aestronglyMeasurable
  simpa only [lpNorm_eq_integral_norm_rpow_toReal hp0 hp hf,
    lpNorm_eq_integral_norm_rpow_toReal hp0 hp (hm _)] using
      h.rpow_const (p := p.toReal⁻¹) (Or.inr (by positivity))

/-- The `Lᵖ` norms of finite Fourier synthesis on the separated circle curves converge to
the `Lᵖ` norm of the corresponding synthesis on the product torus. The coefficient index
need not enumerate distinct frequencies. -/
theorem tendsto_norm_sum_fourierModeLp_comp_mul_pow_zsmul {ι E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hr : ∀ i, r i ≠ 0) (s : Finset ι) (k : ι → Fin d → ℤ) (c : ι → E)
    (hp : p ≠ ∞) :
    Tendsto (fun N : ℕ ↦
      ‖∑ b ∈ s, fourierModeLp (T := 1) p (∑ i, k b i * (r i * (N : ℤ) ^ (i : ℕ))) (c b)‖)
      atTop (𝓝 (lpNorm (fun x : UnitAddTorus (Fin d) ↦ ∑ b ∈ s, mFourier (k b) x • c b)
        p volume)) := by
  let f : C(UnitAddTorus (Fin d), E) :=
    ⟨fun x ↦ ∑ b ∈ s, mFourier (k b) x • c b, by fun_prop⟩
  have heq (N : ℕ) :
      ‖∑ b ∈ s, fourierModeLp (T := 1) p (∑ i, k b i * (r i * (N : ℤ) ^ (i : ℕ))) (c b)‖ =
        lpNorm (fun t : UnitAddCircle ↦ f (fun i ↦ (r i * (N : ℤ) ^ (i : ℕ)) • t))
          p volume := by
    rw [TauCeti.UnitAddCircle.volume_eq_haarAddCircle]
    simpa only [f, ContinuousMap.coe_mk, mFourier_apply_zsmul] using
      Lp.norm_eq_lpNorm_of_ae_eq (coeFn_sum_fourierModeLp (T := 1) (p := p) s
        (fun b ↦ ∑ i, k b i * (r i * (N : ℤ) ^ (i : ℕ))) c)
  simpa only [f, ContinuousMap.coe_mk] using
    (tendsto_lpNorm_comp_mul_pow_zsmul r hr f hp).congr'
      (Filter.Eventually.of_forall fun N ↦ (heq N).symm)

/-- A bound between the `Lᵖ` norms of the restrictions of two continuous functions to the
separated circles `t ↦ (rᵢ Nⁱ • t)ᵢ`, holding for all large `N`, passes to their `Lᵖ` norms on
the torus. This transfers inequalities from one circle to a product of circles. -/
theorem eLpNorm_le_of_eventually_lpNorm_comp_mul_pow_zsmul_le {E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F] (hr : ∀ i, r i ≠ 0) {p : ℝ≥0∞}
    (hp : p ≠ ∞) (f : C(UnitAddTorus (Fin d), E)) (g : C(UnitAddTorus (Fin d), F)) (C : ℝ≥0)
    (h : ∀ᶠ N : ℕ in atTop,
      lpNorm (fun t : UnitAddCircle ↦ g (fun i ↦ (r i * (N : ℤ) ^ (i : ℕ)) • t)) p volume ≤
        C * lpNorm (fun t : UnitAddCircle ↦ f (fun i ↦ (r i * (N : ℤ) ^ (i : ℕ)) • t))
          p volume) :
    eLpNorm g p volume ≤ C * eLpNorm f p volume := by
  have hlim : lpNorm g p volume ≤ C * lpNorm f p volume :=
    le_of_tendsto_of_tendsto (tendsto_lpNorm_comp_mul_pow_zsmul r hr g hp)
      ((tendsto_lpNorm_comp_mul_pow_zsmul r hr f hp).const_mul (C : ℝ)) h
  have hg : MemLp g p volume := (g.continuous.memLp_top_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _) volume).mono_exponent le_top
  have hf : MemLp f p volume := (f.continuous.memLp_top_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _) volume).mono_exponent le_top
  rw [← ofReal_lpNorm hg, ← ofReal_lpNorm hf, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul C.coe_nonneg]
  exact ENNReal.ofReal_le_ofReal hlim

end TauCeti.UnitAddTorus

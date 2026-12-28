/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.PowSubstitution
public import Mathlib.Analysis.SumOverResidueClass
public import TauCeti.Analysis.Calculus.FormalMultilinearSeries
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.RootsOfUnity.Complex
import TauCeti.Topology.Algebra.Module.End.CyclicEigenProj
import TauCeti.LinearAlgebra.End.Basic

/-!
# Residue-class power series

Splitting Taylor coefficients modulo a positive integer `m` expresses a convergent series
as the sum of `z ^ a • G_a (z ^ m)`. The residue majorant gives analytic quotient germs.
Over the complex numbers Fourier averaging proves uniqueness of the decomposition.
-/

public section

open scoped BigOperators
open Filter Topology

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V]

/-- Coefficients in one residue class, with the initial exponent retained separately. -/
def residueCoefficients {X : Type*} (v : ℕ → X) (m a : ℕ) : ℕ → X :=
  fun q ↦ v (a + m * q)
/-- The residue subsequence selects indices congruent to `a` modulo `m`. -/
@[simp] theorem residueCoefficients_apply {X : Type*} (v : ℕ → X) (m a q : ℕ) :
    residueCoefficients v m a q = v (a + m * q) := by
  simp only [residueCoefficients]

/-- The residue-class coefficient decomposition is unique: evaluating at `a + m * q` recovers
the `q`th coefficient of the `a`th summand. -/
theorem residueCoefficients_unique {X : Type*} (v : ℕ → X) {m a q : ℕ}
    (ha : a < m) (w : ℕ → ℕ → X) (hrep : ∀ n, v n = w (n % m) (n / m)) :
    w a q = residueCoefficients v m a q := by
  have hm : 0 < m := Nat.zero_lt_of_lt ha
  have hmod : (a + m * q) % m = a := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
  have hdiv : (a + m * q) / m = q := by
    rw [Nat.add_mul_div_left a q hm, Nat.div_eq_of_lt ha, Nat.zero_add]
  simpa only [residueCoefficients_apply, hmod, hdiv] using (hrep (a + m * q)).symm

section NormedField

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 V]

/-- The formal series with coefficients selected from one residue class. -/
noncomputable def residueQuotientPowerSeries (v : ℕ → V) (m a : ℕ) :
    FormalMultilinearSeries 𝕜 𝕜 V :=
  mkPiRingSeries 𝕜 (residueCoefficients v m a)
/-- The residue quotient series is the one-variable series of its residue coefficients. -/
theorem residueQuotientPowerSeries_def (v : ℕ → V) (m a : ℕ) :
    residueQuotientPowerSeries (𝕜 := 𝕜) v m a =
      mkPiRingSeries 𝕜 (residueCoefficients v m a) := (rfl)

/-- Evaluate one coefficient of the residue series on the constant tuple. -/
theorem residueQuotientPowerSeries_apply_diag (v : ℕ → V) (m a n : ℕ) (w : 𝕜) :
    residueQuotientPowerSeries v m a n (fun _ ↦ w) = w ^ n • residueCoefficients v m a n := by
  simp only [residueQuotientPowerSeries_def, mkPiRingSeries_apply]

/-- The sum of the series for one residue class, evaluated in the quotient variable. -/
noncomputable def residueQuotientSum (v : ℕ → V) (m a : ℕ) (w : 𝕜) : V :=
  (residueQuotientPowerSeries v m a).sum w
/-- The residue-quotient germ is the sum of its canonical formal series. -/
theorem residueQuotientSum_eq_sum (v : ℕ → V) (m a : ℕ) :
    residueQuotientSum (𝕜 := 𝕜) v m a = (residueQuotientPowerSeries v m a).sum := by
  funext w
  simp only [residueQuotientSum]

/-- Evaluation is the series of the residue subsequence. -/
theorem residueQuotientSum_eq_tsum (v : ℕ → V) (m a : ℕ) (w : 𝕜) :
    residueQuotientSum v m a w = ∑' q, w ^ q • residueCoefficients v m a q := by
  simp only [residueQuotientSum_eq_sum, residueQuotientPowerSeries_def,
    FormalMultilinearSeries.sum, mkPiRingSeries_apply]

/-- The diagonal coefficient of the quotient series is the residue subsequence. -/
@[simp]
theorem residueQuotientPowerSeries_coeff (v : ℕ → V) (m a q : ℕ) :
    (residueQuotientPowerSeries (𝕜 := 𝕜) v m a).coeff q = residueCoefficients v m a q := by
  simp [residueQuotientPowerSeries_def]
/-- A normally convergent coefficient majorant gives each quotient germ a genuinely positive
analytic radius. -/
theorem hasFPowerSeriesAt_residueQuotientSum [CompleteSpace V] (v : ℕ → V) (m a : ℕ)
    (r : NNReal) (hr : 0 < r)
    (hs : Summable fun q : ℕ ↦ ‖residueCoefficients v m a q‖ * (r : ℝ) ^ q) :
    HasFPowerSeriesAt (residueQuotientSum (𝕜 := 𝕜) v m a)
      (residueQuotientPowerSeries v m a) 0 := by
  let p := residueQuotientPowerSeries (𝕜 := 𝕜) v m a
  have hs' : Summable fun q : ℕ ↦ ‖p q‖ * (r : ℝ) ^ q := by
    simpa [p, residueQuotientPowerSeries_def, norm_mkPiRingSeries] using hs
  have hle : (r : ENNReal) ≤ p.radius := p.le_radius_of_summable hs'
  have hpos : 0 < p.radius := lt_of_lt_of_le (by exact_mod_cast hr) hle
  rw [residueQuotientSum_eq_sum]
  exact (p.hasFPowerSeriesOnBall hpos).hasFPowerSeriesAt
/-- A continuous linear map commutes with evaluation of a summable residue quotient. -/
theorem map_residueQuotientSum {W : Type*} [NormedAddCommGroup W] [NormedSpace 𝕜 W]
    (L : V →L[𝕜] W) (v : ℕ → V) (m a : ℕ) (w : 𝕜)
    (hv : Summable fun q : ℕ ↦ w ^ q • residueCoefficients v m a q) :
    L (residueQuotientSum v m a w) = residueQuotientSum (fun n ↦ L (v n)) m a w := by
  rw [residueQuotientSum_eq_tsum, residueQuotientSum_eq_tsum, L.map_tsum hv]
  exact tsum_congr fun q ↦ by simp only [map_smul, residueCoefficients_apply]
/-- A convergent vector power series is the finite sum of its residue-class germs. -/
theorem tsum_eq_sum_residueQuotientSum [CompleteSpace V] (v : ℕ → V) (z : 𝕜) (m : ℕ)
    [NeZero m] (hv : Summable fun n : ℕ ↦ z ^ n • v n) :
    ∑' n : ℕ, z ^ n • v n =
      ∑ a : ZMod m, z ^ a.val • residueQuotientSum v m a.val (z ^ m) := by
  rw [Nat.sumByResidueClasses hv m]
  apply Finset.sum_congr rfl
  intro a _
  rw [residueQuotientSum, residueQuotientPowerSeries_def, FormalMultilinearSeries.sum,
    ← tsum_const_smul'']
  apply tsum_congr
  intro q
  simp only [mkPiRingSeries_apply, residueCoefficients]
  rw [pow_add, pow_mul, mul_smul]
omit [NormedSpace 𝕜 V] in
/-- Normal convergence of a power series passes to each residue-class germ. -/
theorem summable_mul_norm_residueCoefficients (v : ℕ → V) (r : ℝ) {m : ℕ} (hm : 0 < m) (a : ℕ)
    (hv : Summable fun n : ℕ ↦ r ^ n * ‖v n‖) :
    Summable fun q : ℕ ↦ r ^ a * (r ^ m) ^ q * ‖residueCoefficients v m a q‖ := by
  have hi : Function.Injective (fun q : ℕ ↦ a + m * q) := by
    intro q₁ q₂ hq
    exact Nat.eq_of_mul_eq_mul_left hm (Nat.add_left_cancel hq)
  have hfun :
      (fun q : ℕ ↦ r ^ a * (r ^ m) ^ q * ‖residueCoefficients v m a q‖) =
        (fun n : ℕ ↦ r ^ n * ‖v n‖) ∘ fun q : ℕ ↦ a + m * q := by
    funext q
    simp only [Function.comp_apply, residueCoefficients, pow_add, pow_mul]
  rw [hfun]
  exact hv.comp_injective hi
/-- If the weighted norms of the coefficients are summable at a positive radius, the residue
quotient sum has the corresponding formal power series at zero. -/
theorem hasFPowerSeriesAt_residueQuotientSum_of_summable_norm [CompleteSpace V]
    (v : ℕ → V) (r : ℝ) (hr : 0 < r) {m : ℕ} (hm : 0 < m) (a : ℕ)
    (hv : Summable fun n : ℕ ↦ r ^ n * ‖v n‖) :
    HasFPowerSeriesAt (residueQuotientSum (𝕜 := 𝕜) v m a)
      (residueQuotientPowerSeries v m a) 0 := by
  have hs := summable_mul_norm_residueCoefficients v r hm a hv
  have hra : r ^ a ≠ 0 := pow_ne_zero a hr.ne'
  have hs' : Summable fun q : ℕ ↦ (r ^ m) ^ q * ‖residueCoefficients v m a q‖ := by
    apply (summable_mul_left_iff hra).mp
    convert hs using 1
    ext q
    ring
  let R : NNReal := (r ^ m).toNNReal
  have hR : 0 < R := Real.toNNReal_pos.mpr (pow_pos hr m)
  apply hasFPowerSeriesAt_residueQuotientSum v m a R hR
  simpa only [R, Real.coe_toNNReal (r ^ m) (pow_nonneg hr.le m), mul_comm] using hs'
/-- A positive normal-convergence radius for the original Taylor series automatically gives a
positive analytic radius for every residue quotient. -/
theorem analyticAt_residueQuotientSum_of_summable_norm [CompleteSpace V]
    (v : ℕ → V) (r : ℝ) (hr : 0 < r) {m : ℕ} (hm : 0 < m) (a : ℕ)
    (hv : Summable fun n : ℕ ↦ r ^ n * ‖v n‖) :
    AnalyticAt 𝕜 (residueQuotientSum (𝕜 := 𝕜) v m a) 0 :=
  (hasFPowerSeriesAt_residueQuotientSum_of_summable_norm (𝕜 := 𝕜) v r hr hm a hv).analyticAt
end NormedField

section Complex

variable [NormedSpace ℂ V]

/-- Fourier averaging in the source coordinate isolates any residue summand, without an
eigenspace condition on the competing quotient germs. -/
private theorem fourier_sum_rotated_residue_terms {ξ : ℂ} {m : ℕ} [NeZero m]
    (hξ : IsPrimitiveRoot ξ m) (G : ZMod m → ℂ → V) (a : ZMod m) (z : ℂ) :
    (m : ℂ)⁻¹ • ∑ j ∈ Finset.range m, ξ⁻¹ ^ (a.val * j) •
      ∑ b : ZMod m, (ξ ^ j * z) ^ b.val • G b ((ξ ^ j * z) ^ m) =
        z ^ a.val • G a (z ^ m) := by
  let w (b : ZMod m) := z ^ b.val • G b (z ^ m)
  let L (b : ZMod m) : V →L[ℂ] V := ξ ^ b.val • ContinuousLinearMap.id ℂ V
  have hpow (j : ℕ) : (ξ ^ j * z) ^ m = z ^ m := by
    rw [mul_pow, ← pow_mul, mul_comm j m, pow_mul, hξ.pow_eq_one, one_pow, one_mul]
  have hterm (j : ℕ) (b : ZMod m) :
      (ξ ^ j * z) ^ b.val • G b ((ξ ^ j * z) ^ m) = (ξ ^ b.val) ^ j • w b := by
    rw [hpow, mul_pow, mul_smul]
    dsimp [w]; rw [← pow_mul, mul_comm j b.val, pow_mul]
  have hproject (b : ZMod m) :
      (m : ℂ)⁻¹ • ∑ j ∈ Finset.range m,
        ξ⁻¹ ^ (a.val * j) • ((ξ ^ b.val) ^ j • w b) =
          ContinuousLinearMap.cyclicEigenProj (L b) ξ m a.val (w b) := by
    rw [ContinuousLinearMap.cyclicEigenProj_apply]
    congr 1; apply Finset.sum_congr rfl; intro j _
    congr 1
    simpa only [← ContinuousLinearMap.toLinearMap_pow, ContinuousLinearMap.coe_coe] using
      (Module.End.pow_apply_of_eq_smul
        (S := (L b).toLinearMap) (show L b (w b) = ξ ^ b.val • w b by simp [L]) j).symm
  have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hisolate (b : ZMod m) : ContinuousLinearMap.cyclicEigenProj (L b) ξ m a.val (w b) =
      if b = a then w a else 0 := by
    by_cases hba : b = a
    · subst b; rw [ite_eq_left rfl]
      exact ContinuousLinearMap.cyclicEigenProj_apply_of_apply_eq_smul hm
        (hξ.ne_zero (NeZero.ne m)) (by simp [L])
    · rw [ite_eq_right hba]
      exact ContinuousLinearMap.cyclicEigenProj_apply_eq_zero_of_apply_eq_smul_of_ne hξ hm
        (ZMod.val_lt a) (ZMod.val_lt b) (fun h ↦ hba ((ZMod.val_injective m) h.symm)) (by simp [L])
  simp_rw [hterm, Finset.smul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ b : ZMod m, ContinuousLinearMap.cyclicEigenProj (L b) ξ m a.val (w b) := by
      apply Finset.sum_congr rfl; intro b _; rw [← Finset.smul_sum, hproject]
    _ = _ := by simp_rw [hisolate]; simp [w]
/-- A continuous residue decomposition is unique as a family of germs. -/
theorem residueNormalForm_unique_of_eventuallyEq {m : ℕ} [NeZero m]
    (G G' : ZMod m → ℂ → V) (hG : ∀ a, ContinuousAt (G a) 0)
    (hG' : ∀ a, ContinuousAt (G' a) 0)
    (heq : ∀ᶠ z in 𝓝 (0 : ℂ),
      (∑ a : ZMod m, z ^ a.val • G a (z ^ m)) = ∑ a : ZMod m, z ^ a.val • G' a (z ^ m)) :
    ∀ a, G a =ᶠ[𝓝 0] G' a := by
  let ξ := Complex.exp (2 * Real.pi * Complex.I / m)
  have hξ : IsPrimitiveRoot ξ m := Complex.isPrimitiveRoot_exp m (NeZero.ne m)
  intro a
  have hrot : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ j : Fin m,
      (∑ b : ZMod m, (ξ ^ (j : ℕ) * z) ^ b.val • G b ((ξ ^ (j : ℕ) * z) ^ m)) =
        ∑ b : ZMod m, (ξ ^ (j : ℕ) * z) ^ b.val •
          G' b ((ξ ^ (j : ℕ) * z) ^ m) := by
    apply Filter.eventually_all.2; intro j
    have ht : Tendsto (fun z : ℂ ↦ ξ ^ (j : ℕ) * z) (𝓝 0) (𝓝 0) := by
      simpa using (tendsto_const_nhds.mul (tendsto_id : Tendsto id (𝓝 (0 : ℂ)) (𝓝 0)))
    exact ht.eventually heq
  have hIsolated : ∀ᶠ z in 𝓝 (0 : ℂ),
      z ^ a.val • G a (z ^ m) =
        z ^ a.val • G' a (z ^ m) := by
    filter_upwards [hrot] with z hz
    rw [← fourier_sum_rotated_residue_terms hξ G a z,
      ← fourier_sum_rotated_residue_terms hξ
        G' a z]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    exact congrArg (ξ⁻¹ ^ (a.val * j) • ·) (hz ⟨j, Finset.mem_range.mp hj⟩)
  have hPunctured : ∀ᶠ z in 𝓝[≠] (0 : ℂ),
      G a (z ^ m) = G' a (z ^ m) := by
    filter_upwards [hIsolated.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with z hz hzne
    exact smul_right_injective V (pow_ne_zero a.val hzne) hz
  exact eventuallyEq_of_eventuallyEq_comp_add_pow (NeZero.ne m) (hG a) (hG' a)
    (by simpa only [zero_add] using hPunctured)
/-- A continuous residue decomposition agrees with the canonical analytic quotients. -/
theorem residueNormalForm_unique_of_summable_norm [CompleteSpace V] {m : ℕ} [NeZero m]
    (v : ℕ → V) (r : ℝ) (hr : 0 < r) (hs : Summable fun n : ℕ ↦ r ^ n * ‖v n‖)
    (G : ZMod m → ℂ → V) (hG : ∀ a, ContinuousAt (G a) 0)
    (heq : ∀ᶠ z in 𝓝 (0 : ℂ), (∑ a : ZMod m, z ^ a.val • G a (z ^ m)) =
      ∑ a : ZMod m, z ^ a.val • residueQuotientSum v m a.val (z ^ m)) :
    ∀ a, G a =ᶠ[𝓝 0] residueQuotientSum v m a.val :=
  residueNormalForm_unique_of_eventuallyEq G _ hG
    (fun a ↦ (analyticAt_residueQuotientSum_of_summable_norm (𝕜 := ℂ) v r hr
      (NeZero.pos m) a.val hs).continuousAt) heq

end Complex

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 V]

/-- A genuine local Taylor expansion assembles into the finite residue normal form on a smaller
positive disk, and all quotient germs are analytic at zero. -/
theorem exists_residueNormalForm_of_hasFPowerSeriesOnBall [CompleteSpace V]
    (H : 𝕜 → V) (v : ℕ → V) (m : ℕ) [NeZero m] (R : ENNReal)
    (hH : HasFPowerSeriesOnBall H (mkPiRingSeries 𝕜 v) 0 R) :
    ∃ r : NNReal, 0 < r ∧ (r : ENNReal) < R ∧
      Summable (fun n : ℕ ↦ (r : ℝ) ^ n * ‖v n‖) ∧
      (∀ a : ZMod m, AnalyticAt 𝕜 (residueQuotientSum (𝕜 := 𝕜) v m a.val) 0) ∧
      ∀ {z : 𝕜}, ‖z‖ < r →
        H z = ∑ a : ZMod m, z ^ a.val • residueQuotientSum v m a.val (z ^ m) := by
  rcases ENNReal.lt_iff_exists_nnreal_btwn.mp hH.r_pos with ⟨r, hr, hrR⟩
  have hrNN : 0 < r := ENNReal.coe_pos.mp hr
  have hm : 0 < m := NeZero.pos m
  have hv : Summable fun n : ℕ ↦ (r : ℝ) ^ n * ‖v n‖ := by
    have hs := (mkPiRingSeries 𝕜 v).summable_norm_mul_pow (hrR.trans_le hH.r_le)
    simpa [norm_mkPiRingSeries, mul_comm] using hs
  refine ⟨r, hrNN, hrR, hv, fun a ↦
    analyticAt_residueQuotientSum_of_summable_norm (𝕜 := 𝕜) v r (by exact_mod_cast hrNN) hm a.val
      hv, ?_⟩
  intro z hz
  have hzR : z ∈ Metric.eball (0 : 𝕜) R := by
    apply mem_eball_zero_iff.mpr
    have hzNN : ‖z‖₊ < r := by exact_mod_cast hz
    exact (ENNReal.coe_lt_coe.mpr hzNN).trans hrR
  have hsum : HasSum (fun n : ℕ ↦ z ^ n • v n) (H z) := by
    simpa only [mkPiRingSeries_apply, zero_add] using hH.hasSum hzR
  calc
    H z = ∑' n : ℕ, z ^ n • v n := hsum.tsum_eq.symm
    _ = ∑ a : ZMod m, z ^ a.val • residueQuotientSum v m a.val (z ^ m) :=
      tsum_eq_sum_residueQuotientSum v z m hsum.summable

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.PowSubstitution
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.SumOverResidueClass
public import TauCeti.Analysis.Calculus.FormalMultilinearSeries
public import TauCeti.RingTheory.RootsOfUnity.Orthogonality
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.RootsOfUnity.Complex
import TauCeti.Analysis.Normed.Operator.CyclicEigenProj

/-! # Residue classes of a vector-valued power series -/

public section

open scoped BigOperators
open Filter Topology

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- Coefficients in one residue class, with the initial exponent retained separately. -/
def residueCoefficients {X : Type*} (v : ℕ → X) (m a : ℕ) : ℕ → X :=
  fun q ↦ v (a + m * q)
/-- The residue subsequence selects indices congruent to `a` modulo `m`. -/
@[simp] theorem residueCoefficients_apply {X : Type*} (v : ℕ → X) (m a q : ℕ) :
    residueCoefficients v m a q = v (a + m * q) := by
  simp only [residueCoefficients]

/-- The residue-class coefficient decomposition is unique: evaluating at `a + m * q` recovers
the `q`th coefficient of the `a`th summand. -/
theorem residueCoefficients_unique {M : Type*} [AddCommMonoid M] (v : ℕ → M) {m a q : ℕ}
    (ha : a < m) (w : ℕ → ℕ → M)
    (hrep : ∀ n, v n = ∑ b ∈ Finset.range m,
      if _h : n % m = b then w b (n / m) else 0) :
    w a q = residueCoefficients v m a q := by
  have hm : 0 < m := Nat.zero_lt_of_lt ha
  have hmod : (a + m * q) % m = a := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
  have hdiv : (a + m * q) / m = q := by
    rw [Nat.add_mul_div_left a q hm, Nat.div_eq_of_lt ha, Nat.zero_add]
  have hn := hrep (a + m * q)
  simp [hmod, hdiv, ha] at hn
  exact hn.symm
/-- The formal series with coefficients selected from one residue class. -/
noncomputable def residueQuotientPowerSeries (v : ℕ → V) (m a : ℕ) :
    FormalMultilinearSeries ℂ ℂ V :=
  mkPiRingSeries ℂ (residueCoefficients v m a)
/-- Evaluate one coefficient of the residue series on the constant tuple. -/
theorem residueQuotientPowerSeries_apply_diag (v : ℕ → V) (m a n : ℕ) (w : ℂ) :
    residueQuotientPowerSeries v m a n (fun _ ↦ w) = w ^ n • residueCoefficients v m a n := by
  simp only [residueQuotientPowerSeries, mkPiRingSeries_apply]

/-- The sum of the series for one residue class, evaluated in the quotient variable. -/
noncomputable def residueQuotientGerm (v : ℕ → V) (m a : ℕ) (w : ℂ) : V :=
  (residueQuotientPowerSeries v m a).sum w
/-- The residue-quotient germ is the sum of its canonical formal series. -/
theorem residueQuotientGerm_eq_sum (v : ℕ → V) (m a : ℕ) :
    residueQuotientGerm v m a = (residueQuotientPowerSeries v m a).sum := by
  funext w
  simp only [residueQuotientGerm]

/-- Evaluation is the series of the residue subsequence. -/
theorem residueQuotientGerm_eq_tsum (v : ℕ → V) (m a : ℕ) (w : ℂ) :
    residueQuotientGerm v m a w = ∑' q, w ^ q • residueCoefficients v m a q := by
  simp only [residueQuotientGerm_eq_sum, residueQuotientPowerSeries,
    FormalMultilinearSeries.sum, mkPiRingSeries_apply]

@[simp]
theorem residueQuotientPowerSeries_coeff (v : ℕ → V) (m a q : ℕ) :
    (residueQuotientPowerSeries v m a).coeff q = residueCoefficients v m a q := by
  simp [residueQuotientPowerSeries]
/-- A normally convergent coefficient majorant gives each quotient germ a genuinely positive
analytic radius. -/
theorem hasFPowerSeriesAt_residueQuotientGerm [CompleteSpace V] (v : ℕ → V) (m a : ℕ)
    (r : NNReal) (hr : 0 < r)
    (hs : Summable fun q : ℕ ↦ ‖residueCoefficients v m a q‖ * (r : ℝ) ^ q) :
    HasFPowerSeriesAt (residueQuotientGerm v m a) (residueQuotientPowerSeries v m a) 0 := by
  let p := residueQuotientPowerSeries v m a
  have hs' : Summable fun q : ℕ ↦ ‖p q‖ * (r : ℝ) ^ q := by
    simpa [p, residueQuotientPowerSeries, norm_mkPiRingSeries] using hs
  have hle : (r : ENNReal) ≤ p.radius := p.le_radius_of_summable hs'
  have hpos : 0 < p.radius := lt_of_lt_of_le (by exact_mod_cast hr) hle
  rw [residueQuotientGerm_eq_sum]
  exact (p.hasFPowerSeriesOnBall hpos).hasFPowerSeriesAt
/-- The quotient analytic power series are unique: any coefficient-level residue decomposition
has precisely the canonical residue coefficients. -/
theorem residueQuotientPowerSeries_unique (v : ℕ → V) {m a : ℕ} (ha : a < m)
    (w : ℕ → ℕ → V)
    (hrep : ∀ n, v n = ∑ b ∈ Finset.range m,
      if _h : n % m = b then w b (n / m) else 0) :
    mkPiRingSeries ℂ (w a) = residueQuotientPowerSeries v m a := by
  exact congrArg (mkPiRingSeries ℂ) (funext fun q ↦ residueCoefficients_unique v ha w hrep)
/-- The corresponding quotient germs are therefore unique as analytic sums. -/
theorem residueQuotientGerm_unique (v : ℕ → V) {m a : ℕ} (ha : a < m)
    (w : ℕ → ℕ → V)
    (hrep : ∀ n, v n = ∑ b ∈ Finset.range m,
      if _h : n % m = b then w b (n / m) else 0) (z : ℂ) :
    (mkPiRingSeries ℂ (w a)).sum z = residueQuotientGerm v m a z := by
  rw [residueQuotientGerm, residueQuotientPowerSeries_unique v ha w hrep]
/-- A continuous linear map commutes with evaluation of a summable residue quotient. -/
theorem map_residueQuotientGerm {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    (L : V →L[ℂ] W) (v : ℕ → V) (m a : ℕ) (w : ℂ)
    (hv : Summable fun q : ℕ ↦ w ^ q • residueCoefficients v m a q) :
    L (residueQuotientGerm v m a w) = residueQuotientGerm (fun n ↦ L (v n)) m a w := by
  rw [residueQuotientGerm_eq_tsum, residueQuotientGerm_eq_tsum, L.map_tsum hv]
  exact tsum_congr fun q ↦ by simp only [map_smul, residueCoefficients_apply]
/-- A convergent vector power series is the finite sum of its residue-class germs. -/
theorem tsum_eq_sum_residueQuotientGerm [CompleteSpace V] (v : ℕ → V) (z : ℂ) (m : ℕ)
    [NeZero m] (hv : Summable fun n : ℕ ↦ z ^ n • v n) :
    ∑' n : ℕ, z ^ n • v n =
      ∑ a : ZMod m, z ^ a.val • residueQuotientGerm v m a.val (z ^ m) := by
  rw [Nat.sumByResidueClasses hv m]
  apply Finset.sum_congr rfl
  intro a _
  rw [residueQuotientGerm, residueQuotientPowerSeries, FormalMultilinearSeries.sum,
    ← tsum_const_smul'']
  apply tsum_congr
  intro q
  simp only [mkPiRingSeries_apply, residueCoefficients]
  rw [pow_add, pow_mul, mul_smul]
omit [NormedSpace ℂ V] in
/-- Normal convergence of a power series passes to each residue-class germ. -/
theorem summable_residue_norm (v : ℕ → V) (r : ℝ) {m : ℕ} (hm : 0 < m) (a : ℕ)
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
/-- The same majorant identifies the canonical formal power series of the residue quotient. -/
theorem hasFPowerSeriesAt_residueQuotientGerm_of_summable_norm [CompleteSpace V]
    (v : ℕ → V) (r : ℝ) (hr : 0 < r) {m : ℕ} (hm : 0 < m) (a : ℕ)
    (hv : Summable fun n : ℕ ↦ r ^ n * ‖v n‖) :
    HasFPowerSeriesAt (residueQuotientGerm v m a)
      (residueQuotientPowerSeries v m a) 0 := by
  have hs := summable_residue_norm v r hm a hv
  have hra : r ^ a ≠ 0 := pow_ne_zero a hr.ne'
  have hs' : Summable fun q : ℕ ↦ (r ^ m) ^ q * ‖residueCoefficients v m a q‖ := by
    apply (summable_mul_left_iff hra).mp
    convert hs using 1
    ext q
    ring
  let R : NNReal := (r ^ m).toNNReal
  have hR : 0 < R := Real.toNNReal_pos.mpr (pow_pos hr m)
  apply hasFPowerSeriesAt_residueQuotientGerm v m a R hR
  simpa only [R, Real.coe_toNNReal (r ^ m) (pow_nonneg hr.le m), mul_comm] using hs'
/-- A positive normal-convergence radius for the original Taylor series automatically gives a
positive analytic radius for every residue quotient.  No separate residue summability assumption
is needed. -/
theorem analyticAt_residueQuotientGerm_of_summable_norm [CompleteSpace V]
    (v : ℕ → V) (r : ℝ) (hr : 0 < r) {m : ℕ} (hm : 0 < m) (a : ℕ)
    (hv : Summable fun n : ℕ ↦ r ^ n * ‖v n‖) :
    AnalyticAt ℂ (residueQuotientGerm v m a) 0 :=
  (hasFPowerSeriesAt_residueQuotientGerm_of_summable_norm v r hr hm a hv).analyticAt
/-- Any power series for a germ equal to the residue quotient is the canonical residue series. -/
theorem eq_residueQuotientPowerSeries_of_eventuallyEq [CompleteSpace V]
    (v : ℕ → V) (r : ℝ) (hr : 0 < r) {m : ℕ} (hm : 0 < m) (a : ℕ)
    (hs : Summable fun n : ℕ ↦ r ^ n * ‖v n‖) {G : ℂ → V}
    {p : FormalMultilinearSeries ℂ ℂ V} (hp : HasFPowerSeriesAt G p 0)
    (heq : G =ᶠ[𝓝 0] residueQuotientGerm v m a) :
    p = residueQuotientPowerSeries v m a :=
  hp.eq_formalMultilinearSeries_of_eventually
    (hasFPowerSeriesAt_residueQuotientGerm_of_summable_norm v r hr hm a hs) heq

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
          cyclicEigenProjCLM (L b) ξ m a.val (w b) := by
    rw [cyclicEigenProjCLM_apply]
    congr 1; apply Finset.sum_congr rfl; intro j _
    congr 1
    simpa only [← ContinuousLinearMap.toLinearMap_pow, ContinuousLinearMap.coe_coe] using
      (Module.End.pow_apply_of_eq_smul
        (S := (L b).toLinearMap) (show L b (w b) = ξ ^ b.val • w b by simp [L]) j).symm
  have hisolate (b : ZMod m) : cyclicEigenProjCLM (L b) ξ m a.val (w b) =
      if b = a then w a else 0 := by
    by_cases hba : b = a
    · subst b; rw [ite_eq_left rfl]
      exact cyclicEigenProjCLM_apply_of_apply_eq_smul (NeZero.pos m) (hξ.ne_zero (NeZero.ne m))
        (by simp [L])
    · rw [ite_eq_right hba]
      exact cyclicEigenProjCLM_apply_eq_zero_of_apply_eq_smul_of_ne hξ
        (ZMod.val_lt a) (ZMod.val_lt b) (fun h ↦ hba ((ZMod.val_injective m) h.symm)) (by simp [L])
  simp_rw [hterm, Finset.smul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ b : ZMod m, cyclicEigenProjCLM (L b) ξ m a.val (w b) := by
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
  exact eventuallyEq_of_eventuallyEq_comp_pow (hG a) (hG' a) hPunctured
/-- A continuous residue decomposition agrees with the canonical analytic quotients. -/
theorem residueNormalForm_unique_of_summable_norm [CompleteSpace V] {m : ℕ} [NeZero m]
    (v : ℕ → V) (r : ℝ) (hr : 0 < r) (hs : Summable fun n : ℕ ↦ r ^ n * ‖v n‖)
    (G : ZMod m → ℂ → V) (hG : ∀ a, ContinuousAt (G a) 0)
    (heq : ∀ᶠ z in 𝓝 (0 : ℂ), (∑ a : ZMod m, z ^ a.val • G a (z ^ m)) =
      ∑ a : ZMod m, z ^ a.val • residueQuotientGerm v m a.val (z ^ m)) :
    ∀ a, G a =ᶠ[𝓝 0] residueQuotientGerm v m a.val :=
  residueNormalForm_unique_of_eventuallyEq G _ hG
    (fun a ↦ (analyticAt_residueQuotientGerm_of_summable_norm v r hr
      (NeZero.pos m) a.val hs).continuousAt) heq

/-- A genuine local Taylor expansion assembles into the finite residue normal form on a smaller
positive disk, and all quotient germs are analytic at zero. -/
theorem exists_residueNormalForm_of_hasFPowerSeriesOnBall [CompleteSpace V]
    (H : ℂ → V) (v : ℕ → V) (m : ℕ) [NeZero m] (R : ENNReal)
    (hH : HasFPowerSeriesOnBall H (mkPiRingSeries ℂ v) 0 R) :
    ∃ r : NNReal, 0 < r ∧ (r : ENNReal) < R ∧
      (∀ a : ZMod m, AnalyticAt ℂ (residueQuotientGerm v m a.val) 0) ∧
      ∀ {z : ℂ}, ‖z‖ < r →
        H z = ∑ a : ZMod m, z ^ a.val • residueQuotientGerm v m a.val (z ^ m) := by
  rcases ENNReal.lt_iff_exists_nnreal_btwn.mp hH.r_pos with ⟨r, hr, hrR⟩
  have hrNN : 0 < r := ENNReal.coe_pos.mp hr
  have hm : 0 < m := NeZero.pos m
  have hv : Summable fun n : ℕ ↦ (r : ℝ) ^ n * ‖v n‖ := by
    have hs := (mkPiRingSeries ℂ v).summable_norm_mul_pow (hrR.trans_le hH.r_le)
    simpa [norm_mkPiRingSeries, mul_comm] using hs
  refine ⟨r, hrNN, hrR, fun a ↦
    analyticAt_residueQuotientGerm_of_summable_norm v r (by exact_mod_cast hrNN) hm a.val hv, ?_⟩
  intro z hz
  have hzR : z ∈ Metric.eball (0 : ℂ) R := by
    apply mem_eball_zero_iff.mpr
    have hzNN : ‖z‖₊ < r := by exact_mod_cast hz
    exact (ENNReal.coe_lt_coe.mpr hzNN).trans hrR
  have hsum : HasSum (fun n : ℕ ↦ z ^ n • v n) (H z) := by
    simpa only [mkPiRingSeries_apply, zero_add] using hH.hasSum hzR
  calc
    H z = ∑' n : ℕ, z ^ n • v n := hsum.tsum_eq.symm
    _ = ∑ a : ZMod m, z ^ a.val • residueQuotientGerm v m a.val (z ^ m) :=
      tsum_eq_sum_residueQuotientGerm v z m hsum.summable

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.ExpGrowth
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.LinearAlgebra.Projection
import TauCeti.Analysis.Normed.Operator.Spectral.Power
import TauCeti.LinearAlgebra.End.Basic
import TauCeti.LinearAlgebra.End.Prod

/-!
# Volumes of real linear Bowen balls

A uniformly bounded family of inverse iterates on one summand and geometric power control
on the other give a lower volume estimate by applying block diagonal rescalings to a fixed ball.
An upper estimate holds for every invertible second block, since a point of the Bowen ball and its
last iterate are both bounded. If the first block has characteristic roots of modulus at most one
and the second block has roots of modulus greater than one, the two estimates have the same
exponential rate.
-/

public section

open ExpGrowth Filter MeasureTheory Module Polynomial Set Topology
open scoped ENNReal

namespace MeasureTheory.Measure

open _root_.LinearMap

variable {E U W : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem det_conj_rescale (e : (U × W) ≃ₗ[ℝ] E) (b : W ≃ₗ[ℝ] W) (r : ℝ)
    (hr : 0 ≤ r) (n : ℕ) :
    |LinearMap.det (e.conj (((r⁻¹ ^ n) • (1 : End ℝ U)).prodMap ((b.symm : End ℝ W) ^ n)))| =
      (r ^ finrank ℝ U * |LinearMap.det (b : End ℝ W)|)⁻¹ ^ n := by
  rw [LinearEquiv.conj_apply, LinearMap.comp_assoc, det_conj, det_prodMap, det_smul,
    map_one, mul_one, map_pow, LinearEquiv.det_coe_symm, abs_mul]
  simp only [abs_pow, abs_inv, abs_of_nonneg hr, mul_inv, inv_pow, mul_pow, ← pow_mul]
  rw [Nat.mul_comm n (finrank ℝ U)]

omit [FiniteDimensional ℝ U] in
private theorem norm_stable_rescale (a : End ℝ U) {r A : ℝ} (hr : 1 ≤ r)
    (ha : ∀ (k : ℕ) (x : U), ‖(a ^ k) x‖ ≤ A * r ^ k * ‖x‖)
    {k n : ℕ} (hkn : k ≤ n) (x : U) (hA : 0 < A) :
    ‖(a ^ k) (r⁻¹ ^ n • x)‖ ≤ A * ‖x‖ := by
  have hrg : 0 < r := zero_lt_one.trans_le hr
  have hscale : r ^ k * r⁻¹ ^ n ≤ 1 := by
    rw [inv_pow, ← div_eq_mul_inv, div_le_one (pow_pos hrg n)]
    exact pow_le_pow_right₀ hr hkn
  rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc
    _ ≤ r⁻¹ ^ n * (A * r ^ k * ‖x‖) := mul_le_mul_of_nonneg_left (ha k x) (by positivity)
    _ = (r ^ k * r⁻¹ ^ n) * (A * ‖x‖) := by ring
    _ ≤ A * ‖x‖ := mul_le_of_le_one_left (by positivity) hscale

omit [FiniteDimensional ℝ U] [FiniteDimensional ℝ W] in
private theorem norm_block_rescale (a : End ℝ U) (b : W ≃ₗ[ℝ] W)
    {r A B : ℝ} (hr : 1 ≤ r) (hA : 0 < A) (hB : 0 < B)
    (ha : ∀ (k : ℕ) (x : U), ‖(a ^ k) x‖ ≤ A * r ^ k * ‖x‖)
    (hb : ∀ (k : ℕ) (x : W), ‖((b.symm : End ℝ W) ^ k) x‖ ≤ B * ‖x‖)
    {k n : ℕ} (hk : k ≤ n) (z : U × W) :
    ‖((a ^ k) (r⁻¹ ^ n • z.1), ((b : End ℝ W) ^ k) (((b.symm : End ℝ W) ^ n) z.2))‖ ≤
      max A B * ‖z‖ := by
  rw [Prod.norm_def]
  have hfst : ‖(a ^ k) (r⁻¹ ^ n • z.1)‖ ≤ max A B * ‖z‖ :=
    (norm_stable_rescale a hr ha hk z.1 hA).trans
      (mul_le_mul (le_max_left _ _) (norm_fst_le z) (norm_nonneg _) (hA.le.trans (le_max_left _ _)))
  have hsnd : ‖((b : End ℝ W) ^ k) (((b.symm : End ℝ W) ^ n) z.2)‖ ≤ max A B * ‖z‖ := by
    rw [b.pow_apply_inv_pow hk]
    exact (hb (n - k) z.2).trans
      (mul_le_mul (le_max_right _ _) (norm_snd_le z) (norm_nonneg _)
        (hB.le.trans (le_max_right _ _)))
  exact max_le hfst hsnd

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- An endomorphism preserving two complementary subspaces is conjugate to the product of its
restrictions. -/
private theorem conj_prodEquivOfIsCompl_prodMap_restrict (f : End ℝ E) {S I : Submodule ℝ E}
    (hSI : IsCompl S I) (hS : ∀ x ∈ S, f x ∈ S) (hI : ∀ x ∈ I, f x ∈ I) :
    (S.prodEquivOfIsCompl I hSI).conj ((f.restrict hS).prodMap (f.restrict hI)) = f := by
  rw [← Submodule.conj_symm_prodEquivOfIsCompl_eq_prodMap_restrict hSI hS hI]
  exact (S.prodEquivOfIsCompl I hSI).conj.apply_symm_apply f

/-- A product decomposition gives a finite-horizon lower bound for the volume of a real
Bowen ball. The first block has geometric power bounds, and the second block has uniformly
bounded inverse powers. -/
theorem exists_mul_pow_le_measure_linearBowenBall (μ : Measure E) [μ.IsAddHaarMeasure]
    (e : (U × W) ≃ₗ[ℝ] E) (a : End ℝ U) (b : W ≃ₗ[ℝ] W)
    {r A B ρ : ℝ} (hr : 1 ≤ r) (hA : 0 < A) (hB : 0 < B) (hρ : 0 < ρ)
    (ha : ∀ (k : ℕ) (x : U), ‖(a ^ k) x‖ ≤ A * r ^ k * ‖x‖)
    (hb : ∀ (k : ℕ) (x : W), ‖((b.symm : End ℝ W) ^ k) x‖ ≤ B * ‖x‖) :
    ∃ c : ℝ≥0∞, 0 < c ∧ c ≠ ∞ ∧ ∀ n : ℕ,
      c * ENNReal.ofReal ((r ^ finrank ℝ U * |LinearMap.det (b : End ℝ W)|)⁻¹) ^ n ≤
        μ {x | ∀ k < n, ‖(e.conj (a.prodMap (b : End ℝ W)) ^ k) x‖ < ρ} := by
  let D := max 1 ‖e.toContinuousLinearEquiv.toContinuousLinearMap‖
  let F := max 1 ‖e.symm.toContinuousLinearEquiv.toContinuousLinearMap‖
  let C := D * max A B * F
  have hD : 0 < D := zero_lt_one.trans_le (le_max_left _ _)
  have hF : 0 < F := zero_lt_one.trans_le (le_max_left _ _)
  have hC : 0 < C := mul_pos (mul_pos hD (hA.trans_le (le_max_left _ _))) hF
  have he (x : U × W) : ‖e x‖ ≤ D * ‖x‖ :=
    (e.toContinuousLinearEquiv.toContinuousLinearMap.le_opNorm x).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  have hef (x : E) : ‖e.symm x‖ ≤ F * ‖x‖ :=
    (e.symm.toContinuousLinearEquiv.toContinuousLinearMap.le_opNorm x).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  let S := Metric.ball (0 : E) (ρ / C)
  let _ : ProperSpace E := FiniteDimensional.proper ℝ E
  refine ⟨μ S, ?_, measure_ball_lt_top.ne, fun n ↦ ?_⟩
  · exact pos_iff_ne_zero.2 (IsOpen.measure_ne_zero _ Metric.isOpen_ball
      ⟨0, Metric.mem_ball_self (div_pos hρ hC)⟩)
  let g := e.conj (((r⁻¹ ^ n) • (1 : End ℝ U)).prodMap ((b.symm : End ℝ W) ^ n))
  rw [← ENNReal.ofReal_pow (by positivity), mul_comm,
    ← det_conj_rescale e b r (zero_le_one.trans hr) n, ← Measure.addHaar_image_linearMap μ g S]
  apply measure_mono
  rintro _ ⟨y, hy, rfl⟩ k hk
  let z := e.symm y
  have hg : g y = e (r⁻¹ ^ n • z.1, ((b.symm : End ℝ W) ^ n) z.2) := by
    simp only [g, LinearEquiv.conj_apply_apply, LinearMap.prodMap_apply, z,
      LinearMap.smul_apply, Module.End.one_eq_id, LinearMap.id_apply]
  rw [hg, e.pow_apply_conj_prodMap]
  apply lt_of_le_of_lt (he _)
  have hy' : ‖y‖ < ρ / C := by simpa only [S, Metric.mem_ball, dist_zero_right] using hy
  calc
    _ ≤ D * (max A B * ‖z‖) := mul_le_mul_of_nonneg_left
      (norm_block_rescale a b hr hA hB ha hb hk.le z) hD.le
    _ ≤ C * ‖y‖ := by
      calc
        _ ≤ D * (max A B * (F * ‖y‖)) := by gcongr; exact hef y
        _ = C * ‖y‖ := by dsimp only [C]; ring
    _ < ρ := by
      rw [mul_comm]
      exact (lt_div_iff₀ hC).1 hy'

/-- The exponential lower growth rate of a real Bowen-ball volume is bounded below by the
logarithm of the reciprocal absolute determinant of the expanding block. -/
theorem log_inv_det_le_expGrowthInf_measure_linearBowenBall (μ : Measure E)
    [μ.IsAddHaarMeasure] (e : (U × W) ≃ₗ[ℝ] E) (a : End ℝ U) (b : End ℝ W)
    (ha : ∀ z ∈ a.charpoly.aroots ℂ, ‖z‖ ≤ 1)
    (hb : ∀ z ∈ b.charpoly.aroots ℂ, 1 < ‖z‖) {ρ : ℝ} (hρ : 0 < ρ) :
    ENNReal.log (ENNReal.ofReal |LinearMap.det b|⁻¹) ≤
      expGrowthInf (fun n ↦ μ {x | ∀ k < n, ‖(e.conj (a.prodMap b) ^ k) x‖ < ρ}) := by
  obtain ⟨g, rfl, B, hB, hgb⟩ := b.exists_equiv_norm_inv_pow_apply_le_of_one_lt_aroots hb
  let u := fun n : ℕ ↦ μ {x | ∀ k < n, ‖(e.conj (a.prodMap (g : End ℝ W)) ^ k) x‖ < ρ}
  let L := fun r : ℝ ↦
    ENNReal.log (ENNReal.ofReal (r ^ finrank ℝ U * |LinearMap.det (g : End ℝ W)|)⁻¹)
  have hL (r : ℝ) (hr : 1 < r) : L r ≤ expGrowthInf u := by
    obtain ⟨A, hA, hga⟩ := a.exists_norm_pow_apply_le_of_aroots (zero_lt_one.trans hr)
      (fun z hz ↦ (ha z hz).trans_lt hr)
    obtain ⟨c, hc, hc', h⟩ :=
      exists_mul_pow_le_measure_linearBowenBall μ e a g hr.le hA hB hρ hga hgb
    let v := fun n : ℕ ↦
      ENNReal.ofReal (r ^ finrank ℝ U * |LinearMap.det (g : End ℝ W)|)⁻¹ ^ n
    calc
      L r = expGrowthInf (fun _ ↦ c) + expGrowthInf v := by
        rw [expGrowthInf_const hc.ne' hc', zero_add, expGrowthInf_pow]
      _ ≤ expGrowthInf ((fun _ ↦ c) * v) := le_expGrowthInf_mul
      _ ≤ expGrowthInf u := expGrowthInf_monotone h
  have hdet : LinearMap.det (g : End ℝ W) ≠ 0 := (LinearEquiv.isUnit_det' g).ne_zero
  have hcont : ContinuousAt L 1 := by
    apply ENNReal.continuous_log.continuousAt.comp
    apply ENNReal.continuous_ofReal.continuousAt.comp
    apply ContinuousAt.inv₀
    · exact ((continuous_id.pow _).mul continuous_const).continuousAt
    · simpa only [one_pow, one_mul, abs_ne_zero] using hdet
  have hlim : Tendsto L (𝓝[>] (1 : ℝ)) (𝓝 (L 1)) := hcont.continuousWithinAt
  have hle : L 1 ≤ expGrowthInf u := le_of_tendsto hlim
    (eventually_mem_nhdsWithin |>.mono fun r hr ↦ hL r hr)
  simpa only [L, one_pow, one_mul] using hle

/-- A product decomposition gives a finite-horizon upper bound for the volume of a real Bowen ball:
a point of the Bowen ball and its last iterate are bounded, so the component of the point in the
second summand lies in the preimage of a bounded set under an iterate of the second block. No
assumption on the growth of either block is needed. -/
theorem exists_measure_linearBowenBall_le_mul_pow (μ : Measure E) [μ.IsAddHaarMeasure]
    (e : (U × W) ≃ₗ[ℝ] E) (a : End ℝ U) (b : End ℝ W) (hb : LinearMap.det b ≠ 0) (ρ : ℝ) :
    ∃ c : ℝ≥0∞, c ≠ ∞ ∧ ∀ n : ℕ,
      μ {x | ∀ k < n + 1, ‖(e.conj (a.prodMap b) ^ k) x‖ < ρ} ≤
        c * ENNReal.ofReal |LinearMap.det b|⁻¹ ^ n := by
  let F := ‖e.symm.toContinuousLinearEquiv.toContinuousLinearMap‖
  have hef (x : E) (hx : ‖x‖ < ρ) : ‖e.symm x‖ ≤ F * ρ :=
    (e.symm.toContinuousLinearEquiv.toContinuousLinearMap.le_opNorm x).trans
      (mul_le_mul_of_nonneg_left hx.le (norm_nonneg _))
  let S := e.toContinuousLinearEquiv '' Metric.closedBall 0 (F * ρ)
  have hS : IsCompact S := (isCompact_closedBall _ _).image e.toContinuousLinearEquiv.continuous
  refine ⟨μ S, hS.measure_lt_top.ne, fun n ↦ ?_⟩
  -- `g` is the `n`-th iterate on the second summand only.
  let g : End ℝ E := e.conj ((1 : End ℝ U).prodMap (b ^ n))
  have hg : LinearMap.det g = LinearMap.det b ^ n := by
    simp only [g]
    rw [LinearEquiv.conj_apply, LinearMap.comp_assoc, det_conj, det_prodMap, map_one, one_mul,
      map_pow]
  have hsub : {x | ∀ k < n + 1, ‖(e.conj (a.prodMap b) ^ k) x‖ < ρ} ⊆ g ⁻¹' S := by
    intro x hx
    have h0 : ‖e.symm x‖ ≤ F * ρ := hef x (by simpa using hx 0 n.succ_pos)
    have hn := hef _ (hx n n.lt_succ_self)
    rw [← e.apply_symm_apply x, e.pow_apply_conj_prodMap, e.symm_apply_apply] at hn
    refine ⟨((e.symm x).1, (b ^ n) (e.symm x).2), ?_, ?_⟩
    · rw [mem_closedBall_zero_iff]
      exact max_le ((norm_fst_le (e.symm x)).trans h0)
        ((norm_snd_le ((a ^ n) (e.symm x).1, (b ^ n) (e.symm x).2)).trans hn)
    · simp [g, LinearEquiv.conj_apply_apply]
  refine (measure_mono hsub).trans_eq ?_
  rw [addHaar_preimage_linearMap μ (hg ▸ pow_ne_zero n hb), hg, abs_inv, abs_pow, ← inv_pow,
    ENNReal.ofReal_pow (by positivity), mul_comm]

/-- The exponential upper growth rate of a real Bowen-ball volume is bounded above by the logarithm
of the reciprocal absolute determinant of the second block, for any invertible second block. -/
theorem expGrowthSup_measure_linearBowenBall_le_log_inv_det (μ : Measure E) [μ.IsAddHaarMeasure]
    (e : (U × W) ≃ₗ[ℝ] E) (a : End ℝ U) (b : End ℝ W) (hb : LinearMap.det b ≠ 0) (ρ : ℝ) :
    expGrowthSup (fun n ↦ μ {x | ∀ k < n, ‖(e.conj (a.prodMap b) ^ k) x‖ < ρ}) ≤
      ENNReal.log (ENNReal.ofReal |LinearMap.det b|⁻¹) := by
  obtain ⟨c, hc, h⟩ := exists_measure_linearBowenBall_le_mul_pow μ e a b hb ρ
  set d := ENNReal.ofReal |LinearMap.det b|⁻¹
  have hd0 : d ≠ 0 := (ENNReal.ofReal_pos.2 (inv_pos.2 (abs_pos.2 hb))).ne'
  have hd : d ≠ ∞ := ENNReal.ofReal_ne_top
  rw [← expGrowthSup_pow]
  refine expGrowthSup_le_of_eventually_le (b := c * d⁻¹)
    (ENNReal.mul_ne_top hc (ENNReal.inv_ne_top.2 hd0)) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  refine (h m).trans_eq ?_
  rw [Nat.succ_eq_add_one, pow_succ', mul_assoc, ← mul_assoc d⁻¹, ENNReal.inv_mul_cancel hd0 hd,
    one_mul]

/-- Complementary invariant subspaces with stable and expanding characteristic roots give a lower
exponential growth bound for real Bowen-ball volume. -/
theorem log_inv_det_restrict_le_expGrowthInf_measure_linearBowenBall (μ : Measure E)
    [μ.IsAddHaarMeasure] (f : End ℝ E) {S I : Submodule ℝ E} (hSI : IsCompl S I)
    (hS : ∀ x ∈ S, f x ∈ S) (hI : ∀ x ∈ I, f x ∈ I)
    (hstable : ∀ z ∈ (f.restrict hS).charpoly.aroots ℂ, ‖z‖ ≤ 1)
    (hexpand : ∀ z ∈ (f.restrict hI).charpoly.aroots ℂ, 1 < ‖z‖) {ρ : ℝ} (hρ : 0 < ρ) :
    ENNReal.log (ENNReal.ofReal |LinearMap.det (f.restrict hI)|⁻¹) ≤
      expGrowthInf (fun n ↦ μ {x | ∀ k < n, ‖(f ^ k) x‖ < ρ}) := by
  simpa only [conj_prodEquivOfIsCompl_prodMap_restrict f hSI hS hI] using
    log_inv_det_le_expGrowthInf_measure_linearBowenBall μ (S.prodEquivOfIsCompl I hSI) _ _
      hstable hexpand hρ

/-- Complementary invariant subspaces give an upper exponential growth bound for real Bowen-ball
volume, in terms of the determinant of the restriction to the second subspace, which only needs to
be nonzero. -/
theorem expGrowthSup_measure_linearBowenBall_le_log_inv_det_restrict (μ : Measure E)
    [μ.IsAddHaarMeasure] (f : End ℝ E) {S I : Submodule ℝ E} (hSI : IsCompl S I)
    (hS : ∀ x ∈ S, f x ∈ S) (hI : ∀ x ∈ I, f x ∈ I) (hdet : LinearMap.det (f.restrict hI) ≠ 0)
    (ρ : ℝ) :
    expGrowthSup (fun n ↦ μ {x | ∀ k < n, ‖(f ^ k) x‖ < ρ}) ≤
      ENNReal.log (ENNReal.ofReal |LinearMap.det (f.restrict hI)|⁻¹) := by
  simpa only [conj_prodEquivOfIsCompl_prodMap_restrict f hSI hS hI] using
    expGrowthSup_measure_linearBowenBall_le_log_inv_det μ (S.prodEquivOfIsCompl I hSI)
      (f.restrict hS) (f.restrict hI) hdet ρ

end MeasureTheory.Measure

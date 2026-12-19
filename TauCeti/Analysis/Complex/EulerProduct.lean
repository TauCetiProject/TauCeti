/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.Complex.Periodic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
public import Mathlib.Analysis.Normed.Ring.InfiniteProd
public import Mathlib.Analysis.SpecialFunctions.Log.Summable
public import Mathlib.Analysis.Complex.SummableUniformlyOn
public import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn
public import Mathlib.Analysis.SpecificLimits.ArithmeticGeometric
public import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Tactic

/-!
# Euler products with polynomially bounded integral multiplicities

For nonnegative integral multiplicities of polynomial growth, the weighted logarithmic series
converges uniformly on every strict closed subdisc. Its exponential is the genuine infinite Euler
product, which is nonvanishing and holomorphic on the open unit disc. The full finite products
converge locally uniformly. The reciprocal product composed with a positive-period q parameter,
with any integral q-power divisor, is holomorphic on the upper half-plane.

This module proves analytic realization and convergence from the explicit multiplicity bound.
No modular transformation law or formal-series coefficient identity is assumed or asserted.
-/

public noncomputable section
open Filter Function Topology
namespace TauCeti

/-- No positive Euler factor vanishes on the open unit disc. -/
private theorem one_sub_pow_ne_zero_of_norm_lt_one {z : ℂ} (hz : ‖z‖ < 1) (n : ℕ) :
    1 - z ^ (n + 1) ≠ 0 := by
  apply sub_ne_zero.mpr
  intro heq
  have hp : ‖z ^ (n + 1)‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg z) hz n.succ_ne_zero
  rw [← heq, norm_one] at hp
  exact (lt_irrefl (1 : ℝ)) hp

/-- The genuine logarithmic Euler term at each positive weight. -/
@[expose] def eulerLogTerm (b : ℕ → ℕ) (n : ℕ) (z : ℂ) : ℂ :=
  (b (n + 1) : ℂ) * Complex.log (1 - z ^ (n + 1))

/-- A uniform logarithm bound on every strict closed subdisc. -/
theorem euler_log_factor_bound {r : ℝ} (hr1 : r < 1)
    {u : ℂ} (hu : ‖u‖ ≤ r) :
    ‖Complex.log (1 - u)‖ ≤ ((1 - r)⁻¹ + 1) * ‖u‖ := by
  have hut : ‖u‖ < 1 := hu.trans_lt hr1
  have hden : 0 < 1 - r := by linarith
  have hdenu : 0 < 1 - ‖u‖ := by linarith
  have hbase : ‖Complex.log (1 - u)‖ ≤ ‖u‖ ^ 2 * (1 - ‖u‖)⁻¹ / 2 + ‖u‖ := by
    simpa only [norm_neg, sub_eq_add_neg] using
      Complex.norm_log_one_add_le (z := -u) (by simpa only [norm_neg] using hut)
  have hinv : (1 - ‖u‖)⁻¹ ≤ (1 - r)⁻¹ := by gcongr
  have hsq : ‖u‖ ^ 2 ≤ ‖u‖ := by nlinarith [norm_nonneg u]
  calc
    ‖Complex.log (1 - u)‖ ≤ ‖u‖ ^ 2 * (1 - ‖u‖)⁻¹ / 2 + ‖u‖ := hbase
    _ ≤ ‖u‖ * (1 - r)⁻¹ / 2 + ‖u‖ := by gcongr
    _ ≤ ((1 - r)⁻¹ + 1) * ‖u‖ := by
      nlinarith [mul_nonneg (norm_nonneg u) (inv_nonneg.mpr hden.le)]

/-- Explicit polynomial growth bounds the actual weighted logarithm at every degree. -/
theorem euler_log_term_bound (b : ℕ → ℕ) {C r : ℝ} (d : ℕ)
    (hr1 : r < 1)
    (hb : ∀ n : ℕ, (b (n + 1) : ℝ) ≤ C * ((n + 1 : ℕ) : ℝ) ^ d)
    (n : ℕ) {z : ℂ} (hz : ‖z‖ ≤ r) :
    ‖eulerLogTerm b n z‖ ≤
      (C * ((1 - r)⁻¹ + 1)) * (((n + 1 : ℕ) : ℝ) ^ d * r ^ (n + 1)) := by
  have hC : 0 ≤ C := (Nat.cast_nonneg (b 1) : (0 : ℝ) ≤ _).trans (by simpa using hb 0)
  have hr0 : 0 ≤ r := (norm_nonneg z).trans hz
  have hden : 0 < 1 - r := by linarith
  have hpower : ‖z ^ (n + 1)‖ ≤ r := by
    rw [norm_pow]
    exact (pow_le_of_le_one (norm_nonneg z) (hz.trans hr1.le) n.succ_ne_zero).trans hz
  have hlog := euler_log_factor_bound hr1 hpower
  have hp : ‖z ^ (n + 1)‖ ≤ r ^ (n + 1) := by
    rw [norm_pow]
    gcongr
  dsimp only [eulerLogTerm]
  rw [norm_mul, Complex.norm_natCast]
  calc
    (b (n + 1) : ℝ) * ‖Complex.log (1 - z ^ (n + 1))‖ ≤
        (C * ((n + 1 : ℕ) : ℝ) ^ d) * (((1 - r)⁻¹ + 1) * r ^ (n + 1)) := by
      gcongr
      · exact hb n
      · exact hlog.trans (mul_le_mul_of_nonneg_left hp (by positivity))
    _ = (C * ((1 - r)⁻¹ + 1)) * (((n + 1 : ℕ) : ℝ) ^ d * r ^ (n + 1)) := by ring

/-- The actual logarithmic Euler series converges uniformly on each strict closed subdisc.
Its majorant is explicit and summable; no analytic-realization hypothesis is supplied. -/
theorem euler_log_hasSumUniformlyOn (b : ℕ → ℕ) {C r : ℝ} (d : ℕ)
    (hr1 : r < 1)
    (hb : ∀ n : ℕ, (b (n + 1) : ℝ) ≤ C * ((n + 1 : ℕ) : ℝ) ^ d) :
    HasSumUniformlyOn (eulerLogTerm b)
      (fun z : ℂ ↦ ∑' n : ℕ, eulerLogTerm b n z) {z : ℂ | ‖z‖ ≤ r} := by
  have hC : 0 ≤ C := (Nat.cast_nonneg (b 1) : (0 : ℝ) ≤ _).trans (by simpa using hb 0)
  by_cases hr0 : 0 ≤ r
  ·
    have hu : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ d * r ^ (n + 1)) :=
      (summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) d
        (by simpa [Real.norm_eq_abs, abs_of_nonneg hr0] using hr1)).comp_injective
          Nat.succ_injective
    apply HasSumUniformlyOn.of_norm_le_summable (hu.mul_left (C * ((1 - r)⁻¹ + 1)))
    intro n z hz
    exact euler_log_term_bound b d hr1 hb n hz
  · apply HasSumUniformlyOn.of_norm_le_summable (summable_zero : Summable (fun _ : ℕ ↦ (0 : ℝ)))
    intro n z hz
    exact (hr0 ((norm_nonneg z).trans hz)).elim

/-- The genuine logarithmic series is locally uniformly summable on the entire open unit disc. -/
theorem euler_log_summableLocallyUniformlyOn (b : ℕ → ℕ) {C : ℝ} (d : ℕ)
    (hb : ∀ n : ℕ, (b (n + 1) : ℝ) ≤ C * ((n + 1 : ℕ) : ℝ) ^ d) :
    SummableLocallyUniformlyOn (eulerLogTerm b) {z : ℂ | ‖z‖ < 1} := by
  apply summableLocallyUniformlyOn_of_of_forall_exists_nhds
  intro z hz
  change ‖z‖ < 1 at hz
  let r : ℝ := (‖z‖ + 1) / 2
  have hr0 : 0 ≤ r := by dsimp [r]; positivity
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hzr : ‖z‖ < r := by dsimp [r]; linarith
  refine ⟨{w : ℂ | ‖w‖ ≤ r}, ?_,
    (euler_log_hasSumUniformlyOn b d hr1 hb).summableUniformlyOn⟩
  apply nhdsWithin_le_nhds
  exact mem_of_superset ((isOpen_lt continuous_norm continuous_const).mem_nhds hzr)
    (fun w hw ↦ le_of_lt hw)

/-- The actual infinite Euler product, with every positive-weight multiplicity present. -/
@[expose] def eulerProduct (b : ℕ → ℕ) (z : ℂ) : ℂ :=
  ∏' n : ℕ, (1 - z ^ (n + 1)) ^ b (n + 1)

/-- The summable logarithms give a genuine HasProd to their exponential on the open disc. -/
theorem euler_hasProd_exp_log (b : ℕ → ℕ) {C : ℝ} (d : ℕ)
    (hb : ∀ n : ℕ, (b (n + 1) : ℝ) ≤ C * ((n + 1 : ℕ) : ℝ) ^ d)
    {z : ℂ} (hz : ‖z‖ < 1) :
    HasProd (fun n : ℕ ↦ (1 - z ^ (n + 1)) ^ b (n + 1))
      (Complex.exp (∑' n : ℕ, eulerLogTerm b n z)) := by
  have hs := ((euler_log_summableLocallyUniformlyOn b d hb).summable hz).hasSum
  have hsum : Tendsto (fun s : Finset ℕ ↦ ∑ n ∈ s, eulerLogTerm b n z)
      atTop (𝓝 (∑' n : ℕ, eulerLogTerm b n z)) := hs
  have he := (Complex.continuous_exp.tendsto _).comp hsum
  change Tendsto (fun s : Finset ℕ ↦ ∏ n ∈ s, (1 - z ^ (n + 1)) ^ b (n + 1))
    atTop (𝓝 (Complex.exp (∑' n : ℕ, eulerLogTerm b n z)))
  convert he using 1
  funext s
  change (∏ n ∈ s, (1 - z ^ (n + 1)) ^ b (n + 1)) =
    Complex.exp (∑ n ∈ s, eulerLogTerm b n z)
  rw [Complex.exp_sum]
  apply Finset.prod_congr rfl
  intro n _
  rw [eulerLogTerm, Complex.exp_natCast_mul,
    Complex.exp_log (one_sub_pow_ne_zero_of_norm_lt_one hz n)]

/-- The actual infinite product equals the exponential of the proved summable logarithms. -/
theorem eulerProduct_eq_exp (b : ℕ → ℕ) {C : ℝ} (d : ℕ)
    (hb : ∀ n : ℕ, (b (n + 1) : ℝ) ≤ C * ((n + 1 : ℕ) : ℝ) ^ d)
    {z : ℂ} (hz : ‖z‖ < 1) :
    eulerProduct b z = Complex.exp (∑' n : ℕ, eulerLogTerm b n z) :=
  (euler_hasProd_exp_log b d hb hz).tprod_eq

/-- Genuine convergence of the actual infinite Euler product at every point of the open disc. -/
theorem eulerProduct_hasProd (b : ℕ → ℕ) {C : ℝ} (d : ℕ)
    (hb : ∀ n : ℕ, (b (n + 1) : ℝ) ≤ C * ((n + 1 : ℕ) : ℝ) ^ d)
    {z : ℂ} (hz : ‖z‖ < 1) :
    HasProd (fun n : ℕ ↦ (1 - z ^ (n + 1)) ^ b (n + 1)) (eulerProduct b z) := by
  rw [eulerProduct_eq_exp b d hb hz]
  exact euler_hasProd_exp_log b d hb hz

/-- The genuine infinite Euler product has no zeros anywhere in the open unit disc. -/
theorem eulerProduct_ne_zero (b : ℕ → ℕ) {C : ℝ} (d : ℕ)
    (hb : ∀ n : ℕ, (b (n + 1) : ℝ) ≤ C * ((n + 1 : ℕ) : ℝ) ^ d)
    {z : ℂ} (hz : ‖z‖ < 1) : eulerProduct b z ≠ 0 := by
  rw [eulerProduct_eq_exp b d hb hz]
  exact Complex.exp_ne_zero _

/-- The actual infinite product equals one at zero, for every multiplicity function. -/
theorem eulerProduct_zero (b : ℕ → ℕ) : eulerProduct b 0 = 1 := by
  simp [eulerProduct]

/-- Every logarithmic term is genuinely holomorphic on the open unit disc. -/
theorem euler_log_term_differentiableAt (b : ℕ → ℕ) (n : ℕ)
    {z : ℂ} (hz : ‖z‖ < 1) : DifferentiableAt ℂ (eulerLogTerm b n) z := by
  have hp : DifferentiableAt ℂ (fun w : ℂ ↦ 1 - w ^ (n + 1)) z :=
    ((analyticAt_const (v := (1 : ℂ))).sub
      ((analyticAt_id (𝕜 := ℂ) (z := z)).pow (n + 1))).differentiableAt
  have hn : ‖z ^ (n + 1)‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg z) hz (Nat.succ_ne_zero n)
  have hre : 0 < (1 - z ^ (n + 1)).re := by
    simp only [Complex.sub_re, Complex.one_re]
    linarith [Complex.re_le_norm (z ^ (n + 1))]
  have hslit : 1 - z ^ (n + 1) ∈ Complex.slitPlane := by
    exact Or.inl hre
  exact ((Complex.differentiableAt_log hslit).comp z hp).const_mul (b (n + 1) : ℂ)

/-- The full summable logarithmic Euler series is holomorphic by local uniform convergence. -/
theorem euler_log_tsum_differentiableOn (b : ℕ → ℕ) {C : ℝ} (d : ℕ)
    (hb : ∀ n : ℕ, (b (n + 1) : ℝ) ≤ C * ((n + 1 : ℕ) : ℝ) ^ d) :
    DifferentiableOn ℂ (fun z : ℂ ↦ ∑' n : ℕ, eulerLogTerm b n z)
      {z : ℂ | ‖z‖ < 1} :=
  SummableLocallyUniformlyOn.differentiableOn (isOpen_lt continuous_norm continuous_const)
    (euler_log_summableLocallyUniformlyOn b d hb)
    (fun n _ hz ↦ euler_log_term_differentiableAt b n hz)

/-- The genuine infinite product is holomorphic on the entire open unit disc. -/
theorem eulerProduct_differentiableOn (b : ℕ → ℕ) {C : ℝ} (d : ℕ)
    (hb : ∀ n : ℕ, (b (n + 1) : ℝ) ≤ C * ((n + 1 : ℕ) : ℝ) ^ d) :
    DifferentiableOn ℂ (eulerProduct b) {z : ℂ | ‖z‖ < 1} := by
  have hsum := euler_log_tsum_differentiableOn b d hb
  have hexp : DifferentiableOn ℂ (fun z : ℂ ↦ Complex.exp (∑' n : ℕ, eulerLogTerm b n z))
      {z : ℂ | ‖z‖ < 1} :=
    Complex.differentiable_exp.comp_differentiableOn hsum
  exact hexp.congr (fun _ hz ↦ eulerProduct_eq_exp b d hb hz)

/-- The actual reciprocal infinite product with an explicit q-pole shift. -/
@[expose] def eulerReciprocal (h : ℝ) (b : ℕ → ℕ) (K : ℤ) : UpperHalfPlane → ℂ :=
  fun τ ↦ (eulerProduct b (Function.Periodic.qParam h τ))⁻¹ /
    Function.Periodic.qParam h τ ^ K

/-- The actual reciprocal infinite Euler q-pole is holomorphic throughout the upper half-plane,
under the explicit polynomial multiplicity bound. No coefficient identity is assumed. -/
theorem eulerReciprocal_holomorphic_ne_zero {h : ℝ} (hh : 0 < h) (b : ℕ → ℕ)
    {C : ℝ} (d : ℕ) (K : ℤ)
    (hb : ∀ n : ℕ, (b (n + 1) : ℝ) ≤ C * ((n + 1 : ℕ) : ℝ) ^ d) :
    DifferentiableOn ℂ (eulerReciprocal h b K ∘ UpperHalfPlane.ofComplex)
      {z : ℂ | 0 < z.im} ∧ ∀ τ : UpperHalfPlane, eulerReciprocal h b K τ ≠ 0 := by
  constructor
  ·
    have hprod := eulerProduct_differentiableOn b d hb
    have hopen : IsOpen {z : ℂ | ‖z‖ < 1} := isOpen_lt continuous_norm continuous_const
    have hg : DifferentiableOn ℂ (fun z : ℂ ↦
        (eulerProduct b (Function.Periodic.qParam h z))⁻¹ /
          Function.Periodic.qParam h z ^ K) {z : ℂ | 0 < z.im} := by
      intro z hz
      have hq : ‖Function.Periodic.qParam h z‖ < 1 :=
        Function.Periodic.norm_qParam_lt_one hh hz
      have hp := (hprod.differentiableAt (hopen.mem_nhds hq)).comp z
        Function.Periodic.differentiable_qParam.differentiableAt
      have hpow : DifferentiableAt ℂ (fun w : ℂ ↦ Function.Periodic.qParam h w ^ K) z :=
        ((analyticAt_id (𝕜 := ℂ) (z := Function.Periodic.qParam h z)).zpow
          (n := K) (Function.Periodic.qParam_ne_zero z)).differentiableAt.comp
          z Function.Periodic.differentiable_qParam.differentiableAt
      exact ((hp.inv (eulerProduct_ne_zero b d hb hq)).div hpow
        (zpow_ne_zero K (Function.Periodic.qParam_ne_zero z))).differentiableWithinAt
    apply hg.congr
    intro z hz
    change (eulerProduct b (Function.Periodic.qParam h (UpperHalfPlane.ofComplex z)))⁻¹ /
      Function.Periodic.qParam h (UpperHalfPlane.ofComplex z) ^ K = _
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos hz]
  · intro τ
    apply div_ne_zero
    · exact inv_ne_zero (eulerProduct_ne_zero b d hb
        (Function.Periodic.norm_qParam_lt_one hh τ.im_pos))
    · exact zpow_ne_zero K (Function.Periodic.qParam_ne_zero τ)

/-- Every finite partial product converges uniformly on each strict closed subdisc.
The proof carries the explicit summable log majorant through exponential on a bounded ball. -/
theorem eulerProduct_tendstoUniformlyOn (b : ℕ → ℕ) {C r : ℝ} (d : ℕ)
    (hr1 : r < 1)
    (hb : ∀ n : ℕ, (b (n + 1) : ℝ) ≤ C * ((n + 1 : ℕ) : ℝ) ^ d) :
    TendstoUniformlyOn (fun s : Finset ℕ ↦ fun z : ℂ ↦
      ∏ n ∈ s, (1 - z ^ (n + 1)) ^ b (n + 1)) (eulerProduct b)
      atTop {z : ℂ | ‖z‖ ≤ r} := by
  have hsum : TendstoUniformlyOn (fun s : Finset ℕ ↦ fun z : ℂ ↦
      ∑ n ∈ s, eulerLogTerm b n z)
      (fun z : ℂ ↦ ∑' n : ℕ, eulerLogTerm b n z) atTop {z : ℂ | ‖z‖ ≤ r} :=
    hasSumUniformlyOn_iff_tendstoUniformlyOn.mp (euler_log_hasSumUniformlyOn b d hr1 hb)
  have hs : IsCompact {z : ℂ | ‖z‖ ≤ r} := by
    have heq : {z : ℂ | ‖z‖ ≤ r} = Metric.closedBall (0 : ℂ) r := by
      ext z
      simp only [Set.mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right]
    rw [heq]
    exact isCompact_closedBall (0 : ℂ) r
  have hcontinuous : ContinuousOn (fun z : ℂ ↦ ∑' n : ℕ, eulerLogTerm b n z)
      {z : ℂ | ‖z‖ ≤ r} :=
    (euler_log_tsum_differentiableOn b d hb).continuousOn.mono
      (fun _ hz ↦ hz.trans_lt hr1)
  have hcompact := hs.image_of_continuousOn hcontinuous
  have he : TendstoUniformlyOn (fun s : Finset ℕ ↦ fun z : ℂ ↦
      Complex.exp (∑ n ∈ s, eulerLogTerm b n z))
      (fun z : ℂ ↦ Complex.exp (∑' n : ℕ, eulerLogTerm b n z)) atTop
      {z : ℂ | ‖z‖ ≤ r} := fun _ hu ↦ by
    filter_upwards [hsum _ (hcompact.uniformContinuousAt_of_continuousAt Complex.exp
      (fun _ _ ↦ Complex.continuous_exp.continuousAt) hu)] with s hs z hz
    exact hs z hz (Set.mem_image_of_mem _ hz)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp he ε hε] with s hs z hz
  have hp : Complex.exp (∑ n ∈ s, eulerLogTerm b n z) =
      ∏ n ∈ s, (1 - z ^ (n + 1)) ^ b (n + 1) := by
    rw [Complex.exp_sum]
    apply Finset.prod_congr rfl
    intro n _
    rw [eulerLogTerm, Complex.exp_natCast_mul,
      Complex.exp_log (one_sub_pow_ne_zero_of_norm_lt_one (hz.trans_lt hr1) n)]
  rw [eulerProduct_eq_exp b d hb (hz.trans_lt hr1), ← hp]
  exact hs z hz

/-- Actual finite Euler partial products converge locally uniformly on the full open disc. -/
theorem eulerProduct_hasProdLocallyUniformlyOn (b : ℕ → ℕ) {C : ℝ} (d : ℕ)
    (hb : ∀ n : ℕ, (b (n + 1) : ℝ) ≤ C * ((n + 1 : ℕ) : ℝ) ^ d) :
    HasProdLocallyUniformlyOn
      (fun n : ℕ ↦ fun z : ℂ ↦ (1 - z ^ (n + 1)) ^ b (n + 1))
      (eulerProduct b) {z : ℂ | ‖z‖ < 1} := by
  apply hasProdLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn.mpr
  apply tendstoLocallyUniformlyOn_of_forall_exists_nhds
  intro z hz
  change ‖z‖ < 1 at hz
  let r : ℝ := (‖z‖ + 1) / 2
  have hr0 : 0 ≤ r := by dsimp [r]; positivity
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hzr : ‖z‖ < r := by dsimp [r]; linarith
  refine ⟨{w : ℂ | ‖w‖ ≤ r}, ?_, eulerProduct_tendstoUniformlyOn b d hr1 hb⟩
  apply nhdsWithin_le_nhds
  exact mem_of_superset ((isOpen_lt continuous_norm continuous_const).mem_nhds hzr)
    (fun w hw ↦ le_of_lt hw)

end TauCeti

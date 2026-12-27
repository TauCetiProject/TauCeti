/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import TauCeti.Analysis.Complex.Hadamard.OrderOne
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# The zero contribution for the first Riesz kernel

A zero `ρ` of multiplicity `m` contributes `m y^ρ / (ρ (1 - ρ))` to a first Riesz explicit
formula. This file proves absolute convergence, continuity and power bounds for the zero sum, and
relates its Mellin transform to the logarithmic derivative after subtracting the affine interpolant
at `0` and `1`. It treats the entire factor of the completed function, not the gamma factors
or the trivial-zero correction.

The partial-fraction calculation uses `OrderLE.logDeriv_eq_add_tsum`, the genus-one Hadamard
expansion of the logarithmic derivative.
-/

public section

open Complex Filter MeasureTheory Set

namespace TauCeti

variable {f : ℂ → ℂ}

/-- The contribution of the zeros of an entire function to a first Riesz explicit formula,
with multiplicities read from the whole-plane divisor. -/
noncomputable def rieszZeroSeries (f : ℂ → ℂ) (y : ℝ) : ℂ :=
  ∑' ρ : (MeromorphicOn.divisor f univ).support,
    ((MeromorphicOn.divisor f univ ρ).toNat : ℂ) / (ρ * (1 - ρ)) * (y : ℂ) ^ (ρ : ℂ)

/-- The divisor expansion of the first Riesz zero series. -/
theorem rieszZeroSeries_def (f : ℂ → ℂ) (y : ℝ) :
    rieszZeroSeries f y = ∑' ρ : (MeromorphicOn.divisor f univ).support,
      ((MeromorphicOn.divisor f univ ρ).toNat : ℂ) / (ρ * (1 - ρ)) * (y : ℂ) ^ (ρ : ℂ) := (rfl)

/-- The coefficients of the first Riesz zero series are absolutely summable for an entire
function of order less than two. -/
theorem OrderLE.summable_norm_divisor_div_mul_one_sub {A : ℝ} (h : OrderLE f A)
    (hf : Differentiable ℂ f) (hA : A < 2) :
    Summable (fun ρ : (MeromorphicOn.divisor f univ).support ↦
      ‖((MeromorphicOn.divisor f univ ρ).toNat : ℂ) / (ρ * (1 - ρ))‖) := by
  classical
  refine (h.summable_norm_divisor_mul_one_div_sub_add_one_div hf hA 1).congr_cofinite ?_
  rw [EventuallyEq, eventually_cofinite]
  refine (((finite_singleton (0 : ℂ)).union (finite_singleton 1)).preimage
    Subtype.coe_injective.injOn).subset fun ρ hρ ↦ ?_
  by_contra hnot
  simp only [mem_preimage, mem_union, mem_singleton_iff, not_or] at hnot
  apply hρ
  congr 1
  field_simp [hnot.1, sub_ne_zero.mpr (Ne.symm hnot.2)]
  ring

private theorem norm_rieszTerm_le (hf : Differentiable ℂ f) {σ : ℝ}
    (hσ : ∀ ρ, f ρ = 0 → ρ.re ≤ σ) (ρ : (MeromorphicOn.divisor f univ).support)
    {y : ℝ} (hy : 1 ≤ y) :
    ‖((MeromorphicOn.divisor f univ ρ).toNat : ℂ) / (ρ * (1 - ρ)) * (y : ℂ) ^ (ρ : ℂ)‖ ≤
      ‖((MeromorphicOn.divisor f univ ρ).toNat : ℂ) / (ρ * (1 - ρ))‖ * y ^ σ := by
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans_le hy)]
  have hρ := hσ ρ ((hf.analyticAt _).apply_eq_zero_of_divisor_ne_zero ρ.prop)
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hy hρ) (norm_nonneg _)

/-- Absolute convergence of the first Riesz zero series when the zeros are bounded to the right. -/
theorem OrderLE.summable_norm_rieszZeroSeries {A σ : ℝ} (h : OrderLE f A)
    (hf : Differentiable ℂ f) (hA : A < 2) (hσ : ∀ ρ, f ρ = 0 → ρ.re ≤ σ)
    {y : ℝ} (hy : 1 ≤ y) :
    Summable (fun ρ : (MeromorphicOn.divisor f univ).support ↦
      ‖((MeromorphicOn.divisor f univ ρ).toNat : ℂ) / (ρ * (1 - ρ)) * (y : ℂ) ^ (ρ : ℂ)‖) := by
  refine ((h.summable_norm_divisor_div_mul_one_sub hf hA).mul_right (y ^ σ)).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) (fun ρ ↦ norm_rieszTerm_le hf hσ ρ hy)

/-- A right bound `σ` on the zeros gives a `y^σ` bound for the first Riesz zero series on `y ≥ 1`.
The coefficient sum is independent of `σ`. -/
theorem OrderLE.norm_rieszZeroSeries_le {A σ : ℝ} (h : OrderLE f A)
    (hf : Differentiable ℂ f) (hA : A < 2) (hσ : ∀ ρ, f ρ = 0 → ρ.re ≤ σ)
    {y : ℝ} (hy : 1 ≤ y) :
    ‖rieszZeroSeries f y‖ ≤
      (∑' ρ : (MeromorphicOn.divisor f univ).support,
        ‖((MeromorphicOn.divisor f univ ρ).toNat : ℂ) / (ρ * (1 - ρ))‖) * y ^ σ := by
  rw [rieszZeroSeries_def, ← tsum_mul_right]
  have hs := h.summable_norm_rieszZeroSeries hf hA hσ hy
  exact (norm_tsum_le_tsum_norm hs).trans
    (hs.tsum_le_tsum (fun ρ ↦ norm_rieszTerm_le hf hσ ρ hy)
      ((h.summable_norm_divisor_div_mul_one_sub hf hA).mul_right (y ^ σ)))

/-- The affine interpolation of the logarithmic derivative at `0` and `1` minus the logarithmic
derivative at `s` is the partial-fraction series with first Riesz weights, multiplied by
`s (s - 1)`. No division by `s` or `s - 1` is needed, so the identity includes both endpoints. -/
theorem OrderLE.hasSum_riesz_divisor_logDeriv (h : OrderLE f 1) (hf : Differentiable ℂ f)
    (h0 : f 0 ≠ 0) (h1 : f 1 ≠ 0) {s : ℂ} (hs : f s ≠ 0) :
    HasSum (fun ρ : (MeromorphicOn.divisor f univ).support ↦
      (s * (s - 1)) * (((MeromorphicOn.divisor f univ ρ).toNat : ℂ) /
        (ρ * (1 - ρ)) / (s - ρ)))
      (logDeriv f 0 + s * (logDeriv f 1 - logDeriv f 0) - logDeriv f s) := by
  let a (z : ℂ) (ρ : (MeromorphicOn.divisor f univ).support) : ℂ :=
    ((MeromorphicOn.divisor f univ ρ).toNat : ℂ) * (1 / (z - ρ) + 1 / ρ)
  have ha (z : ℂ) (hz : f z ≠ 0) : HasSum (a z) (logDeriv f z - logDeriv f 0) := by
    have hsum : Summable (a z) :=
      (h.summable_norm_divisor_mul_one_div_sub_add_one_div hf (by norm_num) z).of_norm
    rw [h.logDeriv_eq_add_tsum hf h0 hz, add_sub_cancel_left]
    exact hsum.hasSum
  convert ((ha 1 h1).mul_left s).sub (ha s hs) using 1
  · ext ρ
    have hz (z : ℂ) (h : f z ≠ 0) : z - (ρ : ℂ) ≠ 0 := by
      have hρ := (hf.analyticAt _).apply_eq_zero_of_divisor_ne_zero ρ.prop
      exact sub_ne_zero.mpr fun e ↦ h (e ▸ hρ)
    dsimp [a]
    have hρ : (ρ : ℂ) ≠ 0 := by simpa using (hz 0 h0)
    field_simp [hρ, hz 1 h1, hz s hs]
    ring
  · ring

/-- The first Riesz zero series is continuous up to `y = 1`. -/
theorem OrderLE.continuousOn_rieszZeroSeries {A σ : ℝ} (h : OrderLE f A)
    (hf : Differentiable ℂ f) (hA : A < 2) (hσ : ∀ ρ, f ρ = 0 → ρ.re ≤ σ) :
    ContinuousOn (rieszZeroSeries f) (Ici 1) := by
  refine continuousOn_of_locally_continuousOn fun y _ ↦ ?_
  refine ⟨Iio (y + 1), isOpen_Iio, lt_add_one y, ?_⟩
  simp only [funext (rieszZeroSeries_def f)]
  refine continuousOn_tsum (fun ρ x hx ↦ ?_)
    ((h.summable_norm_divisor_div_mul_one_sub hf hA).mul_right ((y + 1) ^ max σ 0))
    (fun ρ x hx ↦ ?_)
  · exact continuousWithinAt_const.mul
      ((continuousAt_ofReal_cpow_const x ρ
        (Or.inr (zero_lt_one.trans_le (mem_Ici.mp hx.1)).ne')).continuousWithinAt)
  · have hmax z hz := (hσ z hz).trans (le_max_left σ 0)
    refine (norm_rieszTerm_le hf hmax ρ hx.1).trans ?_
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (zero_le_one.trans (mem_Ici.mp hx.1)) (mem_Iio.mp hx.2).le
        (le_max_right _ _)) (norm_nonneg _)

/-- Above the right bound on the zeros the first Riesz zero series has an absolutely convergent
upper-tail Mellin integral. -/
theorem OrderLE.integrableOn_rieszZeroSeries_mul_cpow {A σ : ℝ} (h : OrderLE f A)
    (hf : Differentiable ℂ f) (hA : A < 2) (hσ : ∀ ρ, f ρ = 0 → ρ.re ≤ σ)
    {s : ℂ} (hs : σ < s.re) :
    IntegrableOn (fun y : ℝ ↦ rieszZeroSeries f y * (y : ℂ) ^ (-s - 1)) (Ioi 1) := by
  have hb := (integrableOn_Ioi_rpow_of_lt (a := σ - s.re - 1) (by linarith) zero_lt_one).const_mul
    (∑' ρ : (MeromorphicOn.divisor f univ).support,
      ‖((MeromorphicOn.divisor f univ ρ).toNat : ℂ) / (ρ * (1 - ρ))‖)
  refine hb.mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    exact ((h.continuousOn_rieszZeroSeries hf hA hσ).mono Ioi_subset_Ici_self).mul
      (fun x hx ↦ (continuousAt_ofReal_cpow_const x _
        (Or.inr (zero_lt_one.trans (mem_Ioi.mp hx)).ne')).continuousWithinAt)
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (1 : ℝ)))] with y hy
    have hy' : 1 < y := hy
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans hy')]
    refine (mul_le_mul_of_nonneg_right (h.norm_rieszZeroSeries_le hf hA hσ hy'.le)
      (Real.rpow_nonneg (by positivity) _)).trans_eq ?_
    rw [mul_assoc, ← Real.rpow_add (by positivity)]
    simp [sub_eq_add_neg, add_assoc]

/-- The upper-tail Mellin integral of the first Riesz zero series is the sum of the simple
fractions with residues `m_ρ / (ρ (1 - ρ))`. -/
theorem OrderLE.hasSum_integral_rieszZeroSeries_mul_cpow {A σ : ℝ} (h : OrderLE f A)
    (hf : Differentiable ℂ f) (hA : A < 2) (hσ : ∀ ρ, f ρ = 0 → ρ.re ≤ σ)
    {s : ℂ} (hs : σ < s.re) :
    HasSum (fun ρ : (MeromorphicOn.divisor f univ).support ↦
      ((MeromorphicOn.divisor f univ ρ).toNat : ℂ) / (ρ * (1 - ρ)) / (s - ρ))
      (∫ y : ℝ in Ioi 1, rieszZeroSeries f y * (y : ℂ) ^ (-s - 1)) := by
  let S := (MeromorphicOn.divisor f univ).support
  have hd : IsDiscrete S := by simpa [S] using (MeromorphicOn.divisor f univ).discreteSupport
  have : DiscreteTopology S := isDiscrete_iff_discreteTopology.mp hd
  have : Countable S := countable_of_Lindelof_of_discrete
  let c (ρ : S) : ℂ := ((MeromorphicOn.divisor f univ ρ).toNat : ℂ) / (ρ * (1 - ρ))
  let g (ρ : S) (y : ℝ) : ℂ := c ρ * (y : ℂ) ^ ((ρ : ℂ) - s - 1)
  have hre (ρ : S) : (ρ : ℂ).re ≤ σ :=
    hσ ρ ((hf.analyticAt _).apply_eq_zero_of_divisor_ne_zero ρ.prop)
  have hlt (ρ : S) : ((ρ : ℂ) - s - 1).re < -1 := by
    simp only [sub_re, one_re]
    linarith [hre ρ]
  have hi (ρ : S) : IntegrableOn (g ρ) (Ioi 1) :=
    (integrableOn_Ioi_cpow_of_lt (hlt ρ) zero_lt_one).const_mul _
  have hnorm (ρ : S) : ∫ y : ℝ in Ioi 1, ‖g ρ y‖ ≤
      ‖c ρ‖ * (∫ y : ℝ in Ioi 1, y ^ (σ - s.re - 1)) := by
    have hb := integrableOn_Ioi_rpow_of_lt (a := σ - s.re - 1) (by linarith) zero_lt_one
    rw [← integral_const_mul]
    refine integral_mono_ae (hi ρ).norm (hb.const_mul _) ?_
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (1 : ℝ)))] with y hy
    have hy' : 1 < y := hy
    dsimp [g]
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans hy')]
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hy'.le ?_) (norm_nonneg _)
    simp only [sub_re, one_re]
    linarith [hre ρ]
  have hsum := ((h.summable_norm_divisor_div_mul_one_sub hf hA).mul_right
    (∫ y : ℝ in Ioi 1, y ^ (σ - s.re - 1))).of_nonneg_of_le
      (fun ρ ↦ integral_nonneg fun y ↦ norm_nonneg (g ρ y)) hnorm
  convert hasSum_integral_of_summable_integral_norm hi hsum using 1
  · ext ρ
    dsimp [g, c]
    rw [integral_const_mul, integral_Ioi_cpow_of_lt (hlt ρ) zero_lt_one]
    have he : -(1 : ℂ) / ((ρ : ℂ) - s) = 1 / (s - (ρ : ℂ)) := by
      rw [neg_div, ← div_neg_eq_neg_div, neg_sub]
    simp only [ofReal_one, one_cpow, sub_add_cancel, he, mul_one_div]
  · apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (1 : ℝ)))] with y hy
    have hy' : 1 < y := hy
    rw [rieszZeroSeries_def, ← tsum_mul_right]
    refine tsum_congr fun ρ ↦ ?_
    dsimp [g, c]
    rw [mul_assoc, ← cpow_add _ _ (ofReal_ne_zero.mpr (zero_lt_one.trans hy').ne')]
    congr 2
    ring

/-- The Mellin transform of the first Riesz zero series recovers the logarithmic derivative
of the entire function with its affine interpolant subtracted and sign reversed. -/
theorem OrderLE.mul_integral_rieszZeroSeries_mul_cpow (h : OrderLE f 1)
    (hf : Differentiable ℂ f) (h0 : f 0 ≠ 0) (h1 : f 1 ≠ 0)
    {σ : ℝ} (hσ : ∀ ρ, f ρ = 0 → ρ.re ≤ σ) {s : ℂ} (hs : σ < s.re) :
    (s * (s - 1)) * (∫ y : ℝ in Ioi 1, rieszZeroSeries f y * (y : ℂ) ^ (-s - 1)) =
      logDeriv f 0 + s * (logDeriv f 1 - logDeriv f 0) - logDeriv f s :=
  ((h.hasSum_integral_rieszZeroSeries_mul_cpow hf (by norm_num) hσ hs).mul_left _).unique
    (h.hasSum_riesz_divisor_logDeriv hf h0 h1 fun hfs ↦ hs.not_ge (hσ s hfs))

end TauCeti

/-!
## A geometric second difference of the first Riesz zero series

At the points `x, xr, xr²` the coefficients `r, -(1 + r), 1` annihilate every
affine function. On a complex power they give the factor
`(r^ρ - 1) (r^ρ - r)`. Dividing by the two denominators of the Riesz kernel
leaves two factors bounded by `4 / (T + |Im ρ|)`, up to a factor `r ≤ 2`,
where `r - 1 ≤ 1 / T`. In particular, there is no singular weight at low zeros.

For the additive second difference method in the study of prime gaps, see
A. Dudek, *On the Riemann hypothesis and the difference between primes*, §2.
-/

namespace Complex

/-- The divided difference of a power on a short multiplicative interval.
The real-part restriction controls low frequencies and the denominator
supplies the decay at high frequencies. -/
theorem norm_cpow_sub_one_div_le_of_mul_sub_le_one {r T : ℝ} {z : ℂ}
    (hr : 1 ≤ r) (hr₂ : r ≤ 2) (hT : 0 < T) (hstep : T * (r - 1) ≤ 1)
    (hz : z.re ≤ 1) :
    ‖((r : ℂ) ^ z - 1) / z‖ ≤ 4 / (T + |z.im|) := by
  have hr₀ := zero_lt_one.trans_le hr
  have hnear : ‖((r : ℂ) ^ z - 1) / z‖ ≤ r - 1 := by
    simpa using norm_sub_cpow_div_le_sub_rpow_div (a := 1) le_rfl hr one_ne_zero hz
  have hfar : ‖(r : ℂ) ^ z - 1‖ ≤ 3 := by
    refine (norm_sub_le ..).trans ?_
    rw [norm_one, norm_cpow_eq_rpow_re_of_pos hr₀]
    have h := Real.rpow_le_rpow_of_exponent_le hr hz
    rw [Real.rpow_one] at h
    linarith
  apply (le_div_iff₀ (by positivity : 0 < T + |z.im|)).2
  rw [mul_add]
  have hl := (mul_le_mul_of_nonneg_right hnear hT.le).trans ((mul_comm _ _).le.trans hstep)
  have hh : ‖((r : ℂ) ^ z - 1) / z‖ * |z.im| ≤ 3 := by
    refine (mul_le_mul_of_nonneg_left (abs_im_le_norm z) (norm_nonneg _)).trans ?_
    rcases eq_or_ne z 0 with rfl | hn
    · simp
    rw [norm_div, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hn)]
    exact hfar
  linarith

end Complex

namespace TauCeti

-- Factor before taking norms, so each difference compensates one denominator.
private theorem riesz_geometric_factorization {x r : ℝ} (hx : 0 < x) (hr : 0 < r)
    (z : ℂ) (m : ℕ) :
    let g (y : ℝ) := (m : ℂ) / (z * (1 - z)) * (y : ℂ) ^ z
    g (x * r * r) - (1 + r : ℂ) * g (x * r) + (r : ℂ) * g x =
      -(m : ℂ) * (x : ℂ) ^ z * r * (((r : ℂ) ^ z - 1) / z) *
        (((r : ℂ) ^ (z - 1) - 1) / (z - 1)) := by
  intro g
  have he : (r : ℂ) * ((r : ℂ) ^ (z - 1) - 1) = (r : ℂ) ^ z - r := by
    rw [cpow_sub _ _ (ofReal_ne_zero.mpr hr.ne'), cpow_one, mul_sub, mul_div_cancel₀ _
      (ofReal_ne_zero.mpr hr.ne'), mul_one]
  unfold g
  rw [ofReal_mul (x * r) r, ofReal_mul_cpow (mul_pos hx hr).le, ofReal_mul x r,
    ofReal_mul_cpow hx.le]
  rw [show 1 - z = -(z - 1) by ring, mul_neg, div_neg, div_eq_mul_inv, mul_inv]
  simp only [div_eq_mul_inv]
  linear_combination (m : ℂ) * (x : ℂ) ^ z * ((r : ℂ) ^ z - 1) * z⁻¹ * (z - 1)⁻¹ * he

private theorem norm_riesz_geometric_term_le {x r σ T : ℝ} {z : ℂ} (m : ℕ)
    (hx : 1 ≤ x) (hr : 1 ≤ r) (hr₂ : r ≤ 2) (hT : 0 < T)
    (hstep : T * (r - 1) ≤ 1) (hz : z.re ≤ 1) (hs : z.re ≤ σ) :
    let g (y : ℝ) := (m : ℂ) / (z * (1 - z)) * (y : ℂ) ^ z
    ‖g (x * r * r) - (1 + r : ℂ) * g (x * r) + (r : ℂ) * g x‖ ≤
      32 * x ^ σ * (m / (T + |z.im|) ^ 2) := by
  have hx₀ := zero_lt_one.trans_le hx
  have hr₀ := zero_lt_one.trans_le hr
  have h₁ := norm_cpow_sub_one_div_le_of_mul_sub_le_one hr hr₂ hT hstep hz
  have h₂ := norm_cpow_sub_one_div_le_of_mul_sub_le_one (z := z - 1) hr hr₂ hT hstep
    (by rw [sub_re, one_re]; linarith)
  rw [sub_im, one_im, sub_zero] at h₂
  intro g
  rw [riesz_geometric_factorization hx₀ hr₀ z m]
  simp only [norm_mul, norm_neg, norm_natCast, norm_cpow_eq_rpow_re_of_pos hx₀,
    norm_real, Real.norm_eq_abs, abs_of_pos hr₀]
  calc
    _ ≤ m * x ^ σ * 2 * (4 / (T + |z.im|)) * (4 / (T + |z.im|)) := by
      gcongr
    _ = _ := by rw [sq (T + |z.im|), div_mul_eq_div_div]; ring

/-- If the zeros up to any finite cutoff have total inverse square weight at most
`B` at scale `T`, a geometric second difference at relative step at most `1 / T`
costs at most `32 x^σ B`. The real parts of the zeros are bounded by both `σ` and one. -/
theorem OrderLE.norm_rieszZeroSeries_geometric_sub_le {f : ℂ → ℂ} {A σ : ℝ}
    (ho : OrderLE f A) (hA : A < 2) (hf : Differentiable ℂ f)
    (h₁ : ∀ z, f z = 0 → z.re ≤ 1) (hσ : ∀ z, f z = 0 → z.re ≤ σ)
    {x r T B : ℝ} (hx : 1 ≤ x) (hr : 1 ≤ r) (hr₂ : r ≤ 2) (hT : 0 < T)
    (hstep : T * (r - 1) ≤ 1)
    (hB : ∀ S : Finset ℂ, (∀ z ∈ S, f z = 0) →
      ∑ z ∈ S, ((MeromorphicOn.divisor f univ z).toNat : ℝ) / (T + |z.im|) ^ 2 ≤ B) :
    ‖rieszZeroSeries f (x * r * r) - (1 + r : ℂ) * rieszZeroSeries f (x * r) +
      (r : ℂ) * rieszZeroSeries f x‖ ≤ 32 * x ^ σ * B := by
  classical
  have _hx₀ := zero_lt_one.trans_le hx
  have hxr := one_le_mul_of_one_le_of_one_le hx hr
  have hs (y : ℝ) (hy : 1 ≤ y) := (ho.summable_norm_rieszZeroSeries hf hA h₁ hy).of_norm.hasSum
  have hsum := ((hs (x * r * r) (one_le_mul_of_one_le_of_one_le hxr hr)).sub
    ((hs (x * r) hxr).mul_left (1 + r : ℂ))).add ((hs x hx).mul_left (r : ℂ))
  simp only [rieszZeroSeries_def]
  refine le_of_tendsto hsum.norm (Eventually.of_forall fun s ↦ ?_)
  have h := hB (s.image Subtype.val) (by
    intro z hz
    obtain ⟨ρ, _, rfl⟩ := Finset.mem_image.mp hz
    exact (hf.analyticAt _).apply_eq_zero_of_divisor_ne_zero ρ.prop)
  rw [Finset.sum_image (fun _ _ _ _ he ↦ Subtype.ext he)] at h
  refine (norm_sum_le ..).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 32 * x ^ σ))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ ↦ ?_
  have hz := (hf.analyticAt _).apply_eq_zero_of_divisor_ne_zero z.prop
  exact norm_riesz_geometric_term_le _ hx hr hr₂ hT hstep (h₁ _ hz) (hσ _ hz)

end TauCeti

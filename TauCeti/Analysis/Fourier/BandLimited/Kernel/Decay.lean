/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Algebra.Order.Field.InvOneAdd.Pow
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.CompactSupport
import TauCeti.Analysis.Fourier.Decay
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.MeasureTheory.Function.L1Space.Integrable

/-!
# Pointwise bounds for the kernels of band-limited symbols

Let `V` be a real inner product space of finite dimension `n`. Call a function `σ` of class `C^N` on
`V`, with values in a complex normed space, *adapted to the scale `t > 0` with constant `A`* if it
is supported in `closedBall 0 t` and `‖D^p σ ξ‖ ≤ A / t ^ p` for every `p ≤ N`. The
Littlewood–Paley pieces of a symbol satisfying Mihlin's condition are of this kind, with `t`
comparable to `2 ^ j`. This file bounds the kernel `𝓕⁻ σ` of such a symbol pointwise, with constants
that depend only on `V` and `N` (and, for the derivative bound, on `k`):

* all derivatives of `𝓕 σ` decay to the order `N` at the scale `t⁻¹`,
  `‖D^k (𝓕 σ) x‖ ≤ C A t ^ (n + k) / (1 + t ‖x‖) ^ N`, with `C` depending on `k`;
* so `‖𝓕⁻ σ x‖ ≤ C A t ^ n / (1 + t ‖x‖) ^ N`;
* for every `0 ≤ δ ≤ 1` and `2 ‖x - y‖ ≤ ‖y‖`,
  `‖𝓕⁻ σ x - 𝓕⁻ σ y‖ ≤ C A ‖x - y‖ ^ δ t ^ (n + δ) / (1 + t ‖y‖) ^ N`.

These are the bounds that make the sum of the kernels over the dyadic scales `t = 2 ^ j` a standard
Calderón–Zygmund kernel (`TauCeti.exists_isStandardKernel_tsum_of_dyadic`). The integrated bounds of
`TauCeti.Analysis.Distribution.SchwartzSpace.BandLimited` need only `N > n / 2` derivatives, but
they give Hörmander's integral condition and no pointwise estimate.

## Main declarations

* `TauCeti.norm_iteratedFDeriv_fourier_le_of_tsupport_subset_closedBall`: the decay of the
  derivatives of `𝓕 σ`.
* `TauCeti.norm_fourierInv_le_of_tsupport_subset_closedBall`: the decay of the kernel.
* `TauCeti.norm_fourierInv_sub_le_of_tsupport_subset_closedBall`: the Hölder estimate.

## References

* E. M. Stein, *Harmonic Analysis: Real-Variable Methods, Orthogonality, and Oscillatory Integrals*,
  Chapter VI, §4.4.
* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Section 6.2.
-/

public section

open MeasureTheory Metric Module Real VectorFourier
open scoped FourierTransform

namespace TauCeti

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup E] [NormedSpace ℂ E] {f : V → E}
  {N : ℕ} {t A : ℝ}

/-- The decay of the derivatives of `𝓕 f` at the unit scale: `D^k (𝓕 f)` is the Fourier transform of
`v ↦ (-2πi) ^ k ⟪v, ·⟫ ^ k f v`, whose derivatives are bounded on the unit ball by those of `f`. -/
private theorem norm_iteratedFDeriv_fourier_le_of_tsupport_subset_closedBall_one
    (hf : ContDiff ℝ N f) (hfS : tsupport f ⊆ closedBall 0 1)
    (hA : ∀ p ≤ N, ∀ ξ, ‖iteratedFDeriv ℝ p f ξ‖ ≤ A) (k : ℕ) (w : V) :
    (1 + ‖w‖) ^ N * ‖iteratedFDeriv ℝ k (𝓕 f) w‖ ≤
      2 ^ N * ((2 * π) ^ k * (2 * k + 2) ^ N * A * volume.real (closedBall (0 : V) 1)) := by
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0 (Nat.zero_le _) 0)
  have hfc : HasCompactSupport f := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall 0 1) ((subset_tsupport f).trans hfS)
  set g : V → V [×k]→L[ℝ] E := fun v ↦ fourierPowSMulRight (innerSL ℝ) f v k
  rw [Real.iteratedFDeriv_fourier (N := ⊤)
    (fun i _ ↦ (hf.continuous.integrable_of_hasCompactSupport hfc
      ).integrable_pow_mul_norm_of_hasCompactSupport hfc i)
    hf.continuous.aestronglyMeasurable le_top]
  have hgS : tsupport g ⊆ closedBall 0 1 := by
    refine (closure_mono fun v hv ↦ ?_).trans hfS
    refine fun h ↦ hv ?_
    ext m
    simp [g, h]
  refine one_add_norm_pow_mul_norm_fourier_le_of_tsupport_subset
    (hf.fourierPowSMulRight (innerSL ℝ) k) measure_closedBall_lt_top.ne hgS (fun p hp ξ ↦ ?_) w
  by_cases hξ : ξ ∈ tsupport g
  swap
  · rw [image_eq_zero_of_notMem_tsupport fun h ↦ hξ (tsupport_iteratedFDeriv_subset p h), norm_zero]
    positivity
  have hξ1 : ‖ξ‖ ≤ 1 := by simpa using hgS hξ
  refine (norm_iteratedFDeriv_fourierPowSMulRight (innerSL ℝ) hf (mod_cast hp)
    (C := A) fun i hi j _ ↦ ?_).trans ?_
  · exact (mul_le_mul (pow_le_one₀ (norm_nonneg _) hξ1) (hA i (hi.trans hp) ξ) (norm_nonneg _)
      zero_le_one).trans_eq (one_mul A)
  · have h1 : (1 : ℝ) ≤ 2 * k + 2 := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    calc _ ≤ (2 * π) ^ k * (2 * k + 2) ^ N * 1 ^ k * A := by
          gcongr
          exact norm_innerSL_le _
      _ = _ := by rw [one_pow, mul_one]

/-- **The derivatives of the Fourier transform of a band-limited symbol.** If `f` is of class `C^N`
on the `n`-dimensional space `V`, is supported in `closedBall 0 t` and satisfies
`‖D^p f ξ‖ ≤ A / t ^ p` for `p ≤ N`, then

`‖D^k (𝓕 f) w‖ ≤ C A t ^ (n + k) / (1 + t ‖w‖) ^ N`

for every `k`, where `C = 2 ^ N (2π) ^ k (2k + 2) ^ N |B(0, 1)|`. -/
theorem norm_iteratedFDeriv_fourier_le_of_tsupport_subset_closedBall (ht : 0 < t)
    (hf : ContDiff ℝ N f) (hft : tsupport f ⊆ closedBall 0 t)
    (hA : ∀ p ≤ N, ∀ ξ, ‖iteratedFDeriv ℝ p f ξ‖ ≤ A / t ^ p) (k : ℕ) (w : V) :
    ‖iteratedFDeriv ℝ k (𝓕 f) w‖ ≤
      2 ^ N * (2 * π) ^ k * (2 * k + 2) ^ N * volume.real (closedBall (0 : V) 1) * A *
        t ^ (finrank ℝ V + k) / (1 + t * ‖w‖) ^ N := by
  -- Rescale to the unit ball: `𝓕 f w = t ^ n 𝓕 (f (t ·)) (t w)`.
  set g : V → E := fun ξ ↦ f (t • ξ)
  have hgf : 𝓕 f = fun w ↦ t ^ finrank ℝ V • 𝓕 g (t • w) := by
    funext w
    rw [fourier_comp_smul f, inv_smul_smul₀ ht.ne', abs_of_pos (by positivity),
      smul_inv_smul₀ (by positivity)]
  have hg : ContDiff ℝ N g := hf.comp (contDiff_const_smul t)
  have hgS : tsupport g ⊆ closedBall 0 1 := by
    refine closure_minimal (fun ξ hξ ↦ ?_) isClosed_closedBall
    have h : t • ξ ∈ closedBall (0 : V) t := hft (subset_tsupport f hξ)
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg ht.le] at h
    exact mem_closedBall_zero_iff.2 (le_of_mul_le_mul_left (by rwa [mul_one]) ht)
  have hgA : ∀ p ≤ N, ∀ ξ, ‖iteratedFDeriv ℝ p g ξ‖ ≤ A := fun p hp ξ ↦ by
    rw [norm_iteratedFDeriv_comp_const_smul, Real.norm_of_nonneg ht.le]
    calc _ ≤ t ^ p * (A / t ^ p) := by gcongr; exact hA p hp _
      _ = A := by field_simp
  have key := norm_iteratedFDeriv_fourier_le_of_tsupport_subset_closedBall_one hg hgS hgA k (t • w)
  rw [norm_smul, Real.norm_of_nonneg ht.le] at key
  have hsmul : ‖iteratedFDeriv ℝ k (𝓕 f) w‖ =
      t ^ (finrank ℝ V + k) * ‖iteratedFDeriv ℝ k (𝓕 g) (t • w)‖ := by
    have hgc : HasCompactSupport g := HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall 0 1) ((subset_tsupport g).trans hgS)
    have hsmooth : ContDiff ℝ k fun w ↦ 𝓕 g (t • w) :=
      (contDiff_infty.1 ((hg.continuous.integrable_of_hasCompactSupport hgc
        ).contDiff_fourier_of_hasCompactSupport hgc) k).comp (contDiff_const_smul t)
    rw [hgf, iteratedFDeriv_const_smul_apply' hsmooth.contDiffAt, norm_smul,
      norm_iteratedFDeriv_comp_const_smul, Real.norm_of_nonneg ht.le,
      Real.norm_of_nonneg (by positivity), pow_add, mul_assoc]
  rw [hsmul, le_div_iff₀ (by positivity)]
  calc _ = t ^ (finrank ℝ V + k) *
        ((1 + t * ‖w‖) ^ N * ‖iteratedFDeriv ℝ k (𝓕 g) (t • w)‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left key (by positivity)
    _ = _ := by ring

/-- **The decay of the kernel of a band-limited symbol.** If `f` is of class `C^N` on the
`n`-dimensional space `V`, is supported in `closedBall 0 t` and satisfies `‖D^p f ξ‖ ≤ A / t ^ p`
for `p ≤ N`, then `‖𝓕⁻ f x‖ ≤ 4 ^ N |B(0, 1)| A t ^ n / (1 + t ‖x‖) ^ N`. -/
theorem norm_fourierInv_le_of_tsupport_subset_closedBall (ht : 0 < t) (hf : ContDiff ℝ N f)
    (hft : tsupport f ⊆ closedBall 0 t)
    (hA : ∀ p ≤ N, ∀ ξ, ‖iteratedFDeriv ℝ p f ξ‖ ≤ A / t ^ p) (x : V) :
    ‖𝓕⁻ f x‖ ≤
      4 ^ N * volume.real (closedBall (0 : V) 1) * A * t ^ finrank ℝ V / (1 + t * ‖x‖) ^ N := by
  have h := norm_iteratedFDeriv_fourier_le_of_tsupport_subset_closedBall ht hf hft hA 0 (-x)
  rw [norm_iteratedFDeriv_zero, norm_neg, ← fourierInv_eq_fourier_neg] at h
  refine h.trans_eq ?_
  norm_num [← mul_pow]

/-- The kernel of a band-limited symbol is differentiable, and its derivative decays like the
kernel, with one more power of `t`. -/
private theorem differentiable_fourierInv_and_norm_fderiv_le (ht : 0 < t) (hf : ContDiff ℝ N f)
    (hft : tsupport f ⊆ closedBall 0 t)
    (hA : ∀ p ≤ N, ∀ ξ, ‖iteratedFDeriv ℝ p f ξ‖ ≤ A / t ^ p) :
    Differentiable ℝ (𝓕⁻ f) ∧ ∀ z, ‖fderiv ℝ (𝓕⁻ f) z‖ ≤
      8 ^ N * (2 * π) * volume.real (closedBall (0 : V) 1) * A * t ^ (finrank ℝ V + 1) /
        (1 + t * ‖z‖) ^ N := by
  have hfc : HasCompactSupport f := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall 0 t) ((subset_tsupport f).trans hft)
  have hneg : 𝓕⁻ f = fun x ↦ 𝓕 f ((-1 : ℝ) • x) := by
    funext x
    rw [fourierInv_eq_fourier_neg, neg_one_smul]
  refine ⟨?_, fun z ↦ ?_⟩
  · rw [hneg]
    exact (((hf.continuous.integrable_of_hasCompactSupport hfc
      ).contDiff_fourier_of_hasCompactSupport hfc).comp
      (contDiff_const_smul (-1 : ℝ))).differentiable (by simp)
  · have h := norm_iteratedFDeriv_fourier_le_of_tsupport_subset_closedBall ht hf hft hA 1 (-z)
    have hnorm : ‖fderiv ℝ (𝓕⁻ f) z‖ = ‖iteratedFDeriv ℝ 1 (𝓕 f) (-z)‖ := by
      rw [← norm_iteratedFDeriv_one, hneg, norm_iteratedFDeriv_comp_const_smul]
      simp
    rw [hnorm]
    refine h.trans_eq ?_
    rw [norm_neg, pow_one, show 2 * ((1 : ℕ) : ℝ) + 2 = 4 by norm_num,
      show (8 : ℝ) = 2 * 4 by norm_num, mul_pow]
    ring

/-- The bounds for the kernel of a band-limited symbol and for its derivative at `z`, in terms of
the weight at a point `y` with `‖y‖ ≤ 2 ‖z‖`. -/
private theorem norm_fourierInv_le_and_norm_fderiv_le_of_norm_le (ht : 0 < t) (hf : ContDiff ℝ N f)
    (hft : tsupport f ⊆ closedBall 0 t)
    (hA : ∀ p ≤ N, ∀ ξ, ‖iteratedFDeriv ℝ p f ξ‖ ≤ A / t ^ p) {y z : V} (hz : ‖y‖ ≤ 2 * ‖z‖) :
    ‖𝓕⁻ f z‖ ≤ 16 ^ N * (2 * π) * (volume.real (closedBall (0 : V) 1) * A * t ^ finrank ℝ V *
        ((1 + t * ‖y‖) ^ N)⁻¹) ∧
      ‖fderiv ℝ (𝓕⁻ f) z‖ ≤ 16 ^ N * (4 * π) * (volume.real (closedBall (0 : V) 1) * A *
        t ^ (finrank ℝ V + 1) * ((1 + t * ‖y‖) ^ N)⁻¹) := by
  have hA0 : 0 ≤ A := by simpa using (norm_nonneg _).trans (hA 0 (Nat.zero_le _) 0)
  set v := volume.real (closedBall (0 : V) 1)
  set n := finrank ℝ V
  have : 0 ≤ v := measureReal_nonneg
  have hweight : ((1 + t * ‖z‖) ^ N)⁻¹ ≤ 2 ^ N * ((1 + t * ‖y‖) ^ N)⁻¹ := by
    simpa using inv_one_add_pow_le_pow_mul_inv_one_add_pow_mul N one_le_two le_rfl
      (r := t * ‖z‖) (d := t * ‖y‖) (by positivity) (by positivity) (by nlinarith)
  constructor
  · refine (norm_fourierInv_le_of_tsupport_subset_closedBall ht hf hft hA z).trans ?_
    rw [div_eq_mul_inv]
    calc _ ≤ 4 ^ N * v * A * t ^ n * (2 ^ N * ((1 + t * ‖y‖) ^ N)⁻¹) := by gcongr
      _ = (4 * 2) ^ N * 1 * (v * A * t ^ n * ((1 + t * ‖y‖) ^ N)⁻¹) := by rw [mul_pow]; ring
      _ ≤ _ := by
          gcongr
          · norm_num
          · linarith [two_le_pi]
  · refine ((differentiable_fourierInv_and_norm_fderiv_le ht hf hft hA).2 z).trans ?_
    rw [div_eq_mul_inv]
    calc _ ≤ 8 ^ N * (2 * π) * v * A * t ^ (n + 1) * (2 ^ N * ((1 + t * ‖y‖) ^ N)⁻¹) := by gcongr
      _ = (8 * 2) ^ N * (2 * π) * (v * A * t ^ (n + 1) * ((1 + t * ‖y‖) ^ N)⁻¹) := by
          rw [mul_pow]; ring
      _ ≤ _ := by gcongr <;> norm_num

/-- **The Hölder estimate for the kernel of a band-limited symbol.** If `f` is of class `C^N` on the
`n`-dimensional space `V`, is supported in `closedBall 0 t` and satisfies `‖D^p f ξ‖ ≤ A / t ^ p`
for `p ≤ N`, then for `0 ≤ δ ≤ 1` and `2 ‖x - y‖ ≤ ‖y‖`

`‖𝓕⁻ f x - 𝓕⁻ f y‖ ≤ C A ‖x - y‖ ^ δ t ^ (n + δ) / (1 + t ‖y‖) ^ N`, `C = 16 ^ N 4π |B(0, 1)|`.
-/
theorem norm_fourierInv_sub_le_of_tsupport_subset_closedBall (ht : 0 < t) (hf : ContDiff ℝ N f)
    (hft : tsupport f ⊆ closedBall 0 t)
    (hA : ∀ p ≤ N, ∀ ξ, ‖iteratedFDeriv ℝ p f ξ‖ ≤ A / t ^ p) {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    {x y : V} (hxy : 2 * ‖x - y‖ ≤ ‖y‖) :
    ‖𝓕⁻ f x - 𝓕⁻ f y‖ ≤ 16 ^ N * (4 * π) * volume.real (closedBall (0 : V) 1) * A *
      ‖x - y‖ ^ δ * t ^ (finrank ℝ V + δ) / (1 + t * ‖y‖) ^ N := by
  -- On the segment from `y` to `x` the weight `1 + t ‖·‖` is at least half its value at `y`, so
  -- the decay of `𝓕⁻ f` and that of its derivative bound the difference by the two extreme cases
  -- `δ = 0` and `δ = 1`.
  have hA0 : 0 ≤ A := by simpa using (norm_nonneg _).trans (hA 0 (Nat.zero_le _) 0)
  set v := volume.real (closedBall (0 : V) 1)
  set n := finrank ℝ V
  have : 0 ≤ v := measureReal_nonneg
  have hball {z : V} (hz : z ∈ closedBall y (‖y‖ / 2)) : ‖y‖ ≤ 2 * ‖z‖ := by
    have := norm_sub_norm_le y z
    rw [mem_closedBall, dist_eq_norm, norm_sub_rev] at hz
    linarith
  have hx : x ∈ closedBall y (‖y‖ / 2) := by
    rw [mem_closedBall, dist_eq_norm]
    linarith
  set B : ℝ := 16 ^ N * (4 * π) * v * A * t ^ n * ((1 + t * ‖y‖) ^ N)⁻¹
  have hsize {z : V} (hz : ‖y‖ ≤ 2 * ‖z‖) : ‖𝓕⁻ f z‖ ≤ B / 2 :=
    (norm_fourierInv_le_and_norm_fderiv_le_of_norm_le ht hf hft hA hz).1.trans_eq
      (by simp only [B]; ring)
  have hderiv {z : V} (hz : z ∈ closedBall y (‖y‖ / 2)) : ‖fderiv ℝ (𝓕⁻ f) z‖ ≤ B * t :=
    (norm_fourierInv_le_and_norm_fderiv_le_of_norm_le ht hf hft hA (hball hz)).2.trans_eq
      (by simp only [B]; ring)
  have h₁ : ‖𝓕⁻ f x - 𝓕⁻ f y‖ ≤ B * 1 := by
    rw [mul_one]
    exact (norm_sub_le _ _).trans ((add_le_add (hsize (hball hx))
      (hsize (by linarith [norm_nonneg y]))).trans_eq (add_halves B))
  have h₂ : ‖𝓕⁻ f x - 𝓕⁻ f y‖ ≤ B * (t * ‖x - y‖) :=
    ((convex_closedBall y (‖y‖ / 2)).norm_image_sub_le_of_norm_fderiv_le (fun z _ ↦
      (differentiable_fourierInv_and_norm_fderiv_le ht hf hft hA).1 z)
      (fun z hz ↦ hderiv hz) (mem_closedBall_self (by positivity)) hx).trans_eq (mul_assoc _ _ _)
  -- Interpolate between the two bounds: `B (t ‖x - y‖) ^ δ = (B t ‖x - y‖) ^ δ B ^ (1 - δ)`.
  refine (Real.le_rpow_mul_rpow_of_le_of_le (norm_nonneg _) h₂ h₁ hδ₀ hδ₁).trans_eq ?_
  rw [Real.mul_rpow_mul_mul_rpow_of_add_eq_one (by positivity) (add_sub_cancel δ 1),
    Real.one_rpow, mul_one]
  rw [Real.mul_rpow ht.le (norm_nonneg _), Real.rpow_add ht, Real.rpow_natCast]
  simp only [B]
  ring

end TauCeti

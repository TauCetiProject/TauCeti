/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.CalderonZygmund.T1.Basic
public import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Compactly supported radial dyadic frame for the `T(1)` theorem

On a finite-dimensional real inner product space `V` of dimension `n = Module.finrank ℝ V`,
we construct a smooth compactly supported radial dyadic wavelet `ψ = φ₁ - 2⁻ⁿ φ₁(· / 2)`
where `φ₁` is a normalized `ContDiffBump (0 : V)` supported in `closedBall 0 (1 / 2)`:

* `TauCeti.normalizedRadialBump`: `φ₁ ∈ 𝓢(V, ℂ)` with `∫ φ₁ = 1`,
  `tsupport φ₁ ⊆ closedBall 0 (1 / 2)`, and `φ₁ (-x) = φ₁ x`.
* `TauCeti.dyadicWavelet`: `ψ ∈ 𝓢(V, ℂ)` with `∫ ψ = 0`, `tsupport ψ ⊆ closedBall 0 1`, and
  `ψ (-x) = ψ x`.
* `TauCeti.dyadicWaveletAt k y`: the `L¹`-normalized dilate and translate
  `x ↦ 2^{k n} ψ (2^k (x - y))` supported in `closedBall y (2^{-k})`, with mean zero and
  `IsNormalizedBump` scaling bounds (`TauCeti.exists_isNormalizedBump_dyadicWaveletAt`).

## References

* G. David and J.-L. Journé, *A boundedness criterion for generalized Calderón–Zygmund operators*,
  Ann. of Math. **120** (1984), 371–397.
* E. M. Stein, *Harmonic Analysis*, Chapter VII, §3.
-/

public section

open MeasureTheory Metric Set SchwartzMap
open scoped ENNReal NNReal FourierTransform

namespace TauCeti

variable (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The base smooth radial bump on `V` equal to `1` on `closedBall 0 (1 / 4)` and
supported in `ball 0 (1 / 2)`. -/
private noncomputable def t1BaseBump : ContDiffBump (0 : V) :=
  ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

/-- The integral of `t1BaseBump V` is strictly positive. -/
private theorem integral_t1BaseBump_pos : 0 < ∫ x : V, t1BaseBump V x := by
  have hint : Integrable (t1BaseBump V) volume :=
    (t1BaseBump V).continuous.integrable_of_hasCompactSupport (t1BaseBump V).hasCompactSupport
  have hlt : 0 < (volume (ball (0 : V) (1 / 4))).toReal :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 (by norm_num)).ne' measure_ball_lt_top.ne
  calc 0 < (volume (ball (0 : V) (1 / 4))).toReal := hlt
    _ = ∫ _ in ball (0 : V) (1 / 4), (1 : ℝ) := by
        rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def]
    _ ≤ ∫ x in ball (0 : V) (1 / 4), t1BaseBump V x :=
        setIntegral_mono_on (integrableOn_const (hs := measure_ball_lt_top.ne))
          hint.integrableOn measurableSet_ball fun x hx ↦
            ((t1BaseBump V).one_of_mem_closedBall (ball_subset_closedBall hx)).ge
    _ ≤ ∫ x : V, t1BaseBump V x :=
        setIntegral_le_integral hint (ae_of_all _ fun x ↦ (t1BaseBump V).nonneg)

/-- A smooth compactly supported radial bump `φ₁ ∈ 𝓢(V, ℂ)` with `∫ φ₁ = 1` and
`tsupport φ₁ ⊆ ball 0 (1 / 2)`. -/
noncomputable def normalizedRadialBump : 𝓢(V, ℂ) :=
  let c : ℝ := (∫ x : V, t1BaseBump V x)⁻¹
  have hc : HasCompactSupport (fun x : V ↦ (c : ℂ) * (t1BaseBump V x : ℂ)) :=
    ((t1BaseBump V).hasCompactSupport.comp_left Complex.ofReal_zero).mul_left
  have hcd : ContDiff ℝ (⊤ : ℕ∞) (fun x : V ↦ (c : ℂ) * (t1BaseBump V x : ℂ)) :=
    contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (t1BaseBump V).contDiff)
  hc.toSchwartzMap hcd

variable {V}

/-- Evaluating `normalizedRadialBump V`. -/
private theorem normalizedRadialBump_apply (x : V) :
    normalizedRadialBump V x =
      (((∫ y : V, t1BaseBump V y)⁻¹ : ℝ) : ℂ) * (t1BaseBump V x : ℂ) :=
  (rfl)

/-- `normalizedRadialBump V` is even. -/
theorem normalizedRadialBump_neg (x : V) :
    normalizedRadialBump V (-x) = normalizedRadialBump V x := by
  simp only [normalizedRadialBump_apply, (t1BaseBump V).neg x]

/-- `normalizedRadialBump V` has support contained in `closedBall 0 (1 / 2)`. -/
theorem tsupport_normalizedRadialBump_subset :
    tsupport (normalizedRadialBump V) ⊆ closedBall (0 : V) (1 / 2) := by
  refine closure_minimal (fun x hx ↦ ?_) isClosed_closedBall
  simp only [Function.mem_support, normalizedRadialBump_apply, ne_eq, mul_eq_zero,
    Complex.ofReal_eq_zero] at hx
  push Not at hx
  have := subset_tsupport (t1BaseBump V) hx.2
  rwa [(t1BaseBump V).tsupport_eq] at this

/-- `normalizedRadialBump V` has compact support. -/
theorem hasCompactSupport_normalizedRadialBump :
    HasCompactSupport (normalizedRadialBump V) :=
  (isCompact_closedBall (0 : V) (1 / 2)).of_isClosed_subset (isClosed_tsupport _)
    tsupport_normalizedRadialBump_subset

/-- `normalizedRadialBump V` has integral `1`. -/
theorem integral_normalizedRadialBump : ∫ x : V, normalizedRadialBump V x = 1 := by
  have hpos := integral_t1BaseBump_pos V
  simp_rw [normalizedRadialBump_apply]
  have hofReal : (∫ a : V, ((t1BaseBump V a : ℝ) : ℂ)) = ((∫ a : V, t1BaseBump V a : ℝ) : ℂ) :=
    Complex.ofRealCLM.integral_comp_comm
      ((t1BaseBump V).continuous.integrable_of_hasCompactSupport (t1BaseBump V).hasCompactSupport)
  rw [integral_const_mul, hofReal]
  norm_cast
  exact inv_mul_cancel₀ hpos.ne'

variable (V) in
/-- The smooth compactly supported radial dyadic wavelet
`ψ(x) = φ₁(x) - 2⁻ⁿ φ₁(2⁻¹ • x)` in `𝓢(V, ℂ)`. -/
noncomputable def dyadicWavelet : 𝓢(V, ℂ) :=
  let f : V → ℂ := fun x ↦
    normalizedRadialBump V x -
      (((2 : ℝ) ^ (-(Module.finrank ℝ V : ℤ)) : ℝ) : ℂ) *
        normalizedRadialBump V ((2 : ℝ)⁻¹ • x)
  have hcomp_half : HasCompactSupport (fun x : V ↦ normalizedRadialBump V ((2 : ℝ)⁻¹ • x)) := by
    refine hasCompactSupport_normalizedRadialBump.comp_homeomorph
      (Homeomorph.smulOfNeZero (2 : ℝ)⁻¹ (by norm_num))
  have hc : HasCompactSupport f :=
    hasCompactSupport_normalizedRadialBump.sub (hcomp_half.mul_left)
  have hcd : ContDiff ℝ (⊤ : ℕ∞) f :=
    (normalizedRadialBump V).smooth ⊤ |>.sub
      (contDiff_const.mul (((normalizedRadialBump V).smooth ⊤).comp
        (contDiff_const.smul contDiff_id)))
  hc.toSchwartzMap hcd

/-- Evaluating `dyadicWavelet V`. -/
theorem dyadicWavelet_apply (x : V) :
    dyadicWavelet V x = normalizedRadialBump V x -
      (((2 : ℝ) ^ (-(Module.finrank ℝ V : ℤ)) : ℝ) : ℂ) *
        normalizedRadialBump V ((2 : ℝ)⁻¹ • x) :=
  (rfl)

/-- `dyadicWavelet V` is even. -/
@[simp]
theorem dyadicWavelet_neg (x : V) : dyadicWavelet V (-x) = dyadicWavelet V x := by
  simp only [dyadicWavelet_apply, normalizedRadialBump_neg, smul_neg]

/-- `dyadicWavelet V` has support contained in `ball 0 1` — in fact in `closedBall 0 1` and
even `ball 0 (3 / 2)` — wait: since `tsupport φ₁ ⊆ closedBall 0 (1 / 2)`,
`tsupport (φ₁ (2⁻¹ • ·)) ⊆ closedBall 0 1`, so `tsupport ψ ⊆ closedBall 0 1`. -/
theorem tsupport_dyadicWavelet_subset_closedBall :
    tsupport (dyadicWavelet V) ⊆ closedBall (0 : V) 1 := by
  refine closure_minimal (fun x hx ↦ ?_) isClosed_closedBall
  by_contra hnot
  rw [mem_closedBall, dist_zero_right, not_le] at hnot
  have h1 : normalizedRadialBump V x = 0 := by
    by_contra hne
    have hm := tsupport_normalizedRadialBump_subset (subset_tsupport _ hne)
    rw [mem_closedBall, dist_zero_right] at hm
    linarith
  have h2 : normalizedRadialBump V ((2 : ℝ)⁻¹ • x) = 0 := by
    by_contra hne
    have hm := tsupport_normalizedRadialBump_subset (subset_tsupport _ hne)
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by norm_num)] at hm
    linarith
  exact hx (by simp [dyadicWavelet_apply, h1, h2])

/-- `dyadicWavelet V` has compact support. -/
theorem hasCompactSupport_dyadicWavelet : HasCompactSupport (dyadicWavelet V) :=
  (isCompact_closedBall (0 : V) 1).of_isClosed_subset (isClosed_tsupport _)
    tsupport_dyadicWavelet_subset_closedBall

/-- `dyadicWavelet V` has integral `0`. -/
theorem integral_dyadicWavelet : ∫ x : V, dyadicWavelet V x = 0 := by
  have hhalf_int : Integrable (fun x : V ↦
      (((2 : ℝ) ^ (-(Module.finrank ℝ V : ℤ)) : ℝ) : ℂ) *
        normalizedRadialBump V ((2 : ℝ)⁻¹ • x)) volume := by
    have hcomp : HasCompactSupport (fun x : V ↦ normalizedRadialBump V ((2 : ℝ)⁻¹ • x)) :=
      hasCompactSupport_normalizedRadialBump.comp_homeomorph
        (Homeomorph.smulOfNeZero (2 : ℝ)⁻¹ (by norm_num))
    exact (((normalizedRadialBump V).continuous.comp
      (continuous_const.smul continuous_id)).integrable_of_hasCompactSupport hcomp).const_mul _
  simp_rw [dyadicWavelet_apply]
  rw [integral_sub (normalizedRadialBump V).integrable hhalf_int, integral_const_mul,
    Measure.integral_comp_smul_of_nonneg volume (normalizedRadialBump V) (2 : ℝ)⁻¹
      (hR := by norm_num),
    integral_normalizedRadialBump]
  simp only [Complex.real_smul, mul_one, zpow_neg, zpow_natCast, inv_pow, inv_inv]
  norm_cast
  field_simp
  ring

/-- The `L¹`-normalized dilate and translate of `dyadicWavelet V` at scale `2^{-k}` centered
at `y`: `x ↦ 2^{k n} ψ (2^k (x - y))`. -/
noncomputable def dyadicWaveletAt (k : ℤ) (y : V) : 𝓢(V, ℂ) :=
  let s : ℝ := (2 : ℝ) ^ k
  let f : V → ℂ := fun x ↦
    (((2 : ℝ) ^ (k * (Module.finrank ℝ V : ℤ)) : ℝ) : ℂ) * dyadicWavelet V (s • (x - y))
  have hs : s ≠ 0 := (zpow_pos (by norm_num : (0 : ℝ) < 2) k).ne'
  have hcomp : HasCompactSupport f := by
    have h1 : HasCompactSupport (fun x : V ↦ dyadicWavelet V (s • (x - y))) :=
      (hasCompactSupport_dyadicWavelet.comp_homeomorph
        (Homeomorph.smulOfNeZero s hs)).comp_homeomorph (Homeomorph.subRight y)
    exact h1.mul_left
  have hcd : ContDiff ℝ (⊤ : ℕ∞) f :=
    contDiff_const.mul (((dyadicWavelet V).smooth ⊤).comp
      (contDiff_const.smul (contDiff_id.sub contDiff_const)))
  hcomp.toSchwartzMap hcd

/-- Evaluating `dyadicWaveletAt k y`. -/
theorem dyadicWaveletAt_apply (k : ℤ) (y x : V) :
    dyadicWaveletAt k y x =
      (((2 : ℝ) ^ (k * (Module.finrank ℝ V : ℤ)) : ℝ) : ℂ) *
        dyadicWavelet V ((2 : ℝ) ^ k • (x - y)) :=
  (rfl)

/-- `dyadicWaveletAt k y` is supported in `closedBall y (2 ^ (-k))` (hence in
`ball y (2 * 2 ^ (-k))`). -/
theorem tsupport_dyadicWaveletAt_subset_closedBall (k : ℤ) (y : V) :
    tsupport (dyadicWaveletAt k y) ⊆ closedBall y ((2 : ℝ) ^ (-k)) := by
  have hs : 0 < (2 : ℝ) ^ k := zpow_pos (by norm_num) k
  refine closure_minimal (fun x hx ↦ ?_) isClosed_closedBall
  simp only [Function.mem_support, dyadicWaveletAt_apply, ne_eq, mul_eq_zero] at hx
  push Not at hx
  have hm := tsupport_dyadicWavelet_subset_closedBall (subset_tsupport _ hx.2)
  rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hs.le] at hm
  rw [mem_closedBall, dist_eq_norm, zpow_neg]
  rw [← one_div, le_div_iff₀' hs]; simpa [mul_comm] using hm

/-- `dyadicWaveletAt k y` has compact support. -/
theorem hasCompactSupport_dyadicWaveletAt (k : ℤ) (y : V) :
    HasCompactSupport (dyadicWaveletAt k y) :=
  (isCompact_closedBall y ((2 : ℝ) ^ (-k))).of_isClosed_subset (isClosed_tsupport _)
    (tsupport_dyadicWaveletAt_subset_closedBall k y)

/-- `dyadicWaveletAt k y` has mean zero. -/
theorem integral_dyadicWaveletAt (k : ℤ) (y : V) : ∫ x : V, dyadicWaveletAt k y x = 0 := by
  simp_rw [dyadicWaveletAt_apply]
  rw [integral_const_mul,
    integral_sub_right_eq_self (f := fun z ↦ dyadicWavelet V ((2 : ℝ) ^ k • z)),
    Measure.integral_comp_smul_of_nonneg volume (dyadicWavelet V) ((2 : ℝ) ^ k)
      (hR := by positivity),
    integral_dyadicWavelet, smul_zero, mul_zero]

/-- The `L¹` norm of `dyadicWaveletAt k y` equals `∫ ‖dyadicWavelet V‖`, independent of `k`
and `y`. -/
theorem integral_norm_dyadicWaveletAt (k : ℤ) (y : V) :
    ∫ x : V, ‖dyadicWaveletAt k y x‖ = ∫ x : V, ‖dyadicWavelet V x‖ := by
  have hs : 0 < (2 : ℝ) ^ k := zpow_pos (by norm_num) k
  have hpow_pos : 0 < (2 : ℝ) ^ (k * (Module.finrank ℝ V : ℤ)) := zpow_pos (by norm_num) _
  have hfn : ∀ x, ‖dyadicWaveletAt k y x‖ =
      (2 : ℝ) ^ (k * (Module.finrank ℝ V : ℤ)) * ‖dyadicWavelet V ((2 : ℝ) ^ k • (x - y))‖ :=
    fun x ↦ by
      rw [dyadicWaveletAt_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg hpow_pos.le]
  simp_rw [hfn]
  rw [integral_const_mul,
    integral_sub_right_eq_self (f := fun z ↦ ‖dyadicWavelet V ((2 : ℝ) ^ k • z)‖),
    Measure.integral_comp_smul_of_nonneg volume (fun z ↦ ‖dyadicWavelet V z‖) ((2 : ℝ) ^ k)
      (hR := hs.le),
    smul_eq_mul, ← mul_assoc]
  have hcancel : (2 : ℝ) ^ (k * (Module.finrank ℝ V : ℤ)) *
      (((2 : ℝ) ^ k) ^ Module.finrank ℝ V)⁻¹ = 1 := by
    rw [← zpow_natCast ((2 : ℝ) ^ k), ← zpow_mul, mul_inv_cancel₀ hpow_pos.ne']
  rw [hcancel, one_mul]

/-- Scaling `dyadicWaveletAt k y` by `(C * 2^{k n})⁻¹` produces a normalized bump of order
`N` at `y` of scale `2 * 2^{-k}`, with `C > 0` depending only on `V` and `N`. -/
theorem exists_isNormalizedBump_dyadicWaveletAt (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : ℤ) (y : V),
      IsNormalizedBump
        ((((C * (2 : ℝ) ^ (k * (Module.finrank ℝ V : ℤ)))⁻¹ : ℝ) : ℂ) •
          dyadicWaveletAt k y) N y (2 * (2 : ℝ) ^ (-k)) := by
  -- Bound the derivatives of `dyadicWavelet V` up to order `N`.
  have hderiv_bdd (m : ℕ) :
      ∃ M : ℝ, 0 ≤ M ∧ ∀ x : V, ‖iteratedFDeriv ℝ m (dyadicWavelet V) x‖ ≤ M := by
    obtain ⟨M, hM⟩ := (dyadicWavelet V).decay' 0 m
    exact ⟨max M 0, le_max_right _ _, fun x ↦ by
      have hx := hM x; simp only [pow_zero, one_mul] at hx; exact hx.trans (le_max_left _ _)⟩
  choose M hM0 hM using hderiv_bdd
  let C : ℝ := 1 + ∑ m ∈ Finset.range (N + 1), (2 : ℝ) ^ m * M m
  have hC_pos : 0 < C := by
    have : 0 ≤ ∑ m ∈ Finset.range (N + 1), (2 : ℝ) ^ m * M m :=
      Finset.sum_nonneg fun m _ ↦ by positivity [hM0 m]
    linarith
  refine ⟨C, hC_pos, fun k y ↦ ?_⟩
  have h2k : 0 < (2 : ℝ) ^ k := zpow_pos (by norm_num) k
  have h2kn : 0 < (2 : ℝ) ^ (k * (Module.finrank ℝ V : ℤ)) := zpow_pos (by norm_num) _
  refine ⟨by positivity, ?_, fun m hm x ↦ ?_⟩
  · refine (tsupport_smul_subset_right (fun _ : V ↦
        (((C * (2 : ℝ) ^ (k * (Module.finrank ℝ V : ℤ)))⁻¹ : ℝ) : ℂ))
        ⇑(dyadicWaveletAt k y)).trans ?_
    refine (tsupport_dyadicWaveletAt_subset_closedBall k y).trans ?_
    exact closedBall_subset_ball (by linarith [zpow_pos (by norm_num : (0 : ℝ) < 2) (-k)])
  · have hfn : (⇑((((C * (2 : ℝ) ^ (k * (Module.finrank ℝ V : ℤ)))⁻¹ : ℝ) : ℂ) •
        dyadicWaveletAt k y) : V → ℂ) =
        C⁻¹ • fun z ↦ dyadicWavelet V ((2 : ℝ) ^ k • (z - y)) := by
      ext z
      simp only [smul_apply, Pi.smul_apply, dyadicWaveletAt_apply, Complex.real_smul, smul_eq_mul]
      rw [← mul_assoc]; norm_cast; field_simp [hC_pos.ne', h2kn.ne']
    have hcd0 : ContDiff ℝ m (dyadicWavelet V) :=
      ((dyadicWavelet V).smooth ⊤).of_le (by exact_mod_cast le_top)
    have hcd1 : ContDiff ℝ m (fun z : V ↦ dyadicWavelet V ((2 : ℝ) ^ k • (z - y))) :=
      hcd0.comp (contDiff_const.smul (contDiff_id.sub contDiff_const))
    rw [hfn, iteratedFDeriv_const_smul_apply hcd1.contDiffAt, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 hC_pos.le)]
    have htr : iteratedFDeriv ℝ m (fun z : V ↦ dyadicWavelet V ((2 : ℝ) ^ k • (z - y))) x =
        iteratedFDeriv ℝ m (fun z : V ↦ dyadicWavelet V ((2 : ℝ) ^ k • z)) (x - y) := by
      simpa only [sub_eq_add_neg] using
        iteratedFDeriv_comp_add_right (f := fun z : V ↦ dyadicWavelet V ((2 : ℝ) ^ k • z)) m (-y) x
    rw [htr, iteratedFDeriv_comp_const_smul ((2 : ℝ) ^ k) hcd0, norm_smul, norm_pow,
      Real.norm_of_nonneg h2k.le]
    have hMle : (2 : ℝ) ^ m * M m ≤ C := by
      have hle := Finset.single_le_sum (f := fun j ↦ (2 : ℝ) ^ j * M j)
        (fun j _ ↦ by positivity [hM0 j]) (Finset.mem_range.2 (Nat.lt_succ_of_le hm))
      linarith
    rw [zpow_neg, zpow_natCast, mul_pow, mul_inv, zpow_neg, inv_pow, inv_inv]
    calc C⁻¹ * (((2 : ℝ) ^ k) ^ m * ‖iteratedFDeriv ℝ m (dyadicWavelet V) ((2 : ℝ) ^ k • (x - y))‖)
        ≤ C⁻¹ * (((2 : ℝ) ^ k) ^ m * M m) := by gcongr; exact hM m _
      _ = (C⁻¹ * ((2 : ℝ) ^ m * M m)) * (((2 : ℝ) ^ m)⁻¹ * ((2 : ℝ) ^ k) ^ m) := by field_simp
      _ ≤ 1 * (((2 : ℝ) ^ m)⁻¹ * ((2 : ℝ) ^ k) ^ m) := by
          gcongr; rwa [inv_mul_le_iff₀ hC_pos, mul_one]
      _ = ((2 : ℝ) ^ m)⁻¹ * ((2 : ℝ) ^ k) ^ m := one_mul _

end TauCeti

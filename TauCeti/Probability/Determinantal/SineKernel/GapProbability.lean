/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Determinantal.Kernel.Fredholm
public import TauCeti.Probability.Determinantal.SineKernel
public import TauCeti.Probability.Determinantal.SineKernel.PainleveV
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Sinc
import TauCeti.MeasureTheory.Integral.OddSymmetric
import TauCeti.Probability.Determinantal.Kernel.Gram

/-!
# The gap probability of the sine process

The sine kernel `TauCeti.sineKernel`, `K(x, y) = sin (π (x - y)) / (π (x - y))`, is the correlation
kernel of the bulk scaling limit of the eigenvalues of the GUE. The probability that this process
has no point in an interval `(a, b)` is the Fredholm determinant `det(1 - K)` on `L²(a, b)`. This
file proves the theorem of Jimbo, Miwa, Môri and Sato which computes it through a solution of the
fifth Painlevé equation:

`det(1 - K)_{L²(a, b)} = exp(∫₀^{π(b - a)} σ(x) / x dx)`,

where `σ` is the function `TauCeti.sineKernelSigma`. It solves
`(x σ'')² + 4 (x σ' - σ) (x σ' - σ + σ'²) = 0` (`TauCeti.sineKernelSigma_jimboMiwaMoriSato`) and
satisfies `σ(x) = -x/π - x²/π² - x³/π³ + O(x⁴)` at `0` (`TauCeti.isBigO_sineKernelSigma_add`). In
terms of the function `r`, `TauCeti.sineResolventAntidiag`, this is

`det(1 - K)_{L²(a, b)} = exp(-(b - a) - ∫₀^{π(b - a)} (π(b - a) - x) r(x)² dx)`.

In particular the gap probability is at most `exp(-(b - a))`, and it tends to `0` as the length of
the interval tends to `∞`.

On a window `(-s/2, s/2)` which is symmetric about `0`, the operator with kernel `K` is the direct
sum of its restrictions to the even and to the odd functions, with kernels
`(K(x, y) ± K(x, -y)) / 2`. We also compute their Fredholm determinants, as
`√(det(1 - K)) exp(∓½ ∫₀^{πs} r(x) dx)`. The bulk gap probabilities of the GOE and of the GSE, which
are not treated here, are given in Anderson–Guionnet–Zeitouni, Theorem 3.1.6, by the expression for
the even part and by the mean of the two expressions, respectively.

## Proof

The sine kernel is the Gram kernel `K(x, y) = ½ ⟪c_{πx} + s_{πx}, c_{πy} + s_{πy}⟫` of the curves
`c_t = cos (t ·)` and `s_t = sin (t ·)` in `L²(-1, 1)`. For the window `(-t, t)` the operator
`∫ a(x) ⊗ a(x) dx` of Jacobi's formula for Gram kernels (`TauCeti.fredholmDet_inner_eq_mul_exp`) is
`TauCeti.sineKernelGram (π t)`, since the mixed terms cancel by symmetry. The formula gives the
determinant as the exponential of minus the integral of the resolvent kernel at the endpoints of
the window. The even and the odd part are the Gram kernels of `c_{πx} / √2` and `s_{πx} / √2`.

## Main results

* `TauCeti.fredholmDet_sineKernel_Ioo`: the determinant as the integral of the diagonal resolvent.
* `TauCeti.fredholmDet_sineKernel_Ioo_eq_exp_integral_sineKernelSigma_div`: the formula of Jimbo,
  Miwa, Môri and Sato.
* `TauCeti.fredholmDet_sineKernel_Ioo_eq_exp_neg_sub_integral`: the formula in terms of `r`.
* `TauCeti.fredholmDet_sineKernel_Ioo_le`, `TauCeti.tendsto_fredholmDet_sineKernel_Ioo`: the decay
  of the gap probability.
* `TauCeti.fredholmDet_sineKernel_even_Ioo`, `TauCeti.fredholmDet_sineKernel_odd_Ioo`: the
  determinants of the even and of the odd part.

## References

* M. Jimbo, T. Miwa, Y. Môri and M. Sato, *Density matrix of an impenetrable Bose gas and the fifth
  Painlevé transcendent*, Physica D 1 (1980), 80–158.
* M. L. Mehta, *Random Matrices*, 3rd edition, Elsevier, 2004, Chapters 6, 7 and 21.
* G. W. Anderson, A. Guionnet and O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press, 2010, Theorem 3.1.2, Lemma 3.6.6 and Theorem 3.1.6.
-/

public section

open MeasureTheory Set InnerProductSpace Filter
open scoped Real RealInnerProductSpace Ring Topology Interval

namespace TauCeti

/-- `L²(-1, 1)`. -/
local notation "L2I" => Lp ℝ 2 (Measure.comap (Subtype.val : Icc (-1 : ℝ) 1 → ℝ) volume)

/-! ### Gram kernels over a symmetric window -/

section Gram

variable {κ : Type*} [Fintype κ] {a : ℝ → L2I} {e : κ → ℝ → L2I} {G : ℝ → L2I →L[ℝ] L2I}

private theorem hasDerivAt_comp_pi_mul
    (hG : ∀ t, HasDerivAt G (π⁻¹ • ∑ j, rankOne ℝ (e j t) (e j t)) t) (t : ℝ) :
    HasDerivAt (fun t ↦ G (π * t))
      (∑ j, rankOne ℝ (e j (π * t)) (e j (π * t))) t := by
  refine ((hG _).scomp t ((hasDerivAt_id' t).const_mul π)).congr_deriv ?_
  rw [mul_one, smul_smul, mul_inv_cancel₀ Real.pi_ne_zero, one_smul]

/-- The operator `∫ a(x - m) ⊗ a(x - m) dx` over the window `(m - t, m + t)`. -/
private theorem integral_rankOne_Ioo (ha : Continuous a)
    (hG : ∀ t, HasDerivAt G (π⁻¹ • ∑ j, rankOne ℝ (e j t) (e j t)) t) (hG0 : G 0 = 0)
    (hae : ∀ x, rankOne ℝ (a (-x)) (a (-x)) + rankOne ℝ (a x) (a x) =
      ∑ j, rankOne ℝ (e j (π * x)) (e j (π * x))) (m : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ∫ x, rankOne ℝ (a (x - m)) (a (x - m)) ∂volume.restrict (Ioo (m - t) (m + t)) =
      G (π * t) := by
  have hc : Continuous fun x ↦ rankOne ℝ (a x) (a x) :=
    ((rankOne ℝ).continuous.comp ha).clm_apply ha
  have hc' : Continuous fun x ↦ rankOne ℝ (a (-x)) (a (-x)) := hc.comp continuous_neg
  have hce : Continuous fun x ↦ ∑ j, rankOne ℝ (e j (π * x)) (e j (π * x)) := by
    simp only [← hae]
    exact hc'.add hc
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_comp_sub_right (fun x ↦ rankOne ℝ (a x) (a x)),
    sub_sub_cancel_left, add_sub_cancel_left,
    ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ 0)
      (hc.intervalIntegrable _ _), ← neg_zero (G := ℝ), ← intervalIntegral.integral_comp_neg,
    neg_zero, ← intervalIntegral.integral_add (hc'.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)]
  simp only [hae]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hasDerivAt_comp_pi_mul hG x)
    (hce.intervalIntegrable _ _), mul_zero, hG0, sub_zero]

/-- The Fredholm determinant of a Gram kernel `⟪a (x - m), a (y - m)⟫` over the window
`(m - T, m + T)`. The hypothesis `hae` says that the operators `a(x) ⊗ a(x)` and `a(-x) ⊗ a(-x)`
add up to the operators `∑ⱼ e_j ⊗ e_j` at `π x`, for which `G` is a primitive. -/
private theorem fredholmDet_inner_Ioo (ha : Continuous a) (he : ∀ j, Continuous (e j))
    (hG : ∀ t, HasDerivAt G (π⁻¹ • ∑ j, rankOne ℝ (e j t) (e j t)) t) (hG0 : G 0 = 0)
    (hae : ∀ x, rankOne ℝ (a (-x)) (a (-x)) + rankOne ℝ (a x) (a x) =
      ∑ j, rankOne ℝ (e j (π * x)) (e j (π * x))) (hG1 : ∀ t, ‖G t‖ < 1)
    (m : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    fredholmDet (fun x y ↦ ⟪a (x - m), a (y - m)⟫) (volume.restrict (Ioo (m - T) (m + T))) =
      Real.exp (-∫ t in 0..T, ∑ j, ⟪e j (π * t),
        (1 - G (π * t))⁻¹ʳ (e j (π * t))⟫) := by
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  have ham : Continuous fun x ↦ a (x - m) := by fun_prop
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := m - T) (b := m + T)).exists_bound_of_continuousOn
    ham.continuousOn
  have hL : MemLp (fun x ↦ a (x - m)) 2 (volume.restrict (Ioo (m - T) (m + T))) :=
    MemLp.of_bound ham.aestronglyMeasurable C
      (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ hC x (Ioo_subset_Icc_self hx))
  have h := fredholmDet_inner_eq_mul_exp (μ := 0) (G := fun t ↦ G (π * t)) (α := 0) (β := T)
    (c := fun j t ↦ e j (π * t)) (d := fun j t ↦ e j (π * t)) memLp_measure_zero hL
    (by simp [hG0]) (integral_rankOne_Ioo ha hG hG0 hae m hT).symm (fun t _ ↦ hG1 _)
    (fun j ↦ by fun_prop) (fun j ↦ by fun_prop)
    fun t _ ↦ (hasDerivAt_comp_pi_mul hG t).hasDerivWithinAt
  rw [h, fredholmDet_zero_measure, one_mul]

end Gram

/-! ### The sine kernel as a Gram kernel -/

/-- The addition formula `cos (x - y) = cos x cos y + sin x sin y`, integrated over `(-1, 1)`. -/
private theorem inner_cosLp_add_inner_sinLp (x y : ℝ) :
    ⟪cosLp (π * x), cosLp (π * y)⟫ + ⟪sinLp (π * x), sinLp (π * y)⟫ =
      2 * sineKernel x y := by
  rw [inner_cosLp_cosLp, inner_sinLp_sinLp, ← intervalIntegral.integral_add
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [← Real.cos_sub, ← sub_mul, ← mul_sub]
  rw [intervalIntegral.integral_eq_two_smul_of_even (.of_forall fun u ↦ by simp),
    Real.integral_cos_mul_eq_mul_sinc, sineKernel_def]
  simp

private theorem inner_cosLp_pi_mul (x y : ℝ) : ⟪cosLp (π * x), cosLp (π * y)⟫ =
    sineKernel x y + sineKernel x (-y) := by
  have h1 := inner_cosLp_add_inner_sinLp x y
  have h2 := inner_cosLp_add_inner_sinLp x (-y)
  rw [mul_neg, cosLp_neg, sinLp_neg, inner_neg_right] at h2
  linarith

private theorem inner_sinLp_pi_mul (x y : ℝ) : ⟪sinLp (π * x), sinLp (π * y)⟫ =
    sineKernel x y - sineKernel x (-y) := by
  have h1 := inner_cosLp_add_inner_sinLp x y
  have h2 := inner_cosLp_add_inner_sinLp x (-y)
  rw [mul_neg, cosLp_neg, sinLp_neg, inner_neg_right] at h2
  linarith

private theorem inv_sqrt_two_mul_self : (√2)⁻¹ * (√2)⁻¹ = (2 : ℝ)⁻¹ := by
  rw [← mul_inv, Real.mul_self_sqrt zero_le_two]

/-- The sine kernel as a Gram kernel, centred at `m`. -/
private theorem sineKernel_eq_inner (m x y : ℝ) : sineKernel x y =
    ⟪(√2)⁻¹ • (cosLp (π * (x - m)) + sinLp (π * (x - m))),
      (√2)⁻¹ • (cosLp (π * (y - m)) + sinLp (π * (y - m)))⟫ := by
  have h := inner_cosLp_add_inner_sinLp (x - m) (y - m)
  rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, inv_sqrt_two_mul_self,
    inner_add_left, inner_add_right, inner_add_right, inner_cosLp_sinLp, inner_sinLp_cosLp,
    add_zero, zero_add, h, sineKernel_def, sineKernel_def, sub_sub_sub_cancel_right,
    inv_mul_cancel_left₀ two_ne_zero]

/-- The substitution `x = 2 π t` in the exponent. -/
private theorem integral_comp_two_pi_mul (f : ℝ → ℝ) (T : ℝ) :
    ∫ t in 0..T, 2 * π * f (2 * π * t) = ∫ x in 0..2 * π * T, f x := by
  rw [intervalIntegral.integral_const_mul, intervalIntegral.mul_integral_comp_mul_left, mul_zero]

/-! ### The gap probability -/

/-- **The gap probability of the sine process as an integral of the resolvent.** For `a ≤ b`, the
Fredholm determinant of the sine kernel on `L²(a, b)` is `exp(-∫₀^{π(b - a)} R(x) dx)`, where
`R(x)` is the value `TauCeti.sineResolventDiag` of the resolvent kernel at the endpoint of a window.
The factor `π` comes from the normalization of `TauCeti.sineKernel`, which has density `1`. -/
theorem fredholmDet_sineKernel_Ioo {a b : ℝ} (hab : a ≤ b) :
    fredholmDet sineKernel (volume.restrict (Ioo a b)) =
      Real.exp (-∫ x in 0..π * (b - a), sineResolventDiag x) := by
  have h := fredholmDet_inner_Ioo (κ := Bool) (G := sineKernelGram)
    (a := fun x ↦ (√2)⁻¹ • (cosLp (π * x) + sinLp (π * x)))
    (e := fun j ↦ bif j then cosLp else sinLp) (by fun_prop)
    (Bool.forall_bool.2 ⟨continuous_sinLp, continuous_cosLp⟩)
    (fun t ↦ by simpa using hasDerivAt_sineKernelGram t) sineKernelGram_zero (fun x ↦ ?_)
    norm_sineKernelGram_lt_one ((a + b) / 2) (T := (b - a) / 2) (by linarith)
  · simp only [← sineKernel_eq_inner] at h
    rw [show (a + b) / 2 - (b - a) / 2 = a by ring, show (a + b) / 2 + (b - a) / 2 = b by ring] at h
    rw [h, show π * (b - a) = 2 * π * ((b - a) / 2) by ring, ← integral_comp_two_pi_mul]
    congr 2
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp only [Fintype.sum_bool, Bool.cond_true, Bool.cond_false, sineResolventDiag_def]
    rw [show 2 * π * t / 2 = π * t by ring, mul_inv_cancel_left₀ (by positivity)]
  · simp only [mul_neg, cosLp_neg, sinLp_neg, Fintype.sum_bool, Bool.cond_true, Bool.cond_false,
      map_smul, map_add, map_neg, smul_apply, add_apply, neg_apply, smul_add, smul_neg, smul_smul,
      inv_sqrt_two_mul_self]
    module

/-- **The Jimbo–Miwa–Môri–Sato formula** (Anderson–Guionnet–Zeitouni, Theorem 3.1.2). For `a ≤ b`,
the Fredholm determinant of the sine kernel on `L²(a, b)` is `exp(∫₀^{π(b - a)} σ(x) / x dx)`, where
`σ` is the solution `TauCeti.sineKernelSigma` of the `σ`-form of the fifth Painlevé equation
(`TauCeti.sineKernelSigma_jimboMiwaMoriSato`). -/
theorem fredholmDet_sineKernel_Ioo_eq_exp_integral_sineKernelSigma_div {a b : ℝ} (hab : a ≤ b) :
    fredholmDet sineKernel (volume.restrict (Ioo a b)) =
      Real.exp (∫ x in 0..π * (b - a), sineKernelSigma x / x) := by
  rw [fredholmDet_sineKernel_Ioo hab, ← intervalIntegral.integral_neg]
  congr 1
  refine intervalIntegral.integral_congr_ae (.of_forall fun x hx ↦ ?_)
  rw [uIoc_of_le (mul_nonneg Real.pi_pos.le (sub_nonneg.2 hab))] at hx
  rw [sineKernelSigma_def, neg_div, mul_div_cancel_left₀ _ hx.1.ne']

/-- **The gap probability of the sine process in terms of the off-diagonal resolvent**
(Anderson–Guionnet–Zeitouni, (3.6.35)). For `a ≤ b` and `t = π (b - a)`, the Fredholm determinant of
the sine kernel on `L²(a, b)` is `exp(-t/π - ∫₀ᵗ (t - x) r(x)² dx)`, where `r` is
`TauCeti.sineResolventAntidiag`. -/
theorem fredholmDet_sineKernel_Ioo_eq_exp_neg_sub_integral {a b : ℝ} (hab : a ≤ b) :
    fredholmDet sineKernel (volume.restrict (Ioo a b)) =
      Real.exp (-(b - a) - ∫ x in 0..π * (b - a),
        (π * (b - a) - x) * sineResolventAntidiag x ^ 2) := by
  have hr : Continuous sineResolventAntidiag :=
    (contDiff_sineResolventAntidiag (n := 0)).continuous
  rw [fredholmDet_sineKernel_Ioo hab, intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x _ ↦ (hasDerivAt_id' x).const_sub _) (fun x _ ↦ hasDerivAt_sineResolventDiag x)
    intervalIntegrable_const ((hr.pow 2).intervalIntegrable _ _)]
  simp only [neg_one_mul, intervalIntegral.integral_neg, sub_self, zero_mul, sub_zero,
    sineResolventDiag_zero, zero_sub, sub_neg_eq_add]
  congr 1
  field_simp
  ring

/-- The gap probability of the sine process is at most that of the Poisson process of the same
density: the Fredholm determinant on `L²(a, b)` is at most `exp(-(b - a))`. -/
theorem fredholmDet_sineKernel_Ioo_le (a b : ℝ) :
    fredholmDet sineKernel (volume.restrict (Ioo a b)) ≤ Real.exp (-(b - a)) := by
  rcases lt_or_ge b a with hba | hab
  · rw [Ioo_eq_empty_of_le hba.le, Measure.restrict_empty, fredholmDet_zero_measure]
    exact Real.one_le_exp (by linarith)
  have hT : 0 ≤ π * (b - a) := mul_nonneg Real.pi_pos.le (sub_nonneg.2 hab)
  rw [fredholmDet_sineKernel_Ioo_eq_exp_neg_sub_integral hab, Real.exp_le_exp]
  exact sub_le_self _ (intervalIntegral.integral_nonneg hT fun x hx ↦
    mul_nonneg (sub_nonneg.2 hx.2) (sq_nonneg _))

/-- The gap probability of the sine process tends to `0` along intervals whose length tends to
`∞`. -/
theorem tendsto_fredholmDet_sineKernel_Ioo {ι : Type*} {l : Filter ι} {a b : ι → ℝ}
    (h : Tendsto (fun i ↦ b i - a i) l atTop) :
    Tendsto (fun i ↦ fredholmDet sineKernel (volume.restrict (Ioo (a i) (b i)))) l (𝓝 0) := by
  have hab : ∀ᶠ i in l, a i ≤ b i := (h.eventually_ge_atTop 0).mono fun i hi ↦ sub_nonneg.1 hi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp h) (hab.mono fun i hi ↦ ?_)
    (.of_forall fun i ↦ fredholmDet_sineKernel_Ioo_le _ _)
  rw [fredholmDet_sineKernel_Ioo hi]
  positivity

/-! ### The even and the odd part of the sine kernel -/

/-- The resolvent of the even part at the endpoint of the window. -/
private theorem inner_cosLp_resolvent (x : ℝ) :
    ⟪cosLp (x / 2), (1 - cosGram (x / 2))⁻¹ʳ (cosLp (x / 2))⟫ =
      2 * π * ((sineResolventDiag x + sineResolventAntidiag x) / 2) := by
  rw [← ringInverse_one_sub_sineKernelGram_cosLp, sineResolventDiag_def, sineResolventAntidiag_def]
  field_simp
  ring

/-- The resolvent of the odd part at the endpoint of the window. -/
private theorem inner_sinLp_resolvent (x : ℝ) :
    ⟪sinLp (x / 2), (1 - sinGram (x / 2))⁻¹ʳ (sinLp (x / 2))⟫ =
      2 * π * ((sineResolventDiag x - sineResolventAntidiag x) / 2) := by
  rw [← ringInverse_one_sub_sineKernelGram_sinLp, sineResolventDiag_def, sineResolventAntidiag_def]
  field_simp
  ring

/-- The Fredholm determinant over a symmetric window of the Gram kernel `⟪e (π x), e (π y)⟫ / 2` of
a curve `e` which is even or odd. -/
private theorem fredholmDet_inner_div_two_Ioo {e : ℝ → L2I} {G : ℝ → L2I →L[ℝ] L2I} {f : ℝ → ℝ}
    (he : Continuous e) (he' : ∀ x, rankOne ℝ (e (-x)) (e (-x)) = rankOne ℝ (e x) (e x))
    (hG : ∀ t, HasDerivAt G (π⁻¹ • rankOne ℝ (e t) (e t)) t) (hG0 : G 0 = 0)
    (hG1 : ∀ t, ‖G t‖ < 1)
    (hf : ∀ x, ⟪e (x / 2), (1 - G (x / 2))⁻¹ʳ (e (x / 2))⟫ = 2 * π * f x)
    {s : ℝ} (hs : 0 ≤ s) :
    fredholmDet (fun x y ↦ ⟪e (π * x), e (π * y)⟫ / 2)
        (volume.restrict (Ioo (-(s / 2)) (s / 2))) = Real.exp (-∫ x in 0..π * s, f x) := by
  have h := fredholmDet_inner_Ioo (κ := Unit) (G := G) (a := fun x ↦ (√2)⁻¹ • e (π * x))
    (e := fun _ ↦ e) (by fun_prop) (fun _ ↦ he) (fun t ↦ by simpa using hG t) hG0
    (fun x ↦ ?_) hG1 0 (T := s / 2) (by linarith)
  · simp only [real_inner_smul_left, real_inner_smul_right, inv_mul_eq_div, div_div,
      Real.mul_self_sqrt zero_le_two, sub_zero, zero_sub, zero_add] at h
    rw [h, show π * s = 2 * π * (s / 2) by ring, ← integral_comp_two_pi_mul]
    congr 2
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp only [Finset.univ_unique, Finset.sum_singleton, ← hf]
    rw [show 2 * π * t / 2 = π * t by ring]
  · simp only [mul_neg, Finset.univ_unique, Finset.sum_singleton, map_smul, smul_apply, he',
      smul_smul, inv_sqrt_two_mul_self]
    module

/-- **The even part of the sine kernel.** For `s ≥ 0`, the Fredholm determinant on `L²(-s/2, s/2)`
of the restriction `(K(x, y) + K(x, -y)) / 2` of the sine kernel `K` to the even functions is the
square root of that of `K` times `exp(-½ ∫₀^{πs} r(x) dx)`, where `r` is
`TauCeti.sineResolventAntidiag`. -/
theorem fredholmDet_sineKernel_even_Ioo {s : ℝ} (hs : 0 ≤ s) :
    fredholmDet (fun x y ↦ (sineKernel x y + sineKernel x (-y)) / 2)
        (volume.restrict (Ioo (-(s / 2)) (s / 2))) =
      √(fredholmDet sineKernel (volume.restrict (Ioo (-(s / 2)) (s / 2)))) *
        Real.exp (-(∫ x in 0..π * s, sineResolventAntidiag x) / 2) := by
  simp only [← inner_cosLp_pi_mul]
  rw [fredholmDet_inner_div_two_Ioo continuous_cosLp (fun x ↦ by simp) hasDerivAt_cosGram
    cosGram_zero norm_cosGram_lt_one inner_cosLp_resolvent hs,
    fredholmDet_sineKernel_Ioo (by linarith), ← Real.exp_half, ← Real.exp_add,
    intervalIntegral.integral_div, intervalIntegral.integral_add
      ((contDiff_sineResolventDiag (n := 0)).continuous.intervalIntegrable _ _)
      ((contDiff_sineResolventAntidiag (n := 0)).continuous.intervalIntegrable _ _)]
  ring_nf

/-- **The odd part of the sine kernel.** For `s ≥ 0`, the Fredholm determinant on `L²(-s/2, s/2)`
of the restriction `(K(x, y) - K(x, -y)) / 2` of the sine kernel `K` to the odd functions is the
square root of that of `K` times `exp(½ ∫₀^{πs} r(x) dx)`, where `r` is
`TauCeti.sineResolventAntidiag`. -/
theorem fredholmDet_sineKernel_odd_Ioo {s : ℝ} (hs : 0 ≤ s) :
    fredholmDet (fun x y ↦ (sineKernel x y - sineKernel x (-y)) / 2)
        (volume.restrict (Ioo (-(s / 2)) (s / 2))) =
      √(fredholmDet sineKernel (volume.restrict (Ioo (-(s / 2)) (s / 2)))) *
        Real.exp ((∫ x in 0..π * s, sineResolventAntidiag x) / 2) := by
  simp only [← inner_sinLp_pi_mul]
  rw [fredholmDet_inner_div_two_Ioo continuous_sinLp (fun x ↦ by simp) hasDerivAt_sinGram
    sinGram_zero norm_sinGram_lt_one inner_sinLp_resolvent hs,
    fredholmDet_sineKernel_Ioo (by linarith), ← Real.exp_half, ← Real.exp_add,
    intervalIntegral.integral_div, intervalIntegral.integral_sub
      ((contDiff_sineResolventDiag (n := 0)).continuous.intervalIntegrable _ _)
      ((contDiff_sineResolventAntidiag (n := 0)).continuous.intervalIntegrable _ _)]
  ring_nf

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Analytic.IsolatedZeros
import TauCeti.Analysis.Complex.ParametricIntegralHolomorphy
import TauCeti.Analysis.SpecialFunctions.Gamma.Reciprocal.Fourier
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Horizontal
import TauCeti.Analysis.SpecialFunctions.Integrability.Rpow

/-!
# Ramanujan's integral of four reciprocal Gamma functions

For complex parameters with `Re (a + b + c + d) > 3`, the product
`1 / (Γ(a + t) Γ(b + t) Γ(c - t) Γ(d - t))` is integrable over the real line and its integral
is a quotient of Gamma values. The proof uses the integral representation of a product of two
reciprocal Gamma functions and Fourier inversion, followed by analytic continuation from the
region where all four parameters have large real parts.

## Main results

* `Complex.integrable_inv_Gamma_four`: the integrand is integrable.
* `Complex.integral_inv_Gamma_four`: evaluation of the integral.

## References

* R. B. Paris, D. Kaminski, *Asymptotics and Mellin-Barnes Integrals*, Cambridge University Press,
  2001, section 3.3.5, equation (3.3.44).
* NIST Digital Library of Mathematical Functions, equation 5.13.4,
  <https://dlmf.nist.gov/5.13.E4>.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped Real Topology

namespace Complex

private def four (a b c d : ℂ) (t : ℝ) : ℂ :=
  (Gamma (a + t))⁻¹ * (Gamma (b + t))⁻¹ * (Gamma (c - t))⁻¹ * (Gamma (d - t))⁻¹

private lemma four_eq_mul (a b c d : ℂ) (t : ℝ) :
    four a b c d t =
      ((Gamma (a + t))⁻¹ * (Gamma (c - t))⁻¹) *
        ((Gamma (b + t))⁻¹ * (Gamma (d - t))⁻¹) := by
  simp only [four]; ring

private lemma exists_uniform_four (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a b c d : ℂ,
      ‖a‖ ≤ R → ‖b‖ ≤ R → ‖c‖ ≤ R → ‖d‖ ≤ R →
      ∀ t : ℝ, 2 * (R + 1) + 2 < |t| →
        ‖four a b c d t‖ ≤ C * |t| ^ ((1 - (a + c).re) + (1 - (b + d).re)) := by
  obtain ⟨C, hC, hb⟩ := exists_norm_inv_Gamma_add_mul_inv_Gamma_sub_le R
  refine ⟨C * C, mul_nonneg hC hC, ?_⟩
  intro a b c d ha hb' hc hd t ht
  have pairbound : ∀ x y : ℂ, ‖x‖ ≤ R → ‖y‖ ≤ R →
      ‖((Gamma (x + t))⁻¹ * (Gamma (y - t))⁻¹)‖ ≤ C * |t| ^ (1 - (x + y).re) :=
    fun x y hx hy ↦ hb x y hx hy t ht
  have htpos : 0 < |t| := by linarith [(norm_nonneg a).trans ha]
  rw [four_eq_mul, norm_mul]
  calc ‖((Gamma (a + t))⁻¹ * (Gamma (c - t))⁻¹)‖ * ‖((Gamma (b + t))⁻¹ * (Gamma (d - t))⁻¹)‖
      ≤ (C * |t| ^ (1 - (a + c).re)) * (C * |t| ^ (1 - (b + d).re)) := by
        gcongr
        · exact pairbound _ _ ha hc
        · exact pairbound _ _ hb' hd
    _ = C * C * |t| ^ ((1 - (a + c).re) + (1 - (b + d).re)) := by
        rw [Real.rpow_add htpos]; ring

private lemma continuous_four (a b c d : ℂ) : Continuous (four a b c d) := by
  unfold four
  have hc : Continuous (fun z : ℂ ↦ (Gamma z)⁻¹) := differentiable_one_div_Gamma.continuous
  exact (((hc.comp (by fun_prop)).mul (hc.comp (by fun_prop))).mul
    (hc.comp (by fun_prop))).mul (hc.comp (by fun_prop))

private lemma exists_bound_four_compact (a b c d : ℂ) (T : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ a' b' c' d' : ℂ,
      ‖a' - a‖ ≤ 1 → ‖b' - b‖ ≤ 1 → ‖c' - c‖ ≤ 1 → ‖d' - d‖ ≤ 1 →
      ∀ t : ℝ, |t| ≤ T → ‖four a' b' c' d' t‖ ≤ K := by
  let box : Set ((ℂ × ℂ × ℂ × ℂ) × ℝ) :=
    (Metric.closedBall a 1 ×ˢ Metric.closedBall b 1 ×ˢ
      Metric.closedBall c 1 ×ˢ Metric.closedBall d 1) ×ˢ Icc (-T) T
  have hbox : IsCompact box :=
    ((isCompact_closedBall a 1).prod ((isCompact_closedBall b 1).prod
      ((isCompact_closedBall c 1).prod (isCompact_closedBall d 1)))).prod isCompact_Icc
  have hcont : Continuous (fun p : ((ℂ × ℂ × ℂ × ℂ) × ℝ) ↦ four p.1.1 p.1.2.1
      p.1.2.2.1 p.1.2.2.2 p.2) := by
    unfold four
    have hc : ∀ F : ((ℂ × ℂ × ℂ × ℂ) × ℝ) → ℂ, Continuous F →
        Continuous (fun p : ((ℂ × ℂ × ℂ × ℂ) × ℝ) ↦ (Gamma (F p))⁻¹) :=
      fun F hF ↦ differentiable_one_div_Gamma.continuous.comp hF
    exact (((hc (fun p : ((ℂ × ℂ × ℂ × ℂ) × ℝ) ↦ p.1.1 + p.2) (by fun_prop)).mul
      (hc (fun p : ((ℂ × ℂ × ℂ × ℂ) × ℝ) ↦ p.1.2.1 + p.2) (by fun_prop))).mul
      (hc (fun p : ((ℂ × ℂ × ℂ × ℂ) × ℝ) ↦ p.1.2.2.1 - p.2) (by fun_prop))).mul
      (hc (fun p : ((ℂ × ℂ × ℂ × ℂ) × ℝ) ↦ p.1.2.2.2 - p.2) (by fun_prop))
  obtain ⟨K, hK⟩ := hbox.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max K 0, le_max_right _ _, ?_⟩
  intro a' b' c' d' ha hb hc hd t ht
  have close : ∀ x x' : ℂ, ‖x' - x‖ ≤ 1 → x' ∈ Metric.closedBall x 1 := by
    intro x x' hx
    rwa [Metric.mem_closedBall, dist_eq_norm]
  exact (hK (((a', b', c', d') : ℂ × ℂ × ℂ × ℂ), t)
    ⟨⟨close a a' ha, close b b' hb, close c c' hc, close d d' hd⟩, abs_le.mp ht⟩).trans
      (le_max_left _ _)

/-- Near any admissible point, the fourfold integrand is dominated by a fixed integrable
function. -/
private lemma exists_local_bound_four {a b c d : ℂ} (h : 3 < (a + b + c + d).re) :
    ∃ δ > 0, ∃ bound : ℝ → ℝ, Integrable bound ∧
      ∀ a' b' c' d' : ℂ, ‖a' - a‖ < δ → ‖b' - b‖ < δ → ‖c' - c‖ < δ →
          ‖d' - d‖ < δ →
        ∀ t : ℝ, ‖four a' b' c' d' t‖ ≤ bound t := by
  let δ := min 1 (((a + b + c + d).re - 3) / 8)
  have hδ : 0 < δ := lt_min one_pos (by linarith)
  let R := ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + 1
  obtain ⟨C, hC, hb⟩ := exists_uniform_four R
  let T := 2 * (R + 1) + 2
  obtain ⟨K, _, hK⟩ := exists_bound_four_compact a b c d T
  let p := -1 - ((a + b + c + d).re - 3) / 2
  have hp : p < -1 := by dsimp [p]; simp only [add_re] at h ⊢; linarith only [h]
  obtain ⟨M, hM, hbound⟩ := TauCeti.exists_integrable_bound_of_central_of_rpow
    (T := T) (K := K) (C := C) (p := p) (by
      dsimp [T]; linarith only [show 0 ≤ R by dsimp [R]; positivity]) hp
  refine ⟨δ, hδ, fun t ↦ M * (1 + |t|) ^ p, hM, ?_⟩
  intro a' b' c' d' ha hb' hc hd t
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ2 : δ ≤ ((a + b + c + d).re - 3) / 8 := min_le_right _ _
  have normR : ∀ x x' : ℂ, ‖x' - x‖ < δ → ‖x‖ ≤ R - 1 → ‖x'‖ ≤ R := by
    intro x x' hx hxR
    have := norm_add_le (x' - x) x
    rw [sub_add_cancel] at this
    linarith
  have na := norm_nonneg a; have nb := norm_nonneg b
  have nc := norm_nonneg c; have nd := norm_nonneg d
  have Ra : ‖a'‖ ≤ R := normR a a' ha (by dsimp [R]; linarith)
  have Rb : ‖b'‖ ≤ R := normR b b' hb' (by dsimp [R]; linarith)
  have Rc : ‖c'‖ ≤ R := normR c c' hc (by dsimp [R]; linarith)
  have Rd : ‖d'‖ ≤ R := normR d d' hd (by dsimp [R]; linarith)
  apply hbound
  · intro ht
    exact hK a' b' c' d' (ha.le.trans hδ1) (hb'.le.trans hδ1) (hc.le.trans hδ1)
      (hd.le.trans hδ1) t ht
  · intro ht
    have hexp : (1 - (a' + c').re) + (1 - (b' + d').re) ≤ p := by
      have rea : ∀ x x' : ℂ, ‖x' - x‖ < δ → x.re - δ ≤ x'.re := by
        intro x x' hx
        have := (abs_le.mp ((abs_re_le_norm (x' - x)).trans hx.le)).1
        simp only [sub_re] at this
        linarith
      have hsum : (a + b + c + d).re - 4 * δ ≤ (a' + c').re + (b' + d').re := by
        simp only [add_re]
        linarith only [rea a a' ha, rea b b' hb', rea c c' hc, rea d d' hd]
      have hδs : 4 * δ ≤ ((a + b + c + d).re - 3) / 2 := by
        linarith only [hδ2]
      dsimp only [p]
      linarith only [hsum, hδs]
    have ht1 : 1 ≤ |t| := by linarith
    exact (hb a' b' c' d' Ra Rb Rc Rd t ht).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht1 hexp) hC)

/-- **Integrability in Ramanujan's integral.** If `Re (a + b + c + d) > 3`, the product
`1 / (Γ(a + t) Γ(b + t) Γ(c - t) Γ(d - t))` is integrable over the real line. -/
theorem integrable_inv_Gamma_four {a b c d : ℂ} (h : 3 < (a + b + c + d).re) :
    Integrable (fun t : ℝ ↦ (Gamma (a + t))⁻¹ * (Gamma (b + t))⁻¹ *
      (Gamma (c - t))⁻¹ * (Gamma (d - t))⁻¹) := by
  obtain ⟨δ, hδ, bound, hbound, hle⟩ := exists_local_bound_four h
  have hfour : Integrable (fun t : ℝ ↦ four a b c d t) :=
    hbound.mono' (continuous_four a b c d).aestronglyMeasurable
      (Eventually.of_forall fun t ↦ hle a b c d (by simpa using hδ) (by simpa using hδ)
        (by simpa using hδ) (by simpa using hδ) t)
  simpa only [four] using hfour

private def rhs (a b c d : ℂ) : ℂ :=
  Gamma (a + b + c + d - 3) * (Gamma (a + c - 1))⁻¹ * (Gamma (a + d - 1))⁻¹ *
    (Gamma (b + c - 1))⁻¹ * (Gamma (b + d - 1))⁻¹

private lemma kernel_mul_kernel_neg (a b c d : ℂ) (y : ℝ)
    (hG : Gamma (a + b + c + d - 3) ≠ 0) :
    reciprocalGammaKernel b d y * reciprocalGammaKernel a c (-y) =
      (Gamma (a + c - 1))⁻¹ * (Gamma (b + d - 1))⁻¹ * Gamma (a + b + c + d - 3) *
        reciprocalGammaKernel (b + c - 1) (a + d - 1) y := by
  rw [reciprocalGammaKernel_neg]
  by_cases h : y ∈ Ioo (-π) π
  · rw [reciprocalGammaKernel_of_mem _ _ h,
      reciprocalGammaKernel_of_mem _ _ h, reciprocalGammaKernel_of_mem _ _ h]
    have hne : ((2 * Real.cos (y / 2) : ℝ) : ℂ) ≠ 0 := by
      apply ofReal_ne_zero.mpr
      have : 0 < Real.cos (y / 2) := Real.cos_pos_of_mem_Ioo
        ⟨by linarith [h.1], by linarith [h.2]⟩
      linarith
    have hpow :
        ((2 * Real.cos (y / 2) : ℝ) : ℂ) ^ (b + c - 1 + (a + d - 1) - 2) =
        ((2 * Real.cos (y / 2) : ℝ) : ℂ) ^ (b + d - 2) *
          ((2 * Real.cos (y / 2) : ℝ) : ℂ) ^ (c + a - 2) := by
      rw [← cpow_add _ _ hne]
      congr 1; ring
    have hexp : cexp (I * y * ((b + c - 1 - (a + d - 1)) / 2)) =
        cexp (I * y * ((b - d) / 2)) * cexp (I * y * ((c - a) / 2)) := by
      rw [← exp_add]
      congr 1
      ring
    rw [hpow, hexp, show b + c - 1 + (a + d - 1) - 1 = a + b + c + d - 3 by ring,
      show c + a - 1 = a + c - 1 by ring]
    field_simp
  · simp [h]

private lemma integrable_pair_mul_kernel {a b c d : ℂ} (hac : 2 < (a + c).re)
    (hbd : 1 < (b + d).re) :
    Integrable
      (fun p : ℝ × ℝ ↦ ((Gamma (a + p.1))⁻¹ * (Gamma (c - p.1))⁻¹) *
        (reciprocalGammaKernel b d p.2 * cexp (I * p.2 * p.1)))
      ((volume : Measure ℝ).prod volume) := by
  have hpair := integrable_inv_Gamma_add_mul_inv_Gamma_sub hac
  have hkernel := integrable_reciprocalGammaKernel hbd
  refine (hpair.norm.mul_prod hkernel.norm).mono' ?_ (Eventually.of_forall fun p ↦ ?_)
  · exact hpair.aestronglyMeasurable.comp_fst.mul
      (hkernel.aestronglyMeasurable.comp_snd.mul (Continuous.aestronglyMeasurable (by fun_prop)))
  · have hn : ‖cexp (I * (p.2 : ℂ) * p.1)‖ = 1 := by
      simp [norm_exp, mul_re, mul_im]
    simp only [norm_mul, hn, mul_one, le_refl]

/-- Ramanujan's integral when the first pair satisfies Fourier inversion and the second
has an integrable kernel. -/
private lemma integral_four_of_pairs {a b c d : ℂ} (hac : 2 < (a + c).re)
    (hbd : 1 < (b + d).re) : (∫ t : ℝ, four a b c d t) = rhs a b c d := by
  -- The product is integrated by substituting the kernel representation of the second pair.
  have hprod := integrable_pair_mul_kernel hac hbd
  calc (∫ t : ℝ, four a b c d t)
      = (2 * (π : ℂ))⁻¹ * ∫ t : ℝ, ∫ y : ℝ, ((Gamma (a + t))⁻¹ * (Gamma (c - t))⁻¹) *
          (reciprocalGammaKernel b d y * cexp (I * y * t)) := by
        rw [← integral_const_mul]
        congr 1
        funext t
        rw [four_eq_mul]
        rw [inv_Gamma_add_mul_inv_Gamma_sub_eq_integral hbd (t : ℂ), integral_const_mul]
        ring
    _ = (2 * (π : ℂ))⁻¹ * ∫ y : ℝ, ∫ t : ℝ, ((Gamma (a + t))⁻¹ * (Gamma (c - t))⁻¹) *
          (reciprocalGammaKernel b d y * cexp (I * y * t)) := by
        rw [integral_integral_swap hprod]
    _ = (2 * (π : ℂ))⁻¹ * ∫ y : ℝ,
          reciprocalGammaKernel b d y * reciprocalGammaKernel a c (-y) := by
        congr 1
        congr 1
        funext y
        rw [← integral_inv_Gamma_add_mul_inv_Gamma_sub_mul_cexp hac y, ← integral_const_mul]
        congr 1
        funext t
        ring
    _ = rhs a b c d := by
        have hsum : 1 < (b + c - 1 + (a + d - 1)).re := by
          simp only [add_re, sub_re, one_re] at hac hbd ⊢
          linarith
        have hG : Gamma (a + b + c + d - 3) ≠ 0 := by
          apply Gamma_ne_zero_of_re_pos
          simp only [add_re, sub_re] at hac hbd ⊢
          norm_num
          linarith
        have heq : ∀ y : ℝ,
            reciprocalGammaKernel b d y * reciprocalGammaKernel a c (-y) =
            ((Gamma (a + c - 1))⁻¹ * (Gamma (b + d - 1))⁻¹ * Gamma (a + b + c + d - 3)) *
              reciprocalGammaKernel (b + c - 1) (a + d - 1) y :=
          fun y ↦ kernel_mul_kernel_neg a b c d y hG
        simp_rw [heq]
        rw [integral_const_mul, integral_reciprocalGammaKernel hsum]
        have hπ : (2 * (π : ℂ)) ≠ 0 :=
          mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)
        unfold rhs
        linear_combination
          ((Gamma (a + c - 1))⁻¹ * (Gamma (b + d - 1))⁻¹ * Gamma (a + b + c + d - 3) *
            (Gamma (b + c - 1))⁻¹ * (Gamma (a + d - 1))⁻¹) * inv_mul_cancel₀ hπ

private def Holds (a b c d : ℂ) : Prop := (∫ t : ℝ, four a b c d t) = rhs a b c d

-- Unfold the continuation predicate when entering or leaving the equation.
private lemma holds_iff {a b c d : ℂ} :
    Holds a b c d ↔ (∫ t : ℝ, four a b c d t) = rhs a b c d := Iff.rfl

private lemma analyticOnNhd_rhs (A B C D : ℂ → ℂ)
    (hA : Differentiable ℂ A) (hB : Differentiable ℂ B)
    (hC : Differentiable ℂ C) (hD : Differentiable ℂ D)
    (K : ℂ) (hK : ∀ z, A z + B z + C z + D z = z + K) :
    AnalyticOnNhd ℂ (fun z ↦ rhs (A z) (B z) (C z) (D z))
      {z : ℂ | 3 < (z + K).re} := by
  let U := {z : ℂ | 3 < (z + K).re}
  have hopen : IsOpen U := isOpen_lt continuous_const (by fun_prop)
  apply DifferentiableOn.analyticOnNhd _ hopen
  intro z hz
  apply DifferentiableAt.differentiableWithinAt
  have h := differentiable_one_div_Gamma
  have hG : DifferentiableAt ℂ Gamma (A z + B z + C z + D z - 3) := by
    apply Complex.differentiableAt_Gamma
    intro m hm
    have hpos : 0 < (A z + B z + C z + D z - 3).re := by
      rw [hK]
      simp only [U, mem_ofPred_eq] at hz
      simp only [sub_re]
      norm_num
      rw [add_re] at hz
      linarith only [hz]
    rw [hm] at hpos
    simp only [neg_re, natCast_re] at hpos
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  unfold rhs
  have h1 : DifferentiableAt ℂ (fun z ↦ Gamma (A z + B z + C z + D z - 3)) z :=
    hG.comp z (by fun_prop)
  have hinv : ∀ F : ℂ → ℂ, Differentiable ℂ F →
      DifferentiableAt ℂ (fun z ↦ (Gamma (F z))⁻¹) z :=
    fun F hF ↦ (h.comp hF) z
  exact (((h1.mul (hinv (fun z ↦ A z + C z - 1) (by fun_prop))).mul
    (hinv (fun z ↦ A z + D z - 1) (by fun_prop))).mul
    (hinv (fun z ↦ B z + C z - 1) (by fun_prop))).mul
    (hinv (fun z ↦ B z + D z - 1) (by fun_prop))
/-- Continuation along an affine line of parameters on which the sum increases with the
parameter. -/
private lemma continue_affine (A B C D : ℂ → ℂ)
    (hA : Differentiable ℂ A) (hB : Differentiable ℂ B)
    (hC : Differentiable ℂ C) (hD : Differentiable ℂ D)
    (hlin : ∀ z w : ℂ, ‖A z - A w‖ ≤ ‖z - w‖ ∧ ‖B z - B w‖ ≤ ‖z - w‖ ∧
      ‖C z - C w‖ ≤ ‖z - w‖ ∧ ‖D z - D w‖ ≤ ‖z - w‖)
    (K : ℂ) (hK : ∀ z, A z + B z + C z + D z = z + K)
    (z₀ : ℂ) (hz₀ : 3 < (z₀ + K).re)
    (h₀ : ∀ᶠ z in 𝓝 z₀, Holds (A z) (B z) (C z) (D z)) :
    ∀ z : ℂ, 3 < (z + K).re → Holds (A z) (B z) (C z) (D z) := by
  let U := {z : ℂ | 3 < (z + K).re}
  have hopen : IsOpen U := isOpen_lt continuous_const (by fun_prop)
  have hconv : Convex ℝ U := by
    have : U = {z : ℂ | 3 - K.re < z.re} := by
      ext z; simp only [U, mem_ofPred_eq, add_re]; constructor <;> intro h <;> linarith
    rw [this]
    exact convex_halfSpace_re_gt _
  have hL : AnalyticOnNhd ℂ (fun z ↦ ∫ t : ℝ, four (A z) (B z) (C z) (D z) t) U := by
    refine TauCeti.analyticOnNhd_integral_of_dominated hopen
      (fun z _ ↦ (continuous_four _ _ _ _).aestronglyMeasurable) ?_ ?_
    · intro z hz
      have hz' : 3 < (A z + B z + C z + D z).re := by rw [hK]; exact hz
      obtain ⟨δ, hδ, bound, hbound, hle⟩ := exists_local_bound_four hz'
      refine ⟨Metric.ball z δ, Metric.ball_mem_nhds z hδ, bound, hbound, ?_⟩
      refine Eventually.of_forall fun t y hy ↦ ?_
      have hy' : ‖y - z‖ < δ := by simpa [dist_eq_norm] using hy
      obtain ⟨l1, l2, l3, l4⟩ := hlin y z
      exact hle _ _ _ _ (l1.trans_lt hy') (l2.trans_lt hy') (l3.trans_lt hy')
        (l4.trans_lt hy') t
    · refine Eventually.of_forall fun t ↦ ?_
      have h := differentiable_one_div_Gamma
      apply Differentiable.differentiableOn
      unfold four
      have hi : ∀ F : ℂ → ℂ, Differentiable ℂ F → Differentiable ℂ (fun z ↦
          (Gamma (F z))⁻¹) :=
        fun F hF ↦ h.comp hF
      exact (((hi (fun z ↦ A z + t) (by fun_prop)).mul
        (hi (fun z ↦ B z + t) (by fun_prop))).mul
        (hi (fun z ↦ C z - t) (by fun_prop))).mul
        (hi (fun z ↦ D z - t) (by fun_prop))
  have hR := analyticOnNhd_rhs A B C D hA hB hC hD K hK
  have heq : (fun z ↦ ∫ t : ℝ, four (A z) (B z) (C z) (D z) t) =ᶠ[𝓝 z₀]
      (fun z ↦ rhs (A z) (B z) (C z) (D z)) :=
    h₀.mono fun _ hz ↦ holds_iff.mp hz
  intro z hz
  exact holds_iff.mpr (hL.eqOn_of_preconnected_of_eventuallyEq hR hconv.isPreconnected hz₀ heq hz)

/-- Extend a property to the whole half-plane by varying one parameter, if the property holds
whenever that parameter has real part greater than 3. -/
private lemma extend_step (A B C D : ℂ → ℂ)
    (hA : Differentiable ℂ A) (hB : Differentiable ℂ B)
    (hC : Differentiable ℂ C) (hD : Differentiable ℂ D)
    (hlin : ∀ z w : ℂ, ‖A z - A w‖ ≤ ‖z - w‖ ∧ ‖B z - B w‖ ≤ ‖z - w‖ ∧
      ‖C z - C w‖ ≤ ‖z - w‖ ∧ ‖D z - D w‖ ≤ ‖z - w‖)
    (K : ℂ) (hK : ∀ z, A z + B z + C z + D z = z + K)
    (hprev : ∀ z : ℂ, 3 < z.re → 3 < (z + K).re → Holds (A z) (B z) (C z) (D z)) :
    ∀ z : ℂ, 3 < (z + K).re → Holds (A z) (B z) (C z) (D z) := by
  let z₀ : ℂ := ((|K.re| + 4 : ℝ) : ℂ)
  have hopen : IsOpen {z : ℂ | |K.re| + 3 < z.re} :=
    isOpen_lt continuous_const continuous_re
  have hsum : ∀ z : ℂ, |K.re| + 3 < z.re → 3 < (z + K).re := by
    intro z hz
    simp only [add_re]
    linarith [neg_abs_le K.re]
  apply continue_affine A B C D hA hB hC hD hlin K hK z₀
  · apply hsum; simp [z₀]; linarith
  · filter_upwards [hopen.mem_nhds (show z₀ ∈ {z : ℂ | |K.re| + 3 < z.re} by
        simp [z₀]; linarith)] with z hz
    exact hprev z (by
      -- `hz` is membership in a set, which linarith cannot use until it is unfolded.
      change |K.re| + 3 < z.re at hz
      linarith [abs_nonneg K.re])
      (hsum z hz)

private lemma holds_all (a b c d : ℂ) (h : 3 < (a + b + c + d).re) : Holds a b c d := by
  have s1 : ∀ a b c d : ℂ, 3 < a.re → 3 < b.re → 3 < c.re →
      3 < (a + b + c + d).re → Holds a b c d := by
    intro a b c d ha hb hc hd
    refine extend_step (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ c) (fun z ↦ z)
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by intro z w; simp)
      (a + b + c) (fun z ↦ by ring) ?_ d (by convert hd using 2; ring)
    intro z hz _
    rw [holds_iff]
    apply integral_four_of_pairs <;> simp only [add_re] <;> linarith
  have s2 : ∀ a b c d : ℂ, 3 < a.re → 3 < b.re →
      3 < (a + b + c + d).re → Holds a b c d := by
    intro a b c d ha hb hd
    refine extend_step (fun _ ↦ a) (fun _ ↦ b) (fun z ↦ z) (fun _ ↦ d)
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by intro z w; simp)
      (a + b + d) (fun z ↦ by ring) ?_ c (by convert hd using 2; ring)
    intro z hz hs
    exact s1 a b z d ha hb hz (by convert hs using 2; ring)
  have s3 : ∀ a b c d : ℂ, 3 < a.re →
      3 < (a + b + c + d).re → Holds a b c d := by
    intro a b c d ha hd
    refine extend_step (fun _ ↦ a) (fun z ↦ z) (fun _ ↦ c) (fun _ ↦ d)
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by intro z w; simp)
      (a + c + d) (fun z ↦ by ring) ?_ b (by convert hd using 2; ring)
    intro z hz hs
    exact s2 a z c d ha hz (by convert hs using 2; ring)
  refine extend_step (fun z ↦ z) (fun _ ↦ b) (fun _ ↦ c) (fun _ ↦ d)
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by intro z w; simp)
    (b + c + d) (fun z ↦ by ring) ?_ a (by convert h using 2; ring)
  intro z hz hs
  exact s3 z b c d hz (by convert hs using 2; ring)

/-- **Ramanujan's integral** (DLMF 5.13.4). For complex `a, b, c, d` with
`Re (a + b + c + d) > 3`, the integral over the real line of
`1 / (Γ(a + t) Γ(b + t) Γ(c - t) Γ(d - t))` equals
`Γ(a + b + c + d - 3) / (Γ(a + c - 1) Γ(a + d - 1) Γ(b + c - 1) Γ(b + d - 1))`. -/
theorem integral_inv_Gamma_four {a b c d : ℂ} (h : 3 < (a + b + c + d).re) :
    (∫ t : ℝ, (Gamma (a + t))⁻¹ * (Gamma (b + t))⁻¹ * (Gamma (c - t))⁻¹ *
        (Gamma (d - t))⁻¹) =
      Gamma (a + b + c + d - 3) * (Gamma (a + c - 1))⁻¹ * (Gamma (a + d - 1))⁻¹ *
        (Gamma (b + c - 1))⁻¹ * (Gamma (b + d - 1))⁻¹ := by
  simpa only [Holds, four, rhs] using holds_all a b c d h

end Complex

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.Completion.RiemannZeta.ArchimedeanWeight
public import TauCeti.NumberTheory.LFunctions.Zeros.Completion.RiemannZeta.Multiplicity
import TauCeti.Analysis.Complex.VerticalStrip.Line.Basic
import TauCeti.Analysis.Contour.Residue.LogDeriv
import TauCeti.Analysis.Contour.Residue.Rectangle
import TauCeti.Analysis.MellinTransform.AEInversion
import TauCeti.Analysis.MellinTransform.Decay
import TauCeti.Analysis.SpecialFunctions.Gamma.LogDeriv.Bound
import TauCeti.Analysis.SpecialFunctions.Integrability.Log
import TauCeti.Analysis.SpecialFunctions.Log.Limits
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.NumberTheory.LSeries.RiemannZeta.FunctionalEquation
import TauCeti.NumberTheory.LSeries.RiemannZeta.LogDeriv.Basic
import TauCeti.NumberTheory.LSeries.SmoothedSum.Basic
import TauCeti.NumberTheory.LFunctions.Zeros.Completion.RiemannZeta.SafeHeight
import TauCeti.Topology.Instances.Real.TSupport

/-!
# Weil's explicit formula for the Riemann zeta function

Let `φ` be of class `C²` on `(0, ∞)` with compact support there (or, more generally, continuous
there with a Mellin transform decaying like `|Im s|⁻²` on vertical strips), and let `Φ = mellin φ`
be its Mellin transform. Weil's explicit formula expresses the sum of `Φ` over the nontrivial zeros
`ρ` of `ζ`, counted with their multiplicities `m_ρ`, by the values of `φ` at the prime powers:
`∑_ρ m_ρ Φ(ρ) = Φ(0) + Φ(1) + A(φ) - ∑_n Λ(n) (φ(n) + φ(1/n)/n)`, where
`A(φ) = (2π)⁻¹ ∫ (Γℝ'/Γℝ)(2 + it) (Φ(2 + it) + Φ(-1 - it)) dt` is the archimedean term and `Λ`
is the von Mangoldt function. The family `ρ ↦ m_ρ Φ(ρ)` is absolutely summable, so the zero side
is an unconditional sum.

This is the identity through which Weil's quadratic form
(`TauCeti.LFunctions.weilForm`, a sum over the zeros of the Mellin transform of an
autocorrelation) is compared with the primes, for instance in Yoshida's local positivity.
For tests vanishing on the positive ray outside `[1/2, 2]` with quadratic Mellin decay on
`-1 ≤ Re s ≤ 2`, the zero sum admits a critical-line formula without a prime sum. When the
transform converges, Mellin inversion gives a continuous representative on the positive ray
vanishing at both endpoints.

## Main results

* `TauCeti.LFunctions.intervalIntegral_logDeriv_completedRiemannZeta_mul_add_one_sub`: the
  explicit formula for `Λ'/Λ` against a function analytic on the strip `-1 ≤ Re s ≤ 2`, at a finite
  height free of zeros.
* `TauCeti.LFunctions.integral_logDeriv_completedRiemannZeta_mul_add_one_sub`: its limit along
  safe heights, for a function analytic on that strip and decaying like `|Im s|⁻²` there.
* `TauCeti.LFunctions.riemannZeta_weilExplicitFormula_of_one_add_abs_im_sq_mul_norm_le`: Weil's
  explicit formula for `φ` continuous on `(0, ∞)` with compact support there, whose Mellin
  transform decays like `|Im s|⁻²` on the strip `-1 ≤ Re s ≤ 2`.
* `TauCeti.LFunctions.riemannZeta_weilExplicitFormula`: Weil's explicit formula for `φ` of class
  `C²`.
* `TauCeti.LFunctions.riemannZeta_weilExplicitFormula_of_support_inter_Ioi_subset_Icc`:
  the critical-line formula, with summability of the zero family, for tests vanishing on `(0, ∞)`
  off `[1/2, 2]` with the same quadratic Mellin decay, without a continuity assumption.

## Proof

The logarithmic derivative `Λ'/Λ` of the completed zeta function `Λ = completedRiemannZeta` has
simple poles with residue `-1` at `0` and `1`, residue `m_ρ` at each zero `ρ`, and no other
poles; `Φ` is entire. The residue theorem on the rectangle `[-1, 2] × [-T, T]` therefore gives
`∑_{|Im ρ| < T} m_ρ Φ(ρ) - Φ(0) - Φ(1)` in terms of its four edges. The functional equation
`Λ'/Λ(1 - s) = -Λ'/Λ(s)` reflects the left edge onto the line `Re s = 2`, with `Φ(1 - s)` in
place of `Φ(s)`. Along heights `T` at which `Λ'/Λ` is `O(log² T)` on the whole horizontal
segment (`TauCeti.LFunctions.exists_safe_height_norm_logDeriv_completedRiemannZeta_le`), the
horizontal edges tend to `0`, because `Φ` decays like `|Im s|⁻²` on vertical strips. On
`Re s = 2`, `Λ'/Λ = Γℝ'/Γℝ + ζ'/ζ`, and the Dirichlet series `-ζ'/ζ = ∑ Λ(n) n⁻ˢ` together
with Mellin inversion for `φ` and for `y ↦ φ(1/y)/y`, whose Mellin transform is `Φ(1 - s)`, gives
the prime side
(`TauCeti.hasSum_vonMangoldt_mul_add_inv_div`).

## References

* E. Bombieri, *Remarks on Weil's quadratic functional in the theory of prime numbers, I*,
  Rend. Mat. Acc. Lincei s. 9 v. 11 (2000), §12, (12.3), pp. 226–227, for autocorrelations.
* S. Lang, *Algebraic Number Theory*, 2nd ed., GTM 110, Chapter XVII, §3, Theorem 3.1.
* H. Davenport, *Multiplicative Number Theory*, 3rd ed., §17, for the contour at well-chosen
  heights.
-/

public section

open ArithmeticFunction Complex Filter MeasureTheory Set
open scoped Real Topology

namespace TauCeti.LFunctions

open Contour

/-! ### The logarithmic derivative of the completed zeta function -/

/-- Off the poles and zeros of `Λ`, the product `(Λ'/Λ) G` is analytic where `G` is. -/
private theorem analyticAt_logDeriv_completedRiemannZeta_mul {G : ℂ → ℂ} {s : ℂ}
    (hG : AnalyticAt ℂ G s) (h₀ : s ≠ 0) (h₁ : s ≠ 1) (hs : zetaZeroMult s = 0) :
    AnalyticAt ℂ (fun z ↦ logDeriv completedRiemannZeta z * G z) s :=
  ((analyticAt_completedRiemannZeta h₀ h₁).logDeriv
    fun hΛ ↦ zetaZeroMult_ne_zero_iff_completedRiemannZeta_eq_zero.2 hΛ hs).mul
      hG

/-! ### The rectangle -/

/-- The residues of `(Λ'/Λ) G` at `0`, `1` and the zeros of height at most `T`. -/
private theorem sum_residue_logDeriv_completedRiemannZeta_mul {G : ℂ → ℂ}
    (hG : AnalyticOnNhd ℂ G {s | s.re ∈ Icc (-1 : ℝ) 2}) (T : ℝ) :
    ∑ p ∈ insert 0 (insert 1 (zetaZerosWithinHeight T)),
        residue (fun s ↦ logDeriv completedRiemannZeta s * G s) p =
      ∑ z ∈ zetaZerosWithinHeight T, (zetaZeroMult z : ℂ) * G z - G 0 - G 1 := by
  have h0Z : (0 : ℂ) ∉ zetaZerosWithinHeight T := by simp
  have h1Z : (1 : ℂ) ∉ zetaZerosWithinHeight T := by simp
  have hres {z : ℂ} {n : ℤ} (hz : z.re ∈ Icc (-1 : ℝ) 2)
      (hn : meromorphicOrderAt completedRiemannZeta z = n) :=
    residue_logDeriv_mul_eq_meromorphicOrderAt_mul (meromorphic_completedRiemannZeta z) hn (hG z hz)
  have hZ {z : ℂ} (hz : z ∈ zetaZerosWithinHeight T) : z.re ∈ Icc (-1 : ℝ) 2 := by
    have hre := re_mem_Ioo_of_zetaZeroMult_ne_zero (mem_zetaZerosWithinHeight.1 hz).1
    exact ⟨by linarith [hre.1], by linarith [hre.2]⟩
  rw [Finset.sum_insert (by simp [h0Z]), Finset.sum_insert h1Z,
    hres (by norm_num) meromorphicOrderAt_completedRiemannZeta_zero,
    hres (by norm_num) meromorphicOrderAt_completedRiemannZeta_one]
  rw [Finset.sum_congr rfl fun z hz ↦ hres (hZ hz)
    (meromorphicOrderAt_completedRiemannZeta_eq_zetaZeroMult (fun h ↦ h0Z (h ▸ hz))
      (fun h ↦ h1Z (h ▸ hz)))]
  push_cast
  ring

/-- A function analytic on the strip `-1 ≤ Re s ≤ 2` is continuous along its right edge. -/
private theorem continuous_two_add_mul_I {G : ℂ → ℂ}
    (hG : AnalyticOnNhd ℂ G {s | s.re ∈ Icc (-1 : ℝ) 2}) :
    Continuous fun y : ℝ ↦ G (2 + y * I) := by
  simpa only [ofReal_ofNat] using continuous_comp_ofReal_add_mul_I (σ := 2) fun y ↦
    (hG (((2 : ℝ) : ℂ) + y * I) (by norm_num)).continuousAt

/-- A function analytic on the strip `-1 ≤ Re s ≤ 2` is continuous along its left edge, the
reflection of the right edge. -/
private theorem continuous_one_sub_two_add_mul_I {G : ℂ → ℂ}
    (hG : AnalyticOnNhd ℂ G {s | s.re ∈ Icc (-1 : ℝ) 2}) :
    Continuous fun y : ℝ ↦ G (1 - (2 + y * I)) :=
  continuous_iff_continuousAt.2 fun y ↦ ContinuousAt.comp (g := G)
    (f := fun y : ℝ ↦ 1 - (2 + y * I)) (hG _ (by norm_num)).continuousAt (by fun_prop)

/-- The functional equation `Λ'/Λ(s) = -Λ'/Λ(1 - s)` moves the edge `Re s = -1` to `Re s = 2`. -/
private theorem intervalIntegral_logDeriv_completedRiemannZeta_neg_one (G : ℂ → ℂ) (T : ℝ) :
    (∫ y in (-T)..T, logDeriv completedRiemannZeta ((-1 : ℝ) + y * I) * G ((-1 : ℝ) + y * I)) =
      -∫ y in (-T)..T, logDeriv completedRiemannZeta (2 + y * I) * G (1 - (2 + y * I)) := by
  have hneg := intervalIntegral.integral_comp_neg (a := -T) (b := T)
    (fun y : ℝ ↦ logDeriv completedRiemannZeta ((-1 : ℝ) + y * I) * G ((-1 : ℝ) + y * I))
  beta_reduce at hneg
  rw [neg_neg] at hneg
  rw [← hneg, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun y _ ↦ ?_
  have harg : (1 : ℂ) - (2 + y * I) = ((-1 : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I := by
    push_cast
    ring
  rw [← harg, logDeriv_completedRiemannZeta_one_sub (2 + y * I)]
  ring

/-- **The explicit formula at finite height.** Let `G` be analytic on the closed strip
`-1 ≤ Re s ≤ 2` and let `T > 0` be a height at which no zero of `Λ` lies. The residue theorem on
`[-1, 2] × [-T, T]`, with the left edge reflected to `Re s = 2` by the functional equation,
expresses the integral of `(Λ'/Λ)(s) (G(s) + G(1 - s))` along `Re s = 2`, `|Im s| ≤ T`, by the zeros
of height at most `T`, the poles `0, 1`, and the two horizontal edges. -/
theorem intervalIntegral_logDeriv_completedRiemannZeta_mul_add_one_sub {G : ℂ → ℂ}
    (hG : AnalyticOnNhd ℂ G {s | s.re ∈ Icc (-1 : ℝ) 2}) {T : ℝ} (hT : 0 < T)
    (hclear : ∀ z ∈ zetaZerosWithinHeight T, |z.im| < T) :
    (∫ y in (-T)..T, logDeriv completedRiemannZeta (2 + y * I) *
        (G (2 + y * I) + G (1 - (2 + y * I)))) =
      ((∫ x in (-1 : ℝ)..2, logDeriv completedRiemannZeta (x + T * I) * G (x + T * I)) -
        ∫ x in (-1 : ℝ)..2, logDeriv completedRiemannZeta (x + (-T : ℝ) * I) *
          G (x + (-T : ℝ) * I)) / I +
      2 * π * (∑ z ∈ zetaZerosWithinHeight T, (zetaZeroMult z : ℂ) * G z - G 0 - G 1) := by
  set f : ℂ → ℂ := fun s ↦ logDeriv completedRiemannZeta s * G s
  set Z := zetaZerosWithinHeight T
  have hP : ∀ p ∈ insert 0 (insert 1 Z), p ∈ Ioo (-1 : ℝ) 2 ×ℂ Ioo (-T) T := by
    intro p hp
    simp only [Finset.mem_insert] at hp
    rcases hp with rfl | rfl | hp
    · exact ⟨by norm_num, by simp [hT]⟩
    · exact ⟨by norm_num, by simp [hT]⟩
    · obtain ⟨hm, -⟩ := mem_zetaZerosWithinHeight.1 hp
      have hre := re_mem_Ioo_of_zetaZeroMult_ne_zero hm
      exact ⟨⟨by linarith [hre.1], by linarith [hre.2]⟩, abs_lt.1 (hclear p hp)⟩
  have han : ∀ s ∈ Icc (-1 : ℝ) 2 ×ℂ Icc (-T) T \ ↑(insert 0 (insert 1 Z)), AnalyticAt ℂ f s := by
    rintro s ⟨hs, hsP⟩
    simp only [Finset.coe_insert, mem_insert_iff, not_or, Finset.mem_coe] at hsP
    obtain ⟨h₀, h₁, hsZ⟩ := hsP
    refine analyticAt_logDeriv_completedRiemannZeta_mul (hG s hs.1) h₀ h₁ ?_
    by_contra hm
    exact hsZ (mem_zetaZerosWithinHeight.2 ⟨hm, abs_le.2 hs.2⟩)
  have hrect := intervalIntegral_vertical_eq_uShaped_add_two_pi_mul_sum_residue (σ₁ := -1)
    (σ₂ := 2) (by norm_num) (by linarith : -T ≤ T) hP (f := f)
    (fun s hs ↦ (han s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (han s ⟨⟨Ioo_subset_Icc_self hs.1.1, Ioo_subset_Icc_self hs.1.2⟩,
      hs.2⟩).differentiableAt.differentiableWithinAt)
  have hcont : Continuous fun y : ℝ ↦ logDeriv completedRiemannZeta (2 + y * I) := by
    simpa using continuous_logDeriv_completedRiemannZeta_add_mul_I (σ := 2) (by norm_num)
  have hi₁ : IntervalIntegrable (fun y : ℝ ↦ logDeriv completedRiemannZeta (2 + y * I) *
      G (2 + y * I)) volume (-T) T :=
    (hcont.mul (continuous_two_add_mul_I hG)).intervalIntegrable _ _
  have hi₂ : IntervalIntegrable (fun y : ℝ ↦ logDeriv completedRiemannZeta (2 + y * I) *
      G (1 - (2 + y * I))) volume (-T) T :=
    (hcont.mul (continuous_one_sub_two_add_mul_I hG)).intervalIntegrable _ _
  simp only [ofReal_ofNat] at hrect
  have hsplit : (∫ y in (-T)..T, logDeriv completedRiemannZeta (2 + y * I) *
        (G (2 + y * I) + G (1 - (2 + y * I)))) =
      (∫ y in (-T)..T, f (2 + y * I)) +
        ∫ y in (-T)..T, logDeriv completedRiemannZeta (2 + y * I) * G (1 - (2 + y * I)) := by
    simp only [mul_add]
    exact intervalIntegral.integral_add hi₁ hi₂
  rw [hsplit, hrect, intervalIntegral_logDeriv_completedRiemannZeta_neg_one,
    sum_residue_logDeriv_completedRiemannZeta_mul hG]
  ring

/-! ### The limit along safe heights -/

/-- On `Re s = 2`, `Λ'/Λ` splits as `ζ'/ζ + Γℝ'/Γℝ`. For `G` analytic on the strip `-1 ≤ Re s ≤ 2`
with `(1 + |Im s|)² ‖G s‖ ≤ CG` there, `G(s)` and `G(1 - s)` are integrable along that line, and so
is `(Λ'/Λ)(s) (G(s) + G(1 - s))`, whose integral splits accordingly. -/
private theorem integrable_logDeriv_completedRiemannZeta_mul_add_one_sub {G : ℂ → ℂ}
    (hG : AnalyticOnNhd ℂ G {s | s.re ∈ Icc (-1 : ℝ) 2}) {CG : ℝ}
    (hCG : ∀ s : ℂ, s.re ∈ Icc (-1 : ℝ) 2 → (1 + |s.im|) ^ 2 * ‖G s‖ ≤ CG) :
    (Integrable fun y : ℝ ↦ G (2 + y * I)) ∧ (Integrable fun y : ℝ ↦ G (1 - (2 + y * I))) ∧
    (Integrable fun y : ℝ ↦
      logDeriv completedRiemannZeta (2 + y * I) * (G (2 + y * I) + G (1 - (2 + y * I)))) ∧
    ∫ y : ℝ, logDeriv completedRiemannZeta (2 + y * I) * (G (2 + y * I) + G (1 - (2 + y * I))) =
      (∫ y : ℝ, logDeriv riemannZeta (2 + y * I) * G (2 + y * I)) +
        (∫ y : ℝ, logDeriv riemannZeta (2 + y * I) * G (1 - (2 + y * I))) +
        ∫ y : ℝ, logDeriv Gammaℝ (2 + y * I) * (G (2 + y * I) + G (1 - (2 + y * I))) := by
  have hb₁ (y : ℝ) : (1 + |y|) ^ 2 * ‖G (2 + y * I)‖ ≤ CG := by
    simpa using hCG (2 + y * I) (by norm_num)
  have hb₂ (y : ℝ) : (1 + |y|) ^ 2 * ‖G (1 - (2 + y * I))‖ ≤ CG := by
    simpa using hCG (1 - (2 + y * I)) (by norm_num)
  have hb (y : ℝ) : (1 + |y|) ^ 2 * ‖G (2 + y * I) + G (1 - (2 + y * I))‖ ≤ CG + CG := by
    nlinarith [norm_add_le (G (2 + y * I)) (G (1 - (2 + y * I))), hb₁ y, hb₂ y,
      sq_nonneg (1 + |y|)]
  have hm₁ := integrable_of_one_add_abs_sq_mul_norm_le
    (continuous_two_add_mul_I hG).aestronglyMeasurable (ae_of_all _ hb₁)
  have hm₂ := integrable_of_one_add_abs_sq_mul_norm_le
    (continuous_one_sub_two_add_mul_I hG).aestronglyMeasurable (ae_of_all _ hb₂)
  have hi₁ : Integrable fun y : ℝ ↦ logDeriv riemannZeta (2 + y * I) * G (2 + y * I) := by
    simpa only [ofReal_ofNat] using integrable_logDeriv_riemannZeta_add_mul_I_mul one_lt_two hm₁
  have hi₂ : Integrable fun y : ℝ ↦ logDeriv riemannZeta (2 + y * I) * G (1 - (2 + y * I)) := by
    simpa only [ofReal_ofNat] using integrable_logDeriv_riemannZeta_add_mul_I_mul one_lt_two hm₂
  have hiΓ : Integrable fun y : ℝ ↦
      logDeriv Gammaℝ (2 + y * I) * (G (2 + y * I) + G (1 - (2 + y * I))) := by
    simpa only [ofReal_ofNat, Pi.add_apply] using integrable_logDeriv_Gammaℝ_add_mul_I_mul two_pos
      (hm₁.add hm₂).aestronglyMeasurable (ae_of_all _ hb)
  have hi₁₂ : Integrable fun y : ℝ ↦ logDeriv riemannZeta (2 + y * I) * G (2 + y * I) +
      logDeriv riemannZeta (2 + y * I) * G (1 - (2 + y * I)) := hi₁.add hi₂
  have hsplit : (fun y : ℝ ↦ logDeriv completedRiemannZeta (2 + y * I) *
      (G (2 + y * I) + G (1 - (2 + y * I)))) = fun y : ℝ ↦
      (logDeriv riemannZeta (2 + y * I) * G (2 + y * I) +
        logDeriv riemannZeta (2 + y * I) * G (1 - (2 + y * I))) +
        logDeriv Gammaℝ (2 + y * I) * (G (2 + y * I) + G (1 - (2 + y * I))) :=
    funext fun y ↦ by
      have hs : 1 < (2 + y * I : ℂ).re := by simp
      rw [logDeriv_completedRiemannZeta_eq_riemannZeta_add_Gammaℝ
        (fun h ↦ by rw [h] at hs; norm_num at hs) (fun h ↦ by rw [h] at hs; norm_num at hs)
        (riemannZeta_ne_zero_of_one_lt_re hs)]
      ring
  refine ⟨hm₁, hm₂, by rw [hsplit]; exact hi₁₂.add hiΓ, ?_⟩
  rw [hsplit, integral_add hi₁₂ hiΓ, integral_add hi₁ hi₂]

/-- **The explicit formula for `Λ'/Λ` against a function analytic on a strip.** Let `G` be analytic
on the closed strip `-1 ≤ Re s ≤ 2` with `(1 + |Im s|)² ‖G s‖ ≤ C` there, and let `ρ ↦ m_ρ G(ρ)`
have sum `S`. Then the integral of `(Λ'/Λ)(2 + iy) (G(2 + iy) + G(-1 - iy))` over `y ∈ ℝ` is
`2π (S - G(0) - G(1))`. -/
theorem integral_logDeriv_completedRiemannZeta_mul_add_one_sub {G : ℂ → ℂ}
    (hG : AnalyticOnNhd ℂ G {s | s.re ∈ Icc (-1 : ℝ) 2}) {CG : ℝ}
    (hCG : ∀ s : ℂ, s.re ∈ Icc (-1 : ℝ) 2 → (1 + |s.im|) ^ 2 * ‖G s‖ ≤ CG)
    {S : ℂ} (hS : HasSum (fun ρ ↦ (zetaZeroMult ρ : ℂ) * G ρ) S) :
    ∫ y : ℝ, logDeriv completedRiemannZeta (2 + y * I) * (G (2 + y * I) + G (1 - (2 + y * I))) =
      2 * π * (S - G 0 - G 1) := by
  obtain ⟨-, -, hg, -⟩ := integrable_logDeriv_completedRiemannZeta_mul_add_one_sub hG hCG
  obtain ⟨C, hC0, hC⟩ := exists_safe_height_norm_logDeriv_completedRiemannZeta_le
  choose T' hT' hclear hbound using fun n : ℕ ↦
    hC (n + 2) (by linarith [n.cast_nonneg (α := ℝ)])
  have hCG0 : 0 ≤ CG := le_trans (by positivity) (hCG 0 (by norm_num))
  have hT'lo (n : ℕ) : (n : ℝ) + 2 ≤ T' n := (hT' n).1
  have hT'pos (n : ℕ) : 0 < T' n := by linarith [hT'lo n, n.cast_nonneg (α := ℝ)]
  have htop : Tendsto T' atTop atTop :=
    tendsto_atTop_mono hT'lo (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  -- Along each horizontal edge the integrand is `O(log² n / n)`, so the edge tends to `0`.
  have hedge (ε : ℕ → ℝ) (hε : ∀ n, ε n ∈ ({T' n, -T' n} : Set ℝ)) :
      Tendsto (fun n ↦ ∫ x in (-1 : ℝ)..2,
        logDeriv completedRiemannZeta (x + ε n * I) * G (x + ε n * I)) atTop (𝓝 0) := by
    refine TauCeti.intervalIntegral.tendsto_integral_nhds_zero_of_ae_norm_le
      (B := fun n : ℕ ↦ C * CG * (Real.log ((n : ℝ) + 4) ^ 2 / ((n : ℝ) + 3)))
      (by simpa using ((Real.tendsto_pow_log_add_div_add_atTop 4 3 2).comp
        tendsto_natCast_atTop_atTop).const_mul (C * CG))
      (Eventually.of_forall fun n ↦ ae_of_all _ fun x hx ↦ ?_)
    have hx' : x ∈ Icc (-1 : ℝ) 2 := Ioc_subset_Icc_self (by rwa [uIoc_of_le (by norm_num)] at hx)
    have habs : |ε n| = T' n := by
      rcases hε n with h | (h : ε n = -T' n) <;> simp [h, abs_of_pos (hT'pos n)]
    have hden : (n : ℝ) + 3 ≤ (1 + T' n) ^ 2 := by nlinarith [hT'lo n]
    refine (norm_mul_le_of_le (hbound n x hx' (ε n) (hε n))
      ((le_div_iff₀' (by positivity)).2 (hCG _ (by simpa using hx')))).trans ?_
    rw [show ((x : ℂ) + ε n * I).im = ε n by simp, habs, show (n : ℝ) + 2 + 2 = n + 4 by ring]
    calc C * Real.log ((n : ℝ) + 4) ^ 2 * (CG / (1 + T' n) ^ 2) ≤
          C * Real.log ((n : ℝ) + 4) ^ 2 * (CG / ((n : ℝ) + 3)) := by gcongr
      _ = _ := by ring
  have hH : Tendsto (fun n : ℕ ↦
      ((∫ x in (-1 : ℝ)..2, logDeriv completedRiemannZeta (x + T' n * I) * G (x + T' n * I)) -
        ∫ x in (-1 : ℝ)..2, logDeriv completedRiemannZeta (x + (-T' n : ℝ) * I) *
          G (x + (-T' n : ℝ) * I)) / I) atTop (𝓝 0) := by
    simpa using ((hedge T' fun n ↦ by simp).sub
      (hedge (fun n ↦ -T' n) fun n ↦ by simp)).div_const I
  have hZ : Tendsto (fun n ↦ ∑ z ∈ zetaZerosWithinHeight (T' n), (zetaZeroMult z : ℂ) * G z)
      atTop (𝓝 S) := by
    have h := tendsto_sum_zetaZerosWithinHeight_of_hasSum (f := G)
      (by simpa only [nsmul_eq_mul] using hS)
    simpa only [nsmul_eq_mul, Function.comp_def] using h.comp htop
  have hA : Tendsto (fun n ↦ ∫ y in (-T' n)..T' n,
      logDeriv completedRiemannZeta (2 + y * I) * (G (2 + y * I) + G (1 - (2 + y * I))))
      atTop (𝓝 (∫ y : ℝ, logDeriv completedRiemannZeta (2 + y * I) *
        (G (2 + y * I) + G (1 - (2 + y * I))))) :=
    intervalIntegral_tendsto_integral hg (tendsto_neg_atTop_atBot.comp htop) htop
  have hB := hH.add (((hZ.sub_const (G 0)).sub_const (G 1)).const_mul (2 * π : ℂ))
  rw [zero_add] at hB
  exact tendsto_nhds_unique hA (hB.congr fun n ↦
    (intervalIntegral_logDeriv_completedRiemannZeta_mul_add_one_sub hG (hT'pos n)
      (hclear n)).symm)

/-! ### Weil's explicit formula -/

/-- **Weil's explicit formula under a decay hypothesis.** Let `φ` be continuous on `(0, ∞)` with
compact support there, and let `Φ = mellin φ` satisfy `(1 + |Im s|)² ‖Φ s‖ ≤ C` on the strip
`-1 ≤ Re s ≤ 2`. Then the family `ρ ↦ m_ρ Φ(ρ)` over the zeros of the completed zeta function,
counted with multiplicity `m_ρ = zetaZeroMult ρ`, is summable, and
`∑_ρ m_ρ Φ(ρ) = Φ(0) + Φ(1) + (2π)⁻¹ ∫ (Γℝ'/Γℝ)(2 + it) (Φ(2 + it) + Φ(-1 - it)) dt
  - ∑_n Λ(n) (φ(n) + φ(1/n)/n)`.
Functions of class `C²` on `(0, ∞)` satisfy the decay hypothesis
(`riemannZeta_weilExplicitFormula`), and so do continuous kernels with corners whose Mellin
transforms decay quadratically. -/
theorem riemannZeta_weilExplicitFormula_of_one_add_abs_im_sq_mul_norm_le {φ : ℝ → ℂ}
    (hφ : ContinuousOn φ (Ioi 0)) (hc : IsCompact (tsupport φ ∩ Ioi 0)) {CG : ℝ}
    (hCG : ∀ s : ℂ, s.re ∈ Icc (-1 : ℝ) 2 → (1 + |s.im|) ^ 2 * ‖mellin φ s‖ ≤ CG) :
    Summable (fun ρ : ℂ ↦ (zetaZeroMult ρ : ℂ) * mellin φ ρ) ∧
      ∑' ρ : ℂ, (zetaZeroMult ρ : ℂ) * mellin φ ρ =
        mellin φ 0 + mellin φ 1 +
          (2 * π : ℂ)⁻¹ * (∫ t : ℝ, logDeriv Gammaℝ (2 + t * I) *
            (mellin φ (2 + t * I) + mellin φ (1 - (2 + t * I)))) -
          ∑' n : ℕ, (Λ n : ℂ) * (φ n + φ (n : ℝ)⁻¹ / n) := by
  have hsum : Summable fun ρ : ℂ ↦ (zetaZeroMult ρ : ℂ) * mellin φ ρ := by
    simpa only [nsmul_eq_mul] using summable_zetaZeroMult_smul_of_one_add_abs_im_sq_mul_norm_le
      fun s hs ↦ hCG s (by
        obtain ⟨h0, h1⟩ := re_mem_Ioo_of_zetaZeroMult_ne_zero hs
        exact ⟨by linarith, by linarith⟩)
  refine ⟨hsum, ?_⟩
  have hG : AnalyticOnNhd ℂ (mellin φ) {s | s.re ∈ Icc (-1 : ℝ) 2} := fun s _ ↦
    hc.differentiable_mellin_of_tsupport_inter_Ioi.analyticAt s
  obtain ⟨hm₁, hm₂, -, hsplit⟩ := integrable_logDeriv_completedRiemannZeta_mul_add_one_sub hG hCG
  -- The contour argument and the prime side.
  have hΛ := integral_logDeriv_completedRiemannZeta_mul_add_one_sub hG hCG hsum.hasSum
  rw [hsplit] at hΛ
  have h' := congrArg ((2 * π : ℂ)⁻¹ * ·) hΛ
  simp only [← mul_assoc, inv_mul_cancel₀ (by simp [Real.pi_ne_zero] : (2 * π : ℂ) ≠ 0),
    one_mul] at h'
  have hmc :=
    (hφ.locallyIntegrableOn measurableSet_Ioi).mellinConvergent_of_isCompact_tsupport_inter_Ioi hc
  have hpos (n : ℕ) (hn : Λ n ≠ 0) : (0 : ℝ) < n :=
    Nat.cast_pos.2 (Nat.pos_of_ne_zero (by rintro rfl; simp at hn))
  have hP := hasSum_vonMangoldt_mul_add_inv_div (c := 2) one_lt_two (hmc _) (hmc _)
    (by simpa only [ofReal_ofNat] using hm₁) (by simpa only [ofReal_ofNat] using hm₂)
    (fun n hn ↦ hφ.continuousAt (Ioi_mem_nhds (hpos n hn)))
    (fun n hn ↦ hφ.continuousAt (Ioi_mem_nhds (inv_pos.2 (hpos n hn))))
  simp only [ofReal_ofNat] at hP
  rw [hP.tsum_eq]
  linear_combination -h'

/-- **Weil's explicit formula for the Riemann zeta function.** Let `φ` be of class `C²` on
`(0, ∞)` with compact support there, and let `Φ = mellin φ`. Then the family `ρ ↦ m_ρ Φ(ρ)` over
the zeros of the completed zeta function, counted with multiplicity `m_ρ = zetaZeroMult ρ`, is
summable, and
`∑_ρ m_ρ Φ(ρ) = Φ(0) + Φ(1) + (2π)⁻¹ ∫ (Γℝ'/Γℝ)(2 + it) (Φ(2 + it) + Φ(-1 - it)) dt
  - ∑_n Λ(n) (φ(n) + φ(1/n)/n)`.
Here `m_ρ` is the order of vanishing of `completedRiemannZeta` at `ρ` (`zetaZeroMult_def`). Smooth
functions with compact support in `(0, ∞)` satisfy the hypotheses. -/
theorem riemannZeta_weilExplicitFormula {φ : ℝ → ℂ} (hφ : ContDiffOn ℝ 2 φ (Ioi 0))
    (hc : IsCompact (tsupport φ ∩ Ioi 0)) :
    Summable (fun ρ : ℂ ↦ (zetaZeroMult ρ : ℂ) * mellin φ ρ) ∧
      ∑' ρ : ℂ, (zetaZeroMult ρ : ℂ) * mellin φ ρ =
        mellin φ 0 + mellin φ 1 +
          (2 * π : ℂ)⁻¹ * (∫ t : ℝ, logDeriv Gammaℝ (2 + t * I) *
            (mellin φ (2 + t * I) + mellin φ (1 - (2 + t * I)))) -
          ∑' n : ℕ, (Λ n : ℂ) * (φ n + φ (n : ℝ)⁻¹ / n) := by
  obtain ⟨CG, -, hCG⟩ := exists_one_add_abs_im_pow_mul_norm_mellin_le (N := 2) hφ hc
    (isCompact_Icc (a := (-1 : ℝ)) (b := 2))
  exact riemannZeta_weilExplicitFormula_of_one_add_abs_im_sq_mul_norm_le hφ.continuousOn hc hCG

/-- Weil's explicit formula on the critical line for a test vanishing on the positive ray off
`[1/2, 2]` whose Mellin transform decays quadratically on `-1 ≤ Re s ≤ 2`: the family over the
zeros is summable, and its sum is given without a prime term. Both statements depend only on the
transform, so even the values of the test at `1/2` and `2` are immaterial. -/
theorem riemannZeta_weilExplicitFormula_of_support_inter_Ioi_subset_Icc {φ : ℝ → ℂ}
    (hs : Function.support φ ∩ Ioi 0 ⊆ Icc (1 / 2) 2) {B : ℝ}
    (hB : ∀ s : ℂ, s.re ∈ Icc (-1 : ℝ) 2 → (1 + |s.im|) ^ 2 * ‖mellin φ s‖ ≤ B) :
    Summable (fun ρ : ℂ ↦ (zetaZeroMult ρ : ℂ) * mellin φ ρ) ∧
      ∑' ρ : ℂ, (zetaZeroMult ρ : ℂ) * mellin φ ρ =
        mellin φ 0 + mellin φ 1 + (2 * π : ℂ)⁻¹ *
          ∫ v : ℝ, (weilArchimedeanWeight v : ℂ) * mellin φ (1 / 2 + v * I) := by
  rcases eq_or_ne (mellin φ) 0 with hz | hz
  · simp [hz]
  obtain ⟨s₀, hs₀⟩ := Function.ne_iff.mp hz
  have hm₀ : MellinConvergent φ s₀ := Integrable.of_integral_ne_zero hs₀
  have hm := hm₀.of_support_inter_Ioi_subset_Icc one_half_pos hs
  have hc := isCompact_tsupport_inter_Ioi_of_support_inter_Ioi_subset_Icc one_half_pos hs
  have hd := hc.differentiable_mellin_of_tsupport_inter_Ioi
  have hv : VerticalIntegrable (mellin φ) 0 :=
    integrable_of_one_add_abs_sq_mul_norm_le
      (hd.continuous.comp (by fun_prop)).aestronglyMeasurable
      (B := B) (ae_of_all _ fun v ↦ by simpa using hB (v * I) (by norm_num))
  -- Only the continuous representative enters the prime sum.
  obtain ⟨ψ, hψ, hsψ, hae⟩ := (hm (0 : ℝ))
    |>.exists_continuousOn_ae_eq_of_support_inter_Ioi_subset hv isClosed_Icc hs
  rw [interior_Icc] at hsψ
  have he : mellin ψ = mellin φ := funext fun s ↦
    ((hasMellin_congr_ae hae (s := s) (m := mellin φ s)).mpr ⟨hm s, rfl⟩).2
  have hcψ := isCompact_tsupport_inter_Ioi_of_support_inter_Ioi_subset_Icc one_half_pos
    (hsψ.trans Ioo_subset_Icc_self)
  have hW := riemannZeta_weilExplicitFormula_of_one_add_abs_im_sq_mul_norm_le hψ hcψ
    (CG := B) (by rwa [he])
  have hp : (∑' n : ℕ, (Λ n : ℂ) * (ψ n + ψ (n : ℝ)⁻¹ / n)) = 0 := by
    refine (tsum_congr (g := fun _ ↦ (0 : ℂ)) fun n ↦ ?_).trans tsum_zero
    by_cases hn : Λ n = 0
    · simp [hn]
    have hn₂ : (2 : ℝ) ≤ n := by exact_mod_cast (vonMangoldt_ne_zero_iff.mp hn).two_le
    have hn₀ := two_pos.trans_le hn₂
    have hi : (n : ℝ)⁻¹ ≤ 1 / 2 := by simpa [one_div] using inv_anti₀ two_pos hn₂
    have h₁ : ψ n = 0 := Function.notMem_support.mp fun h ↦
      hn₂.not_gt (hsψ ⟨h, hn₀⟩).2
    have h₂ : ψ (n : ℝ)⁻¹ = 0 := Function.notMem_support.mp fun h ↦
      hi.not_gt (hsψ ⟨h, inv_pos.mpr hn₀⟩).1
    simp [h₁, h₂]
  have hleft : (1 : ℝ) - 2 = -1 := by norm_num
  have hshift := integral_logDeriv_Gammaℝ_mul_add_one_sub_eq_integral_weilArchimedeanWeight_mul
    (H := mellin φ) (c := 2) (by norm_num)
    hd.continuous.continuousOn hd.differentiableOn (B := B) (by rwa [hleft])
  rw [he, hp, sub_zero] at hW
  refine ⟨hW.1, hW.2.trans ?_⟩
  simpa only [ofReal_ofNat] using congrArg
    (fun z ↦ mellin φ 0 + mellin φ 1 + (2 * π : ℂ)⁻¹ * z) hshift

end TauCeti.LFunctions

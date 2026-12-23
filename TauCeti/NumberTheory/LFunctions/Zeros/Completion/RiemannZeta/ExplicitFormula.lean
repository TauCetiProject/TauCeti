/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.MellinInversion
public import Mathlib.NumberTheory.LSeries.Dirichlet
public import TauCeti.NumberTheory.LFunctions.Zeros.Completion.RiemannZeta.Multiplicity
import TauCeti.Analysis.Contour.Residue.LogDeriv
import TauCeti.Analysis.Contour.Residue.Rectangle
import TauCeti.Analysis.MellinTransform.Decay
import TauCeti.Analysis.SpecialFunctions.Gamma.LogDeriv.Bound
import TauCeti.Analysis.SpecialFunctions.Integrability.LogQuadraticDecay
import TauCeti.Analysis.SpecialFunctions.Log.Bounds
import TauCeti.Analysis.SpecialFunctions.Log.TwoAdd
import TauCeti.NumberTheory.LSeries.RiemannZeta.FunctionalEquation
import TauCeti.NumberTheory.LSeries.RiemannZeta.LogDeriv.Basic
import TauCeti.NumberTheory.LSeries.RiemannZeta.LogDeriv.Window
import TauCeti.NumberTheory.LSeries.SmoothedSum.Basic

/-!
# Weil's explicit formula for the Riemann zeta function

Let `φ` be of class `C²` on `(0, ∞)` with compact support there, and let `Φ = mellin φ` be its
Mellin transform. Weil's explicit formula expresses the sum of `Φ` over the nontrivial zeros
`ρ` of `ζ`, counted with their multiplicities `m_ρ`, by the values of `φ` at the prime powers:
`∑_ρ m_ρ Φ(ρ) = Φ(0) + Φ(1) + A(φ) - ∑_n Λ(n) (φ(n) + φ(1/n)/n)`, where
`A(φ) = (2π)⁻¹ ∫ (Γℝ'/Γℝ)(2 + it) (Φ(2 + it) + Φ(-1 - it)) dt` is the archimedean term and `Λ`
is the von Mangoldt function. The family `ρ ↦ m_ρ Φ(ρ)` is absolutely summable, so the zero side
is an unconditional sum.

This is the identity through which Weil's quadratic form
(`TauCeti.LFunctions.weilForm`, a sum over the zeros of the Mellin transform of an
autocorrelation) is compared with the primes, for instance in Yoshida's local positivity.

## Main results

* `TauCeti.LFunctions.summable_zetaZeroMult_mul_mellin`: the zero side converges absolutely.
* `TauCeti.LFunctions.riemannZeta_weilExplicitFormula`: Weil's explicit formula.

## Proof

The logarithmic derivative `Λ'/Λ` of the completed zeta function `Λ = completedRiemannZeta` has
simple poles with residue `-1` at `0` and `1`, residue `m_ρ` at each zero `ρ`, and no other
poles; `Φ` is entire. The residue theorem on the rectangle `[-1, 2] × [-T, T]` therefore gives
`∑_{|Im ρ| < T} m_ρ Φ(ρ) - Φ(0) - Φ(1)` in terms of its four edges. The functional equation
`Λ'/Λ(1 - s) = -Λ'/Λ(s)` reflects the left edge onto the line `Re s = 2`, with `Φ(1 - s)` in
place of `Φ(s)`. Along heights `T` at which `ζ'/ζ` is `O(log² T)` on the whole horizontal
segment (`TauCeti.riemannZeta_safe_height`), the horizontal edges tend to `0`, because `Φ`
decays like `|Im s|⁻²` on vertical strips. On `Re s = 2`, `Λ'/Λ = Γℝ'/Γℝ + ζ'/ζ`, and the
Dirichlet series `-ζ'/ζ = ∑ Λ(n) n⁻ˢ` together with Mellin inversion for `φ` and for
`y ↦ φ(1/y)/y`, whose Mellin transform is `Φ(1 - s)`, gives the prime side
(`TauCeti.hasSum_vonMangoldt_mul_of_mellinConvergent`).

## References

* S. Lang, *Algebraic Number Theory*, 2nd ed., GTM 110, Chapter XVII, §3, Theorem 3.1.
* H. Davenport, *Multiplicative Number Theory*, 3rd ed., §17, for the contour at well-chosen
  heights.
-/

public section

open ArithmeticFunction Complex Filter MeasureTheory Set
open scoped Real Topology

namespace TauCeti.LFunctions

open Contour

/-! ### The zero side -/

/-- For `φ` of class `C²` on `(0, ∞)` with compact support there, and `Φ = mellin φ`, the family
`ρ ↦ m_ρ Φ(ρ)` over the zeros of the completed Riemann zeta function is summable. -/
theorem summable_zetaZeroMult_mul_mellin {φ : ℝ → ℂ} (hφ : ContDiffOn ℝ 2 φ (Ioi 0))
    (hc : IsCompact (tsupport φ ∩ Ioi 0)) :
    Summable fun ρ : ℂ ↦ (zetaZeroMult ρ : ℂ) * mellin φ ρ := by
  obtain ⟨C, -, hC⟩ := exists_one_add_abs_im_pow_mul_norm_mellin_le (N := 2) hφ hc
    (isCompact_Icc (a := (0 : ℝ)) (b := 1))
  simpa only [nsmul_eq_mul] using summable_zetaZeroMult_smul_of_one_add_abs_im_sq_mul_norm_le
    fun s hs ↦ hC s ⟨hs.1.le, hs.2.le⟩

/-! ### The logarithmic derivative of the completed zeta function -/

/-- Off the poles and zeros of `Λ`, the product `(Λ'/Λ) G` with an entire `G` is analytic. -/
private theorem analyticAt_logDeriv_completedRiemannZeta_mul {G : ℂ → ℂ}
    (hG : Differentiable ℂ G) {s : ℂ} (h₀ : s ≠ 0) (h₁ : s ≠ 1) (hs : zetaZeroMult s = 0) :
    AnalyticAt ℂ (fun z ↦ logDeriv completedRiemannZeta z * G z) s :=
  ((analyticAt_completedRiemannZeta h₀ h₁).logDeriv
    fun hΛ ↦ zetaZeroMult_ne_zero_iff_completedRiemannZeta_eq_zero.2 hΛ hs).mul
      (hG.analyticAt s)

/-- The residue of `(Λ'/Λ) G`, for `G` entire, is the order of `Λ` times the value of `G`. -/
private theorem residue_logDeriv_completedRiemannZeta_mul {G : ℂ → ℂ} (hG : Differentiable ℂ G)
    {z : ℂ} {n : ℤ} (hn : meromorphicOrderAt completedRiemannZeta z = n) :
    residue (fun s ↦ logDeriv completedRiemannZeta s * G s) z = n * G z := by
  have hΛ := meromorphic_completedRiemannZeta z
  rw [residue_mul_of_neg_one_le hΛ.logDeriv (neg_one_le_meromorphicOrderAt_logDeriv hΛ)
    (hG.analyticAt z), residue_logDeriv_eq_meromorphicOrderAt hΛ hn]

/-! ### The rectangle -/

/-- The residues of `(Λ'/Λ) G` at `0`, `1` and the zeros of height at most `T`. -/
private theorem sum_residue_logDeriv_completedRiemannZeta_mul {G : ℂ → ℂ}
    (hG : Differentiable ℂ G) (T : ℝ) :
    ∑ p ∈ insert 0 (insert 1 (zetaZerosWithinHeight T)),
        residue (fun s ↦ logDeriv completedRiemannZeta s * G s) p =
      ∑ z ∈ zetaZerosWithinHeight T, (zetaZeroMult z : ℂ) * G z - G 0 - G 1 := by
  have h0Z : (0 : ℂ) ∉ zetaZerosWithinHeight T := by simp
  have h1Z : (1 : ℂ) ∉ zetaZerosWithinHeight T := by simp
  rw [Finset.sum_insert (by simp [h0Z]), Finset.sum_insert h1Z,
    residue_logDeriv_completedRiemannZeta_mul hG meromorphicOrderAt_completedRiemannZeta_zero,
    residue_logDeriv_completedRiemannZeta_mul hG meromorphicOrderAt_completedRiemannZeta_one]
  rw [Finset.sum_congr rfl fun z hz ↦ residue_logDeriv_completedRiemannZeta_mul hG
    (meromorphicOrderAt_completedRiemannZeta_eq_zetaZeroMult
      (fun h ↦ h0Z (h ▸ hz)) (fun h ↦ h1Z (h ▸ hz)))]
  push_cast
  ring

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

/-- **The explicit formula at finite height.** Let `G` be entire and let `T > 0` be a height at
which no zero of `Λ` lies. The residue theorem on `[-1, 2] × [-T, T]`, with the left edge reflected
to `Re s = 2` by the functional equation, expresses the integral of `(Λ'/Λ)(s) (G(s) + G(1 - s))`
along `Re s = 2`, `|Im s| ≤ T`, by the zeros of height at most `T`, the poles `0, 1`, and the two
horizontal edges. -/
private theorem intervalIntegral_logDeriv_completedRiemannZeta_mul_add_one_sub {G : ℂ → ℂ}
    (hG : Differentiable ℂ G) {T : ℝ} (hT : 0 < T)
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
    refine analyticAt_logDeriv_completedRiemannZeta_mul hG h₀ h₁ ?_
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
    (hcont.mul (hG.continuous.comp (f := fun y : ℝ ↦ 2 + y * I) (by fun_prop))).intervalIntegrable
      _ _
  have hi₂ : IntervalIntegrable (fun y : ℝ ↦ logDeriv completedRiemannZeta (2 + y * I) *
      G (1 - (2 + y * I))) volume (-T) T :=
    (hcont.mul (hG.continuous.comp (f := fun y : ℝ ↦ 1 - (2 + y * I))
      (by fun_prop))).intervalIntegrable _ _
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

/-! ### The horizontal edges -/

/-- **Safe heights, right half.** There is a constant `C` such that every `T ≥ 2` has a height
`T' ∈ [T, T + 1]` at which no zero of `Λ` lies and `‖Λ'/Λ(σ ± iT')‖ ≤ C log² (T + 2)` for every
`σ ∈ [1/2, 2]`. -/
private theorem exists_safe_height_norm_logDeriv_completedRiemannZeta_le_of_half_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 2 ≤ T → ∃ T' ∈ Icc T (T + 1),
      (∀ z ∈ zetaZerosWithinHeight T', |z.im| < T') ∧
      ∀ x ∈ Icc (1 / 2 : ℝ) 2, ∀ ε ∈ ({T', -T'} : Set ℝ),
        ‖logDeriv completedRiemannZeta (x + ε * I)‖ ≤ C * Real.log (T + 2) ^ 2 := by
  obtain ⟨Cζ, hCζ⟩ := riemannZeta_safe_height
  obtain ⟨CΓ, hCΓ, hΓ⟩ := exists_norm_logDeriv_completedRiemannZeta_le (a := 1 / 2) (b := 2)
    one_half_pos
  refine ⟨|Cζ| + 2 * CΓ, by positivity, fun T hT ↦ ?_⟩
  obtain ⟨T', hT', hsafe⟩ := hCζ T hT
  have hsafe' (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 2) (ε : ℝ) (hε : ε ∈ ({T', -T'} : Set ℝ)) :
      riemannZeta (x + ε * I) ≠ 0 ∧
        ‖deriv riemannZeta (x + ε * I) / riemannZeta (x + ε * I)‖ ≤
          Cζ * Real.log (T + 2) ^ 2 := by
    refine hsafe x hx.1 hx.2 _ ?_
    rcases (show ε = T' ∨ ε = -T' by simpa using hε) with h | h <;> rw [h]
    · exact Or.inl rfl
    · exact Or.inr (Set.mem_singleton_iff.2 (by push_cast; ring))
  refine ⟨T', hT', fun z hz ↦ ?_, fun x hx ε hε ↦ ?_⟩
  · -- No zero lies on the horizontal segments.
    obtain ⟨hm, hle⟩ := mem_zetaZerosWithinHeight.1 hz
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    obtain ⟨h0, h1⟩ := re_mem_Ioo_of_zetaZeroMult_ne_zero hm
    have hε : z.im ∈ ({T', -T'} : Set ℝ) := (abs_eq (by linarith [hT'.1])).1 heq
    have hζ := (hsafe' z.re ⟨by linarith, by linarith⟩ z.im hε).1
    rw [re_add_im] at hζ
    exact hζ (zetaZeroMult_ne_zero_iff_riemannZeta_eq_zero.1 hm).1
  obtain ⟨-, hζb⟩ := hsafe' x ⟨by linarith [hx.1], hx.2⟩ ε hε
  have him : ((x : ℂ) + ε * I).im = ε := by simp
  have habs : |ε| = T' := by
    rcases (show ε = T' ∨ ε = -T' by simpa using hε) with h | h <;>
      simp [h, abs_of_nonneg (by linarith [hT'.1] : (0 : ℝ) ≤ T')]
  have hL : 1 ≤ Real.log (T + 2) := (Real.one_lt_log_of_three_le (by linarith)).le
  have hlog : Real.log (|ε| + 2) ≤ 2 * Real.log (T + 2) :=
    Real.log_add_two_le_two_mul_log_add_two (by linarith) (abs_nonneg ε)
      (by rw [habs]; linarith [hT'.2])
  have hb := hΓ ((x : ℂ) + ε * I) (by simpa using hx)
  rw [him] at hb
  rw [← logDeriv_apply] at hζb
  have hLL : Real.log (T + 2) ≤ Real.log (T + 2) ^ 2 := by nlinarith
  nlinarith [hζb.trans (mul_le_mul_of_nonneg_right (le_abs_self Cζ) (by positivity)),
    mul_le_mul_of_nonneg_left hlog hCΓ.le, mul_le_mul_of_nonneg_left hLL hCΓ.le]

/-- **Safe heights for the completed zeta function.** There is a constant `C` such that every
`T ≥ 2` has a height `T' ∈ [T, T + 1]` at which no zero of `Λ` lies and
`‖Λ'/Λ(σ ± iT')‖ ≤ C log² (T + 2)` for every `σ ∈ [-1, 2]`. -/
private theorem exists_safe_height_norm_logDeriv_completedRiemannZeta_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 2 ≤ T → ∃ T' ∈ Icc T (T + 1),
      (∀ z ∈ zetaZerosWithinHeight T', |z.im| < T') ∧
      ∀ x ∈ Icc (-1 : ℝ) 2, ∀ ε ∈ ({T', -T'} : Set ℝ),
        ‖logDeriv completedRiemannZeta (x + ε * I)‖ ≤ C * Real.log (T + 2) ^ 2 := by
  obtain ⟨C, hC, hright⟩ := exists_safe_height_norm_logDeriv_completedRiemannZeta_le_of_half_le
  refine ⟨C, hC, fun T hT ↦ ?_⟩
  obtain ⟨T', hT', hclear, hb⟩ := hright T hT
  refine ⟨T', hT', hclear, fun x hx ε hε ↦ ?_⟩
  rcases le_or_gt (1 / 2) x with hx' | hx'
  · exact hb x ⟨hx', hx.2⟩ ε hε
  -- To the left of the critical line, reflect by the functional equation.
  have h := logDeriv_completedRiemannZeta_one_sub (x + ε * I)
  have harg : (1 : ℂ) - (x + ε * I) = ((1 - x : ℝ) : ℂ) + ((-ε : ℝ) : ℂ) * I := by
    push_cast
    ring
  rw [harg] at h
  have hε' : -ε ∈ ({T', -T'} : Set ℝ) := by
    rcases (show ε = T' ∨ ε = -T' by simpa using hε) with h | h <;> simp [h]
  rw [← norm_neg, ← h]
  exact hb (1 - x) ⟨by linarith, by linarith [hx.1]⟩ (-ε) hε'

/-! ### The limit along safe heights -/

/-- The horizontal edges at the heights `T' ∈ [n + 2, n + 3]` are `O(log² n / n)`, which tends
to `0`. -/
private theorem tendsto_log_add_four_sq_div_add_three :
    Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) + 4) ^ 2 / ((n : ℝ) + 3)) atTop (𝓝 0) := by
  refine ((Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 2 one_ne_zero).comp
    (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (4 : ℝ))))).congr
    fun n ↦ ?_
  simp only [Function.comp_apply]
  congr 1
  ring

/-- A horizontal edge `[-1, 2] + iε` along which `‖Λ'/Λ‖ ≤ A` contributes at most
`3 A C / (1 + |ε|)²` against `G` with `(1 + |Im s|)² ‖G s‖ ≤ C`. -/
private theorem norm_intervalIntegral_horizontal_le {G : ℂ → ℂ} {CG : ℝ}
    (hCG : ∀ s : ℂ, s.re ∈ Icc (-1 : ℝ) 2 → (1 + |s.im|) ^ 2 * ‖G s‖ ≤ CG) {ε A : ℝ}
    (hA : ∀ x ∈ Icc (-1 : ℝ) 2, ‖logDeriv completedRiemannZeta (x + ε * I)‖ ≤ A) :
    ‖∫ x in (-1 : ℝ)..2, logDeriv completedRiemannZeta (x + ε * I) * G (x + ε * I)‖ ≤
      A * (CG / (1 + |ε|) ^ 2) * 3 := by
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := A * (CG / (1 + |ε|) ^ 2))
    fun x hx ↦ ?_).trans (le_of_eq (by norm_num))
  have hx' : x ∈ Icc (-1 : ℝ) 2 := by
    have := Set.uIoc_subset_uIcc hx
    rwa [Set.uIcc_of_le (by norm_num)] at this
  have hGx : ‖G (x + ε * I)‖ ≤ CG / (1 + |ε|) ^ 2 := by
    rw [le_div_iff₀ (by positivity), mul_comm]
    simpa using hCG (x + ε * I) (by simpa using hx')
  rw [norm_mul]
  exact mul_le_mul (hA x hx') hGx (norm_nonneg _) ((norm_nonneg _).trans (hA x hx'))

/-- **The explicit formula for `Λ'/Λ` against an entire function.** Let `G` be entire with
`(1 + |Im s|)² ‖G s‖ ≤ C` on the strip `-1 ≤ Re s ≤ 2`, and let `ρ ↦ m_ρ G(ρ)` have sum `S`. If
`y ↦ (Λ'/Λ)(2 + iy) (G(2 + iy) + G(-1 - iy))` is integrable, its integral is
`2π (S - G(0) - G(1))`. -/
private theorem integral_logDeriv_completedRiemannZeta_mul_add_one_sub {G : ℂ → ℂ}
    (hG : Differentiable ℂ G) {CG : ℝ}
    (hCG : ∀ s : ℂ, s.re ∈ Icc (-1 : ℝ) 2 → (1 + |s.im|) ^ 2 * ‖G s‖ ≤ CG)
    {S : ℂ} (hS : HasSum (fun ρ ↦ (zetaZeroMult ρ : ℂ) * G ρ) S)
    (hg : Integrable fun y : ℝ ↦
      logDeriv completedRiemannZeta (2 + y * I) * (G (2 + y * I) + G (1 - (2 + y * I)))) :
    ∫ y : ℝ, logDeriv completedRiemannZeta (2 + y * I) * (G (2 + y * I) + G (1 - (2 + y * I))) =
      2 * π * (S - G 0 - G 1) := by
  obtain ⟨C, hC0, hC⟩ := exists_safe_height_norm_logDeriv_completedRiemannZeta_le
  choose T' hT' hclear hbound using fun n : ℕ ↦
    hC (n + 2) (by linarith [n.cast_nonneg (α := ℝ)])
  have hCG0 : 0 ≤ CG := (by positivity : 0 ≤ (1 + |(0 : ℂ).im|) ^ 2 * ‖G 0‖).trans
    (hCG 0 (by norm_num))
  have hT'lo (n : ℕ) : (n : ℝ) + 2 ≤ T' n := (hT' n).1
  have hT'pos (n : ℕ) : 0 < T' n := by linarith [hT'lo n, n.cast_nonneg (α := ℝ)]
  have htop : Tendsto T' atTop atTop :=
    tendsto_atTop_mono hT'lo (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  -- Each horizontal edge is `O(log² n / n)`.
  have hedge (n : ℕ) (ε : ℝ) (hε : ε ∈ ({T' n, -T' n} : Set ℝ)) :
      ‖∫ x in (-1 : ℝ)..2, logDeriv completedRiemannZeta (x + ε * I) * G (x + ε * I)‖ ≤
        C * CG * (Real.log ((n : ℝ) + 4) ^ 2 / ((n : ℝ) + 3)) * 3 := by
    have habs : |ε| = T' n := by
      rcases (show ε = T' n ∨ ε = -T' n by simpa using hε) with h | h <;>
        simp [h, abs_of_pos (hT'pos n)]
    have hden : (n : ℝ) + 3 ≤ (1 + T' n) ^ 2 := by nlinarith [hT'lo n]
    refine (norm_intervalIntegral_horizontal_le hCG fun x hx ↦ hbound n x hx ε hε).trans ?_
    rw [habs, show (n : ℝ) + 2 + 2 = n + 4 by ring]
    calc C * Real.log ((n : ℝ) + 4) ^ 2 * (CG / (1 + T' n) ^ 2) * 3 ≤
          C * Real.log ((n : ℝ) + 4) ^ 2 * (CG / ((n : ℝ) + 3)) * 3 := by
          gcongr
      _ = _ := by ring
  have hH : Tendsto (fun n : ℕ ↦
      ((∫ x in (-1 : ℝ)..2, logDeriv completedRiemannZeta (x + T' n * I) * G (x + T' n * I)) -
        ∫ x in (-1 : ℝ)..2, logDeriv completedRiemannZeta (x + (-T' n : ℝ) * I) *
          G (x + (-T' n : ℝ) * I)) / I) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n ↦ ?_)
      (by simpa using tendsto_log_add_four_sq_div_add_three.const_mul (C * CG * 3 * 2))
    rw [norm_div, norm_I, div_one]
    refine (norm_sub_le _ _).trans ?_
    have h₁ := hedge n (T' n) (by simp)
    have h₂ := hedge n (-T' n) (by simp)
    linarith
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
  have hB := hH.add (((hZ.sub (tendsto_const_nhds (x := G 0))).sub
    (tendsto_const_nhds (x := G 1))).const_mul (2 * π : ℂ))
  rw [zero_add] at hB
  exact tendsto_nhds_unique hA (hB.congr fun n ↦
    (intervalIntegral_logDeriv_completedRiemannZeta_mul_add_one_sub hG (hT'pos n)
      (hclear n)).symm)

/-- On the line `Re s = 2`, `Λ'/Λ = ζ'/ζ + Γℝ'/Γℝ`. -/
private theorem logDeriv_completedRiemannZeta_two_add_mul_I (y : ℝ) :
    logDeriv completedRiemannZeta (2 + y * I) =
      logDeriv riemannZeta (2 + y * I) + logDeriv Gammaℝ (2 + y * I) := by
  have hs : 1 < (2 + y * I : ℂ).re := by simp
  have h₀ : (2 + y * I : ℂ) ≠ 0 := fun h ↦ by rw [h] at hs; norm_num at hs
  have h₁ : (2 + y * I : ℂ) ≠ 1 := fun h ↦ by rw [h] at hs; norm_num at hs
  rw [logDeriv_riemannZeta_eq_completedRiemannZeta_sub_Gammaℝ h₀ h₁
    (riemannZeta_ne_zero_of_one_lt_re hs)]
  ring

/-- A continuous `H` with `(1 + |y|)² ‖H y‖ ≤ B` stays integrable after multiplication by
`(ζ'/ζ)(2 + iy)`, which is bounded. -/
private theorem integrable_logDeriv_riemannZeta_mul {H : ℝ → ℂ} (hH : Continuous H) {B : ℝ}
    (hB : ∀ y, (1 + |y|) ^ 2 * ‖H y‖ ≤ B) :
    Integrable fun y : ℝ ↦ logDeriv riemannZeta (2 + y * I) * H y := by
  obtain ⟨Bζ, hBζ⟩ : ∃ B, ∀ y : ℝ, ‖logDeriv riemannZeta (2 + y * I)‖ ≤ B :=
    ⟨_, fun y ↦ norm_logDeriv_riemannZeta_le_of_le_re one_lt_two (by simp)⟩
  have hc : Continuous fun y : ℝ ↦ logDeriv riemannZeta (2 + y * I) := by
    simpa using continuous_logDeriv_riemannZeta_add_mul_I one_lt_two
  refine integrable_mul_of_norm_le_one_add_log_of_one_add_abs_sq_mul_norm_le (A := Bζ)
    hc.aestronglyMeasurable hH.aestronglyMeasurable (fun y ↦ ?_) hB
  refine (hBζ y).trans (le_mul_of_one_le_right ((norm_nonneg _).trans (hBζ y)) ?_)
  linarith [Real.log_nonneg (show (1 : ℝ) ≤ |y| + 2 by linarith [abs_nonneg y])]

/-- A continuous `H` with `(1 + |y|)² ‖H y‖ ≤ B` stays integrable after multiplication by
`(Γℝ'/Γℝ)(2 + iy)`, which is `O(log |y|)`. -/
private theorem integrable_logDeriv_Gammaℝ_mul {H : ℝ → ℂ} (hH : Continuous H) {B : ℝ}
    (hB : ∀ y, (1 + |y|) ^ 2 * ‖H y‖ ≤ B) :
    Integrable fun y : ℝ ↦ logDeriv Gammaℝ (2 + y * I) * H y := by
  obtain ⟨CΓ, hCΓ, hΓ⟩ := exists_norm_logDeriv_Gammaℝ_le_log (a := 1 / 2) (b := 2) one_half_pos
  have hc : Continuous fun y : ℝ ↦ logDeriv Gammaℝ (2 + y * I) :=
    continuousOn_logDeriv_Gammaℝ.comp_continuous (by fun_prop) fun y ↦ by simp
  refine integrable_mul_of_norm_le_one_add_log_of_one_add_abs_sq_mul_norm_le (A := CΓ)
    hc.aestronglyMeasurable hH.aestronglyMeasurable (fun y ↦ ?_) hB
  have hm : (2 + y * I : ℂ).re ∈ Icc (1 / 2 : ℝ) 2 := by
    rw [show (2 + y * I : ℂ).re = 2 by simp]
    norm_num
  have h := hΓ _ hm
  simp only [add_im, im_ofNat, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero,
    add_zero, zero_add] at h
  nlinarith

/-- **The prime side.** For `φ` continuous on `(0, ∞)` with compact support there, whose Mellin
transform is integrable along `Re s = 2` and `Re s = -1`, Mellin inversion against `-ζ'/ζ`
applied to `φ` and to `t ↦ φ(1/t)/t` gives `∑_n Λ(n) (φ(n) + φ(1/n)/n)`. -/
private theorem hasSum_vonMangoldt_mul_add_inv_div {φ : ℝ → ℂ} (hφ : ContinuousOn φ (Ioi 0))
    (hc : IsCompact (tsupport φ ∩ Ioi 0)) (h₁ : Integrable fun y : ℝ ↦ mellin φ (2 + y * I))
    (h₂ : Integrable fun y : ℝ ↦ mellin φ (1 - (2 + y * I))) :
    HasSum (fun n : ℕ ↦ (Λ n : ℂ) * (φ n + φ (n : ℝ)⁻¹ / n))
      (-((2 * π : ℂ)⁻¹ * ((∫ t : ℝ, logDeriv riemannZeta (2 + t * I) * mellin φ (2 + t * I)) +
        ∫ t : ℝ, logDeriv riemannZeta (2 + t * I) * mellin φ (1 - (2 + t * I))))) := by
  have hmc :=
    (hφ.locallyIntegrableOn measurableSet_Ioi).mellinConvergent_of_isCompact_tsupport_inter_Ioi hc
  have hcont {t : ℝ} (ht : 0 < t) : ContinuousAt φ t := hφ.continuousAt (Ioi_mem_nhds ht)
  have hcont' (n : ℕ) (hn : 0 < n) : ContinuousAt (fun t : ℝ ↦ (t : ℂ)⁻¹ • φ t⁻¹) n := by
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    exact (continuous_ofReal.continuousAt.inv₀ (by exact_mod_cast hn'.ne')).smul
      (ContinuousAt.comp (g := φ) (f := fun t : ℝ ↦ t⁻¹) (hcont (inv_pos.2 hn'))
        (continuousAt_inv₀ hn'.ne'))
  have hpos (n : ℕ) (hn : Λ n ≠ 0) : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
  have hP₁ := hasSum_vonMangoldt_mul_of_mellinConvergent (c := 2) one_lt_two (hmc 2)
    (by simpa [VerticalIntegrable] using h₁) fun n hn ↦ hcont (by exact_mod_cast hpos n hn)
  have hP₂ := hasSum_vonMangoldt_mul_of_mellinConvergent (ψ := fun t : ℝ ↦ (t : ℂ)⁻¹ • φ t⁻¹)
    (c := 2) one_lt_two (mellinConvergent_inv_smul_comp_inv (hmc _))
    (by simpa only [VerticalIntegrable, mellin_inv_smul_comp_inv, ofReal_ofNat] using h₂)
    fun n hn ↦ hcont' n (hpos n hn)
  simp only [mellin_inv_smul_comp_inv, ofReal_ofNat] at hP₁ hP₂
  convert hP₁.add hP₂ using 1
  · funext n
    simp only [ofReal_natCast, smul_eq_mul, div_eq_mul_inv]
    ring
  · ring

/-! ### Weil's explicit formula -/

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
  have hsum := summable_zetaZeroMult_mul_mellin hφ hc
  refine ⟨hsum, ?_⟩
  have hG : Differentiable ℂ (mellin φ) := hc.differentiable_mellin_of_tsupport_inter_Ioi
  obtain ⟨CG, -, hCG⟩ := exists_one_add_abs_im_pow_mul_norm_mellin_le (N := 2) hφ hc
    (isCompact_Icc (a := (-1 : ℝ)) (b := 2))
  -- The values of `Φ` on the lines `Re s = 2` and `Re s = -1`.
  have hcH₁ : Continuous fun y : ℝ ↦ mellin φ (2 + y * I) :=
    hG.continuous.comp (f := fun y : ℝ ↦ 2 + y * I) (by fun_prop)
  have hcH₂ : Continuous fun y : ℝ ↦ mellin φ (1 - (2 + y * I)) :=
    hG.continuous.comp (f := fun y : ℝ ↦ 1 - (2 + y * I)) (by fun_prop)
  have hbH₁ (y : ℝ) : (1 + |y|) ^ 2 * ‖mellin φ (2 + y * I)‖ ≤ CG := by
    simpa using hCG (2 + y * I) (by norm_num)
  have hbH₂ (y : ℝ) : (1 + |y|) ^ 2 * ‖mellin φ (1 - (2 + y * I))‖ ≤ CG := by
    simpa using hCG (1 - (2 + y * I)) (by norm_num)
  have hbH (y : ℝ) :
      (1 + |y|) ^ 2 * ‖mellin φ (2 + y * I) + mellin φ (1 - (2 + y * I))‖ ≤ CG + CG := by
    nlinarith [norm_add_le (mellin φ (2 + y * I)) (mellin φ (1 - (2 + y * I))), hbH₁ y, hbH₂ y,
      sq_nonneg (1 + |y|)]
  have hi₁ : Integrable fun y : ℝ ↦ logDeriv riemannZeta (2 + y * I) * mellin φ (2 + y * I) :=
    integrable_logDeriv_riemannZeta_mul hcH₁ hbH₁
  have hi₂ : Integrable fun y : ℝ ↦
      logDeriv riemannZeta (2 + y * I) * mellin φ (1 - (2 + y * I)) :=
    integrable_logDeriv_riemannZeta_mul hcH₂ hbH₂
  have hiΓ : Integrable fun y : ℝ ↦
      logDeriv Gammaℝ (2 + y * I) * (mellin φ (2 + y * I) + mellin φ (1 - (2 + y * I))) :=
    integrable_logDeriv_Gammaℝ_mul (hcH₁.add hcH₂) hbH
  have hi₁₂ : Integrable fun y : ℝ ↦
      logDeriv riemannZeta (2 + y * I) * mellin φ (2 + y * I) +
        logDeriv riemannZeta (2 + y * I) * mellin φ (1 - (2 + y * I)) :=
    hi₁.add hi₂
  -- The contour argument and the prime side.
  have hΛ := integral_logDeriv_completedRiemannZeta_mul_add_one_sub hG hCG hsum.hasSum
    ((hi₁₂.add hiΓ).congr (ae_of_all _ fun y ↦ by
      simp only [Pi.add_apply, logDeriv_completedRiemannZeta_two_add_mul_I]
      ring))
  rw [show (fun y : ℝ ↦ logDeriv completedRiemannZeta (2 + y * I) *
      (mellin φ (2 + y * I) + mellin φ (1 - (2 + y * I)))) = fun y : ℝ ↦
      (logDeriv riemannZeta (2 + y * I) * mellin φ (2 + y * I) +
        logDeriv riemannZeta (2 + y * I) * mellin φ (1 - (2 + y * I))) +
        logDeriv Gammaℝ (2 + y * I) * (mellin φ (2 + y * I) + mellin φ (1 - (2 + y * I)))
      from funext fun y ↦ by rw [logDeriv_completedRiemannZeta_two_add_mul_I]; ring,
    integral_add hi₁₂ hiΓ, integral_add hi₁ hi₂] at hΛ
  have h' := congrArg ((2 * π : ℂ)⁻¹ * ·) hΛ
  simp only [← mul_assoc, inv_mul_cancel₀ (by simp [Real.pi_ne_zero] : (2 * π : ℂ) ≠ 0),
    one_mul] at h'
  rw [(hasSum_vonMangoldt_mul_add_inv_div hφ.continuousOn hc
    (integrable_of_one_add_abs_sq_mul_norm_le hcH₁.aestronglyMeasurable hbH₁)
    (integrable_of_one_add_abs_sq_mul_norm_le hcH₂.aestronglyMeasurable hbH₂)).tsum_eq]
  linear_combination -h'

end TauCeti.LFunctions

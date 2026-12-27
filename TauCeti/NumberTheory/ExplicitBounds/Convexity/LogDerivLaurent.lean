/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import TauCeti.NumberTheory.ExplicitBounds.VerifiedZeros.Basic
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.Complex.TaylorSeries
import TauCeti.Analysis.Calculus.IteratedDeriv.Star
import TauCeti.Analysis.Calculus.LogDeriv
import TauCeti.Analysis.Calculus.LogDeriv.Symmetry
import TauCeti.NumberTheory.LFunctions.Zeros.Completion.RiemannZeta.Basic
import TauCeti.NumberTheory.LSeries.RiemannZeta.Growth
import TauCeti.NumberTheory.LSeries.RiemannZeta.LogDeriv.NearOne
import TauCeti.NumberTheory.LSeries.RiemannZeta.Meromorphic

/-!
# The alternating Laurent expansion of `-ζ′/ζ` at `1`

The function `F(s) = -ζ′(s)/ζ(s) - 1/(s - 1)` is holomorphic on the disc `|s - 1| < 3`, whose
boundary passes through the trivial zero `-2` of `ζ`. Kalmynin's lemma says that its Taylor
coefficients at `1` alternate in sign: `F(s) = ∑ₙ (-1)ⁿ⁺¹ aₙ (s - 1)ⁿ` with every `aₙ > 0` and
`a₀ = γ`. Explicit zero-free regions use this alternation to bound `-ζ′/ζ` on the real axis to the
right of `1`.

The proof rests on a numerical record, `TauCeti.KalmyninRecord`: the function
`G(s) = -ζ′(s)/ζ(s) - 1/(s - 1) + 1/(s + 2)` satisfies `‖G‖ ≤ 1.396` on the boundary of the
rectangle `[-3, 5] × [-4, 4]`, and the coefficients `aₙ` with `1 ≤ n ≤ 4` are positive. Given that
`ζ` has no zero in the critical strip up to height `4`, `G` is holomorphic on the rectangle: the
pole of `-ζ′/ζ` at `1` and the one at the simple zero `-2` are removed by the two rational terms.
Concretely, `(s - 1) ζ(s) = (s + 2) W(s)` with `W(s) = ξ(s) Γℝ(s + 4)⁻¹ / (2π)²`, where `ξ` is
`TauCeti.LFunctions.zetaEntireCompletion`, and `G = -W′/W` there. The maximum modulus principle
bounds `G` on the disc `|s - 1| ≤ 4`, Cauchy's estimate bounds its Taylor coefficients by
`1.396 · 4⁻ⁿ`, and the coefficients `(-1)ⁿ⁺¹ 3⁻ⁿ⁻¹` of `-1/(s + 2)` dominate them from `n = 5` on.

## Main results

* `TauCeti.KalmyninRecord`: the numerical record behind Kalmynin's lemma, with its accessors
  `TauCeti.KalmyninRecord.norm_le` and `TauCeti.KalmyninRecord.coeff_pos`;
* `TauCeti.neg_logDeriv_riemannZeta_laurent`: given `ZetaZeroFreeUpTo 4` and the record, there
  are reals `aₙ > 0` with `a₀ = γ` and `-ζ′(s)/ζ(s) - 1/(s - 1) = ∑ₙ (-1)ⁿ⁺¹ aₙ (s - 1)ⁿ` for
  `0 < |s - 1| < 3`.

## References

* A. Chirre and H. A. Helfgott, *Optimal bounds for sums of non-negative arithmetic functions*,
  arXiv:2512.15709, Lemma A.7 and its proof (the argument there attributed to A. Kalmynin).
-/

public section

open Complex Filter Metric Set Topology
open scoped ComplexConjugate Nat

namespace TauCeti

/-- **Kalmynin's record.** With `G(s) = -ζ′(s)/ζ(s) - 1/(s - 1) + 1/(s + 2)`, `‖G(s)‖ ≤ 1.396` on
the boundary of the rectangle `[-3, 5] × [-4, 4]`; and every power series `∑ cₙ (s - 1)ⁿ`
representing `-ζ′(s)/ζ(s) - 1/(s - 1)` on a punctured neighbourhood of `1` has
`(-1)ⁿ⁺¹ Re cₙ > 0` for `1 ≤ n ≤ 4`. The first clause is an interval-arithmetic bisection, the
second a computation of the first Taylor coefficients (Chirre and Helfgott, Lemma A.7). -/
def KalmyninRecord : Prop :=
  (∀ s : ℂ, -3 ≤ s.re → s.re ≤ 5 → |s.im| ≤ 4 → (s.re = -3 ∨ s.re = 5 ∨ |s.im| = 4) →
      ‖-(deriv riemannZeta s / riemannZeta s) - 1 / (s - 1) + 1 / (s + 2)‖ ≤ 1.396) ∧
    ∀ c : ℕ → ℂ,
      (∀ᶠ s in 𝓝[{1}ᶜ] (1 : ℂ), HasSum (fun n ↦ c n * (s - 1) ^ n)
        (-(deriv riemannZeta s / riemannZeta s) - 1 / (s - 1))) →
      ∀ n ∈ Finset.Icc 1 4, 0 < (-1 : ℝ) ^ (n + 1) * (c n).re

/-- The defining statement of Kalmynin's record. -/
theorem kalmyninRecord_def : KalmyninRecord =
    ((∀ s : ℂ, -3 ≤ s.re → s.re ≤ 5 → |s.im| ≤ 4 → (s.re = -3 ∨ s.re = 5 ∨ |s.im| = 4) →
      ‖-(deriv riemannZeta s / riemannZeta s) - 1 / (s - 1) + 1 / (s + 2)‖ ≤ 1.396) ∧
    ∀ c : ℕ → ℂ,
      (∀ᶠ s in 𝓝[{1}ᶜ] (1 : ℂ), HasSum (fun n ↦ c n * (s - 1) ^ n)
        (-(deriv riemannZeta s / riemannZeta s) - 1 / (s - 1))) →
      ∀ n ∈ Finset.Icc 1 4, 0 < (-1 : ℝ) ^ (n + 1) * (c n).re) :=
  (rfl)

/-- Kalmynin's record bounds `-ζ′/ζ - 1/(s - 1) + 1/(s + 2)` on the boundary of the rectangle
`[-3, 5] × [-4, 4]`. -/
theorem KalmyninRecord.norm_le (h : KalmyninRecord) {s : ℂ} (h₁ : -3 ≤ s.re) (h₂ : s.re ≤ 5)
    (h₃ : |s.im| ≤ 4) (hs : s.re = -3 ∨ s.re = 5 ∨ |s.im| = 4) :
    ‖-(deriv riemannZeta s / riemannZeta s) - 1 / (s - 1) + 1 / (s + 2)‖ ≤ 1.396 :=
  h.1 s h₁ h₂ h₃ hs

/-- Kalmynin's record gives the signs of the coefficients of degree `1` to `4` of any power series
representing `-ζ′/ζ - 1/(s - 1)` near `1`. -/
theorem KalmyninRecord.coeff_pos (h : KalmyninRecord) {c : ℕ → ℂ}
    (hc : ∀ᶠ s in 𝓝[{1}ᶜ] (1 : ℂ), HasSum (fun n ↦ c n * (s - 1) ^ n)
      (-(deriv riemannZeta s / riemannZeta s) - 1 / (s - 1)))
    {n : ℕ} (hn₁ : 1 ≤ n) (hn₄ : n ≤ 4) : 0 < (-1 : ℝ) ^ (n + 1) * (c n).re :=
  h.2 c hc n (Finset.mem_Icc.2 ⟨hn₁, hn₄⟩)

/-! ### Removing the pole at `1` and the trivial zero at `-2` -/

/-- The entire function `W(s) = ξ(s) Γℝ(s + 4)⁻¹ / (2π)²`, with `(s - 1) ζ(s) = (s + 2) W(s)`:
the regularized zeta function with its trivial zero at `-2` divided out. -/
private noncomputable def zetaQuotient (s : ℂ) : ℂ :=
  LFunctions.zetaEntireCompletion s * (Gammaℝ (s + 4))⁻¹ / (2 * Real.pi : ℂ) ^ 2

private theorem differentiable_zetaQuotient : Differentiable ℂ zetaQuotient :=
  (LFunctions.differentiable_zetaEntireCompletion.mul
    (differentiable_Gammaℝ_inv.comp (differentiable_id.add_const 4))).div_const _

private theorem zetaQuotient_conj (s : ℂ) : zetaQuotient (conj s) = conj (zetaQuotient s) := by
  rw [zetaQuotient, zetaQuotient, LFunctions.zetaEntireCompletion_conj,
    show conj s + 4 = conj (s + 4) by simp [map_ofNat], Gammaℝ_conj]
  simp [map_ofNat]

private theorem LFunctionTrivChar₁_one_eq_mul_zetaQuotient (s : ℂ) :
    DirichletCharacter.LFunctionTrivChar₁ 1 s = (s + 2) * zetaQuotient s := by
  rw [LFunctions.LFunctionTrivChar₁_one_eq_zetaEntireCompletion_mul_inv_Gammaℝ, zetaQuotient]
  rcases eq_or_ne (s + 2) 0 with hs | hs
  · have hΓ : Gammaℝ 0 = 0 := Gammaℝ_eq_zero_iff.2 ⟨0, by simp⟩
    simp [hs, hΓ]
  · have h4 : Gammaℝ (s + 4) = Gammaℝ (s + 2) * (s + 2) / 2 / Real.pi := by
      rw [← Gammaℝ_add_two hs]
      ring_nf
    have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    rw [h4]
    simp only [div_eq_mul_inv, mul_inv, inv_inv]
    field_simp

private theorem zetaQuotient_neg_two_ne_zero : zetaQuotient (-2) ≠ 0 := by
  have hξ := LFunctions.zetaEntireCompletion_ne_zero_of_re_nonpos (s := -2) (by norm_num)
  have hΓ : Gammaℝ (-2 + 4) ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by norm_num)
  have hπ : (2 * Real.pi : ℂ) ≠ 0 := mul_ne_zero two_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero)
  exact div_ne_zero (mul_ne_zero hξ (inv_ne_zero hΓ)) (pow_ne_zero 2 hπ)

/-- `W(s)` is nonzero wherever `ζ(s)` is. -/
private theorem zetaQuotient_ne_zero {s : ℂ} (hζ : riemannZeta s ≠ 0) :
    zetaQuotient s ≠ 0 := by
  have h := DirichletCharacter.LFunctionTrivChar₁_one_ne_zero hζ
  rw [LFunctionTrivChar₁_one_eq_mul_zetaQuotient] at h
  exact right_ne_zero_of_mul h

/-- The logarithmic derivative of `(s - 1) ζ(s)` splits off the simple zero of `s + 2`. -/
private theorem logDeriv_LFunctionTrivChar₁_one_eq {s : ℂ} (hs : s ≠ -2)
    (hW : zetaQuotient s ≠ 0) :
    logDeriv (DirichletCharacter.LFunctionTrivChar₁ 1) s =
      (s + 2)⁻¹ + logDeriv zetaQuotient s := by
  have hs2 : s + 2 ≠ 0 := fun h ↦ hs (eq_neg_of_add_eq_zero_left h)
  have hfun : DirichletCharacter.LFunctionTrivChar₁ 1 = (fun z ↦ z + 2) * zetaQuotient :=
    funext LFunctionTrivChar₁_one_eq_mul_zetaQuotient
  rw [hfun, logDeriv_mul s hs2 hW (by fun_prop) (differentiable_zetaQuotient s)]
  simp [logDeriv_apply]

/-- Off `1` and the zeros of `ζ`, Kalmynin's function `G` is `-W′/W`. -/
private theorem neg_logDeriv_zetaQuotient_eq {s : ℂ} (hs₁ : s ≠ 1) (hζ : riemannZeta s ≠ 0) :
    -(deriv riemannZeta s / riemannZeta s) - 1 / (s - 1) + 1 / (s + 2) =
      -logDeriv zetaQuotient s := by
  -- `-2` is a zero of `ζ`
  have hs₂ : s ≠ -2 := by
    rintro rfl
    exact hζ (by simpa using riemannZeta_neg_two_mul_nat_add_one 0)
  have h := logDeriv_riemannZeta_add_inv_sub_one hs₁ hζ
  rw [logDeriv_LFunctionTrivChar₁_one_eq hs₂ (zetaQuotient_ne_zero hζ), logDeriv_apply] at h
  rw [one_div, one_div]
  linear_combination -h

/-! ### The zeros of `ζ` in the rectangle -/

/-- The only zero of `ζ` with `-3 ≤ Re s` and `|Im s| ≤ 4` is the trivial zero `-2`, given that
the critical strip is zero-free up to height `4`. -/
private theorem riemannZeta_ne_zero_of_mem_rect (hZ : ZetaZeroFreeUpTo 4) {s : ℂ}
    (hre : -3 ≤ s.re) (him : |s.im| ≤ 4) (hs : s ≠ -2) : riemannZeta s ≠ 0 := by
  intro h0
  by_cases htriv : ∃ n : ℕ, s = -2 * (n + 1)
  · obtain ⟨n, rfl⟩ := htriv
    have hre' : -3 ≤ -2 * ((n : ℝ) + 1) := by simpa using hre
    have hn : (n : ℝ) < 1 := by linarith
    have hn0 : n = 0 := by exact_mod_cast Nat.lt_one_iff.1 (by exact_mod_cast hn)
    exact hs (by simp [hn0])
  · have hstrip := re_mem_Ioo_of_riemannZeta_eq_zero h0 htriv
    exact (hZ.lt_abs_im h0 hstrip.1 hstrip.2).not_ge him

/-- The rectangle `[-3, 5] × [-4, 4]`. -/
private abbrev kalmyninRect : Set ℂ := Icc (-3) 5 ×ℂ Icc (-4) 4

private theorem zetaQuotient_ne_zero_of_mem_rect (hZ : ZetaZeroFreeUpTo 4) {s : ℂ}
    (hs : s ∈ kalmyninRect) : zetaQuotient s ≠ 0 := by
  rcases eq_or_ne s (-2) with rfl | hs₂
  · exact zetaQuotient_neg_two_ne_zero
  rw [mem_reProdIm] at hs
  exact zetaQuotient_ne_zero
    (riemannZeta_ne_zero_of_mem_rect hZ hs.1.1 (abs_le.2 hs.2) hs₂)

/-- Kalmynin's function `G = -W′/W`, holomorphic wherever `W` does not vanish. -/
private noncomputable def kalmyninG (z : ℂ) : ℂ := -logDeriv zetaQuotient z

private theorem differentiableAt_kalmyninG (hZ : ZetaZeroFreeUpTo 4) {s : ℂ}
    (hs : s ∈ kalmyninRect) : DifferentiableAt ℂ kalmyninG s :=
  ((differentiable_zetaQuotient.analyticAt s).logDeriv
    (zetaQuotient_ne_zero_of_mem_rect hZ hs)).differentiableAt.neg

private theorem closedBall_one_four_subset_rect : closedBall (1 : ℂ) 4 ⊆ kalmyninRect := by
  intro z hz
  rw [mem_closedBall, dist_eq] at hz
  have hre := (abs_re_le_norm (z - 1)).trans hz
  have him := (abs_im_le_norm (z - 1)).trans hz
  simp only [sub_re, one_re, sub_im, one_im, sub_zero] at hre him
  rw [mem_reProdIm]
  exact ⟨⟨by linarith [(abs_le.1 hre).1], by linarith [(abs_le.1 hre).2]⟩, abs_le.1 him⟩

/-- The maximum modulus principle on the rectangle transfers the record's bound from its
boundary to the disc `|s - 1| ≤ 4`. -/
private theorem norm_kalmyninG_le (hZ : ZetaZeroFreeUpTo 4) (hK : KalmyninRecord)
    {z : ℂ} (hz : z ∈ closedBall (1 : ℂ) 4) : ‖kalmyninG z‖ ≤ 1.396 := by
  have hclosed : IsClosed kalmyninRect := isClosed_Icc.reProdIm isClosed_Icc
  refine Complex.norm_le_of_forall_mem_frontier_norm_le
    (Metric.isBounded_Icc _ _ |>.reProdIm (Metric.isBounded_Icc _ _))
    (DifferentiableOn.diffContOnCl fun w hw ↦
      (differentiableAt_kalmyninG hZ (hclosed.closure_subset hw)).differentiableWithinAt)
    (fun w hw ↦ ?_) (subset_closure (closedBall_one_four_subset_rect hz))
  have hw' := hw
  rw [frontier_reProdIm, closure_Icc, closure_Icc, frontier_Icc (by norm_num),
    frontier_Icc (by norm_num)] at hw'
  have hedge : w ∈ kalmyninRect ∧ (w.re = -3 ∨ w.re = 5 ∨ |w.im| = 4) := by
    rcases hw' with hw' | hw' <;> rw [mem_reProdIm] at hw' ⊢
    · obtain ⟨hre, him | him⟩ := hw' <;>
        exact ⟨⟨hre, by rw [him]; norm_num⟩, Or.inr (Or.inr (by rw [him]; norm_num))⟩
    · obtain ⟨hre | hre, him⟩ := hw'
      · exact ⟨⟨by rw [hre]; norm_num, him⟩, Or.inl hre⟩
      · exact ⟨⟨by rw [hre]; norm_num, him⟩, Or.inr (Or.inl hre)⟩
  have hmem := hedge.1
  rw [mem_reProdIm] at hmem
  have hw₁ : w ≠ 1 := by rintro rfl; norm_num at hedge
  have hw₂ : w ≠ -2 := by rintro rfl; norm_num at hedge
  rw [kalmyninG, ← neg_logDeriv_zetaQuotient_eq hw₁
    (riemannZeta_ne_zero_of_mem_rect hZ hmem.1.1 (abs_le.2 hmem.2) hw₂)]
  exact hK.norm_le hmem.1.1 hmem.1.2 (abs_le.2 hmem.2) hedge.2

/-! ### The Taylor coefficients of `-W′/W` at `1` -/

/-- The Taylor coefficients of `-W′/W` at `1` are real, since `W` commutes with conjugation. -/
private theorem im_iteratedDeriv_kalmyninG (n : ℕ) :
    (iteratedDeriv n kalmyninG 1).im = 0 := by
  have hW : conj ∘ zetaQuotient ∘ conj = zetaQuotient := by
    funext z
    simp [zetaQuotient_conj]
  have hG : conj ∘ kalmyninG ∘ conj = kalmyninG := by
    funext z
    have hd := logDeriv_conj_conj zetaQuotient z
    rw [hW] at hd
    rw [Function.comp_apply, Function.comp_apply, kalmyninG, kalmyninG, map_neg, ← hd]
  have h := congrFun (iteratedDeriv_conj_conj n kalmyninG) 1
  rw [hG, Function.comp_apply, Function.comp_apply, map_one] at h
  exact conj_eq_iff_im.1 h.symm

/-- Cauchy's estimate on the circle `|s - 1| = 4`. -/
private theorem norm_iteratedDeriv_kalmyninG_le (hZ : ZetaZeroFreeUpTo 4)
    (hK : KalmyninRecord) (n : ℕ) :
    ‖iteratedDeriv n kalmyninG 1‖ ≤ n ! * 1.396 / 4 ^ n := by
  refine Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n (by norm_num)
    (DifferentiableOn.diffContOnCl fun w hw ↦ ?_)
    (fun w hw ↦ norm_kalmyninG_le hZ hK (sphere_subset_closedBall hw))
  rw [closure_ball _ (by norm_num)] at hw
  exact (differentiableAt_kalmyninG hZ
    (closedBall_one_four_subset_rect hw)).differentiableWithinAt

/-- At `1`, `-W′/W` is `1/3 - γ`: the logarithmic derivative of `(s - 1) ζ(s)` at `1` is `γ`. -/
private theorem kalmyninG_one (hZ : ZetaZeroFreeUpTo 4) :
    kalmyninG 1 = 1 / 3 - Real.eulerMascheroniConstant := by
  have hW := zetaQuotient_ne_zero_of_mem_rect hZ (s := 1)
    (by rw [mem_reProdIm]; norm_num)
  have h := logDeriv_LFunctionTrivChar₁_one_eq (by norm_num) hW
  rw [DirichletCharacter.logDeriv_LFunctionTrivChar₁_one_one] at h
  rw [kalmyninG]
  linear_combination h

/-- The Taylor coefficients of `-ζ′/ζ - 1/(s - 1)` at `1`: those of `-W′/W` plus those of
`-1/(s + 2)`. -/
private noncomputable def laurentCoeff (n : ℕ) : ℝ :=
  (iteratedDeriv n kalmyninG 1).re / n ! +
    (-1) ^ (n + 1) / 3 ^ (n + 1)

/-- The geometric expansion `-1/(s + 2) = ∑ₙ (-1)ⁿ⁺¹ 3⁻ⁿ⁻¹ (s - 1)ⁿ` on `|s - 1| < 3`. -/
private theorem hasSum_neg_inv_add_two {s : ℂ} (hs : ‖s - 1‖ < 3) :
    HasSum (fun n : ℕ ↦ ((-1 : ℂ) ^ (n + 1) / 3 ^ (n + 1)) * (s - 1) ^ n)
      (-1 / (s + 2)) := by
  have hq : ‖-(s - 1) / 3‖ < 1 := by
    rw [norm_div, norm_neg, Complex.norm_ofNat, div_lt_one (by norm_num)]
    exact hs
  have h := (hasSum_geometric_of_norm_lt_one hq).mul_left (-1 / 3)
  have h3 : (1 - -(s - 1) / 3) = (s + 2) / 3 := by ring
  rw [h3, inv_div, ← mul_div_assoc, show (-1 / 3 : ℂ) * 3 = -1 by ring] at h
  convert h using 1
  funext n
  rw [show -(s - 1) / 3 = (-1) * ((s - 1) / 3) by ring, mul_pow, div_pow]
  ring

/-- The Taylor series of `-ζ′/ζ - 1/(s - 1)` at `1` converges to it on `0 < |s - 1| < 3`. -/
private theorem hasSum_laurentCoeff (hZ : ZetaZeroFreeUpTo 4) {s : ℂ} (hs₁ : s ≠ 1)
    (hs : ‖s - 1‖ < 3) :
    HasSum (fun n : ℕ ↦ (laurentCoeff n : ℂ) * (s - 1) ^ n)
      (-(deriv riemannZeta s / riemannZeta s) - 1 / (s - 1)) := by
  have hball : s ∈ ball (1 : ℂ) 4 := by rw [mem_ball, dist_eq]; linarith
  have hdiff : DifferentiableOn ℂ kalmyninG (ball 1 4) := fun w hw ↦
    (differentiableAt_kalmyninG hZ
      (closedBall_one_four_subset_rect (ball_subset_closedBall hw))).differentiableWithinAt
  have htaylor := (Complex.hasSum_taylorSeries_on_ball hdiff hball).add (hasSum_neg_inv_add_two hs)
  have hs₂ : s ≠ -2 := by rintro rfl; norm_num at hs
  have hmem : s ∈ kalmyninRect := closedBall_one_four_subset_rect (ball_subset_closedBall hball)
  rw [mem_reProdIm] at hmem
  have hζ := riemannZeta_ne_zero_of_mem_rect hZ hmem.1.1 (abs_le.2 hmem.2) hs₂
  have hval : kalmyninG s + -1 / (s + 2) =
      -(deriv riemannZeta s / riemannZeta s) - 1 / (s - 1) := by
    rw [kalmyninG, ← neg_logDeriv_zetaQuotient_eq hs₁ hζ]
    ring
  rw [hval] at htaylor
  convert htaylor using 1
  funext n
  have hre : ((iteratedDeriv n kalmyninG 1).re : ℂ) =
      iteratedDeriv n kalmyninG 1 :=
    Complex.ext (ofReal_re _) (by simp [im_iteratedDeriv_kalmyninG])
  simp only [laurentCoeff, ofReal_add, ofReal_div, ofReal_pow, ofReal_neg, ofReal_one,
    ofReal_natCast, ofReal_ofNat, hre, smul_eq_mul]
  ring

/-- `1.396 · 4⁻ⁿ < 3⁻ⁿ⁻¹` for `n ≥ 5`, since `(4/3)⁵ > 3 · 1.396`. -/
private theorem lt_inv_three_pow (n : ℕ) (hn : 5 ≤ n) :
    (1.396 : ℝ) / 4 ^ n < 1 / 3 ^ (n + 1) := by
  rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul]
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n _ ih =>
    rw [pow_succ 3, pow_succ 4]
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 4) n]

/-- The alternating coefficients `aₙ = (-1)ⁿ⁺¹ cₙ` are positive from `n = 5` on, by Cauchy's
estimate. -/
private theorem laurentCoeff_pos_of_five_le (hZ : ZetaZeroFreeUpTo 4) (hK : KalmyninRecord)
    {n : ℕ} (hn : 5 ≤ n) : 0 < (-1 : ℝ) ^ (n + 1) * laurentCoeff n := by
  set D := iteratedDeriv n kalmyninG 1
  have hfact : (0 : ℝ) < n ! := by exact_mod_cast n.factorial_pos
  have hD : |D.re / n !| ≤ 1.396 / 4 ^ n := by
    rw [abs_div, Nat.abs_cast, div_le_iff₀ hfact]
    calc |D.re| ≤ ‖D‖ := abs_re_le_norm D
      _ ≤ n ! * 1.396 / 4 ^ n := norm_iteratedDeriv_kalmyninG_le hZ hK n
      _ = 1.396 / 4 ^ n * n ! := by ring
  have hsq : ((-1 : ℝ) ^ (n + 1)) * (-1) ^ (n + 1) = 1 := pow_mul_pow_eq_one _ (by norm_num)
  have hlow : -(1.396 / 4 ^ n) ≤ (-1 : ℝ) ^ (n + 1) * (D.re / n !) := by
    have := neg_abs_le ((-1 : ℝ) ^ (n + 1) * (D.re / n !))
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] at this
    linarith
  have hexp : (-1 : ℝ) ^ (n + 1) * laurentCoeff n =
      (-1) ^ (n + 1) * (D.re / n !) + 1 / 3 ^ (n + 1) := by
    simp only [laurentCoeff, D]
    linear_combination (1 / 3 ^ (n + 1) : ℝ) * hsq
  rw [hexp]
  linarith [lt_inv_three_pow n hn]

/-! ### Kalmynin's lemma -/

/-- **Kalmynin's lemma: the alternating Laurent expansion of `-ζ′/ζ` at `1`.** If `ζ` has no zero
in the critical strip up to height `4` (a consequence of the record `ZetaZeroFreeUpTo 14`), then
Kalmynin's record gives reals `aₙ > 0` with `a₀ = γ` such that
`-ζ′(s)/ζ(s) - 1/(s - 1) = ∑ₙ (-1)ⁿ⁺¹ aₙ (s - 1)ⁿ` for `0 < |s - 1| < 3`. The radius `3` is the
distance from `1` to the trivial zero `-2` (Chirre and Helfgott, Lemma A.7). -/
theorem neg_logDeriv_riemannZeta_laurent (hZ : ZetaZeroFreeUpTo 4) (hK : KalmyninRecord) :
    ∃ a : ℕ → ℝ, (∀ n, 0 < a n) ∧ a 0 = Real.eulerMascheroniConstant ∧
      ∀ s : ℂ, s ≠ 1 → ‖s - 1‖ < 3 →
        HasSum (fun n : ℕ ↦ (-1 : ℂ) ^ (n + 1) * (a n : ℂ) * (s - 1) ^ n)
          (-(deriv riemannZeta s / riemannZeta s) - 1 / (s - 1)) := by
  have ha0 : (-1 : ℝ) ^ (0 + 1) * laurentCoeff 0 = Real.eulerMascheroniConstant := by
    have h1 := congrArg re (kalmyninG_one hZ)
    simp only [laurentCoeff, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    rw [h1]
    norm_num
  refine ⟨fun n ↦ (-1) ^ (n + 1) * laurentCoeff n, fun n ↦ ?_, ha0, fun s hs₁ hs ↦ ?_⟩
  · rcases lt_or_ge n 5 with hn | hn
    · rcases Nat.eq_zero_or_pos n with rfl | hn₀
      · beta_reduce
        rw [ha0]
        linarith [Real.one_half_lt_eulerMascheroniConstant]
      have hc : ∀ᶠ z in 𝓝[{1}ᶜ] (1 : ℂ), HasSum (fun n ↦ (laurentCoeff n : ℂ) * (z - 1) ^ n)
          (-(deriv riemannZeta z / riemannZeta z) - 1 / (z - 1)) := by
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds (1 : ℂ)
          (by norm_num : (0 : ℝ) < 3))] with z hz₁ hz
        exact hasSum_laurentCoeff hZ hz₁ (by rwa [mem_ball, dist_eq] at hz)
      simpa using hK.coeff_pos hc hn₀ (by omega)
    · exact laurentCoeff_pos_of_five_le hZ hK hn
  · convert hasSum_laurentCoeff hZ hs₁ hs using 1
    funext n
    push_cast
    rw [← mul_assoc, pow_mul_pow_eq_one _ (by norm_num : (-1 : ℂ) * -1 = 1), one_mul]

end TauCeti

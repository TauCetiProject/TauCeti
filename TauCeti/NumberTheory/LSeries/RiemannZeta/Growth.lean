/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import TauCeti.Analysis.Complex.GrowthOrder
public import TauCeti.Analysis.Complex.VerticalStrip.Growth
public import TauCeti.NumberTheory.LFunctions.Zeros.Completion.RiemannZeta.Basic
import TauCeti.Analysis.Complex.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Archimedean
import TauCeti.Analysis.SpecialFunctions.Gamma.Reciprocal.Order
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Basic
import TauCeti.NumberTheory.LFunctions.Data.RiemannZeta
import TauCeti.NumberTheory.LFunctions.GammaFactor.Vertical
import TauCeti.NumberTheory.LFunctions.Zeros.Completion.RiemannZeta.Growth
import TauCeti.NumberTheory.LSeries.RiemannZeta.Bounds
import TauCeti.NumberTheory.LSeries.RiemannZeta.FunctionalEquation
import TauCeti.NumberTheory.LSeries.RiemannZeta.LogDeriv.NearOne
import TauCeti.Topology.Compactness.Normed

/-!
# Growth of the pole-removed Riemann zeta function

Mathlib's entire function `DirichletCharacter.LFunctionTrivChar₁ 1` extends `(s - 1) ζ(s)`
through the pole at one. It is the product of the entire completion of zeta and a shifted
reciprocal Gamma factor, divided by `2π`. Both factors have order at most one, so the
pole-removed uncompleted function does too. The identity holds at the cancelled poles,
including zero and one.

On every closed vertical strip `a ≤ Re s ≤ b` the same function has polynomial growth
`C (|Im s| + 2) ^ B`. To the right of `Re s = 1/2` this follows from the right-half-plane bound
`TauCeti.norm_riemannZeta_le_one_half_add_inv_add_div`. To the left, the functional equation
`ζ(s) = ζ(1 - s) Γℝ(1 - s) / Γℝ(s)` reflects the linear bound
`TauCeti.norm_riemannZeta_le_three_halves_add_norm`, and the Stirling estimate for the
gamma quotient, `AnalyticLFunctionData.exists_norm_dual_gammaFactor_div_bounds` for the zeta
record, is a power of `|Im s|`. This gives `HasVerticalStripGrowth`, and continuity extends the
bound to bounded heights. No Phragmén–Lindelöf interpolation is used, so the exponent is not
the convexity exponent.

## Main results

* `TauCeti.LFunctions.LFunctionTrivChar₁_one_eq_zetaEntireCompletion_mul_inv_Gammaℝ` and
  `TauCeti.orderLE_LFunctionTrivChar₁_one`: the factorization and order at most one.
* `TauCeti.LFunctions.logDeriv_zetaEntireCompletion_eq_add_logDeriv_Gammaℝ`: the factorization
  in logarithmic-derivative form.
* `TauCeti.LFunctions.logDeriv_zetaEntireCompletion_eq_add_logDeriv_riemannZeta`: its unshifted
  form `Ξ'/Ξ(s) = 1/s + 1/(s - 1) + Γℝ'/Γℝ(s) + ζ'/ζ(s)`, with `Γℝ'/Γℝ` in digamma form.
* `TauCeti.hasVerticalStripGrowth_LFunctionTrivChar₁_one`: vertical-strip growth at large height.
* `TauCeti.exists_norm_LFunctionTrivChar₁_one_le_rpow`: polynomial growth on vertical strips at
  every height.
* `TauCeti.exists_norm_LFunctionTrivChar₁_one_le_rpow_of_norm_sub_le`: the same polynomial growth
  on closed discs of a fixed radius centred on a vertical line.
* `TauCeti.exists_isBigO_riemannZeta_abs_rpow`: `ζ(σ + it) = O(|t| ^ B)` as `|t| → ∞`, uniformly
  for `σ` in a bounded interval.

## References

* H. Davenport, *Multiplicative Number Theory*, 3rd ed., Chapter 12.
* H. Iwaniec and E. Kowalski, *Analytic Number Theory*, Chapter 5.
* E. C. Titchmarsh, *The Theory of the Riemann Zeta-Function*, 2nd ed., §5.1.
-/

public section

open Complex DirichletCharacter Filter Real Topology Set

namespace TauCeti.LFunctions

/-- The entire pole-removed zeta function is the entire completion times the shifted reciprocal
Gamma factor. The equality includes the removed pole and the trivial zeros. -/
theorem LFunctionTrivChar₁_one_eq_zetaEntireCompletion_mul_inv_Gammaℝ (s : ℂ) :
    LFunctionTrivChar₁ 1 s =
      zetaEntireCompletion s * (Gammaℝ (s + 2))⁻¹ / (2 * π : ℂ) := by
  have hg : Differentiable ℂ (fun z : ℂ ↦
      zetaEntireCompletion z * (Gammaℝ (z + 2))⁻¹ / (2 * π : ℂ)) :=
    (differentiable_zetaEntireCompletion.mul
      (differentiable_Gammaℝ_inv.comp (differentiable_id.add_const 2))).div_const _
  suffices heq : LFunctionTrivChar₁ 1 = (fun z : ℂ ↦
      zetaEntireCompletion z * (Gammaℝ (z + 2))⁻¹ / (2 * π : ℂ)) by
    exact congrFun heq s
  apply AnalyticOnNhd.eq_of_eventuallyEq
    (fun z _ ↦ (differentiable_LFunctionTrivChar₁ 1).analyticAt z)
    (fun z _ ↦ hg.analyticAt z) (z₀ := (2 : ℂ))
  filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
    (by norm_num : 1 < (2 : ℂ).re)] with z hz
  have hz0 : z ≠ 0 := by intro h; subst z; norm_num at hz
  have hz1 : z ≠ 1 := by intro h; subst z; norm_num at hz
  have hΓ : Gammaℝ z ≠ 0 := Gammaℝ_ne_zero_of_re_pos (lt_trans zero_lt_one hz)
  rw [LFunctionTrivChar₁_one_apply_of_ne_one hz1, zetaEntireCompletion_eq_mul hz0 hz1,
    riemannZeta_def_of_ne_zero hz0, Gammaℝ_add_two hz0]
  field_simp [hz0, hΓ, ofReal_ne_zero.mpr pi_ne_zero]

/-- The shifted real gamma factor gives the difference between the logarithmic derivatives of
zeta's entire completion and its pole-removed continuation. This applies at `0` and `1` too. -/
theorem logDeriv_zetaEntireCompletion_eq_add_logDeriv_Gammaℝ {s : ℂ}
    (hξ : zetaEntireCompletion s ≠ 0) (hΓ : Gammaℝ (s + 2) ≠ 0) :
    logDeriv zetaEntireCompletion s = logDeriv (LFunctionTrivChar₁ 1) s +
      logDeriv Gammaℝ (s + 2) := by
  have hc : (2 * Real.pi : ℂ) ≠ 0 := mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hfactor := funext LFunctionTrivChar₁_one_eq_zetaEntireCompletion_mul_inv_Gammaℝ
  have hinv : DifferentiableAt ℂ (Gammaℝ⁻¹) (s + 2) := differentiable_Gammaℝ_inv _
  have hg : DifferentiableAt ℂ Gammaℝ (s + 2) := by
    simpa only [inv_inv] using hinv.inv (inv_ne_zero hΓ)
  have hshift : DifferentiableAt ℂ (fun z : ℂ ↦ z + 2) s := by fun_prop
  have hfun := hg.comp s hshift
  have hl : logDeriv (fun z : ℂ ↦ (Gammaℝ (z + 2))⁻¹) s = -logDeriv Gammaℝ (s + 2) := by
    have hz := logDeriv_fun_zpow hfun (-1 : ℤ)
    rw [logDeriv_comp (x := s) (g := fun z : ℂ ↦ z + 2) hg hshift] at hz
    simpa [Function.comp_def, deriv_add_const] using hz
  have hlog : logDeriv (LFunctionTrivChar₁ 1) s =
      logDeriv zetaEntireCompletion s + -logDeriv Gammaℝ (s + 2) := by
    rw [hfactor]
    simp only [div_eq_mul_inv, logDeriv_mul_const _ _ (inv_ne_zero hc)]
    rw [logDeriv_fun_mul (g := fun z : ℂ ↦ (Gammaℝ (z + 2))⁻¹) s hξ (inv_ne_zero hΓ)
      (differentiable_zetaEntireCompletion s) (hfun.inv hΓ), hl]
  linear_combination -hlog

/-- Away from `0`, `1` and the zeros of `ζ`, the logarithmic derivative of the entire completion
of zeta splits into those of `s (s - 1)`, of `Γℝ` (in digamma form) and of `ζ`. -/
theorem logDeriv_zetaEntireCompletion_eq_add_logDeriv_riemannZeta {s : ℂ} (hs0 : s ≠ 0)
    (hs1 : s ≠ 1) (hζ : riemannZeta s ≠ 0) :
    logDeriv zetaEntireCompletion s =
      s⁻¹ + (s - 1)⁻¹ + (digamma (s / 2) / 2 - (Real.log π : ℂ) / 2) +
        logDeriv riemannZeta s := by
  -- The poles of `Γℝ` other than `0` are trivial zeros of `ζ`.
  have hΓ : Gammaℝ s ≠ 0 := by
    rw [Ne, Gammaℝ_eq_zero_iff]
    rintro ⟨_ | n, rfl⟩
    · simp at hs0
    · exact hζ (by simpa [neg_mul] using riemannZeta_neg_two_mul_nat_add_one n)
  have hξ : zetaEntireCompletion s ≠ 0 := fun h ↦ hζ (zetaEntireCompletion_eq_zero_iff.mp h).1
  rw [logDeriv_zetaEntireCompletion_eq_add_logDeriv_Gammaℝ hξ (Gammaℝ_add_two_ne_zero hΓ),
    ← logDeriv_riemannZeta_add_inv_sub_one hs1 hζ, logDeriv_Gammaℝ_add_two hΓ,
    logDeriv_Gammaℝ (ne_neg_two_mul_of_Gammaℝ_ne_zero hΓ)]
  ring

end TauCeti.LFunctions

namespace TauCeti

/-- The entire extension of `(s - 1) ζ(s)` has order at most one on the whole complex plane. -/
theorem orderLE_LFunctionTrivChar₁_one : OrderLE (LFunctionTrivChar₁ 1) 1 := by
  rw [funext LFunctions.LFunctionTrivChar₁_one_eq_zetaEntireCompletion_mul_inv_Gammaℝ]
  simpa only [one_mul, div_eq_mul_inv] using
    (LFunctions.orderLE_zetaEntireCompletion.mul (orderLE_inv_Gammaℝ.comp_mul_add 1 2)).mul
      (orderLE_const ((2 * π : ℂ)⁻¹) 1)

/-- On `1/2 ≤ Re s`, `‖(s - 1) ζ(s)‖ ≤ (‖s‖ + 3) ^ 2`. -/
private theorem norm_sub_one_mul_riemannZeta_le_of_half_le_re {s : ℂ} (hre : 1 / 2 ≤ s.re) :
    ‖(s - 1) * riemannZeta s‖ ≤ (‖s‖ + 3) ^ 2 := by
  rcases eq_or_ne s 1 with rfl | hs1
  · simp only [sub_self, zero_mul, norm_zero]
    positivity
  have hs : ‖s - 1‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hs1)
  have hζ := norm_riemannZeta_le_one_half_add_inv_add_div (by linarith) hs1
  have hdiv : ‖s‖ / (2 * s.re) ≤ ‖s‖ := div_le_self (norm_nonneg s) (by linarith)
  have h1 : ‖s - 1‖ ≤ ‖s‖ + 1 := by linarith [norm_sub_le s 1, norm_one (α := ℂ)]
  rw [norm_mul]
  calc ‖s - 1‖ * ‖riemannZeta s‖ ≤ ‖s - 1‖ * (1 / 2 + 1 / ‖s - 1‖ + ‖s‖) := by
        gcongr
        linarith
    _ = ‖s - 1‖ * (1 / 2 + ‖s‖) + 1 := by field_simp; ring
    _ ≤ (‖s‖ + 1) * (1 / 2 + ‖s‖) + 1 := by gcongr
    _ ≤ (‖s‖ + 3) ^ 2 := by nlinarith [norm_nonneg s]

/-- Away from the real axis by at least `1`, on `Re s ≤ 1/2`,
`‖(s - 1) ζ(s)‖ ≤ (‖s‖ + 3) ^ 2 ‖Γℝ(1 - s) / Γℝ(s)‖`. -/
private theorem norm_sub_one_mul_riemannZeta_le_of_re_le_half {s : ℂ} (hre : s.re ≤ 1 / 2)
    (him : 1 ≤ |s.im|) :
    ‖(s - 1) * riemannZeta s‖ ≤ (‖s‖ + 3) ^ 2 * ‖Gammaℝ (1 - s) / Gammaℝ s‖ := by
  have h1 : ‖s - 1‖ ≤ ‖s‖ + 3 := by linarith [norm_sub_le s 1, norm_one (α := ℂ)]
  have h1' : ‖1 - s‖ ≤ ‖s‖ + 1 := by
    rw [norm_sub_rev]; linarith [norm_sub_le s 1, norm_one (α := ℂ)]
  have hpole : 1 ≤ ‖1 - s - 1‖ := him.trans (by simpa using abs_im_le_norm s)
  have hζ := norm_riemannZeta_le_three_halves_add_norm
    (by rw [sub_re, one_re]; linarith) hpole
  have him0 : s.im ≠ 0 := abs_pos.1 (by linarith)
  rw [riemannZeta_eq_riemannZeta_one_sub_mul_Gammaℝ_div (fun h ↦ him0 (by simp [h]))
    (Gammaℝ_ne_zero_of_im_ne_zero (by simpa using him0)), norm_mul, norm_mul, sq, mul_assoc]
  exact mul_le_mul h1 (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
    (by positivity) (by positivity)

/-- **`(s - 1) ζ(s)` has vertical-strip growth.** On every vertical strip, the entire function
`LFunctionTrivChar₁ 1` is bounded by a power of `1 + |Im s|` at large height. -/
theorem hasVerticalStripGrowth_LFunctionTrivChar₁_one :
    HasVerticalStripGrowth (LFunctionTrivChar₁ 1) := by
  refine hasVerticalStripGrowth_iff.2 fun a b _ ↦ ?_
  obtain ⟨_, _, C₂, _, T, _, hΓ⟩ :=
    LFunctions.riemannZetaData.exists_norm_dual_gammaFactor_div_bounds a b
  set E := max ((1 - 2 * a) / 2) 0
  set K := max |a| |b| + 3
  have hK0 : 0 < K := three_pos.trans_le (le_add_of_nonneg_left (le_max_of_le_left (abs_nonneg a)))
  refine ⟨K ^ 2 * max C₂ 1, by positivity, 2 + E, by positivity, max T 1,
    zero_le_one.trans (le_max_right _ _), fun s ⟨ha, hb⟩ ht ↦ ?_⟩
  have ht1 : 1 ≤ |s.im| := (le_max_right _ _).trans ht
  have hs1 : s ≠ 1 := fun h ↦ by norm_num [h] at ht1
  rw [LFunctionTrivChar₁_one_apply_of_ne_one hs1]
  have hx : 1 ≤ 1 + |s.im| := by linarith [abs_nonneg s.im]
  have hX : (‖s‖ + 3) ^ 2 ≤ K ^ 2 * (1 + |s.im|) ^ (2 : ℝ) := by
    have hn := norm_le_abs_re_add_abs_im s
    have hr := abs_le_max_abs_abs ha hb
    have hK : ‖s‖ + 3 ≤ K * (1 + |s.im|) := by
      nlinarith [abs_nonneg s.im, abs_nonneg a, le_max_left |a| |b|]
    rw [Real.rpow_two, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hK 2
  have hsplit : (1 + |s.im|) ^ (2 + E) = (1 + |s.im|) ^ (2 : ℝ) * (1 + |s.im|) ^ E :=
    Real.rpow_add (by linarith) _ _
  have hE1 : 1 ≤ (1 + |s.im|) ^ E := Real.one_le_rpow hx (le_max_right _ _)
  rcases le_or_gt (1 / 2) s.re with hre | hre
  · refine (norm_sub_one_mul_riemannZeta_le_of_half_le_re hre).trans (hX.trans ?_)
    rw [hsplit, mul_assoc]
    gcongr
    calc (1 + |s.im|) ^ (2 : ℝ) = 1 * ((1 + |s.im|) ^ (2 : ℝ) * 1) := by ring
      _ ≤ max C₂ 1 * ((1 + |s.im|) ^ (2 : ℝ) * (1 + |s.im|) ^ E) := by
        gcongr
        exact le_max_right _ _
  obtain ⟨-, hQ⟩ := hΓ s ⟨ha, hb⟩ ((le_max_left _ _).trans ht)
  simp only [LFunctions.riemannZetaData_dual, LFunctions.riemannZetaData_gammaFactor,
    LFunctions.riemannZetaData_degree, Nat.cast_one] at hQ
  have hpow : |s.im| ^ (1 / 2 * (1 - 2 * s.re)) ≤ (1 + |s.im|) ^ E :=
    (Real.rpow_le_rpow (abs_nonneg _) (by linarith) (by nlinarith)).trans
      (Real.rpow_le_rpow_of_exponent_le hx (le_max_of_le_left (by linarith)))
  refine (norm_sub_one_mul_riemannZeta_le_of_re_le_half hre.le ht1).trans ?_
  rw [hsplit]
  calc (‖s‖ + 3) ^ 2 * ‖Gammaℝ (1 - s) / Gammaℝ s‖
      ≤ (K ^ 2 * (1 + |s.im|) ^ (2 : ℝ)) * (max C₂ 1 * (1 + |s.im|) ^ E) := by
        gcongr
        exact hQ.trans (by gcongr; exact le_max_left _ _)
    _ = _ := by ring

/-- **Polynomial growth of `(s - 1) ζ(s)` on vertical strips.** On every closed vertical strip
`a ≤ Re s ≤ b`, the entire function `LFunctionTrivChar₁ 1`, which is `(s - 1) ζ(s)` away from
`s = 1` and the residue `1` at `s = 1`, satisfies `‖LFunctionTrivChar₁ 1 s‖ ≤ C (|Im s| + 2) ^ B`
at every height. The strip may reach into `Re s < 0`. -/
theorem exists_norm_LFunctionTrivChar₁_one_le_rpow (a b : ℝ) :
    ∃ C B : ℝ, ∀ s : ℂ, a ≤ s.re → s.re ≤ b →
      ‖LFunctionTrivChar₁ 1 s‖ ≤ C * (|s.im| + 2) ^ B := by
  obtain ⟨C, hC, B, hB, h⟩ :=
    hasVerticalStripGrowth_LFunctionTrivChar₁_one.exists_bound_of_continuousOn
      (differentiable_LFunctionTrivChar₁ 1).continuous.continuousOn (a := a) (b := b)
  exact ⟨C, B, fun s ha hb ↦ (h s ⟨ha, hb⟩).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) (by linarith) hB) hC.le)⟩

/-- On the closed discs of a fixed radius `R` centred on a vertical line `Re s₀ = σ₀`,
`‖(s - 1) ζ(s)‖ ≤ K (|Im s₀| + 2) ^ B` with `K > 0` and `B` independent of `s₀`. -/
theorem exists_norm_LFunctionTrivChar₁_one_le_rpow_of_norm_sub_le (σ₀ R : ℝ) :
    ∃ K B : ℝ, 0 < K ∧ ∀ s₀ w : ℂ, s₀.re = σ₀ → ‖w - s₀‖ ≤ R →
      ‖LFunctionTrivChar₁ 1 w‖ ≤ K * (|s₀.im| + 2) ^ B := by
  obtain ⟨C, B, hC⟩ := exists_norm_LFunctionTrivChar₁_one_le_rpow (σ₀ - R) (σ₀ + R)
  refine ⟨max C 1 * (|R| + 1) ^ max B 0, max B 0,
    mul_pos (lt_max_of_lt_right one_pos) (Real.rpow_pos_of_pos (by positivity) _),
    fun s₀ w hs₀ hw ↦ ?_⟩
  have hstrip (s : ℂ) (ha : σ₀ - R ≤ s.re) (hb : s.re ≤ σ₀ + R) :
      ‖LFunctionTrivChar₁ 1 s‖ ≤ max C 1 * (1 * (|s.im| + 2)) ^ max B 0 := by
    rw [one_mul]
    refine (hC s ha hb).trans ?_
    gcongr
    · exact le_max_left _ _
    · linarith [abs_nonneg s.im]
    · exact le_max_left _ _
  simpa only [one_mul] using le_mul_rpow_mul_rpow_of_norm_sub_le
    (zero_le_one.trans (le_max_right _ _)) zero_le_one (le_max_right _ _) hstrip hs₀ hw

/-- On every vertical strip `a ≤ σ ≤ b` the Riemann zeta function has polynomial growth:
`ζ(σ + it) = O(|t| ^ B)` as `|t| → ∞`, uniformly in `σ`, for some `B`. -/
theorem exists_isBigO_riemannZeta_abs_rpow (a b : ℝ) :
    ∃ B : ℝ, (fun q : ℝ × ℝ ↦ riemannZeta (q.1 + q.2 * I))
      =O[𝓟 (Icc a b) ×ˢ cocompact ℝ] fun q ↦ |q.2| ^ B := by
  obtain ⟨C, -, B, -, hC⟩ :=
    hasVerticalStripGrowth_LFunctionTrivChar₁_one.exists_bound_of_continuousOn
      (differentiable_LFunctionTrivChar₁ 1).continuous.continuousOn (a := a) (b := b)
  refine ⟨B, Asymptotics.isBigO_rpow_of_norm_le_mul_one_add_rpow (C := C)
    (tendsto_abs_cocompact_atTop.comp tendsto_snd) ?_⟩
  filter_upwards [prod_mem_prod (mem_principal_self _)
    (tendsto_abs_cocompact_atTop.eventually_ge_atTop 1)] with q ⟨hq, ht⟩
  set s : ℂ := q.1 + q.2 * I with hs
  have him : 1 ≤ |s.im| := by simpa [hs] using ht
  have h := hC s (by simpa [hs] using hq)
  rw [LFunctionTrivChar₁_one_apply_of_ne_one (ne_one_of_one_le_abs_im him), norm_mul] at h
  simpa [hs, Function.comp_def] using
    (le_mul_of_one_le_left (norm_nonneg _) (one_le_norm_sub_one him)).trans h

/-- A product of `ζ` with a function of rapid decay on a vertical strip has rapid decay. -/
theorem isBigO_riemannZeta_mul {M : ℂ → ℂ} {u v : ℝ}
    (hM : ∀ K : ℝ, (fun q : ℝ × ℝ ↦ M (q.1 + q.2 * I)) =O[𝓟 (Icc u v) ×ˢ cocompact ℝ]
      fun q ↦ |q.2| ^ (-K)) (K : ℝ) :
    (fun q : ℝ × ℝ ↦ riemannZeta (q.1 + q.2 * I) * M (q.1 + q.2 * I))
      =O[𝓟 (Icc u v) ×ˢ cocompact ℝ] fun q ↦ |q.2| ^ (-K) := by
  obtain ⟨B, hB⟩ := exists_isBigO_riemannZeta_abs_rpow u v
  refine (hB.mul (hM (B + K))).congr' EventuallyEq.rfl ?_
  filter_upwards [tendsto_snd.eventually
    (tendsto_abs_cocompact_atTop.eventually_gt_atTop (0 : ℝ))] with q hq
  rw [← Real.rpow_add hq]
  ring_nf

end TauCeti

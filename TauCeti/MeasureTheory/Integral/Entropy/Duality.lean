/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Bounds.Defs
public import TauCeti.MeasureTheory.Integral.Entropy.Basic
import TauCeti.Analysis.SpecialFunctions.Log.MulLog

/-!
# Duality and variational formulas for entropy

For an a.e. nonnegative function `g` with `g` and `g log g` integrable, the entropy
`Ent_μ(g) = ∫ g log g dμ - (∫ g dμ) log (∫ g dμ)` has two variational descriptions.

* **Duality.** `Ent_μ(g)` is the least upper bound of `∫ U g dμ` over the functions `U` with
  `∫ exp U dμ = 1` and `U g` integrable. The upper bound is the Fenchel–Young inequality
  `x U ≤ x log x - x log m - x + m exp U` for `x ≥ 0` and `m > 0`, integrated with
  `x = g` and `m = ∫ g`; the supremum is approached by `U = log ((g + s) / (∫ g + s μ(univ)))`
  as `s → 0⁺`, which comes within `s μ(univ)` of `Ent_μ(g)`.
* **Variational formula.** Under a probability measure, `Ent_μ(g)` is the infimum over `u > 0` of
  the expected Bregman divergence `∫ (g (log g - log u) - (g - u)) dμ` of `x log x`, attained at
  `u = ∫ g` when `∫ g > 0`. This file proves the lower bound `Ent_μ(g) ≤ …`, the nonnegativity
  of the Bregman divergence from `u` to `∫ g`.

## Main results

* `MeasureTheory.Measure.integral_mul_le_entropy`: `∫ U g dμ ≤ Ent_μ(g)` whenever
  `∫ exp U dμ = 1` and `U g` is integrable, for every measure `μ`.
* `MeasureTheory.Measure.isLUB_entropy`: the duality formula, for a finite nonzero measure.
* `MeasureTheory.Measure.entropy_le_integral_mul_log_sub`: the variational formula
  `Ent_μ(g) ≤ ∫ (g (log g - log u) - (g - u)) dμ` for `u > 0` and a probability measure `μ`.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities: A Nonasymptotic Theory of
  Independence*, Oxford University Press, 2013, Theorem 4.13, p. 97, Remark 4.3, p. 98, and
  Theorem 4.16 and Corollary 4.17, p. 100.
* R. van Handel, *Probability in High Dimension*, lecture notes, 2016, Lemma 3.15, p. 57.
-/

public section

open Real

namespace MeasureTheory.Measure

variable {α : Type*} {mα : MeasurableSpace α}

private theorem integral_mul_log_sub_mul_log_sub (μ : Measure α) {g : α → ℝ}
    (hgi : Integrable g μ) (hgl : Integrable (fun x ↦ g x * log (g x)) μ) (c : ℝ) :
    ∫ x, (g x * log (g x) - g x * log c - g x) ∂μ =
      ∫ x, g x * log (g x) ∂μ - (∫ x, g x ∂μ) * log c - ∫ x, g x ∂μ := by
  have hi : Integrable (fun x ↦ g x * log (g x) - g x * log c) μ :=
    hgl.sub (hgi.mul_const _)
  rw [integral_sub hi hgi, integral_sub hgl (hgi.mul_const _), integral_mul_const]

/-- **Entropy dominates the dual pairing.** If `g` is a.e. nonnegative with `g` and `g log g`
integrable, then `∫ U g dμ ≤ Ent_μ(g)` for every `U` with `∫ exp U dμ = 1` and `U g` integrable.
No finiteness of `μ` is needed. -/
theorem integral_mul_le_entropy (μ : Measure α) {g U : α → ℝ} (hg : 0 ≤ᵐ[μ] g)
    (hgi : Integrable g μ) (hgl : Integrable (fun x ↦ g x * log (g x)) μ)
    (hU : ∫ x, exp (U x) ∂μ = 1) (hUg : Integrable (fun x ↦ U x * g x) μ) :
    ∫ x, U x * g x ∂μ ≤ entropy μ g := by
  have hUi : Integrable (fun x ↦ exp (U x)) μ :=
    Integrable.of_integral_ne_zero (by rw [hU]; exact one_ne_zero)
  set m := ∫ x, g x ∂μ with hm_def
  rcases (integral_nonneg_of_ae hg).eq_or_lt with hm | hm
  · -- If `∫ g = 0`, then `g = 0` almost everywhere and both sides vanish.
    have hg0 : g =ᵐ[μ] fun _ ↦ 0 := (integral_eq_zero_iff_of_nonneg_ae hg hgi).1 hm.symm
    rw [entropy_congr_ae μ hg0, entropy_zero, integral_eq_zero_of_ae]
    filter_upwards [hg0] with x hx
    simp [hx]
  -- The Fenchel–Young inequality `g U ≤ g log g - g log m - g + m exp U`.
  have hpt : ∀ᵐ x ∂μ, U x * g x ≤ g x * log (g x) - g x * log m - g x + m * exp (U x) := by
    filter_upwards [hg] with x hx
    have h := mul_log_sub_mul_log_ge (mul_pos hm (exp_pos (U x))) hx
    rw [log_mul hm.ne' (exp_pos _).ne', log_exp] at h
    linarith
  have i₂ : Integrable (fun x ↦ g x * log (g x) - g x * log m - g x) μ :=
    (hgl.sub (hgi.mul_const _)).sub hgi
  have hint : Integrable (fun x ↦ g x * log (g x) - g x * log m - g x + m * exp (U x)) μ :=
    i₂.add (hUi.const_mul m)
  refine (integral_mono_ae hUg hint hpt).trans_eq ?_
  rw [integral_add i₂ (hUi.const_mul m), integral_mul_log_sub_mul_log_sub μ hgi hgl,
    integral_const_mul, hU, ← hm_def, entropy_def]
  ring

/-- **The duality formula for entropy.** For a finite nonzero measure `μ` and an a.e. nonnegative
`g` with `g` and `g log g` integrable, `Ent_μ(g)` is the least upper bound of `∫ U g dμ` over the
`U` with `exp U` integrable, `∫ exp U dμ = 1` and `U g` integrable. -/
theorem isLUB_entropy (μ : Measure α) [IsFiniteMeasure μ] [NeZero μ] {g : α → ℝ}
    (hg : 0 ≤ᵐ[μ] g) (hgi : Integrable g μ) (hgl : Integrable (fun x ↦ g x * log (g x)) μ) :
    IsLUB {r | ∃ U : α → ℝ, Integrable (fun x ↦ exp (U x)) μ ∧
        ∫ x, exp (U x) ∂μ = 1 ∧ Integrable (fun x ↦ U x * g x) μ ∧
          r = ∫ x, U x * g x ∂μ}
      (entropy μ g) := by
  refine ⟨?_, fun b hb ↦ ?_⟩
  · rintro r ⟨U, -, hU, hUg, rfl⟩
    exact integral_mul_le_entropy μ hg hgi hgl hU hUg
  set m := ∫ x, g x ∂μ with hm_def
  set c := μ.real Set.univ
  have hm : 0 ≤ m := integral_nonneg_of_ae hg
  have hc : 0 < c := measureReal_univ_pos
  -- For `x ≥ 0` and `s > 0`: `x log x ≤ x log (x + s) ≤ x log x + s`.
  have hle (x s : ℝ) (hx : 0 ≤ x) (hs : 0 < s) : x * log (x + s) ≤ x * log x + s := by
    linarith [sub_le_mul_log_sub_mul_log hx (add_pos_of_nonneg_of_pos hx hs).le
      (fun h ↦ by linarith)]
  have hge (x s : ℝ) (hx : 0 ≤ x) (hs : 0 < s) : x * log x ≤ x * log (x + s) := by
    rcases hx.eq_or_lt with rfl | hx
    · simp
    exact mul_le_mul_of_nonneg_left (log_le_log hx (by linarith)) hx.le
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  -- The function `U = log ((g + s) / (m + s c))` with `s c = ε`.
  set s := ε / c
  have hs : 0 < s := div_pos hε hc
  have hmsc : 0 < m + s * c := by positivity
  have hgs : Integrable (fun x ↦ g x * log (g x + s)) μ := by
    have hbd : Integrable (fun x ↦ |g x * log (g x)| + s) μ := hgl.abs.add (integrable_const s)
    refine hbd.mono' (hgi.1.mul (measurable_log.comp_aemeasurable
      (hgi.1.aemeasurable.add_const s)).aestronglyMeasurable) ?_
    filter_upwards [hg] with x hx
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hle _ _ hx hs, hge _ _ hx hs, le_abs_self (g x * log (g x)),
      neg_abs_le (g x * log (g x))]
  set U : α → ℝ := fun x ↦ log ((g x + s) / (m + s * c))
  have hexp : (fun x ↦ exp (U x)) =ᵐ[μ] fun x ↦ (g x + s) / (m + s * c) := by
    filter_upwards [hg] with x (hx : 0 ≤ g x)
    exact exp_log (div_pos (by linarith) hmsc)
  have hexp1 : ∫ x, exp (U x) ∂μ = 1 := by
    rw [integral_congr_ae hexp, integral_div, integral_add hgi (integrable_const s),
      integral_const, smul_eq_mul, ← hm_def, mul_comm c s]
    exact div_self hmsc.ne'
  have hUg : (fun x ↦ U x * g x) =ᵐ[μ] fun x ↦ g x * log (g x + s) - g x * log (m + s * c) := by
    filter_upwards [hg] with x (hx : 0 ≤ g x)
    simp only [U]
    rw [log_div (show g x + s ≠ 0 by linarith) hmsc.ne']
    ring
  have hval := hb ⟨U, ((hgi.add (integrable_const s)).div_const _).congr hexp.symm, hexp1,
    (hgs.sub (hgi.mul_const _)).congr hUg.symm, rfl⟩
  rw [integral_congr_ae hUg, integral_sub hgs (hgi.mul_const _), integral_mul_const,
    ← hm_def] at hval
  have h₁ := integral_mono_ae hgl hgs (by filter_upwards [hg] with x hx using hge _ _ hx hs)
  have h₂ := hle m (s * c) hm (mul_pos hs hc)
  have hsc : s * c = ε := div_mul_cancel₀ ε hc.ne'
  rw [entropy_def, ← hm_def]
  linarith

/-- **The variational formula for entropy.** For a probability measure `μ`, an a.e. nonnegative
`g` with `g` and `g log g` integrable, and `u > 0`,
`Ent_μ(g) ≤ ∫ (g (log g - log u) - (g - u)) dμ`, the expected Bregman divergence of `x log x`
from `u` to `g`. At `u = ∫ g > 0` the right side is `Ent_μ(g)`. -/
theorem entropy_le_integral_mul_log_sub (μ : Measure α) [IsProbabilityMeasure μ] {g : α → ℝ}
    (hg : 0 ≤ᵐ[μ] g) (hgi : Integrable g μ) (hgl : Integrable (fun x ↦ g x * log (g x)) μ)
    {u : ℝ} (hu : 0 < u) :
    entropy μ g ≤ ∫ x, (g x * (log (g x) - log u) - (g x - u)) ∂μ := by
  set m := ∫ x, g x ∂μ with hm_def
  have hm : 0 ≤ m := integral_nonneg_of_ae hg
  have hrhs : ∫ x, (g x * (log (g x) - log u) - (g x - u)) ∂μ =
      ∫ x, g x * log (g x) ∂μ - m * log u - m + u := by
    have i₂ : Integrable (fun x ↦ g x * log (g x) - g x * log u - g x) μ :=
      (hgl.sub (hgi.mul_const _)).sub hgi
    have hpt : (fun x ↦ g x * (log (g x) - log u) - (g x - u)) =
        fun x ↦ g x * log (g x) - g x * log u - g x + u := by
      ext x
      ring
    rw [hpt, integral_add i₂ (integrable_const u), integral_mul_log_sub_mul_log_sub μ hgi hgl,
      integral_const, probReal_univ, one_smul]
  -- The Bregman divergence `m log m - m log u - m + u` from `u` to `m` is nonnegative.
  have hbreg := sub_le_mul_log_sub_mul_log hm hu.le (fun h ↦ absurd h hu.ne')
  rw [hrhs, entropy_def, ← hm_def]
  linarith

end MeasureTheory.Measure

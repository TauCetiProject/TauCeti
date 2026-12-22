/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.DirichletCharacter.LFunction.Entire
public import Mathlib.Order.Filter.AtTopBot.Basic
import TauCeti.NumberTheory.DirichletCharacter.Basic
import TauCeti.NumberTheory.DirichletCharacter.Conductor
import TauCeti.NumberTheory.DirichletCharacter.LFunction.ChangeLevel
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.ClassicalRegion.Basic

/-!
# A uniform zero-free region of polynomial width from the classical region

Let `c > 0`. For `l` large, every Dirichlet character `χ` modulo `q ≤ e ^ l` whose L-function,
when `χ` is real and nonprincipal, has no zero in `[1 - c / l, 1)` satisfies: `E_χ(s) ≠ 0` and
`‖E_χ′/E_χ(s)‖ ≤ 2 l ^ 25` at every `s` with `Re s ≥ 1 - l ^ (-25)` and `|s| ≤ e ^ l`. This
follows from the bound in the classical region,
`TauCeti.exists_entireLFunction_ne_zero_and_norm_logDeriv_le_log_sq`: there
`log (q (|Im s| + 3)) ≤ 2 l + 2`, the region of width `l ^ (-25)` lies in the classical region,
and an exceptional zero `β` has `β < 1 - c / l`, so `‖s - β‖ ≥ c / (2 l)`.

A lower bound `(1 - β) log q' ≥ c₂` for the real zeros of the primitive real characters of
conductor `q'` removes the hypothesis on `χ`: a real zero of `L(·, χ)` in `(0, 1)` is one of
`L(·, ψ)` for the primitive character `ψ` inducing `χ`, whose conductor is at most `q ≤ e ^ l`.

## Main results

* `TauCeti.eventually_entireLFunction_ne_zero_and_norm_logDeriv_le_of_forall_real`: the region
  of width `l ^ (-25)`, uniformly in the characters modulo `q ≤ e ^ l` with no real zero in
  `[1 - c / l, 1)`.
* `TauCeti.eventually_entireLFunction_ne_zero_and_norm_logDeriv_le_of_forall_primitive`: the
  same region for every character modulo `q ≤ e ^ l`, given `(1 - β) log q' ≥ c₂` for the real
  zeros `β` of the real primitive nonprincipal characters.

## References

* H. L. Montgomery and R. C. Vaughan, *Multiplicative Number Theory I. Classical Theory*
  (2007), Theorem 11.3.
-/

public section

open Complex Filter

namespace TauCeti

/-- **A uniform region of width `l ^ (-25)`.** Let `c > 0`. For all large `l`, every Dirichlet
character `χ` modulo `q ≤ e ^ l` such that, if `χ` is real and nonprincipal, `L(x, χ) ≠ 0` for
real `x ∈ [1 - c / l, 1)`, satisfies `E_χ(s) ≠ 0` and `‖E_χ′/E_χ(s)‖ ≤ 2 l ^ 25` at every `s`
with `Re s ≥ 1 - 1 / l ^ 25` and `‖s‖ ≤ e ^ l`. -/
theorem eventually_entireLFunction_ne_zero_and_norm_logDeriv_le_of_forall_real {c : ℝ}
    (hc : 0 < c) :
    ∀ᶠ l : ℝ in atTop, ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), (q : ℝ) ≤ Real.exp l →
      (χ ^ 2 = 1 → χ ≠ 1 → ∀ x : ℝ, 1 - c / l ≤ x → x < 1 → χ.LFunction x ≠ 0) →
      ∀ s : ℂ, 1 - 1 / l ^ 25 ≤ s.re → ‖s‖ ≤ Real.exp l →
        χ.entireLFunction s ≠ 0 ∧ ‖logDeriv χ.entireLFunction s‖ ≤ 2 * l ^ 25 := by
  obtain ⟨c₁, C₁, hc₁, hR⟩ := exists_entireLFunction_ne_zero_and_norm_logDeriv_le_log_sq
  filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop (4 / c₁),
    eventually_ge_atTop (8 * |C₁| + 1), eventually_ge_atTop (2 / c)] with l hl2 hlc hlC hlc'
    q _ χ hq hreal s hs hsl
  have hl0 : 0 < l := by linarith
  have hl1 : 1 ≤ l := by linarith
  have hpow : l ≤ l ^ 23 := le_self_pow₀ hl1 (by norm_num)
  -- The size of `ℒ(s) = log (q (|Im s| + 3))`: between `log 3` and `2 l + 2`.
  set L := Real.log (q * (|s.im| + 3))
  have hq1 : (1 : ℝ) ≤ q := Nat.one_le_cast.mpr NeZero.one_le
  have hL0 : 0 < L := Real.log_pos (by nlinarith [abs_nonneg s.im])
  have hL : L ≤ 2 * l + 2 := by
    have he : (4 : ℝ) ≤ Real.exp 2 := by
      have h := Real.add_one_le_exp 1
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith
    have hel : 1 ≤ Real.exp l := Real.one_le_exp hl0.le
    have him : |s.im| ≤ Real.exp l := (abs_im_le_norm s).trans hsl
    have hprod : (q : ℝ) * (|s.im| + 3) ≤ Real.exp (2 * l + 2) := by
      rw [show 2 * l + 2 = l + (l + 2) by ring, Real.exp_add, Real.exp_add]
      have h3 : |s.im| + 3 ≤ Real.exp l * Real.exp 2 := by nlinarith [hel, he, him]
      exact mul_le_mul hq h3 (by positivity) (Real.exp_pos l).le
    calc L ≤ Real.log (Real.exp (2 * l + 2)) :=
          Real.log_le_log (by nlinarith [abs_nonneg s.im]) hprod
      _ = 2 * l + 2 := Real.log_exp _
  -- The region of width `l ^ (-25)` lies in the classical region.
  have hwidth : 1 / l ^ 25 ≤ c₁ / L := by
    have h24 : l ≤ l ^ 24 := le_self_pow₀ hl1 (by norm_num)
    have hc4 : 4 ≤ c₁ * l ^ 24 := by
      have := (div_le_iff₀ hc₁).mp hlc
      nlinarith
    rw [div_le_div_iff₀ (by positivity) hL0]
    calc 1 * L ≤ 2 * l + 2 := by linarith
      _ ≤ 4 * l := by linarith
      _ ≤ c₁ * l ^ 24 * l := by nlinarith
      _ = c₁ * l ^ 25 := by ring
  have hsreg : 1 - c₁ / L ≤ s.re := by linarith
  -- The bound `|C₁| ℒ(s) ^ 2 + 2 l ≤ 2 l ^ 25`.
  have hsq : C₁ * L ^ 2 ≤ |C₁| * (4 * l) ^ 2 := by
    have : L ^ 2 ≤ (4 * l) ^ 2 := pow_le_pow_left₀ hL0.le (by linarith) 2
    calc C₁ * L ^ 2 ≤ |C₁| * L ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
      _ ≤ |C₁| * (4 * l) ^ 2 := mul_le_mul_of_nonneg_left this (abs_nonneg _)
  have hfinal : |C₁| * (4 * l) ^ 2 + l ^ 2 ≤ 2 * l ^ 25 := by
    have h2 : 16 * |C₁| + 1 ≤ 2 * l ^ 23 := by linarith
    calc |C₁| * (4 * l) ^ 2 + l ^ 2 = (16 * |C₁| + 1) * l ^ 2 := by ring
      _ ≤ 2 * l ^ 23 * l ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
      _ = 2 * l ^ 25 := by ring
  have hcl : 2 ≤ c * l := by
    have := (div_le_iff₀ hc).mp hlc'
    linarith
  rcases hR q χ with hA | ⟨β, hsq1, hχ1, hβ, hB⟩
  · obtain ⟨hE, hbound⟩ := hA s hsreg
    exact ⟨hE, by linarith [sq_nonneg l]⟩
  · -- The exceptional zero lies left of `1 - c / l`, so it is at distance at least `c / (2 l)`.
    have hβ1 : β < 1 - c / l := by
      by_contra! h
      have hβlt : β < 1 := by
        by_contra! h'
        exact χ.entireLFunction_ne_zero_of_one_le_re (by simpa using h') hβ
      exact hreal hsq1 hχ1 β h hβlt ((χ.entireLFunction_eq_zero_iff.mp hβ).1)
    have h25 : 1 / l ^ 25 ≤ c / (2 * l) := by
      have h24 : l ≤ l ^ 24 := le_self_pow₀ hl1 (by norm_num)
      have : 2 ≤ c * l ^ 24 := by nlinarith [h24, hc]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [this]
    have hgap : c / (2 * l) ≤ ‖s - β‖ := by
      have := re_le_norm (s - β)
      rw [sub_re, ofReal_re] at this
      have h2l : c / (2 * l) = c / l - c / (2 * l) := by field_simp; ring
      linarith
    have hsβ : s ≠ β := by
      intro h
      rw [h, sub_self, norm_zero] at hgap
      have : (0 : ℝ) < c / (2 * l) := by positivity
      linarith
    obtain ⟨hE, hbound⟩ := hB s hsreg hsβ
    have hinv : 1 / ‖s - β‖ ≤ l ^ 2 := by
      have hpos : (0 : ℝ) < c / (2 * l) := by positivity
      rw [div_le_iff₀ (hpos.trans_le hgap)]
      calc (1 : ℝ) ≤ l ^ 2 * (c / (2 * l)) := by
            rw [show l ^ 2 * (c / (2 * l)) = c * l / 2 by field_simp]
            linarith
        _ ≤ l ^ 2 * ‖s - β‖ := mul_le_mul_of_nonneg_left hgap (sq_nonneg _)
    exact ⟨hE, by linarith⟩

/-- **The uniform region without a hypothesis on the characters.** Let `c₂ > 0`, and suppose
that every real zero `β ∈ (0, 1)` of `L(·, ψ)`, for every real primitive nonprincipal Dirichlet
character `ψ` of conductor `q' ≥ 3`, satisfies `(1 - β) log q' ≥ c₂`. Then for all large `l`,
every Dirichlet character `χ` modulo `q ≤ e ^ l` satisfies `E_χ(s) ≠ 0` and
`‖E_χ′/E_χ(s)‖ ≤ 2 l ^ 25` at every `s` with `Re s ≥ 1 - 1 / l ^ 25` and `‖s‖ ≤ e ^ l`. -/
theorem eventually_entireLFunction_ne_zero_and_norm_logDeriv_le_of_forall_primitive {c₂ : ℝ}
    (hc₂ : 0 < c₂)
    (H : ∀ (q' : ℕ) [NeZero q'] (ψ : DirichletCharacter ℂ q'), ψ.IsPrimitive → ψ ^ 2 = 1 →
      ψ ≠ 1 → 3 ≤ q' → ∀ β : ℝ, 0 < β → β < 1 → ψ.LFunction β = 0 →
        c₂ ≤ (1 - β) * Real.log q') :
    ∀ᶠ l : ℝ in atTop, ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), (q : ℝ) ≤ Real.exp l →
      ∀ s : ℂ, 1 - 1 / l ^ 25 ≤ s.re → ‖s‖ ≤ Real.exp l →
        χ.entireLFunction s ≠ 0 ∧ ‖logDeriv χ.entireLFunction s‖ ≤ 2 * l ^ 25 := by
  filter_upwards [eventually_entireLFunction_ne_zero_and_norm_logDeriv_le_of_forall_real
    (half_pos hc₂), eventually_gt_atTop c₂] with l hl hlc q _ χ hq
  refine hl q χ hq fun hsq hχ1 x hx hx1 hLx ↦ ?_
  have hl0 : 0 < l := hc₂.trans hlc
  -- Pass to the primitive character `ψ` inducing `χ`, of conductor `3 ≤ q' ≤ q ≤ e ^ l`.
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hδ : c₂ / 2 / l < 1 := by
    rw [div_lt_one hl0]
    linarith
  have hx0 : 0 < x := by linarith
  have hψx : χ.primitiveCharacter.LFunction x = 0 :=
    (χ.LFunction_primitiveCharacter_eq_zero_iff (by simpa using hx0)
      (.inl (mt χ.primitiveCharacter_eq_one_iff.mp hχ1))).mpr hLx
  have key := H χ.conductor χ.primitiveCharacter χ.primitiveCharacter_isPrimitive
    ((χ.primitiveCharacter_pow_eq_one_iff 2).mpr hsq)
    (mt χ.primitiveCharacter_eq_one_iff.mp hχ1)
    (DirichletCharacter.three_le_conductor_of_ne_one hχ1) x hx0 hx1 hψx
  have hcond : (χ.conductor : ℝ) ≤ q :=
    mod_cast Nat.le_of_dvd (NeZero.pos q) χ.conductor_dvd_level
  have hlog0 : 0 ≤ Real.log χ.conductor := Real.log_natCast_nonneg _
  have hlog : Real.log χ.conductor ≤ l := by
    have h3 : (0 : ℝ) < χ.conductor := mod_cast Nat.pos_of_ne_zero χ.conductor_ne_zero
    calc Real.log χ.conductor ≤ Real.log (Real.exp l) := Real.log_le_log h3 (hcond.trans hq)
      _ = l := Real.log_exp l
  have : (1 - x) * Real.log χ.conductor ≤ c₂ / 2 / l * l :=
    mul_le_mul (by linarith) hlog hlog0 (by positivity)
  rw [div_mul_cancel₀ _ hl0.ne'] at this
  linarith

end TauCeti

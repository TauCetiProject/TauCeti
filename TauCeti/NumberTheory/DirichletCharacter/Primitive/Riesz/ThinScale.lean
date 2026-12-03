/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.DirichletCharacter.Primitive.Riesz
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Riesz.ThinScale
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Riesz.UniformTransfer
import TauCeti.NumberTheory.LSeries.RiemannZeta.PrimeNumberRemainder

/-!
# Thin-scale Riesz bounds from the character prime number theorem

Partial summation transfers the character prime number estimate to a first Riesz estimate with
an exceptional term. A fixed gap from one makes that term negligible when the logarithm of the
conductor is at most a power `α < 1` of the logarithm of the cutoff. The thin-scale exponential
rate can be chosen before the gap, the family of characters and the scale exponent. The trivial
character uses the unconditional Riemann zeta bound instead of a twisted prime sum hypothesis.

The conductor-uniform prime sum input is the form of Iwaniec–Kowalski, *Analytic Number Theory*,
Theorem 5.27. For the thin-scale application, see Levent Alpöge's
`ShortIntervalPrimes.Conclusion6` (<https://github.com/leanprover-community/riemann-hypothesis>).
-/

public section

open Filter Real Set
open scoped ArithmeticFunction

namespace TauCeti.PrimitiveDirichletCharacter

/-- The principal remainder has a unit-constant bound at the thin-scale exponent, for any
rate strictly below its square-root logarithmic rate. -/
private theorem eventually_norm_rieszRemainder_one_le {p α C : ℝ} {k : ℝ}
    (hk : k < p) (hα : 1 / 2 ≤ α)
    (hp : ∀ y : ℝ, 1 ≤ y → ‖(1 : PrimitiveDirichletCharacter).rieszRemainder y‖ ≤
      C * y * exp (-p * √(log y))) (hk₀ : 0 ≤ k) :
    ∀ᶠ y : ℝ in atTop,
      ‖(1 : PrimitiveDirichletCharacter).rieszRemainder y‖ ≤ y * exp (-k * log y ^ (1 - α)) := by
  have hs := (tendsto_sqrt_atTop.comp tendsto_log_atTop).eventually_ge_atTop
    (log (max C 1) / (p - k))
  filter_upwards [hs, eventually_ge_atTop (exp 1)] with y hs hy
  have hy₁ : 1 ≤ y := (one_le_exp zero_le_one).trans hy
  have hl : 1 ≤ log y := (le_log_iff_exp_le (zero_lt_one.trans_le hy₁)).2 hy
  have hpow : log y ^ (1 - α) ≤ √(log y) := by
    rw [sqrt_eq_rpow]
    exact rpow_le_rpow_of_exponent_le hl (by linarith)
  have hC : C ≤ exp ((p - k) * √(log y)) := by
    rw [Function.comp_apply, div_le_iff₀ (sub_pos.mpr hk)] at hs
    refine (le_max_left C 1).trans ?_
    rw [← log_le_iff_le_exp (zero_lt_one.trans_le (le_max_right _ _))]
    exact hs.trans_eq (mul_comm _ _)
  calc
    _ ≤ C * y * exp (-p * √(log y)) := hp y hy₁
    _ ≤ exp ((p - k) * √(log y)) * y * exp (-p * √(log y)) := by gcongr
    _ = y * exp (-k * √(log y)) := by rw [mul_comm _ y, mul_assoc, ← exp_add]; congr 2; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (mul_le_mul_of_nonpos_left hpow (neg_nonpos.mpr hk₀))) (zero_le_one.trans hy₁)

/-- Transfer a conductor-uniform prime sum estimate for the nonprincipal members of a family
into a unit-constant thin-scale Riesz bound for all its members. The prime sum estimate is
needed only at large cutoffs with `q ≤ √t`. The optional exceptional exponents must lie in
`[1/2, 1 - δ]`; the output exponential rate is uniform in the gap `δ`, the family, and the
scale exponent `α`. -/
theorem exists_eventually_norm_rieszRemainder_le_of_prime_estimate {c : ℝ} (hc : 0 < c)
    (C X₀ : ℝ) :
    ∃ k > 0, ∀ {α δ : ℝ}, 1 / 2 ≤ α → α < 1 → 0 < δ →
      ∀ {S : Set PrimitiveDirichletCharacter} (exception : PrimitiveDirichletCharacter → Option ℝ),
      (∀ χ ∈ S, χ ≠ 1 → ∀ β ∈ exception χ, 1 / 2 ≤ β ∧ β ≤ 1 - δ) →
      (∀ χ ∈ S, χ ≠ 1 → ∀ t > 1, X₀ ≤ t → (χ.level : ℝ) ≤ √t →
        ‖(∑ n ∈ Finset.Icc 1 ⌊t⌋₊, χ.character n * Λ n) +
          ((exception χ).elim 0 (fun β ↦ t ^ β / β) : ℝ)‖ ≤
          C * t * log χ.level ^ 4 * exp (-c * (log t / (√(log t) + log χ.level)))) →
      ∀ᶠ y : ℝ in atTop, ∀ χ ∈ S, log χ.level ≤ log y ^ α →
        ‖χ.rieszRemainder y‖ ≤ y * exp (-k * log y ^ (1 - α)) := by
  obtain ⟨K, _, htransfer⟩ :=
    DirichletCharacter.exists_norm_rieszSum_add_mul_logDeriv_sub_exceptional_le hc C X₀
  obtain ⟨p, hp₀, C₁, _, hp⟩ := exists_norm_rieszRemainder_one_le_mul_exp_neg_mul_sqrt_log
  let k := min (c / 8) (p / 2)
  have hk : 0 < k := lt_min (by positivity) (by positivity)
  refine ⟨k, hk, fun {α δ} hα hα₁ hδ S exception hgap hψ ↦ ?_⟩
  let d := min δ (1 / 2)
  have hd : 0 < d := lt_min hδ (by norm_num)
  have hpr := eventually_norm_rieszRemainder_one_le (k := k)
    (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hp₀)) hα hp hk.le
  have hh := eventually_riesz_error_with_exception_le hα hα₁ (half_pos hc) hd K
  filter_upwards [hpr, hh, eventually_ge_atTop (1 : ℝ)] with y hpr hh hy χ hχ hlev
  by_cases hχ₀ : χ = 1
  · simpa only [hχ₀] using hpr
  have hχ₁ : χ.character ≠ 1 := fun h ↦ hχ₀ ((character_eq_one_iff χ).mp h)
  let β : ℝ := (exception χ).getD (1 / 2)
  let e : ℝ := if (exception χ).isSome then 1 else 0
  have hβ : 1 / 2 ≤ β ∧ β ≤ 1 - d := by
    cases hex : exception χ with
    | none => simpa [β, hex] using (by linarith [min_le_right δ (1 / 2)] : (1 / 2 : ℝ) ≤ 1 - d)
    | some β' =>
      obtain ⟨hb, hb'⟩ := hgap χ hχ hχ₀ β' (by simp [hex])
      simpa [β, hex, d] using And.intro hb (hb'.trans (sub_le_sub_left (min_le_left δ (1 / 2)) 1))
  have he₀ : 0 ≤ e := by dsimp only [e]; split <;> norm_num
  have he₁ : e ≤ 1 := by dsimp only [e]; split <;> norm_num
  have hβ₁ : β < 1 := by linarith [hβ.2]
  have ht := htransfer hχ₁ hβ.1 hβ₁ (by rwa [abs_of_nonneg he₀]) (fun t ht hx hq ↦ by
    have hs := hψ χ hχ hχ₀ t ht hx hq
    cases hex : exception χ <;> simpa [β, e, hex] using hs) y hy
  rw [← rieszRemainder_of_ne_one hχ₀] at ht
  let E : ℝ := e * (y ^ β / (β * (1 - β)))
  have hE : 0 ≤ E := by
    have : 0 ≤ β := by linarith [hβ.1]
    have : 0 ≤ 1 - β := by linarith
    positivity
  have hrate : k ≤ c / 2 / 4 := (min_le_left _ _).trans_eq (by ring)
  calc
    ‖χ.rieszRemainder y‖ ≤ ‖χ.rieszRemainder y - (E : ℂ)‖ + E := by
      simpa only [sub_add_cancel, Complex.norm_real, Real.norm_of_nonneg hE] using
        norm_add_le (χ.rieszRemainder y - (E : ℂ)) (E : ℂ)
    _ ≤ y * exp (-(c / 2 / 4) * log y ^ (1 - α)) := (add_le_add ht le_rfl).trans (by
      simpa only [E, mul_div_assoc] using hh χ.level hlev β e hβ.1 hβ.2 he₁)
    _ ≤ _ := by gcongr; exact rpow_nonneg (log_nonneg hy) _

end TauCeti.PrimitiveDirichletCharacter

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import TauCeti.Analysis.Asymptotics.Expansion.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Calculus.MeanValue.Infinity

/-!
# The expansion of a derivative in the exponential coordinate

An asymptotic expansion may not in general be differentiated term by term. But if the derivative
has an asymptotic expansion at all, its coefficients are those of the termwise derivative. This file
proves this for expansions in the powers of `z = z₀ eˣ` as `x → -∞`, that is, along a ray to the
origin, and for a derivative multiplied by a power of `z`, as it occurs in a differential equation
with an irregular singular point (`Asymptotics.HasAsymptoticExpansion.coeff_eq_of_hasDerivAt`). No
holomorphy is assumed, in contrast to Ritt's theorem
(`Asymptotics.HasAsymptoticExpansion.deriv_sector`), where the expansion of the derivative is part
of the conclusion.

The proof is by strong induction on the index: the remainder of `f`, divided by the right power of
`z`, converges together with its derivative, so the limit of the derivative is `0`.
-/

public section

open Filter Finset
open scoped Topology

namespace Asymptotics

/-- The scaled remainder `w ^ (r - m) (f - ∑_{n < m - r} wⁿ cₙ)` tends to the coefficient
`c (m - r)`, read as `0` for `m < r`. -/
private lemma HasAsymptoticExpansion.tendsto_scaled_remainder {α E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {l : Filter α} {w : α → ℂ} {f : α → E} {c : ℕ → E}
    (hw : Tendsto w l (𝓝 0)) (hw₀ : ∀ x, w x ≠ 0)
    (hf : HasAsymptoticExpansion l (fun n x ↦ w x ^ n) c f) (r m : ℕ) :
    Tendsto (fun x ↦ ((w x ^ m)⁻¹ * w x ^ r) • (f x - ∑ n ∈ range (m - r), w x ^ n • c n)) l
      (𝓝 (if r ≤ m then c (m - r) else 0)) := by
  by_cases h : r ≤ m
  · rw [ite_eq_left h]
    refine (((isAsymptoticScale_pow hw).hasAsymptoticExpansion_iff_tendsto
      fun n ↦ .of_forall fun x ↦ pow_ne_zero n (hw₀ x)).1 hf (m - r)).congr fun x ↦ ?_
    rw [pow_sub₀ _ (hw₀ x) h, mul_inv, inv_inv]
  · rw [ite_eq_right h]
    have h₁ : Tendsto (fun x ↦ w x ^ (r - m)) l (𝓝 0) := by
      simpa [Nat.sub_ne_zero_of_lt (not_le.1 h)] using hw.pow (r - m)
    refine (by simpa using h₁.smul (hf.tendsto_coeff_zero_of_pow hw) :
      Tendsto (fun x ↦ w x ^ (r - m) • f x) l (𝓝 0)).congr fun x ↦ ?_
    rw [pow_sub₀ _ (hw₀ x) (not_le.1 h).le, mul_comm, Nat.sub_eq_zero_of_le (not_le.1 h).le,
      range_zero, sum_empty, sub_zero]

/-- The derivative of `w ^ (r - m) g` for a function `w` with `w' = w`. -/
private lemma hasDerivAt_inv_pow_mul_pow_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {w : ℝ → ℂ} {g : ℝ → E} {g' : E} {x : ℝ} (hw : HasDerivAt w (w x) x) (hw₀ : w x ≠ 0)
    (hg : HasDerivAt g g' x) (r m : ℕ) :
    HasDerivAt (fun y ↦ ((w y ^ m)⁻¹ * w y ^ r) • g y)
      (((r : ℂ) - m) • (((w x ^ m)⁻¹ * w x ^ r) • g x) + ((w x ^ m)⁻¹ * w x ^ r) • g') x := by
  convert (((hw.pow m).fun_inv (pow_ne_zero m hw₀)).mul (hw.pow r)).smul hg using 1
  have hp (n : ℕ) : (n : ℂ) * w x ^ (n - 1) * w x = n * w x ^ n := by
    rcases n with _ | n
    · simp
    · rw [Nat.add_sub_cancel, mul_assoc, ← pow_succ]
  simp only [hp, Pi.pow_apply, Pi.mul_apply]
  rw [add_comm, smul_smul]
  congr 2
  field_simp
  ring

/-- **The expansion of a derivative.** Let `z = z₀ eˣ`, `z₀ ≠ 0`, run along a ray to the origin as
`x → -∞`. If `f` has the expansion `∑ zⁿ cₙ`, and `z ^ r f'`, where `f' = df/dx = z df/dz`, has some
expansion `∑ zⁿ dₙ`, then the second expansion is the first one differentiated term by term. -/
theorem HasAsymptoticExpansion.coeff_eq_of_hasDerivAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {z₀ : ℂ} (hz₀ : z₀ ≠ 0) {f f' : ℝ → E} {c d : ℕ → E} {r : ℕ}
    (hd : ∀ᶠ x in atBot, HasDerivAt f (f' x) x)
    (hf : HasAsymptoticExpansion atBot (fun n x ↦ (z₀ * Complex.exp (x : ℝ)) ^ n) c f)
    (hf' : HasAsymptoticExpansion atBot (fun n x ↦ (z₀ * Complex.exp (x : ℝ)) ^ n) d
      fun x ↦ (z₀ * Complex.exp x) ^ r • f' x) (m : ℕ) :
    d m = if r ≤ m then (m - r) • c (m - r) else 0 := by
  set w : ℝ → ℂ := fun x ↦ z₀ * Complex.exp x
  have hw (x : ℝ) : HasDerivAt w (w x) x := (Complex.hasDerivAt_exp x).comp_ofReal.const_mul z₀
  have hw₀ (x : ℝ) : w x ≠ 0 := mul_ne_zero hz₀ (Complex.exp_ne_zero _)
  have hw₁ : Tendsto w atBot (𝓝 0) := by
    have h : Tendsto (fun x : ℝ ↦ (x : ℂ)) atBot (comap Complex.re atBot) :=
      tendsto_comap_iff.2 (tendsto_id.congr fun x ↦ (Complex.ofReal_re x).symm)
    simpa [w, Function.comp_def] using (Complex.tendsto_exp_comap_re_atBot.comp h).const_mul z₀
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  -- the termwise derivative of the partial sum of `f` that matches the terms of `f'` below `m`
  let S' (x : ℝ) : E := ∑ n ∈ range (m - r), w x ^ n • (n • c n)
  have hS (x : ℝ) : HasDerivAt (fun y ↦ ∑ n ∈ range (m - r), w y ^ n • c n) (S' x) x := by
    refine HasDerivAt.fun_sum fun n _ ↦ ?_
    convert ((hw x).pow n).smul_const (c n) using 1
    rcases n with _ | n
    · simp
    · rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, Nat.add_sub_cancel, pow_succ]
      congr 1
      ring
  have hlim' : Tendsto (fun x ↦ ((w x ^ m)⁻¹ * w x ^ r) • (f' x - S' x)) atBot (𝓝 (d m)) := by
    refine (((isAsymptoticScale_pow hw₁).hasAsymptoticExpansion_iff_tendsto
      fun n ↦ .of_forall fun x ↦ pow_ne_zero n (hw₀ x)).1 hf' m).congr fun x ↦ ?_
    have : ∑ k ∈ range m, w x ^ k • d k = w x ^ r • S' x := by
      rw [sum_congr rfl fun k hk ↦ by rw [ih k (mem_range.1 hk)]]
      simp only [smul_ite, smul_zero, ← sum_filter, S', smul_sum, smul_smul (w x ^ r), ← pow_add]
      refine (sum_nbij' (· + r) (· - r) ?_ ?_ ?_ ?_ ?_).symm <;>
        simp only [mem_range, mem_filter] <;> intro k hk
      any_goals omega
      simp [add_comm]
    rw [this, ← smul_sub, smul_smul]
  -- the scaled remainder converges, and so does its derivative
  have hlim := hf.tendsto_scaled_remainder hw₁ hw₀ r m
  have h := TauCeti.eq_zero_of_tendsto_atBot_of_hasDerivAt
    (hd.mono fun x hx ↦ hasDerivAt_inv_pow_mul_pow_smul (hw x) (hw₀ x) (hx.fun_sub (hS x)) r m)
    hlim ((hlim.const_smul ((r : ℂ) - m)).add hlim')
  rw [eq_neg_of_add_eq_zero_right h, ← neg_smul, neg_sub]
  split_ifs with h
  · rw [← Nat.cast_sub h, Nat.cast_smul_eq_nsmul]
  · rw [smul_zero]

end Asymptotics

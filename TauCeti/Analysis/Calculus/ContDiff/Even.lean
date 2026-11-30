/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.EvenFunction
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Deriv.Parity
import TauCeti.Analysis.Calculus.Hadamard.Basic

/-!
# Whitney's theorem on differentiable even functions

An even function `e : ℝ → F` of class `C^{2k}` is a function of `x²` of class `C^k`: there is
`E : ℝ → F` of class `C^k` with `e x = E (x²)` for every `x`
(`Function.Even.exists_contDiff_apply_sq_eq`). Likewise an odd function of class `C^{2k + 1}` is
`x • E (x²)` with `E` of class `C^k` (`Function.Odd.exists_contDiff_eq_smul_apply_sq`). Half of
the derivatives are lost, and this is sharp: `|x| ^ 3` is even and of class `C²`, while no
function equal to `y ^ (3 / 2)` on `[0, ∞)` is of class `C²` at `0`. The function `E` is
determined on `[0, ∞)`, where `E y = e (√y)`, but not on the negative half-line.

Whitney used this to prove normal forms near folds. In a one-parameter family of functions near a
birth–death point, where a pair of critical points near `±r` exists for the parameter values
`s = r²`, it turns quantities depending evenly on `r` into differentiable functions of `s`.

## Proof

An odd function `g` of class `C^{k + 1}` vanishes at `0`, so Hadamard division
(`ContDiff.exists_contDiff_sub_eq_smul`) writes it as `g x = x • D x` with `D` of class `C^k`,
and `D` is even, since `x • D (-x) = x • D x` for `x ≠ 0`
(`Function.Odd.exists_contDiff_eq_smul`).

For an even `e` of class `C^{2k + 2}`, the derivative `e'` is odd, so `e' x = x • D x` with `D`
even of class `C^{2k}`. By induction `D x / 2 = G (x²)` for some `G` of class `C^k`, and

`E y = e 0 + ∫₀^y G`

has derivative `G`, so it is of class `C^{k + 1}`. The function `x ↦ E (x²) - e x` vanishes at `0`
and has derivative `2x • G (x²) - e' x = x • D x - e' x = 0`, so it vanishes identically. The
start of the induction is `E = e ∘ √`, using `√(x²) = |x|` and the evenness of `e`.

## Main results

* `Function.Odd.exists_contDiff_eq_smul`: an odd `C^{k + 1}` function is `x • D x` with `D` even
  and `C^k`.
* `Function.Even.exists_contDiff_apply_sq_eq`: an even `C^{2k}` function is `E (x²)` with `E` of
  class `C^k` (Whitney).
* `Function.Odd.exists_contDiff_eq_smul_apply_sq`: an odd `C^{2k + 1}` function is `x • E (x²)`
  with `E` of class `C^k`.

## References

* H. Whitney, *Differentiable even functions*, Duke Math. J. **10** (1943), 159–160.
-/

public section

open Real

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- An odd function of class `C^{k + 1}` is `x • D x` for an even function `D` of class `C^k`,
for every `k : ℕ∞`. -/
theorem Function.Odd.exists_contDiff_eq_smul {k : ℕ∞} {g : ℝ → F} (hodd : g.Odd)
    (hg : ContDiff ℝ (k + 1 : ℕ∞) g) :
    ∃ D : ℝ → F, ContDiff ℝ k D ∧ D.Even ∧ ∀ x, g x = x • D x := by
  have : HasUniqueDiv F := .of_isTorsionFree ℝ F
  have hg0 : g 0 = 0 := by
    have h := hodd 0
    rw [neg_zero] at h
    exact self_eq_neg.1 h
  obtain ⟨D₀, hD₀, hdiv⟩ := ContDiff.exists_contDiff_sub_eq_smul (P := ℝ) (k := k)
    (Φ := g ∘ Prod.snd) (by simpa using hg.comp contDiff_snd)
  have hD : ∀ x, g x = x • D₀ (0, x) := fun x ↦ by simpa [hg0] using hdiv 0 x
  refine ⟨fun x ↦ D₀ (0, x), hD₀.comp (by fun_prop), fun x ↦ ?_, hD⟩
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · refine smul_right_injective F (neg_ne_zero.2 hx) ?_
    dsimp only
    rw [← hD, hodd, hD, neg_smul]

/-- **Whitney's theorem on even functions.** An even function `e : ℝ → F` of class `C^{2k}` is a
function of `x²` of class `C^k`: `e x = E (x ^ 2)` for some `E` of class `C^k`. -/
theorem Function.Even.exists_contDiff_apply_sq_eq {k : ℕ} {e : ℝ → F} (heven : e.Even)
    (he : ContDiff ℝ (2 * k : ℕ) e) :
    ∃ E : ℝ → F, ContDiff ℝ k E ∧ ∀ x, E (x ^ 2) = e x := by
  induction k generalizing e with
  | zero =>
    refine ⟨fun y ↦ e √y, ?_, fun x ↦ ?_⟩
    · exact contDiff_zero.2 (he.continuous.comp continuous_sqrt)
    · dsimp only
      rw [sqrt_sq_eq_abs]
      rcases abs_choice x with h | h <;> simp [h, heven x]
  | succ k ih =>
    have he' : ContDiff ℝ ((2 * k + 1 : ℕ) + 1) e := by
      have h2 : 2 * (k + 1) = 2 * k + 1 + 1 := by ring
      rwa [h2, Nat.cast_add, Nat.cast_one] at he
    have hd : ContDiff ℝ (2 * k + 1 : ℕ) (deriv e) := he'.deriv'
    have hodd : (deriv e).Odd := fun x ↦
      TauCeti.deriv_neg_eq_neg_of_eventually_even (Filter.Eventually.of_forall heven)
    obtain ⟨D, hD, hDeven, hdiv⟩ := hodd.exists_contDiff_eq_smul (k := (2 * k : ℕ))
      (by exact_mod_cast hd)
    obtain ⟨G, hG, hGD⟩ := ih (hDeven.const_smul (2⁻¹ : ℝ)) (hD.const_smul (2⁻¹ : ℝ))
    have hGderiv : ∀ y, HasDerivAt (fun y ↦ e 0 + ∫ u in (0 : ℝ)..y, G u) (G y) y := fun y ↦
      ((hG.continuous.integral_hasStrictDerivAt 0 y).hasDerivAt).const_add (e 0)
    refine ⟨fun y ↦ e 0 + ∫ u in (0 : ℝ)..y, G u, ?_, fun x ↦ ?_⟩
    · rw [Nat.cast_add, Nat.cast_one]
      refine contDiff_succ_iff_deriv (n := (k : WithTop ℕ∞)).2
        ⟨fun y ↦ (hGderiv y).differentiableAt, by simp, ?_⟩
      have : deriv (fun y ↦ e 0 + ∫ u in (0 : ℝ)..y, G u) = G :=
        funext fun y ↦ (hGderiv y).deriv
      simpa [this] using hG
    · -- `x ↦ E (x ^ 2) - e x` vanishes at `0` and has zero derivative.
      have he1 : Differentiable ℝ e := he'.differentiable (by simp)
      have hφ : ∀ x, HasDerivAt (fun x ↦ (e 0 + ∫ u in (0 : ℝ)..x ^ 2, G u) - e x) 0 x := by
        intro x
        have h := ((hGderiv (x ^ 2)).scomp x (hasDerivAt_pow 2 x)).sub (he1 x).hasDerivAt
        convert h using 1
        · ext x
          simp
        · have h2 : ((2 : ℕ) : ℝ) * x ^ (2 - 1) * 2⁻¹ = x := by norm_num; ring
          rw [hdiv x, hGD x, Pi.smul_apply, smul_smul, h2, sub_self]
      have hconst := is_const_of_deriv_eq_zero (fun x ↦ (hφ x).differentiableAt)
        (fun x ↦ (hφ x).deriv) x 0
      simpa [sub_eq_zero] using hconst

/-- An odd function `g : ℝ → F` of class `C^{2k + 1}` is `x • E (x ^ 2)` for some `E` of class
`C^k`. -/
theorem Function.Odd.exists_contDiff_eq_smul_apply_sq {k : ℕ} {g : ℝ → F} (hodd : g.Odd)
    (hg : ContDiff ℝ (2 * k + 1 : ℕ) g) :
    ∃ E : ℝ → F, ContDiff ℝ k E ∧ ∀ x, g x = x • E (x ^ 2) := by
  obtain ⟨D, hD, hDeven, hdiv⟩ := hodd.exists_contDiff_eq_smul (k := (2 * k : ℕ))
    (by exact_mod_cast hg)
  obtain ⟨E, hE, hED⟩ := hDeven.exists_contDiff_apply_sq_eq hD
  exact ⟨E, hE, fun x ↦ by rw [hdiv x, hED x]⟩

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.EvenFunction
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Sqrt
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
(`Function.Odd.exists_contDiff_eq_smul`). The same holds with smooth dependence on a parameter
(`ContDiff.exists_contDiff_eq_smul_of_odd`).

For an even `e` of class `C^{2k + 2}`, the derivative `e'` is odd, so `e' x = x • D x` with `D`
even of class `C^{2k}`. By induction `D x / 2 = G (x²)` for some `G` of class `C^k`, and

`E y = e 0 + ∫₀^y G`

has derivative `G`, so it is of class `C^{k + 1}`. The function `x ↦ E (x²) - e x` vanishes at `0`
and has derivative `2x • G (x²) - e' x = x • D x - e' x = 0`, so it vanishes identically. The
start of the induction is `E = e ∘ √`, using `√(x²) = |x|` and the evenness of `e`.

## Main results

* `ContDiff.exists_contDiff_eq_smul_of_odd`: a `C^{k + 1}` function `g (p, x)` odd in `x` is
  `x • D (p, x)` with `D` even in `x` and `C^k`.
* `Function.Odd.exists_contDiff_eq_smul`: an odd `C^{k + 1}` function is `x • D x` with `D` even
  and `C^k`.
* `Function.Even.exists_contDiff_apply_sq_eq`: an even `C^{2k}` function is `E (x²)` with `E` of
  class `C^k` (Whitney).
* `Function.Odd.exists_contDiff_eq_smul_apply_sq`: an odd `C^{2k + 1}` function is `x • E (x²)`
  with `E` of class `C^k`.
* `ContDiff.exists_contDiff_eq_apply_sq_add_pow_smul_apply_sq`: a `C^{2k + 3}` function with
  `f'(0) = 0` is `C (x²) + x³ • W (x²)` with `C` of class `C^{k + 1}` and `W` of class `C^k`.

## References

* H. Whitney, *Differentiable even functions*, Duke Math. J. **10** (1943), 159–160.
-/

public section

open Real

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- **Hadamard division of an odd function, with parameters.** A function `g (p, x)` of class
`C^{k + 1}` which is odd in the real variable `x` is `x • D (p, x)` for a function `D` of class
`C^k` which is even in `x`, for every `k : ℕ∞`. -/
theorem ContDiff.exists_contDiff_eq_smul_of_odd {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] {k : ℕ∞} {g : P × ℝ → F} (hg : ContDiff ℝ (k + 1 : ℕ∞) g)
    (hodd : ∀ p x, g (p, -x) = -g (p, x)) :
    ∃ D : P × ℝ → F, ContDiff ℝ k D ∧ (∀ p x, D (p, -x) = D (p, x)) ∧
      ∀ p x, g (p, x) = x • D (p, x) := by
  have : HasUniqueDiv F := .of_isTorsionFree ℝ F
  obtain ⟨D, hD, hdiv⟩ := hg.exists_contDiff_sub_eq_smul
  have hg0 : ∀ p, g (p, 0) = 0 := fun p ↦ Function.Odd.map_zero (f := fun x ↦ g (p, x)) (hodd p)
  have hgD : ∀ p x, g (p, x) = x • D (p, x) := fun p x ↦ by simpa [hg0] using hdiv p x
  refine ⟨D, hD, fun p x ↦ ?_, hgD⟩
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · refine smul_right_injective F (neg_ne_zero.2 hx) ?_
    dsimp only
    rw [← hgD, hodd, hgD, neg_smul]

/-- An odd function of class `C^{k + 1}` is `x • D x` for an even function `D` of class `C^k`,
for every `k : ℕ∞`. -/
theorem Function.Odd.exists_contDiff_eq_smul {k : ℕ∞} {g : ℝ → F} (hodd : g.Odd)
    (hg : ContDiff ℝ (k + 1 : ℕ∞) g) :
    ∃ D : ℝ → F, ContDiff ℝ k D ∧ D.Even ∧ ∀ x, g x = x • D x := by
  obtain ⟨D, hD, hDeven, hdiv⟩ := ContDiff.exists_contDiff_eq_smul_of_odd (P := ℝ) (k := k)
    (g := g ∘ Prod.snd) (by simpa using hg.comp contDiff_snd) fun _ x ↦ hodd x
  exact ⟨fun x ↦ D (0, x), hD.comp (by fun_prop), fun x ↦ hDeven 0 x, fun x ↦ hdiv 0 x⟩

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
    set E : ℝ → F := fun y ↦ e 0 + ∫ u in (0 : ℝ)..y, G u with hE
    have hGderiv : ∀ y, HasDerivAt E (G y) y := fun y ↦
      ((hG.continuous.integral_hasStrictDerivAt 0 y).hasDerivAt).const_add (e 0)
    refine ⟨E, ?_, fun x ↦ ?_⟩
    · rw [Nat.cast_add, Nat.cast_one]
      refine contDiff_succ_iff_deriv (n := (k : WithTop ℕ∞)).2
        ⟨fun y ↦ (hGderiv y).differentiableAt, by simp, ?_⟩
      have : deriv E = G := funext fun y ↦ (hGderiv y).deriv
      simpa [this] using hG
    · -- `x ↦ E (x ^ 2) - e x` vanishes at `0` and has zero derivative.
      have he1 : Differentiable ℝ e := he'.differentiable (by simp)
      have hφ : ∀ x, HasDerivAt (fun x ↦ E (x ^ 2) - e x) 0 x := by
        intro x
        have h := ((hGderiv (x ^ 2)).scomp x (hasDerivAt_pow 2 x)).sub (he1 x).hasDerivAt
        convert h using 1
        · ext x
          simp
        · rw [hdiv x, hGD x]
          simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, Pi.smul_apply, smul_smul]
          module
      have hconst := is_const_of_deriv_eq_zero (fun x ↦ (hφ x).differentiableAt)
        (fun x ↦ (hφ x).deriv) x 0
      simpa [sub_eq_zero, hE] using hconst

/-- An odd function `g : ℝ → F` of class `C^{2k + 1}` is `x • E (x ^ 2)` for some `E` of class
`C^k`. -/
theorem Function.Odd.exists_contDiff_eq_smul_apply_sq {k : ℕ} {g : ℝ → F} (hodd : g.Odd)
    (hg : ContDiff ℝ (2 * k + 1 : ℕ) g) :
    ∃ E : ℝ → F, ContDiff ℝ k E ∧ ∀ x, g x = x • E (x ^ 2) := by
  obtain ⟨D, hD, hDeven, hdiv⟩ := hodd.exists_contDiff_eq_smul (k := (2 * k : ℕ))
    (by exact_mod_cast hg)
  obtain ⟨E, hE, hED⟩ := hDeven.exists_contDiff_apply_sq_eq hD
  exact ⟨E, hE, fun x ↦ by rw [hdiv x, hED x]⟩

/-- **A function with a critical point at `0`, split into even and odd parts.** A function
`f : ℝ → F` of class `C^{2k + 3}` with `f'(0) = 0` is `C (x²) + x³ • W (x²)` with `C` of class
`C^{k + 1}` and `W` of class `C^k`. The even part `(f x + f (-x)) / 2` is `C (x²)` and the odd part
`(f x - f (-x)) / 2` is `x • E (x²)` (Whitney), and `E (0)`, the derivative of the odd part at `0`,
vanishes, so `E y = y • W y`. -/
theorem ContDiff.exists_contDiff_eq_apply_sq_add_pow_smul_apply_sq {k : ℕ} {f : ℝ → F}
    (hf : ContDiff ℝ (2 * k + 3 : ℕ) f) (hf0 : deriv f 0 = 0) :
    ∃ C W : ℝ → F, ContDiff ℝ (k + 1 : ℕ) C ∧ ContDiff ℝ k W ∧
      ∀ x, f x = C (x ^ 2) + x ^ 3 • W (x ^ 2) := by
  have hfneg : ContDiff ℝ (2 * k + 3 : ℕ) fun x ↦ f (-x) := hf.comp contDiff_neg
  have he : (fun x ↦ (2 : ℝ)⁻¹ • (f x + f (-x))).Even := fun x ↦ by simp [add_comm]
  have ho : (fun x ↦ (2 : ℝ)⁻¹ • (f x - f (-x))).Odd := fun x ↦ by
    simp only [neg_neg, ← smul_neg, neg_sub]
  obtain ⟨C, hC, hCe⟩ := he.exists_contDiff_apply_sq_eq (k := k + 1)
    (((hf.add hfneg).const_smul _).of_le (by exact_mod_cast (by omega : 2 * (k + 1) ≤ 2 * k + 3)))
  obtain ⟨E, hE, hEo⟩ := ho.exists_contDiff_eq_smul_apply_sq (k := k + 1)
    (((hf.sub hfneg).const_smul _).of_le le_rfl)
  -- The derivative of the odd part at `0` is `E 0`, and it is `0` since `f'(0) = 0`.
  have hE0 : E 0 = 0 := by
    have hEd : HasDerivAt (fun x ↦ x • E (x ^ 2)) (E 0) 0 := by
      have h := (hasDerivAt_id' (0 : ℝ)).smul
        ((((hE.differentiable (by simp)) ((0 : ℝ) ^ 2)).hasDerivAt).scomp (0 : ℝ)
          (hasDerivAt_pow 2 (0 : ℝ)))
      exact h.congr_deriv (by simp)
    have hfd : HasDerivAt f 0 0 := hf0 ▸ ((hf.differentiable (by simp)) 0).hasDerivAt
    have hod : HasDerivAt (fun x ↦ (2 : ℝ)⁻¹ • (f x - f (-x))) 0 0 := by
      have hfd' : HasDerivAt f 0 (-(0 : ℝ)) := by simpa using hfd
      have h := (hfd.sub (hfd'.scomp (0 : ℝ) (hasDerivAt_neg 0))).const_smul (2 : ℝ)⁻¹
      exact h.congr_deriv (by simp)
    rw [show (fun x ↦ (2 : ℝ)⁻¹ • (f x - f (-x))) = fun x ↦ x • E (x ^ 2) from funext hEo] at hod
    exact hEd.unique hod
  obtain ⟨W, hW, hWeq⟩ := ContDiff.exists_contDiff_sub_eq_smul (P := ℝ) (k := k)
    (Φ := fun q : ℝ × ℝ ↦ E q.2) (by exact_mod_cast hE.comp contDiff_snd)
  refine ⟨C, fun y ↦ W (0, y), hC, hW.comp (by fun_prop), fun x ↦ ?_⟩
  have hEx : E (x ^ 2) = x ^ 2 • W (0, x ^ 2) := by simpa [hE0] using hWeq 0 (x ^ 2)
  calc f x = (2 : ℝ)⁻¹ • (f x + f (-x)) + (2 : ℝ)⁻¹ • (f x - f (-x)) := by module
    _ = C (x ^ 2) + x ^ 3 • W (0, x ^ 2) := by
      rw [hCe, hEo, hEx, smul_smul]
      congr 2
      ring

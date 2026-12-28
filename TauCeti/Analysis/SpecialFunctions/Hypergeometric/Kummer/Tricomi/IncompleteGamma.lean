/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Tricomi.Basic
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Continuation
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Erfc
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.OfReal
import TauCeti.Analysis.Complex.IntegerCompl
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Transformation
import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Complementary

/-!
# Tricomi's function at `b = a`: incomplete Gamma and error functions

At equal parameters Tricomi's function is an incomplete Gamma function,
`U(a, a, z) = e^z Γ(1 - a, z)` (DLMF 13.6.6), and at `a = ½` the complementary error function,
`U(½, ½, z²) = √π e^{z²} erfc z` for `Re z > 0` (DLMF 13.6.8).

For `a ∉ ℤ` the first identity is the connection formula DLMF 13.2.42 for `U(a, a, z)`, in which
`𝐌(a, a, z) = e^z / Γ(a)` and the second term is Tricomi's `γ*(1 - a, z)`, read against
`Γ(1 - a, z) = Γ(1 - a) (1 - z^{1 - a} γ*(1 - a, z))`. Both sides are entire in `a`, so the
identity extends to the integers by continuity.

## Main results

* `Complex.kummerU_self` — `U(a, a, z) = e^z Γ(1 - a, z)` on the slit plane, for every `a`.
* `Complex.kummerULog_self` — the same on the whole logarithmic plane.
* `Complex.kummerU_half_half_sq_of_re_pos` — `U(½, ½, z²) = √π e^{z²} erfc z` for `Re z > 0`.
* `Complex.kummerU_half_half_sq` — the same at real `x > 0`, with `TauCeti.Real.erfc`.
* `Complex.kummerU_one_sub_one_sub` — `U(1 - s, 1 - s, x) = e^x (Γ(s) - γ(s, x))` for real
  `s, x > 0`, with the real lower incomplete Gamma function `TauCeti.lowerIncompleteGamma`.

## References

* NIST Digital Library of Mathematical Functions, 13.6.6 and 13.6.8, <https://dlmf.nist.gov/13.6>.
* F. W. J. Olver, *Asymptotics and Special Functions*, Academic Press, 1974, Ch. 7, Ex. 10.2,
  p. 259.
* N. M. Temme, *Special Functions: An Introduction to the Classical Functions of Mathematical
  Physics*, Wiley, 1996, §7.3.7, p. 186.
* N. N. Lebedev, *Special Functions and Their Applications*, Prentice-Hall, 1965, (9.13.2), p. 272.
-/

public section

noncomputable section

open Set
open scoped Real Topology

namespace Complex

/-- For `a ∉ ℤ`, the connection formula DLMF 13.2.42 at `b = a`:
`U(a, a, z) = e^z Q(1 - a, z) Γ(1 - a)`. -/
private theorem kummerU_self_of_ne_intCast {a z : ℂ} (ha : ∀ n : ℤ, a ≠ n) (hz : z ≠ 0) :
    kummerU a a z = exp z * (regularizedGammaQ (1 - a) z * Gamma (1 - a)) := by
  have hG : Gamma (1 - a) ≠ 0 := Gamma_ne_zero fun n h ↦ ha (n + 1) <| by
    rw [Int.cast_add, Int.cast_natCast, Int.cast_one]; linear_combination -h
  have hGa : Gamma a ≠ 0 := Gamma_ne_zero fun n h ↦ ha (-n) <| by
    rw [Int.cast_neg, Int.cast_natCast, h]
  have he : exp z * exp (-z) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  have h₂ : 1 - a + 1 = 2 - a := by ring
  -- The connection formula, with `𝐌(a, a, z) = e^z / Γ(a)` and `Γ(1) = 1`.
  rw [kummerU_eq_div_sin a ha hz, sub_self, zero_add, Gamma_one, div_one,
    regularizedHGFun_singleton_self]
  -- The reflection formula `π / sin(πa) = Γ(a) Γ(1 - a)`, and
  -- `Q(1 - a, z) = 1 - z^{1 - a} e^{-z} 𝐅(1; 2 - a; z)`.
  rw [← Gamma_mul_Gamma_one_sub, regularizedGammaQ_def, regularizedGamma_def,
    tricomiIncompleteGamma_def, h₂]
  field_simp
  -- After clearing `Γ(a)`, the two sides differ by a multiple of `e^z e^{-z} - 1`.
  linear_combination (z ^ (1 - a) * regularizedHGFun {1} {2 - a} z) * he

/-- **DLMF 13.6.6**: `U(a, a, z) = e^z Γ(1 - a, z)` on the slit plane, for every complex `a`. -/
theorem kummerU_self (a : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    kummerU a a z = exp z * upperIncompleteGamma (1 - a) z := by
  refine congrFun (eq_of_forall_ne_intCast
    (f := fun a ↦ kummerU a a z) (g := fun a ↦ exp z * upperIncompleteGamma (1 - a) z)
    ((differentiable_kummerU_left z).continuous.comp (continuous_id.prodMk continuous_id))
    (continuous_const.mul ((differentiable_upperIncompleteGamma_left hz).continuous.comp
      (continuous_const.sub continuous_id))) fun a hb ↦ ?_) a
  have hG : Gamma (1 - a) ≠ 0 := Gamma_ne_zero fun n h ↦ hb (n + 1) <| by
    rw [Int.cast_add, Int.cast_natCast, Int.cast_one]; linear_combination -h
  rw [kummerU_self_of_ne_intCast hb (slitPlane_ne_zero hz),
    regularizedGammaQ_eq_upperIncompleteGamma_div _ hz, div_mul_cancel₀ _ hG]

/-- **DLMF 13.6.6** on the logarithmic plane: `U(a, a, e^w) = e^{e^w} Γ(1 - a, e^w)` for all complex
`a` and `w`, with the continuations of both functions. -/
theorem kummerULog_self (a w : ℂ) :
    kummerULog a a w = exp (exp w) * upperIncompleteGammaLog (1 - a) w := by
  -- both sides are entire in `w`, and they agree on the strip `|Im w| < π`
  have hL : Differentiable ℂ (kummerULog a a) := by fun_prop
  have hR : Differentiable ℂ fun w => exp (exp w) * upperIncompleteGammaLog (1 - a) w :=
    (by fun_prop : Differentiable ℂ fun w => exp (exp w)).mul
      (differentiable_upperIncompleteGammaLog (1 - a))
  have hstrip : {u : ℂ | |u.im| < π} ∈ 𝓝 (0 : ℂ) :=
    (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simp [Real.pi_pos])
  refine congrFun (AnalyticOnNhd.eq_of_eventuallyEq (z₀ := 0) (fun u _ => hL.analyticAt u)
    (fun u _ => hR.analyticAt u) ?_) w
  filter_upwards [hstrip] with u (hu : |u.im| < π)
  obtain ⟨hu₁, hu₂⟩ := abs_lt.1 hu
  rw [← kummerU_exp a a hu₁ hu₂.le, kummerU_self a (exp_mem_slitPlane_of_abs_im_lt hu),
    upperIncompleteGammaLog_eq_upperIncompleteGamma_exp _ hu]

/-- **DLMF 13.6.8**: `U(½, ½, z²) = √π e^{z²} erfc z` for `Re z > 0`. The condition is needed: at
`z = -1` the left side is `√π e erfc 1`. -/
theorem kummerU_half_half_sq_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    kummerU (1 / 2) (1 / 2) (z ^ 2) =
      (Real.sqrt π : ℂ) * exp (z ^ 2) * TauCeti.Complex.erfc z := by
  have hmem : z ^ 2 ∈ slitPlane := by
    simpa only [pow_two] using TauCeti.mul_mem_slitPlane_of_re_pos hz hz
  -- kummerU_self leaves Gamma parameter 1 - 1 / 2; evaluate it explicitly so
  -- upperIncompleteGamma_half_sq_eq_erfc matches the parameter 1 / 2.
  rw [kummerU_self _ hmem, show (1 : ℂ) - 1 / 2 = 1 / 2 by norm_num,
    upperIncompleteGamma_half_sq_eq_erfc hz]
  ring

/-- **DLMF 13.6.8** at real argument: `U(½, ½, x²) = √π e^{x²} erfc x` for `x > 0`, with the real
complementary error function. -/
theorem kummerU_half_half_sq {x : ℝ} (hx : 0 < x) :
    kummerU (1 / 2) (1 / 2) ((x : ℂ) ^ 2) =
      (Real.sqrt π : ℂ) * cexp ((x : ℂ) ^ 2) * (TauCeti.Real.erfc x : ℂ) := by
  rw [kummerU_half_half_sq_of_re_pos (by rwa [ofReal_re]), TauCeti.Complex.erfc_ofReal]

/-- **DLMF 13.6.6** at real argument: `U(1 - s, 1 - s, x) = e^x (Γ(s) - γ(s, x))` for `s, x > 0`,
with the real lower incomplete Gamma function. -/
theorem kummerU_one_sub_one_sub {s x : ℝ} (hs : 0 < s) (hx : 0 < x) :
    kummerU (1 - s) (1 - s) x =
      cexp x * ((Real.Gamma s - TauCeti.lowerIncompleteGamma s x : ℝ) : ℂ) := by
  have hmem : (x : ℂ) ∈ slitPlane := ofReal_mem_slitPlane.mpr hx
  have hs' : ∀ n : ℕ, (s : ℂ) ≠ -n := ne_neg_natCast_of_re_pos (by rwa [ofReal_re])
  rw [kummerU_self _ hmem, sub_sub_cancel, ofReal_sub, ← Gamma_ofReal,
    ← lowerIncompleteGamma_ofReal hs hx.le,
    ← upperIncompleteGamma_add_lowerIncompleteGamma hs' hmem, add_sub_cancel_right]

end Complex

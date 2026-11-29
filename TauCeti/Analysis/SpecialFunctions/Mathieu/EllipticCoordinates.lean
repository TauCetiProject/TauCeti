/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import TauCeti.Analysis.SpecialFunctions.Mathieu.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Complex

/-!
# Mathieu's equation from the Helmholtz equation in elliptic coordinates

The elliptic coordinates `(ξ, η)` of the plane are given by `x + iy = c cosh (ξ + iη)` with
`c > 0`, so that `x = c cosh ξ cos η` and `y = c sinh ξ sin η`. Separating variables in the
Helmholtz equation `Δf + k² f = 0` in these coordinates gives the modified Mathieu equation in `ξ`
and Mathieu's equation in `η`, with `q = c²k²/4`.

## Main results

* `TauCeti.laplacian_mul_mathieu`: **separation of variables**. If `X` solves the modified Mathieu
  equation and `Θ` solves Mathieu's equation, with the same `a` and `q`, then
  `F (ξ + iη) = X (ξ) Θ (η)` satisfies `ΔF + 4q |sinh (ξ + iη)|² F = 0`.
* `TauCeti.laplacian_add_sq_mul_of_mathieu`: **the Helmholtz equation**. With `q = c²k²/4`, a
  function `f` of class `C²` near `c cosh w₀` with `f (c cosh w) = F (w)` for `w` near `w₀`
  satisfies `Δf + k² f = 0` at `c cosh w₀`.

The separation rests on the identity `cosh 2ξ - cos 2η = 2 |sinh (ξ + iη)|²`
(`TauCeti.norm_sinh_sq_eq`), and the Helmholtz equation on the conformal Laplacian
`TauCeti.laplacian_comp_of_analyticAt` with `|d (c cosh w)/dw|² = c² |sinh w|²`. Over the foci
`±c`, where `sinh w₀ = 0` and the coordinates are singular, the conformal factor vanishes; there
the Helmholtz equation follows from the nearby points, since `f` is of class `C²` and the zeros of
`sinh` are isolated.

## References

* E. T. Whittaker and G. N. Watson, *A Course of Modern Analysis*, 4th ed., Cambridge University
  Press, 1927, §19.1, pp. 404–406.
* R. Courant and D. Hilbert, *Methods of Mathematical Physics*, Vol. I, Interscience, 1953,
  Ch. V, §16.3, pp. 391–392.
* N. M. Temme, *Special Functions*, Wiley, 1996, §10.2.3, pp. 263–264.
-/

public section

open Complex Filter InnerProductSpace Laplacian Topology

namespace TauCeti

/-- `|sinh (ξ + iη)|² = (cosh 2ξ - cos 2η) / 2`, that is `sinh² ξ + sin² η`. -/
theorem norm_sinh_sq_eq (w : ℂ) :
    ((‖Complex.sinh w‖ ^ 2 : ℝ) : ℂ) =
      (Complex.cosh (2 * w.re) - Complex.cos (2 * w.im)) / 2 := by
  obtain ⟨x, y, rfl⟩ : ∃ x y : ℝ, w = x + y * I := ⟨w.re, w.im, (re_add_im w).symm⟩
  push_cast
  rw [← mul_conj', ← sinh_conj, map_add, map_mul, conj_ofReal, conj_ofReal, conj_I,
    show (y : ℂ) * -I = -(y : ℂ) * I by ring, sinh_add, sinh_add, cosh_mul_I, sinh_mul_I,
    cosh_mul_I, sinh_mul_I, cos_neg, sin_neg]
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    add_zero, add_im, mul_im, zero_add]
  linear_combination (-(Complex.cosh x ^ 2 * Complex.sin y ^ 2)) * I_sq -
    1 / 2 * Complex.cosh_two_mul (x : ℂ) + 1 / 2 * Complex.cos_two_mul (y : ℂ) +
    (Complex.sin y ^ 2 - 1 / 2) * Complex.cosh_sq_sub_sinh_sq (x : ℂ) +
    (Complex.sinh x ^ 2 + 1) * Complex.sin_sq_add_cos_sq (y : ℂ)

/-- **Separation of variables in elliptic coordinates.** If `X` solves the modified Mathieu
equation and `Θ` solves Mathieu's equation, then `F (ξ + iη) = X (ξ) Θ (η)` satisfies
`ΔF + 4q |sinh (ξ + iη)|² F = 0`. -/
theorem laplacian_mul_mathieu {a q : ℂ} {X Θ : ℂ → ℂ} (hX : IsModifiedMathieuSolution a q X)
    (hΘ : IsMathieuSolution a q Θ) (w : ℂ) :
    Δ (fun w : ℂ ↦ X w.re * Θ w.im) w +
      4 * q * ((‖Complex.sinh w‖ ^ 2 : ℝ) : ℂ) * (X w.re * Θ w.im) = 0 := by
  rw [laplacian_mul_comp_ofReal_re_im hX.1 hΘ.1, norm_sinh_sq_eq]
  linear_combination Θ w.im * hX.2 w.re + X w.re * hΘ.2 w.im

/-- **The Helmholtz equation in elliptic coordinates.** Let `c ≠ 0` and `k` be real and
`q = c²k²/4`, let `X` solve the modified Mathieu equation and `Θ` Mathieu's equation. If `f` is of
class `C²` near `c cosh w₀` and `f (c cosh w) = X (Re w) Θ (Im w)` for `w` near `w₀`, then
`Δf + k² f = 0` at `c cosh w₀`. Over the foci `±c`, where `sinh w₀ = 0`, this follows from the
other points by continuity. -/
theorem laplacian_add_sq_mul_of_mathieu {a : ℂ} {c k : ℝ} (hc : c ≠ 0) {X Θ : ℂ → ℂ}
    (hX : IsModifiedMathieuSolution a ((c ^ 2 * k ^ 2 / 4 : ℝ) : ℂ) X)
    (hΘ : IsMathieuSolution a ((c ^ 2 * k ^ 2 / 4 : ℝ) : ℂ) Θ) {f : ℂ → ℂ} {w₀ : ℂ}
    (hf : ContDiffAt ℝ 2 f (c * Complex.cosh w₀))
    (hfX : ∀ᶠ w in 𝓝 w₀, f (c * Complex.cosh w) = X w.re * Θ w.im) :
    Δ f (c * Complex.cosh w₀) + (k : ℂ) ^ 2 * f (c * Complex.cosh w₀) = 0 := by
  have hφ : Differentiable ℂ fun w ↦ (c : ℂ) * Complex.cosh w := by fun_prop
  -- Away from the foci, by the conformal Laplacian with `|d (c cosh w)/dw|² = c² |sinh w|²`.
  have key : ∀ w, Complex.sinh w ≠ 0 → ContDiffAt ℝ 2 f (c * Complex.cosh w) →
      (∀ᶠ w' in 𝓝 w, f (c * Complex.cosh w') = X w'.re * Θ w'.im) →
      Δ f (c * Complex.cosh w) + (k : ℂ) ^ 2 * f (c * Complex.cosh w) = 0 := by
    intro w hw hf hfX
    have h₁ := laplacian_comp_of_analyticAt (hφ.analyticAt w) hf
    rw [Function.comp_def, (laplacian_congr_nhds hfX).self_of_nhds,
      ((hasDerivAt_cosh w).const_mul (c : ℂ)).deriv, norm_mul, norm_real, Real.norm_eq_abs,
      mul_pow, sq_abs] at h₁
    have h₂ := laplacian_mul_mathieu hX hΘ w
    have hN : ((‖Complex.sinh w‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
    have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc
    refine mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 hc') hN) ?_
    push_cast at h₁ h₂ hN ⊢
    linear_combination -h₁ + h₂ + c ^ 2 * k ^ 2 * ‖Complex.sinh w‖ ^ 2 * hfX.self_of_nhds
  -- Over the foci: the zeros of `sinh` are isolated, and `Δ f + k² f` is continuous.
  have hne : ∀ᶠ w in 𝓝[≠] w₀, Complex.sinh w ≠ 0 := by
    refine (Complex.differentiable_sinh.analyticAt w₀).eventually_eq_zero_or_eventually_ne_zero
      |>.resolve_left fun h ↦ ?_
    replace h : Complex.sinh =ᶠ[𝓝 w₀] fun _ ↦ 0 := h
    have h₁ : Complex.cosh w₀ = 0 := by
      rw [← (hasDerivAt_sinh w₀).deriv, h.deriv_eq, deriv_const]
    have h₂ := Complex.cosh_sq_sub_sinh_sq w₀
    rw [h₁, h.self_of_nhds] at h₂
    norm_num at h₂
  obtain ⟨u, hu, hfu⟩ := hf.contDiffOn le_rfl (by simp)
  obtain ⟨t, hts, ht, hpt⟩ := mem_nhds_iff.1 hu
  have hG : ContinuousAt (fun z ↦ Δ f z + (k : ℂ) ^ 2 * f z) (c * Complex.cosh w₀) :=
    ((ContDiffOn.continuousOn_laplacian (hfu.mono hts) ht).continuousAt (ht.mem_nhds hpt)).add
      (continuousAt_const.mul hf.continuousAt)
  have hzero : ∀ᶠ w in 𝓝[≠] w₀,
      Δ f (c * Complex.cosh w) + (k : ℂ) ^ 2 * f (c * Complex.cosh w) = 0 := by
    filter_upwards [hne, nhdsWithin_le_nhds ((hφ.continuous.tendsto w₀).eventually
      (hf.eventually (by simp))), nhdsWithin_le_nhds hfX.eventually_nhds] with w hw h₁ h₂
    exact key w hw h₁ h₂
  have h₁ : Tendsto (fun w ↦ Δ f (c * Complex.cosh w) + (k : ℂ) ^ 2 * f (c * Complex.cosh w))
      (𝓝[≠] w₀) (𝓝 (Δ f (c * Complex.cosh w₀) + (k : ℂ) ^ 2 * f (c * Complex.cosh w₀))) :=
    (ContinuousAt.comp (g := fun z ↦ Δ f z + (k : ℂ) ^ 2 * f z)
      (f := fun w ↦ (c : ℂ) * Complex.cosh w) (x := w₀) hG
      hφ.continuous.continuousAt).tendsto.mono_left nhdsWithin_le_nhds
  exact tendsto_nhds_unique h₁ (tendsto_const_nhds.congr' (hzero.mono fun _ h ↦ h.symm))

end TauCeti

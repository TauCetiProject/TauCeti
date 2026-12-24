/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.FunctionsBoundedAtInfty
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.NumberTheory.ModularForms.Derivative

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.Modular

/-!
# Growth bounds on the upper half-plane

An exponential growth bound with real rate `k` on the upper half-plane (typically at `i∞`), in
the form `exp (2 π k Im z / w)` or `exp (k Im z)`, remains valid after increasing `k`. This
monotonicity feeds the independence of a cusp Laurent expansion from the chosen growth bound, and
the closure properties of exponential growth conditions such as that defining weak forms. Every
bound `O(exp (c Im z))` is also a bound `O(exp (2 π k Im z / w))` with an integer rate `k`, for
any `w > 0` (`TauCeti.UpperHalfPlane.exists_isBigO_exp_div`): the form of the growth condition at
a cusp of width `w`.

At `i∞` the constant `1` is `O(Im z)` (`TauCeti.UpperHalfPlane.isBigO_one_im`), more generally
`(Im z)ᵐ = O((Im z)ⁿ)` for `m ≤ n` (`TauCeti.UpperHalfPlane.isBigO_im_pow_of_le`), and `z` itself
is `O(Im z)` on a vertical strip `a ≤ Re z ≤ b` (`TauCeti.UpperHalfPlane.isBigO_coe_im_strip`).
So a polynomial of degree `w` in `z` is `O((Im z)ʷ)` on such a strip, and a function that is
`O(exp (-c Im z))` at `i∞`, with `0 < c`, times one that is `O((Im z)ⁿ)` tends to `0`
(`TauCeti.UpperHalfPlane.tendsto_mul_of_isBigO_exp`).

Integer translation `τ ↦ T ^ m • τ = τ + m` does not change `Im τ`, so it carries `i∞` to `i∞`
(`TauCeti.UpperHalfPlane.tendsto_coe_T_zpow_smul`): growth conditions at `i∞` may be checked after
such a translation, as at the cusps of a congruence subgroup reached through `T ^ m`.

-/

public section

open Asymptotics Filter Set UpperHalfPlane

namespace TauCeti.UpperHalfPlane

/-- An exponential growth bound `O(exp (C · Im z))` on `ℍ` remains valid after increasing the
real rate `C`. -/
theorem isBigO_exp_mul_im_of_le {E : Type*} [Norm E] {l : Filter ℍ} {C C' : ℝ} (hCC' : C ≤ C')
    {f : ℍ → E} (hf : f =O[l] fun z ↦ Real.exp (C * z.im)) :
    f =O[l] fun z ↦ Real.exp (C' * z.im) :=
  hf.trans <| Asymptotics.isBigO_of_le _ fun z ↦ by
    simp only [Real.norm_eq_abs, Real.abs_exp, Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_right hCC' z.im_pos.le

/-- Powers multiply the exponential rate in a growth bound on the upper half-plane. -/
theorem pow_isBigO_exp {E : Type*} [SeminormedRing E] {l : Filter ℍ} {f : ℍ → E} {C : ℝ}
    (h : f =O[l] fun τ ↦ Real.exp (C * τ.im)) (m : ℕ) :
    (f ^ m) =O[l] fun τ ↦ Real.exp ((m * C) * τ.im) :=
  (h.pow m).congr_right fun τ ↦ by rw [← Real.exp_natCast_mul, mul_assoc]

/-- An exponential growth bound on `ℍ` remains valid after increasing its real rate. Since the
comparison holds pointwise, this works along any filter, in particular `atImInfty`. -/
theorem isBigO_exp_of_le {E : Type*} [Norm E] {l : Filter ℍ} {w : ℝ} (hw : 0 ≤ w)
    {k k' : ℝ} (hkk' : k ≤ k') {f : ℍ → E}
    (hf : f =O[l] fun z ↦ Real.exp (2 * Real.pi * k * z.im / w)) :
    f =O[l] fun z ↦ Real.exp (2 * Real.pi * k' * z.im / w) := by
  simp only [mul_div_right_comm _ (UpperHalfPlane.im _) w] at hf ⊢
  exact isBigO_exp_mul_im_of_le (div_le_div_of_nonneg_right (by gcongr) hw) hf

section
open Complex Derivative Metric
open scoped Manifold

private theorem abs_im_sub_le_one_of_mem_closedBall {z : ℍ} {w : ℂ}
    (hw : w ∈ closedBall (z : ℂ) 1) : |w.im - z.im| ≤ 1 := by
  simpa only [Complex.sub_im, UpperHalfPlane.coe_im] using
    (abs_im_le_norm (w - (z : ℂ))).trans (mem_closedBall_iff_norm.mp hw)

private theorem mul_im_le_add_abs {C x y : ℝ} (h : |x - y| ≤ 1) :
    C * x ≤ C * y + |C| := by
  calc
    C * x = C * y + C * (x - y) := by ring
    _ ≤ C * y + |C * (x - y)| := add_le_add_right (le_abs_self _) _
    _ = C * y + |C| * |x - y| := by rw [abs_mul]
    _ ≤ C * y + |C| := by
      simpa only [mul_one] using
        add_le_add_right (mul_le_mul_of_nonneg_left h (abs_nonneg C)) (C * y)

private theorem norm_comp_ofComplex_le_of_mem_sphere {f : ℍ → ℂ} {A C c : ℝ}
    (hA : ∀ w : ℍ, A ≤ w.im → ‖f w‖ ≤ c * ‖Real.exp (C * w.im)‖)
    {z : ℍ} (hzA : A + 1 ≤ z.im) (hz2 : 2 ≤ z.im)
    {w : ℂ} (hw : w ∈ sphere (z : ℂ) 1) :
    ‖(f ∘ ofComplex) w‖ ≤ max c 0 * Real.exp (C * z.im + |C|) := by
  have hdist := abs_im_sub_le_one_of_mem_closedBall (sphere_subset_closedBall hw)
  have hwpos : 0 < w.im := by linarith [(abs_le.mp hdist).1]
  have hwim : (ofComplex w).im = w.im := by
    rw [ofComplex_apply_of_im_pos hwpos]
    rfl
  have hwA : A ≤ (ofComplex w).im := by
    rw [hwim]
    linarith [(abs_le.mp hdist).1]
  have hAw := hA _ hwA
  rw [hwim, Real.norm_eq_abs, Real.abs_exp] at hAw
  exact hAw.trans <| mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr (mul_im_le_add_abs hdist))
    (Real.exp_nonneg _) (le_max_right _ _)

/-- The normalized derivative of a holomorphic function preserves an exponential cusp bound. -/
theorem normalizedDerivOfComplex_isBigO_exp {f : ℍ → ℂ} (hf : MDiff f) {C : ℝ}
    (hgrowth : f =O[atImInfty] fun τ ↦ Real.exp (C * τ.im)) :
    normalizedDerivOfComplex f =O[atImInfty] fun τ ↦ Real.exp (C * τ.im) := by
  obtain ⟨c, hc⟩ := isBigO_iff.mp hgrowth
  obtain ⟨A, hA⟩ := (UpperHalfPlane.atImInfty_mem _).mp hc
  refine isBigO_iff.mpr ⟨(2 * Real.pi)⁻¹ * max c 0 * Real.exp |C|, ?_⟩
  refine (UpperHalfPlane.atImInfty_mem _).mpr ⟨max (A + 1) 2, fun z hz ↦ ?_⟩
  obtain ⟨hzA, hz2⟩ := max_le_iff.mp hz
  -- The closed unit disk lies in the upper half-plane, where the complex chart is holomorphic.
  have hball : DiffContOnCl ℂ (f ∘ ofComplex) (ball (z : ℂ) 1) :=
    (UpperHalfPlane.mdifferentiable_iff.mp hf).diffContOnCl_ball fun w hw ↦ by
      have him := abs_im_sub_le_one_of_mem_closedBall hw
      exact show 0 < w.im by linarith [(abs_le.mp him).1]
  -- Apply Cauchy's estimate on the unit circle and restore the normalization by 2πi.
  have hd : ‖deriv (f ∘ ofComplex) (z : ℂ)‖ ≤ max c 0 * Real.exp (C * z.im + |C|) := by
    simpa only [div_one] using norm_deriv_le_of_forall_mem_sphere_norm_le one_pos hball
      (fun w hw ↦ norm_comp_ofComplex_le_of_mem_sphere hA hzA hz2 hw)
  calc
    ‖normalizedDerivOfComplex f z‖ =
        (2 * Real.pi)⁻¹ * ‖deriv (f ∘ ofComplex) (z : ℂ)‖ := by
          simp [normalizedDerivOfComplex]
    _ ≤ (2 * Real.pi)⁻¹ * (max c 0 * Real.exp (C * z.im + |C|)) :=
      mul_le_mul_of_nonneg_left hd (by positivity)
    _ = ((2 * Real.pi)⁻¹ * max c 0 * Real.exp |C|) * ‖Real.exp (C * z.im)‖ := by
      rw [Real.norm_eq_abs, Real.abs_exp, Real.exp_add]
      ring

end

/-- At `i∞`, `1 = O(Im z)`. -/
theorem isBigO_one_im : (fun _ : ℍ ↦ (1 : ℝ)) =O[atImInfty] fun z ↦ z.im := by
  have h1 : ∀ᶠ z : ℍ in atImInfty, 1 ≤ z.im := (atImInfty_mem _).mpr ⟨1, fun _ h ↦ h⟩
  exact IsBigO.of_bound 1 (h1.mono fun z hz ↦ by simpa [abs_of_pos z.im_pos] using hz)

/-- At `i∞`, `(Im z)ᵐ = O((Im z)ⁿ)` for `m ≤ n`. -/
theorem isBigO_im_pow_of_le {m n : ℕ} (hmn : m ≤ n) :
    (fun z : ℍ ↦ z.im ^ m) =O[atImInfty] fun z ↦ z.im ^ n := by
  have h1 : ∀ᶠ z : ℍ in atImInfty, 1 ≤ z.im := (atImInfty_mem _).mpr ⟨1, fun _ h ↦ h⟩
  refine IsBigO.of_bound 1 (h1.mono fun z hz ↦ ?_)
  simp only [norm_pow, Real.norm_of_nonneg z.im_pos.le, one_mul]
  exact pow_le_pow_right₀ hz hmn

/-- On a vertical strip `a ≤ Re z ≤ b`, `z = O(Im z)` at `i∞`. -/
theorem isBigO_coe_im_strip (a b : ℝ) :
    (fun z : ℍ ↦ (z : ℂ)) =O[atImInfty ⊓ 𝓟 {z : ℍ | z.re ∈ Icc a b}] fun z ↦ z.im := by
  have h1 : ∀ᶠ z : ℍ in atImInfty, 1 ≤ z.im := (atImInfty_mem _).mpr ⟨1, fun _ h ↦ h⟩
  have hl : ∀ᶠ z : ℍ in atImInfty ⊓ 𝓟 {z : ℍ | z.re ∈ Icc a b}, 1 ≤ z.im ∧ z.re ∈ Icc a b :=
    (h1.filter_mono inf_le_left).and (mem_inf_of_right (mem_principal_self _))
  refine IsBigO.of_bound (max |a| |b| + 1) (hl.mono fun z hz ↦ ?_)
  obtain ⟨him, hre⟩ := hz
  have hre' : |z.re| ≤ max |a| |b| := abs_le_max_abs_abs hre.1 hre.2
  rw [Real.norm_of_nonneg z.im_pos.le]
  calc ‖(z : ℂ)‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im _
    _ ≤ max |a| |b| + z.im := by rw [abs_of_pos z.im_pos]; linarith
    _ ≤ (max |a| |b| + 1) * z.im := by
      have hM : 0 ≤ max |a| |b| := le_max_of_le_left (abs_nonneg a)
      nlinarith [mul_le_mul_of_nonneg_left him hM]

open Topology in
/-- Exponential decay at `i∞` beats polynomial growth in the imaginary part: if `u = O(e^{-c Im z})`
at `i∞` with `0 < c` and `v = O((Im z)ⁿ)` along a filter `l ≤ atImInfty`, then `u v` tends to `0`
along `l`. -/
theorem tendsto_mul_of_isBigO_exp {R : Type*} [NormedRing R] {l : Filter ℍ}
    (hl : l ≤ atImInfty) {c : ℝ} (hc : 0 < c) {n : ℕ} {u v : ℍ → R}
    (hu : u =O[atImInfty] fun z ↦ Real.exp (-c * z.im)) (hv : v =O[l] fun z ↦ z.im ^ n) :
    Tendsto (fun z ↦ u z * v z) l (𝓝 0) := by
  have hO : (fun z ↦ u z * v z) =O[l] fun z ↦ z.im ^ n / Real.exp (c * z.im) :=
    ((hu.mono hl).mul hv).congr_right fun z ↦ by
      rw [neg_mul, Real.exp_neg, div_eq_mul_inv, mul_comm]
  exact hO.trans_tendsto ((isLittleO_pow_exp_pos_mul_atTop n hc).tendsto_div_nhds_zero.comp
    (tendsto_comap.mono_left hl))

/-- **An exponential growth bound has an integer rate.** For `w > 0`, a bound `O(exp (c · Im z))`
on `ℍ` is a bound `O(exp (2 π k Im z / w))` for an integer `k`, namely `k = ⌈c w / (2 π)⌉`. -/
theorem exists_isBigO_exp_div {E : Type*} [Norm E] {l : Filter ℍ} {c w : ℝ} (hw : 0 < w)
    {f : ℍ → E} (hf : f =O[l] fun z ↦ Real.exp (c * z.im)) :
    ∃ k : ℤ, f =O[l] fun z ↦ Real.exp (2 * Real.pi * k * z.im / w) := by
  refine ⟨⌈c * w / (2 * Real.pi)⌉, ?_⟩
  have hc : c ≤ 2 * Real.pi * ⌈c * w / (2 * Real.pi)⌉ / w := by
    rw [le_div_iff₀ hw, ← div_le_iff₀' (by positivity)]
    exact Int.le_ceil _
  simp only [mul_div_right_comm _ (UpperHalfPlane.im _) w]
  exact isBigO_exp_mul_im_of_le hc hf

/-- `τ + m → i∞` in `ℂ` as `Im τ → ∞` in `ℍ`, for every integer `m`. -/
theorem tendsto_coe_T_zpow_smul (m : ℤ) :
    Tendsto (fun τ : ℍ ↦ ((ModularGroup.T ^ m • τ : ℍ) : ℂ)) atImInfty
      (comap Complex.im atTop) := by
  refine tendsto_comap_iff.2 ?_
  have h : (fun τ : ℍ ↦ ((ModularGroup.T ^ m • τ : ℍ) : ℂ).im) = UpperHalfPlane.im :=
    funext fun τ ↦ by rw [UpperHalfPlane.coe_im, ModularGroup.im_T_zpow_smul]
  simp only [Function.comp_def, h]
  exact tendsto_comap

end TauCeti.UpperHalfPlane

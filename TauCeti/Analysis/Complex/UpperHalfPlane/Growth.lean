/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.FunctionsBoundedAtInfty
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.Modular
import TauCeti.Analysis.Complex.UpperHalfPlane.Topology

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

A `1`-periodic function bounded by `A exp (B Im z)` on the strip `0 ≤ Re z ≤ 1` above some height
is `O(exp (B Im z))` at `i∞` (`TauCeti.UpperHalfPlane.isBigO_exp_of_periodic_strip`).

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

/-- An exponential growth bound on `ℍ` remains valid after increasing its real rate. Since the
comparison holds pointwise, this works along any filter, in particular `atImInfty`. -/
theorem isBigO_exp_of_le {E : Type*} [Norm E] {l : Filter ℍ} {w : ℝ} (hw : 0 ≤ w)
    {k k' : ℝ} (hkk' : k ≤ k') {f : ℍ → E}
    (hf : f =O[l] fun z ↦ Real.exp (2 * Real.pi * k * z.im / w)) :
    f =O[l] fun z ↦ Real.exp (2 * Real.pi * k' * z.im / w) := by
  simp only [mul_div_right_comm _ (UpperHalfPlane.im _) w] at hf ⊢
  exact isBigO_exp_mul_im_of_le (div_le_div_of_nonneg_right (by gcongr) hw) hf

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

/-- A `1`-periodic function on `ℍ` that is bounded by `A * exp (B * im τ)` on the strip
`0 ≤ re τ ≤ 1` above some height is `O(exp (B * im τ))` at `i∞`. -/
theorem isBigO_exp_of_periodic_strip {E : Type*} [Norm E] (f : ℍ → E)
    (hper : Function.Periodic (f ∘ ofComplex) 1) {A B C : ℝ}
    (hbound : ∀ τ : ℍ, 0 ≤ τ.re → τ.re ≤ 1 → C ≤ τ.im →
      ‖f τ‖ ≤ A * Real.exp (B * τ.im)) :
    f =O[atImInfty] fun τ ↦ Real.exp (B * τ.im) := by
  refine Asymptotics.isBigO_iff.mpr ⟨|A|, ?_⟩
  have hCev : {τ : ℍ | C ≤ τ.im} ∈ atImInfty :=
    (UpperHalfPlane.atImInfty_mem _).2 ⟨C, fun τ hτ ↦ hτ⟩
  filter_upwards [hCev] with τ hτ
  let n : ℤ := ⌊τ.re⌋
  let τ₀ : ℍ := (-(n : ℝ)) +ᵥ τ
  have hnle : (n : ℝ) ≤ τ.re := Int.floor_le τ.re
  have hnlt : τ.re < (n : ℝ) + 1 := Int.lt_floor_add_one τ.re
  have hre0 : 0 ≤ τ₀.re := by
    simp only [τ₀]
    simp
    linarith
  have hre1 : τ₀.re ≤ 1 := by
    simp only [τ₀]
    simp
    linarith
  have him : τ₀.im = τ.im := by simp [τ₀]
  have heq : f τ₀ = f τ := by
    have hp : Function.Periodic (f ∘ ofComplex) (((-(n : ℝ)) : ℝ) : ℂ) := by
      simpa using hper.int_mul (-n)
    exact periodic_comp_ofComplex_iff.mp hp τ
  rw [← heq]
  have hb := hbound τ₀ hre0 hre1 (by simpa [him] using hτ)
  calc
    ‖f τ₀‖ ≤ A * Real.exp (B * τ₀.im) := hb
    _ ≤ |A| * Real.exp (B * τ₀.im) := by
      gcongr
      exact le_abs_self A
    _ = |A| * ‖Real.exp (B * τ₀.im)‖ := by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    _ = |A| * ‖Real.exp (B * τ.im)‖ := by rw [him]

end TauCeti.UpperHalfPlane

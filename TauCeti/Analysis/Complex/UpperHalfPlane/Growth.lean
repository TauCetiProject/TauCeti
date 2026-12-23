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

open Asymptotics Filter Function Set UpperHalfPlane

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

/-- Every value of a positive-width periodic function is attained at the same height
in the standard half-open period strip. -/
theorem exists_mem_Ico_re_eq_im_eq_of_periodic {α : Type*} {f : ℍ → α} {w : ℝ}
    (hw : 0 < w) (hper : Periodic (f ∘ ofComplex) w) (τ : ℍ) :
    ∃ τ' : ℍ, τ'.re ∈ Ico 0 w ∧ τ'.im = τ.im ∧ f τ = f τ' := by
  let φ : ℝ → α := fun x ↦ f (ofComplex ((x : ℂ) + τ.im * Complex.I))
  have hφ : Periodic φ w := fun x ↦ by
    simp only [φ]
    rw [show (((x + w : ℝ) : ℂ) + τ.im * Complex.I) =
      ((x : ℂ) + τ.im * Complex.I) + w by push_cast; ring]
    exact hper ((x : ℂ) + τ.im * Complex.I)
  obtain ⟨x, hx, hxval⟩ := hφ.exists_mem_Ico₀ hw τ.re
  have hzpos : 0 < (((x : ℂ) + τ.im * Complex.I).im) := by simpa using τ.im_pos
  let τ' : ℍ := ⟨(x : ℂ) + τ.im * Complex.I, hzpos⟩
  have hself : ofComplex ((τ.re : ℂ) + τ.im * Complex.I) = τ := by
    rw [ofComplex_apply_of_im_pos (by simpa using τ.im_pos)]
    apply UpperHalfPlane.ext
    apply Complex.ext <;> simp
  have hrep : ofComplex ((x : ℂ) + τ.im * Complex.I) = τ' := by
    rw [ofComplex_apply_of_im_pos hzpos]
  refine ⟨τ', by simpa [τ'] using hx, by simp [τ'], ?_⟩
  simpa only [φ, hself, hrep] using hxval

/-- An exponential bound of rate `C` on the standard width-`w` strip above some height. -/
def IsExpBoundedOnStrip {E : Type*} [Norm E] (w : ℝ) (f : ℍ → E) (C : ℝ) : Prop :=
  ∃ A Y : ℝ, ∀ τ : ℍ, Y ≤ τ.im → τ.re ∈ Ico 0 w →
    ‖f τ‖ ≤ A * Real.exp (C * τ.im)

/-- Characterization of a strip bound by its constant and starting height. -/
theorem isExpBoundedOnStrip_iff {E : Type*} [Norm E] {w C : ℝ} {f : ℍ → E} :
    IsExpBoundedOnStrip w f C ↔
      ∃ A Y : ℝ, ∀ τ : ℍ, Y ≤ τ.im → τ.re ∈ Ico 0 w →
        ‖f τ‖ ≤ A * Real.exp (C * τ.im) := Iff.rfl

/-- A bound on one period strip gives a global exponential bound at `i∞` for a periodic function. -/
theorem isBigO_exp_of_isExpBoundedOnStrip {E : Type*} [Norm E]
    {f : ℍ → E} {w C : ℝ} (hw : 0 < w)
    (hper : Periodic (f ∘ ofComplex) w)
    (hbound : IsExpBoundedOnStrip w f C) :
    f =O[atImInfty] fun τ ↦ Real.exp (C * τ.im) := by
  rcases hbound with ⟨A, Y, hbound⟩
  refine IsBigO.of_bound |A| ((atImInfty_mem _).mpr ⟨Y, fun τ hτ ↦ ?_⟩)
  obtain ⟨τ', hre, him, heq⟩ := exists_mem_Ico_re_eq_im_eq_of_periodic hw hper τ
  calc
    ‖f τ‖ = ‖f τ'‖ := congrArg norm heq
    _ ≤ A * Real.exp (C * τ'.im) := hbound τ' (by simpa [him] using hτ) hre
    _ ≤ |A| * Real.exp (C * τ'.im) := by
      exact mul_le_mul_of_nonneg_right (le_abs_self A) (Real.exp_pos _).le
    _ = |A| * ‖Real.exp (C * τ.im)‖ := by
      rw [him, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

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

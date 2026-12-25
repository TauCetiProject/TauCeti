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
import Mathlib.Analysis.Asymptotics.Lemmas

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
such a translation, as at the cusps of a congruence subgroup reached through `T ^ m`. Likewise,
for an `h`-periodic function an exponential bound on one vertical half-strip `0 ≤ Re τ ≤ h` is a
bound at `i∞` (`TauCeti.UpperHalfPlane.isBigO_exp_of_periodic_of_strip_bound`), since every point
is the translate of a point of the strip by an integer multiple of `h`.

-/

public section

open Asymptotics Filter Matrix Set UpperHalfPlane
open scoped MatrixGroups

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

/-- Approach to `i∞` within the closed vertical strip `a ≤ re τ ≤ b`. -/
def atImInftyOnStrip (a b : ℝ) : Filter ℍ :=
  atImInfty ⊓ Filter.principal {τ : ℍ | τ.re ∈ Set.Icc a b}

/-- The strip filter restricts the approach to infinity to `a ≤ re τ ≤ b`. -/
theorem atImInftyOnStrip_eq (a b : ℝ) :
    atImInftyOnStrip a b = atImInfty ⊓ Filter.principal {τ : ℍ | τ.re ∈ Set.Icc a b} := by
  rfl

/-- A strip eventual statement has a height threshold on that strip. -/
theorem exists_forall_of_eventually_atImInftyOnStrip {a b : ℝ} {P : ℍ → Prop}
    (h : ∀ᶠ τ in atImInftyOnStrip a b, P τ) :
    ∃ Y : ℝ, ∀ τ : ℍ, Y ≤ τ.im → τ.re ∈ Set.Icc a b → P τ := by
  rw [atImInftyOnStrip, eventually_inf_principal] at h
  exact (UpperHalfPlane.atImInfty_mem _).mp h

/-- Exponential growth on each bounded vertical strip, with a strip-dependent rate. -/
def HasStripExponentialGrowth {V : Type*} [Norm V] (f : ℍ → V) : Prop :=
  ∀ a b : ℝ, ∃ C : ℝ, f =O[atImInftyOnStrip a b] fun τ ↦ Real.exp (C * τ.im)

/-- Strip growth gives a separate exponential bound on each closed vertical strip. -/
theorem hasStripExponentialGrowth_iff {V : Type*} [Norm V] {f : ℍ → V} :
    HasStripExponentialGrowth f ↔
      ∀ a b : ℝ, ∃ C : ℝ, f =O[atImInftyOnStrip a b] fun τ ↦ Real.exp (C * τ.im) := by
  rfl

/-- The affine real-part action of an upper-triangular matrix sends a bounded strip into
an explicitly bounded strip. -/
theorem mapsTo_strip_of_upperTriangular (g : GL (Fin 2) ℝ) (hg : g 1 0 = 0)
    (a b : ℝ) :
    let B := |g 0 0 / g 1 1| * max |a| |b| + |g 0 1 / g 1 1|
    Set.MapsTo (g • ·) {τ : ℍ | τ.re ∈ Set.Icc a b}
      {τ : ℍ | τ.re ∈ Set.Icc (-B) B} := by
  let B := |g 0 0 / g 1 1| * max |a| |b| + |g 0 1 / g 1 1|
  have hre (τ : ℍ) : (g • τ).re = (g 0 0 / g 1 1) * τ.re + g 0 1 / g 1 1 := by
    have hd : g 1 1 ≠ 0 := by
      intro h
      have hden := UpperHalfPlane.denom_ne_zero g τ
      apply hden
      simp [UpperHalfPlane.denom, hg, h]
    rw [UpperHalfPlane.re_smul]
    simp only [UpperHalfPlane.num, UpperHalfPlane.denom, hg, Complex.ofReal_zero,
      zero_mul, zero_add, Complex.div_re, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      Complex.normSq_ofReal]
    field_simp
    simp only [UpperHalfPlane.coe_re]
    ring
  have hmap (τ : ℍ) (hτ : τ.re ∈ Set.Icc a b) :
      (g • τ).re ∈ Set.Icc (-B) B := by
    have hx : |τ.re| ≤ max |a| |b| := abs_le_max_abs_abs hτ.1 hτ.2
    have hbound : |(g • τ).re| ≤ B := by
      rw [hre]
      calc
        _ ≤ |(g 0 0 / g 1 1) * τ.re| + |g 0 1 / g 1 1| := abs_add_le _ _
        _ ≤ B := by
          rw [abs_mul]
          dsimp [B]
          exact add_le_add (mul_le_mul_of_nonneg_left hx (abs_nonneg _)) le_rfl
    exact abs_le.mp hbound
  exact hmap

/-- Precomposing with an upper-triangular matrix preserves exponential growth on bounded
strips, with the rate rescaled by its height factor. -/
theorem HasStripExponentialGrowth.comp_smul_upperTriangular {V : Type*} [Norm V]
    {f : ℍ → V} (hC : HasStripExponentialGrowth f) (g : GL (Fin 2) ℝ)
    (hg : g 1 0 = 0) : HasStripExponentialGrowth (fun τ ↦ f (g • τ)) := by
  rw [hasStripExponentialGrowth_iff] at hC ⊢
  intro a b
  let B := |g 0 0 / g 1 1| * max |a| |b| + |g 0 1 / g 1 1|
  have hmap := mapsTo_strip_of_upperTriangular g hg a b
  obtain ⟨C, hc⟩ := hC (-B) B
  have ht : Tendsto (g • ·) (atImInftyOnStrip a b) (atImInftyOnStrip (-B) B) := by
    simp only [atImInftyOnStrip_eq]
    apply tendsto_inf.mpr
    constructor
    · exact (UpperHalfPlane.tendsto_smul_atImInfty hg).mono_left inf_le_left
    · apply tendsto_principal.mpr
      rw [eventually_inf_principal]
      exact Filter.Eventually.of_forall hmap
  have hcomp := hc.comp_tendsto ht
  have him (τ : ℍ) : (g • τ).im = |g 0 0 / g 1 1| * τ.im := by
    simp [UpperHalfPlane.im_smul, UpperHalfPlane.num, UpperHalfPlane.denom, hg, abs_div,
      abs_mul, abs_of_pos (UpperHalfPlane.im_pos τ), mul_div_right_comm]
  exact ⟨C * |g 0 0 / g 1 1|, by
    simpa only [Function.comp_def, him, mul_assoc] using hcomp⟩

/-- Turn a strip exponential bound at `i∞` into a literal inequality on that vertical strip.  The
nonnegative leading constant is obtained without strengthening the asymptotic hypothesis. -/
theorem literal_exp_bound_of_isBigO {W : Type*} [Norm W] {F : ℍ → W} {C a b : ℝ}
    (hF : F =O[atImInftyOnStrip a b] fun τ ↦ Real.exp (C * τ.im)) :
    ∃ A Y : ℝ, 0 ≤ A ∧ ∀ τ : ℍ, Y ≤ τ.im → τ.re ∈ Set.Icc a b →
      ‖F τ‖ ≤ A * Real.exp (C * τ.im) := by
  rw [isBigO_iff] at hF
  rcases hF with ⟨c, hc⟩
  obtain ⟨Y, hY⟩ := exists_forall_of_eventually_atImInftyOnStrip hc
  refine ⟨max c 0, Y, le_max_right _ _, fun τ hτ hstrip ↦ ?_⟩
  calc
    ‖F τ‖ ≤ c * ‖Real.exp (C * τ.im)‖ := hY τ hτ hstrip
    _ ≤ max c 0 * ‖Real.exp (C * τ.im)‖ :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    _ = max c 0 * Real.exp (C * τ.im) := by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

/-- A vector-valued exponential bound in the finite product norm supplies one uniform literal
bound for every component. -/
theorem finite_pi_components_literal_exp_bound {ι : Type*} [Fintype ι]
    {F : ℍ → ι → ℂ} {C a b : ℝ}
    (hF : F =O[atImInftyOnStrip a b] fun τ ↦ Real.exp (C * τ.im)) :
    ∃ A Y : ℝ, 0 ≤ A ∧ ∀ (j : ι) (τ : ℍ), Y ≤ τ.im → τ.re ∈ Set.Icc a b →
      ‖F τ j‖ ≤ A * Real.exp (C * τ.im) := by
  obtain ⟨A, Y, hA, hbound⟩ := literal_exp_bound_of_isBigO hF
  exact ⟨A, Y, hA, fun j τ hτ hstrip ↦ (norm_le_pi_norm (F τ) j).trans (hbound τ hτ hstrip)⟩

/-- **From a strip bound to a bound at `i∞`.** Let `f` be `h`-periodic with `h > 0`. If
`‖f τ‖ ≤ A exp (B · Im τ)` on the half-strip `0 ≤ Re τ ≤ h`, `Im τ ≥ C`, then
`f = O(exp (B · Im τ))` at `i∞`. -/
theorem isBigO_exp_of_periodic_of_strip_bound {E : Type*} [Norm E] {h : ℝ} {f : ℍ → E}
    (hh : 0 < h) (hper : Function.Periodic (f ∘ ofComplex) h) {A B C : ℝ}
    (hbound : ∀ τ : ℍ, 0 ≤ τ.re → τ.re ≤ h → C ≤ τ.im → ‖f τ‖ ≤ A * Real.exp (B * τ.im)) :
    f =O[atImInfty] fun τ ↦ Real.exp (B * τ.im) := by
  refine Asymptotics.IsBigO.of_bound A ?_
  filter_upwards [(atImInfty_mem {τ : ℍ | C ≤ τ.im}).mpr ⟨C, fun τ hτ ↦ hτ⟩] with τ hτ
  -- Along the horizontal line through `τ`, periodicity moves `Re τ` into `[0, h)`.
  have hline : Function.Periodic (fun x : ℝ ↦ (f ∘ ofComplex) (x + τ.im * Complex.I)) h :=
    fun x ↦ by simpa only [Complex.ofReal_add, add_right_comm] using hper (x + τ.im * Complex.I)
  obtain ⟨y, hy, hfy⟩ := hline.exists_mem_Ico₀ hh τ.re
  set τ₀ : ℍ := ⟨y + τ.im * Complex.I, by simpa using τ.im_pos⟩
  have hre : τ₀.re = y := by simp [τ₀, ← coe_re]
  have him : τ₀.im = τ.im := by simp [τ₀, ← coe_im]
  have hfτ : f τ = f τ₀ := by
    have hτ : (τ.re : ℂ) + τ.im * Complex.I = τ := Complex.re_add_im (τ : ℂ)
    have hτ₀ : (y : ℂ) + τ.im * Complex.I = τ₀ := rfl
    simpa only [Function.comp_apply, hτ, hτ₀, ofComplex_apply] using hfy
  rw [hfτ, Real.norm_of_nonneg (Real.exp_pos _).le, ← him]
  exact hbound τ₀ (hre ▸ hy.1) (hre ▸ hy.2.le) (him ▸ hτ)

end TauCeti.UpperHalfPlane

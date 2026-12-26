/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Meromorphic.NormalForm
public import Mathlib.NumberTheory.ModularForms.Basic
public import TauCeti.NumberTheory.ModularForms.ModularCovariantDifferentialEquations.CuspIndicial

import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.Manifold
import TauCeti.Analysis.Meromorphic.Order

/-!
# Monic coefficients of modular differential equations

A modular linear differential equation `W f⁽ˢ⁾ + ∑ₗ hₗ f⁽ˡ⁾ = 0` whose leading coefficient `W`
is a holomorphic function on `ℍ` becomes monic after dividing by `W`. This file treats the
coefficients `bₗ = hₗ / W` of the monic equation.

The quotient `h / W` of two functions on `ℍ` is defined as the meromorphic normal form of the
quotient of their extensions to `ℂ`. For holomorphic `W` and `h`, it equals `h / W` off the zeros
of `W` and takes the limiting value at a removable zero. If moreover `W` divides `h` locally at each
zero of `W`, the quotient is holomorphic on `ℍ` and `W * (h / W) = h` everywhere; when `W` is not
identically zero, it is the only holomorphic function with this property. A common multiplier
for the weight-`k` and weight-`(k + w)` transformations of `W` and `h` gives a weight-`w`
transformation of the normal-form quotient, even at poles. For these laws on a subgroup
`Γ ≤ SL₂(ℤ)`, local analytic divisibility on `ℍ` and boundedness at every cusp give a modular
form of weight `w` on `Γ`. For a modular covariant equation of order `s`, one may choose
`w = 2 * (s - l)`, given the corresponding transformation laws.

The monic operator `f⁽ˢ⁾ + ∑ₗ bₗ f⁽ˡ⁾`, evaluated on a given jet, vanishes wherever `W ≠ 0` once
the cofactor identity holds, and hence on all of `ℍ` when it is continuous and `W` is a nonzero
holomorphic function.

## Main definitions

* `TauCeti.monicCoefficient W h`: the quotient `h / W` of two functions on `ℍ`.
* The existing `TauCeti.ModularCovariantDifferentialEquations.monicSerreOperator` evaluates
  the monic operator on a jet indexed by `ℕ`.

## Main results

* `TauCeti.meromorphicNFOn_monicCoefficient`: the totalized quotient is meromorphic in
  normal form on `ℍ`.
* `TauCeti.meromorphicOrderAt_monicCoefficient`: for holomorphic inputs, its order equals the
  order of the raw quotient.
* `TauCeti.monicCoefficient_slash_eq`: for holomorphic `W` and `h`, common-multiplier laws give
  weight-`w` invariance of the normal-form quotient, including when it has poles.
* `TauCeti.mdifferentiable_monicCoefficient`: for holomorphic `W` and `h`, local divisibility makes
  the quotient holomorphic.
* `TauCeti.mul_monicCoefficient`: for holomorphic `W` and `h`, the quotient times `W` is `h` at
  every point where `h` vanishes if `W` does.
* `TauCeti.eq_monicCoefficient_of_mul_eq`: a holomorphic `b` with `W * b = h`, for a holomorphic
  `W` that is not identically zero, is the quotient.
* `TauCeti.exists_modularForm_coe_eq_monicCoefficient`: for holomorphic `W` and `h` with `W`
  dividing `h` locally at each zero of `W`, a common multiplier and a quotient bounded at
  the cusps give a modular form.
* `TauCeti.ModularCovariantDifferentialEquations.monicSerreOperator_eq_zero_of_ne_zero` and
  `TauCeti.ModularCovariantDifferentialEquations.monicSerreOperator_eq_zero`: the cofactor identity
  gives annihilation off the zeros of `W`, and on all of `ℍ` when the monic operator is continuous
  on the jet and `W` is holomorphic and not identically zero.

## References

* Terry Gannon, *The theory of vector-valued modular forms for the modular group*,
  arXiv:1310.4458v1 (16 October 2013), §2.2, pp. 5–6; §2.4, equation (15) and
  Lemma 2.2(a–b), pp. 7–8, equation (16); §3.4, the cyclic-class paragraph on p. 21.

Lemma 2.2 gives a determinant equation for an admissible rank-d multiplier system and a
weakly holomorphic vector-valued modular form. Its coefficient and Wronskian weights differ
by `2 * (d - l)`. Linear independence gives a Wronskian that is not identically zero and the
converse solution-span statement, not a nowhere-zero Wronskian or local divisibility.
The discussion on p. 21 concerns a special cyclic class with holomorphic monic coefficients;
it does not assert that every Wronskian equation has such coefficients after division.

The results here are conditional quotient and annihilation lemmas. Local analytic divisibility,
common-multiplier transformation laws, cusp boundedness, and the cofactor identity are supplied
hypotheses. The jet is arbitrary; this file does not construct it from derivatives of a
vector-valued modular form, identify order with representation rank, or prove the converse.
The determinant in equation (16) places the unknown function in its first row; matching the
prose convention for the leading coefficient permits an overall factor `(-1)^d`. The monic
quotient is unchanged by that common factor; no determinant-sign identification is proved here.
-/

public section

open Filter Function Topology UpperHalfPlane ModularForm OnePoint
open TauCeti.ModularCovariantDifferentialEquations
open scoped MatrixGroups Manifold

namespace TauCeti

variable {W h : ℍ → ℂ}

/-- The quotient `h / W` of two functions on `ℍ`: the meromorphic normal form, on the upper
half-plane, of the quotient of the extensions `h ∘ ofComplex` and `W ∘ ofComplex`. When `W` and
`h` are holomorphic, it equals `h / W` wherever `W ≠ 0` (`TauCeti.monicCoefficient_eq_div`), and it
is holomorphic if moreover `W` divides `h` locally at each zero of `W`
(`TauCeti.mdifferentiable_monicCoefficient`). -/
noncomputable def monicCoefficient (W h : ℍ → ℂ) : ℍ → ℂ := fun τ ↦
  toMeromorphicNFOn ((h ∘ ofComplex) / (W ∘ ofComplex)) upperHalfPlaneSet τ

/-- The value of `TauCeti.monicCoefficient W h` at `τ` is the value at `τ` of the meromorphic
normal form of `(h ∘ ofComplex) / (W ∘ ofComplex)` on the upper half-plane. -/
theorem monicCoefficient_apply (W h : ℍ → ℂ) (τ : ℍ) :
    monicCoefficient W h τ =
      toMeromorphicNFOn ((h ∘ ofComplex) / (W ∘ ofComplex)) upperHalfPlaneSet τ :=
  (rfl)

/-- For holomorphic `W` and `h`, the quotient `(h ∘ ofComplex) / (W ∘ ofComplex)` that defines
`TauCeti.monicCoefficient W h` is meromorphic on the upper half-plane. -/
private lemma meromorphicOn_div (hW : MDiff W) (hh : MDiff h) :
    MeromorphicOn ((h ∘ ofComplex) / (W ∘ ofComplex)) upperHalfPlaneSet := by
  have hh' : AnalyticOnNhd ℂ (h ∘ ofComplex) upperHalfPlaneSet :=
    fun _ hz ↦ TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex hh hz
  have hW' : AnalyticOnNhd ℂ (W ∘ ofComplex) upperHalfPlaneSet :=
    fun _ hz ↦ TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex hW hz
  exact hh'.meromorphicOn.div hW'.meromorphicOn

/-- The totalized quotient is meromorphic in normal form on the upper half-plane for any
inputs. This includes the zero normal form when the raw quotient is not meromorphic. -/
theorem meromorphicNFOn_monicCoefficient (W h : ℍ → ℂ) :
    MeromorphicNFOn (monicCoefficient W h ∘ ofComplex) upperHalfPlaneSet := by
  intro z hz
  refine (meromorphicNFAt_congr ?_).mp
    (meromorphicNFOn_toMeromorphicNFOn ((h ∘ ofComplex) / (W ∘ ofComplex)) upperHalfPlaneSet hz)
  filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds hz] with u hu
  simp only [comp_apply, monicCoefficient_apply, ofComplex_apply_of_im_pos hu]

/-- For holomorphic inputs, normalizing the quotient preserves its meromorphic order at
any point of the upper half-plane. -/
theorem meromorphicOrderAt_monicCoefficient (hW : MDiff W) (hh : MDiff h) (τ : ℍ) :
    meromorphicOrderAt (monicCoefficient W h ∘ ofComplex) (τ : ℂ) =
      meromorphicOrderAt ((h ∘ ofComplex) / (W ∘ ofComplex)) (τ : ℂ) := by
  have heq : (monicCoefficient W h ∘ ofComplex) =ᶠ[𝓝 (τ : ℂ)]
      toMeromorphicNFOn ((h ∘ ofComplex) / (W ∘ ofComplex)) upperHalfPlaneSet := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with z hz
    simp only [comp_apply, monicCoefficient_apply, ofComplex_apply_of_im_pos hz]
  rw [meromorphicOrderAt_congr (heq.filter_mono nhdsWithin_le_nhds),
    meromorphicOrderAt_toMeromorphicNFOn (meromorphicOn_div hW hh) τ.im_pos]

/-- For holomorphic `W` and `h`, off the zeros of `W` the quotient `TauCeti.monicCoefficient W h`
is the ordinary quotient. -/
theorem monicCoefficient_eq_div (hW : MDiff W) (hh : MDiff h) {τ : ℍ} (hτ : W τ ≠ 0) :
    monicCoefficient W h τ = h τ / W τ := by
  have han : AnalyticAt ℂ ((h ∘ ofComplex) / (W ∘ ofComplex)) τ :=
    (TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex hh τ.im_pos).div
      (TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex hW τ.im_pos) (by simpa using hτ)
  rw [monicCoefficient_apply,
    toMeromorphicNFOn_eq_toMeromorphicNFAt (meromorphicOn_div hW hh) τ.im_pos,
    toMeromorphicNFAt_eq_self.2 han.meromorphicNFAt]
  simp

/-- For holomorphic `W` and `h`, `W * TauCeti.monicCoefficient W h = h` at every point `τ` where
`h` vanishes if `W` does. -/
theorem mul_monicCoefficient (hW : MDiff W) (hh : MDiff h) {τ : ℍ} (hτ : W τ = 0 → h τ = 0) :
    W τ * monicCoefficient W h τ = h τ := by
  by_cases hWτ : W τ = 0
  · simp [hWτ, hτ hWτ]
  · rw [monicCoefficient_eq_div hW hh hWτ, mul_div_cancel₀ _ hWτ]

/-- If `W` and `h` are holomorphic on `ℍ` and, near each zero `τ` of `W`, `h = W * q` for a germ
`q` analytic at `τ`, then the quotient `TauCeti.monicCoefficient W h` is holomorphic on `ℍ`. -/
theorem mdifferentiable_monicCoefficient (hW : MDiff W) (hh : MDiff h)
    (hdiv : ∀ τ : ℍ, W τ = 0 → ∃ q : ℂ → ℂ, AnalyticAt ℂ q τ ∧
      ∀ᶠ z in 𝓝 (τ : ℂ), W (ofComplex z) * q z = h (ofComplex z)) :
    MDiff (monicCoefficient W h) := by
  set f := (h ∘ ofComplex) / (W ∘ ofComplex)
  have han : AnalyticOnNhd ℂ (toMeromorphicNFOn f upperHalfPlaneSet) upperHalfPlaneSet := by
    intro z hz
    refine ((meromorphicNFOn_toMeromorphicNFOn f _) hz).meromorphicOrderAt_nonneg_iff_analyticAt.1
      ?_
    rw [meromorphicOrderAt_toMeromorphicNFOn (meromorphicOn_div hW hh) hz]
    have hWz := TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex hW hz
    by_cases h0 : W (ofComplex z) = 0
    · obtain ⟨q, hq, hWq⟩ := hdiv _ h0
      rw [ofComplex_apply_of_im_pos hz, coe_mk] at hq hWq
      exact meromorphicOrderAt_div_nonneg_of_mul_eventuallyEq hq.meromorphicOrderAt_nonneg
        (hWq.filter_mono nhdsWithin_le_nhds)
    · exact ((TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex hh hz).div hWz
        h0).meromorphicOrderAt_nonneg
  rw [UpperHalfPlane.mdifferentiable_iff]
  refine han.differentiableOn.congr fun z hz ↦ ?_
  rw [comp_apply, monicCoefficient_apply, ofComplex_apply_of_im_pos hz, coe_mk]

/-- A holomorphic function `b` on `ℍ` with `W * b = h`, for a holomorphic `W` that is not
identically zero, is the quotient `TauCeti.monicCoefficient W h`. -/
theorem eq_monicCoefficient_of_mul_eq {b : ℍ → ℂ} (hW : MDiff W) (hb : MDiff b) {τ₀ : ℍ}
    (hτ₀ : W τ₀ ≠ 0) (hWb : W * b = h) : b = monicCoefficient W h := by
  subst hWb
  have hh : MDiff (W * b) := hW.mul hb
  have hb' : MDiff (monicCoefficient W (W * b)) :=
    mdifferentiable_monicCoefficient hW hh fun τ _ ↦
      ⟨b ∘ ofComplex, TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex hb τ.im_pos,
        .of_forall fun _ ↦ rfl⟩
  have hmul : W * (b - monicCoefficient W (W * b)) = 0 := by
    rw [mul_sub, sub_eq_zero]
    exact (funext fun τ ↦ mul_monicCoefficient hW hh fun hτ ↦ by simp [hτ]).symm
  rcases (UpperHalfPlane.mul_eq_zero_iff hW (hb.sub hb')).mp hmul with hzero | hzero
  · exact (hτ₀ (congrFun hzero τ₀)).elim
  · exact sub_eq_zero.mp hzero

/-- The slash action preserves the meromorphic normal form on the upper half-plane. -/
private theorem meromorphicNFAt_SL_slash {f : ℍ → ℂ}
    (hf : MeromorphicNFOn (f ∘ ofComplex) upperHalfPlaneSet) (w : ℤ)
    (γ : SL(2, ℤ)) (τ : ℍ) : MeromorphicNFAt ((f ∣[w] γ) ∘ ofComplex) (τ : ℂ) := by
  let g := Matrix.SpecialLinearGroup.mapGL ℝ γ
  let m (z : ℂ) : ℂ := ↑(g • ofComplex z)
  have hm : AnalyticAt ℂ m (τ : ℂ) := τ.analyticAt_smul (g := g) (by
    rw [← Matrix.GeneralLinearGroup.val_det_apply, Matrix.SpecialLinearGroup.det_mapGL]
    exact zero_lt_one)
  have hfm : MeromorphicNFAt (f ∘ ofComplex) (m τ) := by
    simpa only [m, ofComplex_apply] using hf (g • τ).im_pos
  have hfactor := TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex
    (UpperHalfPlane.mdifferentiable_denom_zpow g (-w)) τ.im_pos
  have heq : (f ∣[w] γ) ∘ ofComplex =
      ((f ∘ ofComplex) ∘ m) * ((fun z : ℍ ↦ denom g z ^ (-w)) ∘ ofComplex) := by
    funext z
    simp only [comp_apply, ModularForm.SL_slash_apply, Pi.mul_apply, m, ofComplex_apply,
      MulAction.compHom_smul_def, g, Matrix.SpecialLinearGroup.coe_GL_eq_mapGL]
  rw [heq]
  exact (meromorphicNFAt_mul_iff_left hfactor
    (by simpa only [comp_apply, ofComplex_apply] using zpow_ne_zero (-w) (denom_ne_zero g τ))).2
      (hfm.comp_analyticAt hm)

/-- The common multiplier cancels at any point where the denominator and its slash are nonzero. -/
private theorem monicCoefficient_slash_eq_at {k w : ℤ} {γ : SL(2, ℤ)} {c : ℂ}
    (hW : MDiff W) (hh : MDiff h) (hc : c ≠ 0)
    (hWslash : W ∣[k] γ = c • W) (hhslash : h ∣[k + w] γ = c • h)
    {τ : ℍ} (hWτ : W τ ≠ 0) :
    (monicCoefficient W h ∣[w] γ) τ = monicCoefficient W h τ := by
  let b := monicCoefficient W h
  have hWγ : (W ∣[k] γ) τ ≠ 0 := by
    rw [congrFun hWslash τ, Pi.smul_apply, smul_eq_mul]
    exact mul_ne_zero hc hWτ
  have hWγτ : W (γ • τ) ≠ 0 := by
    intro hzero
    exact hWγ (by rw [ModularForm.SL_slash_apply, hzero, zero_mul])
  apply mul_left_cancel₀ hWγ
  calc
    (W ∣[k] γ) τ * (b ∣[w] γ) τ = ((W * b) ∣[k + w] γ) τ :=
      congrFun (mul_slash_SL2 k w γ W b).symm τ
    _ = (h ∣[k + w] γ) τ := by
      simp only [ModularForm.SL_slash_apply, Pi.mul_apply, b]
      rw [mul_monicCoefficient hW hh (fun hzero ↦ (hWγτ hzero).elim)]
    _ = (W ∣[k] γ) τ * b τ := by
      simp only [hhslash, hWslash, Pi.smul_apply, smul_eq_mul, mul_assoc, b]
      rw [mul_monicCoefficient hW hh (fun hzero ↦ (hWτ hzero).elim)]

/-- Let `W` and `h` be holomorphic on `ℍ`. If `W ∣[k] γ = c • W` and
`h ∣[k + w] γ = c • h`, then the normal-form quotient is invariant in weight `w` under `γ`,
including at its poles. -/
theorem monicCoefficient_slash_eq {k w : ℤ} {γ : SL(2, ℤ)} {c : ℂ}
    (hW : MDiff W) (hh : MDiff h)
    (hWslash : W ∣[k] γ = c • W) (hhslash : h ∣[k + w] γ = c • h) :
    monicCoefficient W h ∣[w] γ = monicCoefficient W h := by
  by_cases hW0 : W = 0
  · have hraw : (h ∘ ofComplex) / (W ∘ ofComplex) = fun _ ↦ 0 :=
      funext fun z ↦ by simp [hW0]
    have hquot : monicCoefficient W h = 0 := funext fun τ ↦ by
      simp only [monicCoefficient_apply, hraw, Pi.zero_apply,
        toMeromorphicNFOn_eq_self.2 analyticOnNhd_const.meromorphicNFOn]
    rw [hquot, SlashAction.zero_slash]
  have hc : c ≠ 0 := fun hc ↦ hW0 ((SlashAction.slash_eq_zero_iff k γ W).mp (by
    simpa only [hc, zero_smul] using hWslash))
  funext τ
  have hWne : ∀ᶠ z in 𝓝[≠] (τ : ℂ), W (ofComplex z) ≠ 0 := by
    refine (TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex hW τ.im_pos
      |>.eventually_eq_zero_or_eventually_ne_zero).resolve_left ?_
    intro hz
    have hcoe : Tendsto ((↑) : ℍ → ℂ) (𝓝 τ) (𝓝 (τ : ℂ)) := continuous_coe.continuousAt
    have hzero : ∀ᶠ σ in 𝓝 τ, W σ = 0 := by
      simpa only [comp_apply, ofComplex_apply, Pi.zero_apply] using hcoe.eventually hz
    exact hW0 (UpperHalfPlane.eq_zero_of_frequently hW
      (hzero.filter_mono nhdsWithin_le_nhds).frequently)
  have hnf := meromorphicNFOn_monicCoefficient W h
  have heq := (MeromorphicNFAt.eventuallyEq_nhdsNE_iff_eventuallyEq_nhds
    (meromorphicNFAt_SL_slash hnf w γ τ) (hnf τ.im_pos)).mp ?_
  · simpa only [comp_apply, ofComplex_apply] using heq.self_of_nhds
  · filter_upwards [hWne] with z hz
    exact monicCoefficient_slash_eq_at hW hh hc hWslash hhslash hz

/-- **Holomorphic monic coefficients are modular forms.** Let `W` and `h` be holomorphic on `ℍ`,
with `h = W * q` near each zero `τ` of `W` for a germ `q` analytic at `τ`. Suppose that `W` and `h`
transform under `Γ` in weights `k` and `k + w` with a common multiplier `c`, that is,
`W ∣[k] γ = c γ • W` and `h ∣[k + w] γ = c γ • h` for `γ ∈ Γ` (for invariant `W` and `h`, take
`c = 1`). If every translate `TauCeti.monicCoefficient W h ∣[w] g`, `g ∈ SL₂(ℤ)`, is bounded at
`i∞`, then `TauCeti.monicCoefficient W h` is the function of a modular form of weight `w` on
`Γ`. -/
theorem exists_modularForm_coe_eq_monicCoefficient {Γ : Subgroup SL(2, ℤ)} {k w : ℤ}
    {c : SL(2, ℤ) → ℂ} (hW : MDiff W) (hh : MDiff h)
    (hdiv : ∀ τ : ℍ, W τ = 0 → ∃ q : ℂ → ℂ, AnalyticAt ℂ q τ ∧
      ∀ᶠ z in 𝓝 (τ : ℂ), W (ofComplex z) * q z = h (ofComplex z))
    (hWΓ : ∀ γ ∈ Γ, W ∣[k] γ = c γ • W) (hhΓ : ∀ γ ∈ Γ, h ∣[k + w] γ = c γ • h)
    (hcusp : ∀ g : SL(2, ℤ), IsBoundedAtImInfty (monicCoefficient W h ∣[w] g)) :
    ∃ B : ModularForm Γ w, ⇑B = monicCoefficient W h := by
  set b := monicCoefficient W h
  have hb : MDiff b := mdifferentiable_monicCoefficient hW hh hdiv
  have hslash : ∀ γ ∈ Γ, b ∣[w] γ = b :=
    fun γ hγ ↦ monicCoefficient_slash_eq hW hh (hWΓ γ hγ) (hhΓ γ hγ)
  refine ⟨{ toFun := b
            slash_action_eq' := ?_
            holo' := hb
            bdd_at_cusps' := fun hc ↦ ?_ }, rfl⟩
  · rintro _ ⟨γ, hγ, rfl⟩
    rw [← Matrix.SpecialLinearGroup.coe_GL_eq_mapGL, ← ModularForm.SL_slash]
    exact hslash γ hγ
  · exact (OnePoint.isBoundedAt_iff_forall_SL2Z (hc.mono (Subgroup.map_le_range _ _))).mpr
      fun g _ ↦ hcusp g

/-- If the cofactor identity `W z * jet s z + ∑ₗ h l z * jet l z = 0` holds at `z`, with
`W z * b l z = h l z` for all `l` and `W z ≠ 0`, then the monic operator with coefficients `b`
annihilates the jet `jet` at `z`. -/
theorem ModularCovariantDifferentialEquations.monicSerreOperator_eq_zero_of_ne_zero
    {s : ℕ} {W : ℍ → ℂ}
    {h b : Fin s → ℍ → ℂ} {jet : ℕ → ℍ → ℂ} {z : ℍ}
    (hcof : W z * jet s z + ∑ l : Fin s, h l z * jet l z = 0)
    (hb : ∀ l, W z * b l z = h l z) (hWz : W z ≠ 0) : monicSerreOperator s b jet z = 0 := by
  refine (mul_eq_zero.mp ?_).resolve_left hWz
  rw [monicSerreOperator_apply, mul_add, Finset.mul_sum]
  simpa only [← hb, mul_assoc] using hcof

/-- Let `W` be holomorphic on `ℍ` and not identically zero. If the cofactor identity
`W τ * jet s τ + ∑ₗ h l τ * jet l τ = 0` holds on `ℍ`, `W * b l = h l` for all `l`, and the
monic operator with coefficients `b` is continuous on the jet `jet`, then it annihilates `jet` on
all of `ℍ`. -/
theorem ModularCovariantDifferentialEquations.monicSerreOperator_eq_zero
    {s : ℕ} {W : ℍ → ℂ} {h b : Fin s → ℍ → ℂ}
    {jet : ℕ → ℍ → ℂ} (hW : MDiff W) {τ₀ : ℍ} (hτ₀ : W τ₀ ≠ 0)
    (hcof : ∀ τ, W τ * jet s τ + ∑ l : Fin s, h l τ * jet l τ = 0)
    (hb : ∀ l τ, W τ * b l τ = h l τ) (hL : Continuous (monicSerreOperator s b jet)) (τ : ℍ) :
    monicSerreOperator s b jet τ = 0 := by
  have hfreq : ∃ᶠ σ in 𝓝 τ, W σ ≠ 0 := by
    by_contra hnf
    rw [not_frequently] at hnf
    have hW0 : W = 0 := UpperHalfPlane.eq_zero_of_frequently hW
      ((hnf.mono fun _ hσ ↦ not_not.1 hσ).filter_mono nhdsWithin_le_nhds).frequently
    exact hτ₀ (congrFun hW0 τ₀)
  exact tendsto_nhds_unique_of_frequently_eq (hL.tendsto τ) tendsto_const_nhds
    (hfreq.mono fun σ hσ ↦ monicSerreOperator_eq_zero_of_ne_zero (hcof σ) (hb · σ) hσ)

end TauCeti

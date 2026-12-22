/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Meromorphic.NormalForm
public import Mathlib.NumberTheory.ModularForms.Basic

import TauCeti.Analysis.Complex.UpperHalfPlane.IdentityTheorem
import TauCeti.Analysis.Complex.UpperHalfPlane.Manifold
import TauCeti.Analysis.Meromorphic.Order

/-!
# Holomorphic coefficients of monic modular differential equations

A modular linear differential equation `W f⁽ˢ⁾ + ∑ₗ hₗ f⁽ˡ⁾ = 0` whose leading coefficient `W`
is a holomorphic function on `ℍ` becomes monic after dividing by `W`. This file treats the
coefficients `bₗ = hₗ / W` of the monic equation.

The quotient `h / W` of two functions on `ℍ` is defined as the meromorphic normal form of the
quotient of their extensions to `ℂ`. For holomorphic `W` and `h`, it equals `h / W` off the zeros
of `W` and takes the limiting value at a removable zero. If moreover `W` divides `h` locally at each
zero of `W`, the quotient is holomorphic on `ℍ` and `W * (h / W) = h` everywhere; when `W` is not
identically zero, it is the only holomorphic function with this property. If `W` and `h` transform
under a subgroup `Γ` of `SL₂(ℤ)` in weights `k` and `k + w` with a common multiplier `c γ` (for
instance the determinant of a representation of `Γ`), and the quotient is bounded at every cusp, it
is a modular form of weight `w` on `Γ`. For the monic equation of order `s` the coefficient `bₗ`
has weight `w = 2 * (s - l)`.

The monic operator `f⁽ˢ⁾ + ∑ₗ bₗ f⁽ˡ⁾`, evaluated on a given jet, vanishes wherever `W ≠ 0` once
the cofactor identity holds, and hence on all of `ℍ` when it is continuous and `W` is a nonzero
holomorphic function.

## Main definitions

* `TauCeti.monicCoefficient W h`: the quotient `h / W` of two functions on `ℍ`.
* `TauCeti.monicOperatorValue b jet z`: the value at `z` of the monic operator with coefficients
  `b` on the jet `jet`.

## Main results

* `TauCeti.mdifferentiable_monicCoefficient`: for holomorphic `W` and `h`, local divisibility makes
  the quotient holomorphic.
* `TauCeti.mul_monicCoefficient`: for holomorphic `W` and `h`, the quotient times `W` is `h` at
  every point where `h` vanishes if `W` does.
* `TauCeti.eq_monicCoefficient_of_mul_eq`: a holomorphic `b` with `W * b = h`, for a holomorphic
  `W` that is not identically zero, is the quotient.
* `TauCeti.exists_modularForm_coe_eq_monicCoefficient`: a numerator and a denominator that
  transform with a common multiplier, with a quotient bounded at the cusps, give a modular form.
* `TauCeti.monicOperatorValue_eq_zero_of_ne_zero`, `TauCeti.monicOperatorValue_eq_zero`: the
  cofactor identity gives monic annihilation off the zeros of `W`, and then on all of `ℍ`.

## References

* Terry Gannon, *The theory of vector-valued modular forms for the modular group*,
  arXiv:1310.4458v1, Lemma 2.2(b), pp. 7–8, equation (16), and p. 21.
-/

public section

open Filter Function Topology UpperHalfPlane ModularForm OnePoint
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
    MeromorphicOn ((h ∘ ofComplex) / (W ∘ ofComplex)) upperHalfPlaneSet :=
  (TauCeti.UpperHalfPlane.analyticOnNhd_comp_ofComplex hh).meromorphicOn.div
    (TauCeti.UpperHalfPlane.analyticOnNhd_comp_ofComplex hW).meromorphicOn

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
      exact hWz.meromorphicOrderAt_div_nonneg hq hWq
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
  refine TauCeti.UpperHalfPlane.eq_of_mul_eq
    (TauCeti.UpperHalfPlane.analyticOnNhd_comp_ofComplex hb)
    (TauCeti.UpperHalfPlane.analyticOnNhd_comp_ofComplex
      (mdifferentiable_monicCoefficient hW hh fun τ _ ↦
        ⟨b ∘ ofComplex, TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex hb τ.im_pos,
          .of_forall fun _ ↦ rfl⟩))
    hW.continuous.continuousAt hτ₀ (funext fun τ ↦ ?_)
  exact (mul_monicCoefficient hW hh fun hτ ↦ by simp [hτ]).symm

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
  set b := monicCoefficient W h with hb_def
  have hb : MDiff b := mdifferentiable_monicCoefficient hW hh hdiv
  have hWb : W * b = h := funext fun τ ↦ mul_monicCoefficient hW hh fun hτ ↦ by
    obtain ⟨q, -, hWq⟩ := hdiv τ hτ
    simpa [hτ] using hWq.self_of_nhds.symm
  have hslash : ∀ γ ∈ Γ, b ∣[w] γ = b := by
    intro γ hγ
    by_cases hne : ∃ τ, (W ∣[k] γ) τ ≠ 0
    · obtain ⟨τ₀, hτ₀⟩ := hne
      refine TauCeti.UpperHalfPlane.eq_of_mul_eq
        (TauCeti.UpperHalfPlane.analyticOnNhd_comp_ofComplex (hb.slash w _))
        (TauCeti.UpperHalfPlane.analyticOnNhd_comp_ofComplex hb)
        (hW.slash k _).continuous.continuousAt hτ₀ ?_
      calc (W ∣[k] γ) * (b ∣[w] γ) = (W * b) ∣[k + w] γ := (mul_slash_SL2 k w γ W b).symm
        _ = (W ∣[k] γ) * b := by rw [hWb, hhΓ γ hγ, hWΓ γ hγ, smul_mul_assoc, hWb]
    · push Not at hne
      have hW0 : W = 0 := calc
        W = W ∣[k] (γ * γ⁻¹) := by rw [mul_inv_cancel, SlashAction.slash_one]
        _ = (W ∣[k] γ) ∣[k] γ⁻¹ := SlashAction.slash_mul k γ γ⁻¹ W
        _ = 0 := by rw [show W ∣[k] γ = 0 from funext hne, SlashAction.zero_slash]
      have hf : (h ∘ ofComplex) / (W ∘ ofComplex) = fun _ ↦ 0 := funext fun z ↦ by simp [hW0]
      have hb0 : b = 0 := funext fun τ ↦ by
        simp only [hb_def, monicCoefficient_apply, hf,
          toMeromorphicNFOn_eq_self.2 analyticOnNhd_const.meromorphicNFOn, Pi.zero_apply]
      rw [hb0, SlashAction.zero_slash]
  refine ⟨{ toFun := b
            slash_action_eq' := ?_
            holo' := hb
            bdd_at_cusps' := fun hc ↦ ?_ }, rfl⟩
  · rintro _ ⟨γ, hγ, rfl⟩
    exact hslash γ hγ
  · exact (OnePoint.isBoundedAt_iff_forall_SL2Z (hc.mono (Subgroup.map_le_range _ _))).mpr
      fun g _ ↦ hcusp g

/-- The value `jet s z + ∑ₗ b l z * jet l z` at `z` of the monic operator of order `s` with
coefficients `b` on the jet `jet`, whose entry `jet l` stands for the `l`-th derivative. -/
def monicOperatorValue {X : Type*} {s : ℕ} (b : Fin s → X → ℂ) (jet : Fin (s + 1) → X → ℂ)
    (z : X) : ℂ :=
  jet (Fin.last s) z + ∑ l : Fin s, b l z * jet l.castSucc z

/-- Unfolding lemma for `TauCeti.monicOperatorValue`. -/
@[simp]
theorem monicOperatorValue_apply {X : Type*} {s : ℕ} (b : Fin s → X → ℂ)
    (jet : Fin (s + 1) → X → ℂ) (z : X) :
    monicOperatorValue b jet z = jet (Fin.last s) z + ∑ l : Fin s, b l z * jet l.castSucc z :=
  (rfl)

/-- If the cofactor identity `W z * jet s z + ∑ₗ h l z * jet l z = 0` holds at `z`, with
`W z * b l z = h l z` for all `l` and `W z ≠ 0`, then the monic operator with coefficients `b`
annihilates the jet `jet` at `z`. -/
theorem monicOperatorValue_eq_zero_of_ne_zero {X : Type*} {s : ℕ} {W : X → ℂ}
    {h b : Fin s → X → ℂ} {jet : Fin (s + 1) → X → ℂ} {z : X}
    (hcof : W z * jet (Fin.last s) z + ∑ l : Fin s, h l z * jet l.castSucc z = 0)
    (hb : ∀ l, W z * b l z = h l z) (hWz : W z ≠ 0) : monicOperatorValue b jet z = 0 := by
  refine (mul_eq_zero.mp ?_).resolve_left hWz
  rw [monicOperatorValue_apply, mul_add, Finset.mul_sum]
  simpa only [← hb, mul_assoc] using hcof

/-- Let `W` be holomorphic on `ℍ` and not identically zero. If the cofactor identity
`W τ * jet s τ + ∑ₗ h l τ * jet l τ = 0` holds on `ℍ`, `W * b l = h l` for all `l`, and the
monic operator with coefficients `b` is continuous on the jet `jet`, then it annihilates `jet` on
all of `ℍ`. -/
theorem monicOperatorValue_eq_zero {s : ℕ} {W : ℍ → ℂ} {h b : Fin s → ℍ → ℂ}
    {jet : Fin (s + 1) → ℍ → ℂ} (hW : MDiff W) {τ₀ : ℍ} (hτ₀ : W τ₀ ≠ 0)
    (hcof : ∀ τ, W τ * jet (Fin.last s) τ + ∑ l : Fin s, h l τ * jet l.castSucc τ = 0)
    (hb : ∀ l τ, W τ * b l τ = h l τ) (hL : Continuous (monicOperatorValue b jet)) (τ : ℍ) :
    monicOperatorValue b jet τ = 0 := by
  have hfreq : ∃ᶠ σ in 𝓝 τ, W σ ≠ 0 := by
    by_contra hnf
    rw [not_frequently] at hnf
    have hW0 : W = fun _ ↦ 0 :=
      TauCeti.UpperHalfPlane.eq_of_eventuallyEq
        (TauCeti.UpperHalfPlane.analyticOnNhd_comp_ofComplex hW)
        (TauCeti.UpperHalfPlane.analyticOnNhd_comp_ofComplex mdifferentiable_const)
        (hnf.mono fun σ hσ ↦ not_not.1 hσ)
    exact hτ₀ (congrFun hW0 τ₀)
  exact tendsto_nhds_unique_of_frequently_eq (hL.tendsto τ) tendsto_const_nhds
    (hfreq.mono fun σ hσ ↦ monicOperatorValue_eq_zero_of_ne_zero (hcof σ) (hb · σ) hσ)

end TauCeti

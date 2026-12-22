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

/-!
# Holomorphic coefficients of monic modular differential equations

A modular linear differential equation `W f⁽ˢ⁾ + ∑ₗ hₗ f⁽ˡ⁾ = 0` whose leading coefficient `W`
is a holomorphic function on `ℍ` becomes monic after dividing by `W`. This file treats the
coefficients `bₗ = hₗ / W` of the monic equation.

The quotient `h / W` of two functions on `ℍ` is defined as the meromorphic normal form of the
quotient of their extensions to `ℂ`, so it equals `h / W` off the zeros of `W` and takes the
limiting value at a removable zero. When `W` and `h` are holomorphic and `W` divides `h` locally
at each zero of `W`, it is holomorphic on `ℍ`, and `W * (h / W) = h` everywhere. If moreover `W`
and `h` are invariant under a subgroup `Γ` of `SL₂(ℤ)` in weights `k` and `k + w`, and the
quotient is bounded at every cusp, it is a modular form of weight `w` on `Γ`. For the monic
equation of order `s` the coefficient `bₗ` has weight `w = 2 * (s - l)`.

The monic operator `f⁽ˢ⁾ + ∑ₗ bₗ f⁽ˡ⁾`, evaluated on given jets, vanishes wherever `W ≠ 0` once
the cofactor identity holds, and hence on all of `ℍ` when it is continuous and `W` is a nonzero
holomorphic function.

## Main definitions

* `TauCeti.monicCoefficient W h`: the quotient `h / W` of two functions on `ℍ`.
* `TauCeti.monicOperatorValue b jet i z`: the value of the monic operator with coefficients `b`
  on the `i`-th jet at `z`.

## Main results

* `TauCeti.mdifferentiable_monicCoefficient`: local divisibility makes the quotient holomorphic.
* `TauCeti.mul_monicCoefficient`: the quotient times `W` is `h`.
* `TauCeti.exists_modularForm_coe_eq_monicCoefficient`: invariant numerator and denominator with a
  quotient bounded at the cusps give a modular form.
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
half-plane, of the quotient of the extensions `h ∘ ofComplex` and `W ∘ ofComplex`. It equals
`h / W` wherever `W ≠ 0` (`TauCeti.monicCoefficient_eq_div`), and it is holomorphic when `W` and
`h` are and `W` divides `h` locally at each of its zeros
(`TauCeti.mdifferentiable_monicCoefficient`). -/
@[expose] noncomputable def monicCoefficient (W h : ℍ → ℂ) : ℍ → ℂ := fun τ ↦
  toMeromorphicNFOn ((h ∘ ofComplex) / (W ∘ ofComplex)) upperHalfPlaneSet τ

/-- The value of `TauCeti.monicCoefficient W h` at `τ` is the value at `τ` of the meromorphic
normal form of `(h ∘ ofComplex) / (W ∘ ofComplex)` on the upper half-plane. -/
theorem monicCoefficient_apply (W h : ℍ → ℂ) (τ : ℍ) :
    monicCoefficient W h τ =
      toMeromorphicNFOn ((h ∘ ofComplex) / (W ∘ ofComplex)) upperHalfPlaneSet τ :=
  rfl

private lemma analyticOnNhd_comp_ofComplex {f : ℍ → ℂ} (hf : MDiff f) :
    AnalyticOnNhd ℂ (f ∘ ofComplex) upperHalfPlaneSet :=
  fun _ hz ↦ TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex hf hz

private lemma meromorphicOn_div (hW : MDiff W) (hh : MDiff h) :
    MeromorphicOn ((h ∘ ofComplex) / (W ∘ ofComplex)) upperHalfPlaneSet :=
  (analyticOnNhd_comp_ofComplex hh).meromorphicOn.div
    (analyticOnNhd_comp_ofComplex hW).meromorphicOn

private lemma coe_ofComplex {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    ((ofComplex z : ℍ) : ℂ) = z := by
  rw [ofComplex_apply_of_im_pos hz]

/-- Off the zeros of `W`, the quotient `TauCeti.monicCoefficient W h` is the ordinary quotient. -/
theorem monicCoefficient_eq_div (hW : MDiff W) (hh : MDiff h) {τ : ℍ} (hτ : W τ ≠ 0) :
    monicCoefficient W h τ = h τ / W τ := by
  have han : AnalyticAt ℂ ((h ∘ ofComplex) / (W ∘ ofComplex)) τ :=
    (analyticOnNhd_comp_ofComplex hh τ τ.im_pos).div
      (analyticOnNhd_comp_ofComplex hW τ τ.im_pos) (by simpa using hτ)
  rw [monicCoefficient_apply,
    toMeromorphicNFOn_eq_toMeromorphicNFAt (meromorphicOn_div hW hh) τ.im_pos,
    toMeromorphicNFAt_eq_self.2 han.meromorphicNFAt]
  simp

/-- If `h` vanishes wherever `W` does, then `W * TauCeti.monicCoefficient W h = h` at that
point. -/
theorem mul_monicCoefficient (hW : MDiff W) (hh : MDiff h) {τ : ℍ} (hτ : W τ = 0 → h τ = 0) :
    W τ * monicCoefficient W h τ = h τ := by
  by_cases hWτ : W τ = 0
  · simp [hWτ, hτ hWτ]
  · rw [monicCoefficient_eq_div hW hh hWτ, mul_div_cancel₀ _ hWτ]

/-- A quotient `h / W` of germs, with `W` analytic and dividing `h` by an analytic germ near `z`,
has nonnegative meromorphic order at `z`. -/
private lemma meromorphicOrderAt_div_nonneg {W h q : ℂ → ℂ} {z : ℂ} (hW : AnalyticAt ℂ W z)
    (hq : AnalyticAt ℂ q z) (hWq : ∀ᶠ x in 𝓝 z, W x * q x = h x) :
    0 ≤ meromorphicOrderAt (h / W) z := by
  rcases hW.eventually_eq_zero_or_eventually_ne_zero with h0 | hne
  · rw [meromorphicOrderAt_eq_top_iff.2]
    · exact le_top
    · filter_upwards [nhdsWithin_le_nhds h0] with x hx
      simp [hx]
  · rw [meromorphicOrderAt_congr (f₂ := q)]
    · exact hq.meromorphicOrderAt_nonneg
    · filter_upwards [hne, nhdsWithin_le_nhds hWq] with x hx hx'
      rw [Pi.div_apply, ← hx', mul_div_cancel_left₀ _ hx]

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
    have hWz := analyticOnNhd_comp_ofComplex hW z hz
    by_cases h0 : W (ofComplex z) = 0
    · obtain ⟨q, hq, hWq⟩ := hdiv _ h0
      rw [coe_ofComplex hz] at hq hWq
      exact meromorphicOrderAt_div_nonneg hWz hq hWq
    · exact ((analyticOnNhd_comp_ofComplex hh z hz).div hWz h0).meromorphicOrderAt_nonneg
  rw [UpperHalfPlane.mdifferentiable_iff]
  refine han.differentiableOn.congr fun z hz ↦ ?_
  rw [comp_apply, monicCoefficient_apply, coe_ofComplex hz]

/-- Holomorphic functions `F` and `G` on `ℍ` with `W * F = W * G`, for a continuous `W` that
does not vanish identically, are equal. -/
private lemma eq_of_mul_eq {F G : ℍ → ℂ} (hW : Continuous W) (hF : MDiff F) (hG : MDiff G)
    {τ₀ : ℍ} (hτ₀ : W τ₀ ≠ 0) (hFG : W * F = W * G) : F = G :=
  TauCeti.UpperHalfPlane.eq_of_frequently_eq (τ := τ₀) (analyticOnNhd_comp_ofComplex hF)
    (analyticOnNhd_comp_ofComplex hG) <|
      ((hW.continuousAt.eventually_ne hτ₀).mono fun τ hτ ↦
        mul_left_cancel₀ hτ (congrFun hFG τ)).filter_mono nhdsWithin_le_nhds |>.frequently

/-- **Holomorphic monic coefficients are modular forms.** Let `W` and `h` be holomorphic on `ℍ`,
with `h = W * q` near each zero `τ` of `W` for a germ `q` analytic at `τ`. If `W` and `h` are
invariant under `Γ` in weights `k` and `k + w`, and every translate
`TauCeti.monicCoefficient W h ∣[w] g`, `g ∈ SL₂(ℤ)`, is bounded at `i∞`, then
`TauCeti.monicCoefficient W h` is the function of a modular form of weight `w` on `Γ`. -/
theorem exists_modularForm_coe_eq_monicCoefficient {Γ : Subgroup SL(2, ℤ)} {k w : ℤ}
    (hW : MDiff W) (hh : MDiff h)
    (hdiv : ∀ τ : ℍ, W τ = 0 → ∃ q : ℂ → ℂ, AnalyticAt ℂ q τ ∧
      ∀ᶠ z in 𝓝 (τ : ℂ), W (ofComplex z) * q z = h (ofComplex z))
    (hWΓ : ∀ γ ∈ Γ, W ∣[k] γ = W) (hhΓ : ∀ γ ∈ Γ, h ∣[k + w] γ = h)
    (hcusp : ∀ g : SL(2, ℤ), IsBoundedAtImInfty (monicCoefficient W h ∣[w] g)) :
    ∃ B : ModularForm Γ w, ⇑B = monicCoefficient W h := by
  set b := monicCoefficient W h with hb_def
  have hb : MDiff b := mdifferentiable_monicCoefficient hW hh hdiv
  have hWb : W * b = h := funext fun τ ↦ mul_monicCoefficient hW hh fun hτ ↦ by
    obtain ⟨q, -, hWq⟩ := hdiv τ hτ
    simpa [hτ] using hWq.self_of_nhds.symm
  have hslash : ∀ γ ∈ Γ, b ∣[w] γ = b := by
    intro γ hγ
    by_cases hne : ∃ τ, W τ ≠ 0
    · obtain ⟨τ₀, hτ₀⟩ := hne
      refine eq_of_mul_eq hW.continuous (hb.slash w _) hb hτ₀ ?_
      calc W * (b ∣[w] γ) = (W ∣[k] γ) * (b ∣[w] γ) := by rw [hWΓ γ hγ]
        _ = (W * b) ∣[k + w] γ := (mul_slash_SL2 k w γ W b).symm
        _ = W * b := by rw [hWb, hhΓ γ hγ]
    · push Not at hne
      have hf : (h ∘ ofComplex) / (W ∘ ofComplex) = fun _ ↦ 0 := funext fun z ↦ by simp [hne]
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

/-- The value `jet s i z + ∑ₗ b l z * jet l i z` of the monic operator of order `s` with
coefficients `b` on the `i`-th jet at `z`. -/
@[expose] def monicOperatorValue {X I : Type*} {s : ℕ} (b : Fin s → X → ℂ)
    (jet : Fin (s + 1) → I → X → ℂ) (i : I) (z : X) : ℂ :=
  jet (Fin.last s) i z + ∑ l : Fin s, b l z * jet l.castSucc i z

/-- Unfolding lemma for `TauCeti.monicOperatorValue`. -/
@[simp]
theorem monicOperatorValue_apply {X I : Type*} {s : ℕ} (b : Fin s → X → ℂ)
    (jet : Fin (s + 1) → I → X → ℂ) (i : I) (z : X) :
    monicOperatorValue b jet i z = jet (Fin.last s) i z + ∑ l : Fin s, b l z * jet l.castSucc i z :=
  rfl

/-- If the cofactor identity `W z * jet s i z + ∑ₗ h l z * jet l i z = 0` holds at `z`, with
`W z * b l z = h l z` for all `l` and `W z ≠ 0`, then the monic operator with coefficients `b`
annihilates the `i`-th jet at `z`. -/
theorem monicOperatorValue_eq_zero_of_ne_zero {X I : Type*} {s : ℕ} {W : X → ℂ}
    {h b : Fin s → X → ℂ} {jet : Fin (s + 1) → I → X → ℂ} {i : I} {z : X}
    (hcof : W z * jet (Fin.last s) i z + ∑ l : Fin s, h l z * jet l.castSucc i z = 0)
    (hb : ∀ l, W z * b l z = h l z) (hWz : W z ≠ 0) : monicOperatorValue b jet i z = 0 := by
  refine (mul_eq_zero.mp ?_).resolve_left hWz
  rw [monicOperatorValue, mul_add, Finset.mul_sum]
  simpa only [← hb, mul_assoc] using hcof

/-- Let `W` be holomorphic on `ℍ` and not identically zero. If the cofactor identity
`W τ * jet s i τ + ∑ₗ h l τ * jet l i τ = 0` holds on `ℍ`, `W * b l = h l` for all `l`, and the
monic operator with coefficients `b` is continuous on each jet, then it annihilates every jet on
all of `ℍ`. -/
theorem monicOperatorValue_eq_zero {I : Type*} {s : ℕ} {W : ℍ → ℂ} {h b : Fin s → ℍ → ℂ}
    {jet : Fin (s + 1) → I → ℍ → ℂ} (hW : MDiff W) {τ₀ : ℍ} (hτ₀ : W τ₀ ≠ 0)
    (hcof : ∀ i τ, W τ * jet (Fin.last s) i τ + ∑ l : Fin s, h l τ * jet l.castSucc i τ = 0)
    (hb : ∀ l τ, W τ * b l τ = h l τ) (hL : ∀ i, Continuous (monicOperatorValue b jet i))
    (i : I) (τ : ℍ) : monicOperatorValue b jet i τ = 0 := by
  have hfreq : ∃ᶠ σ in 𝓝 τ, W σ ≠ 0 := by
    by_contra hnf
    rw [not_frequently] at hnf
    have hW0 : W = fun _ ↦ 0 :=
      TauCeti.UpperHalfPlane.eq_of_eventuallyEq (analyticOnNhd_comp_ofComplex hW)
        (analyticOnNhd_comp_ofComplex mdifferentiable_const) (hnf.mono fun σ hσ ↦ not_not.1 hσ)
    exact hτ₀ (congrFun hW0 τ₀)
  exact tendsto_nhds_unique_of_frequently_eq ((hL i).tendsto τ) tendsto_const_nhds
    (hfreq.mono fun σ hσ ↦ monicOperatorValue_eq_zero_of_ne_zero (hcof i σ) (hb · σ) hσ)

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Meromorphic.NormalForm
public import TauCeti.NumberTheory.ModularForms.Basic
public import TauCeti.NumberTheory.ModularForms.ModularCovariantDifferentialEquations.CuspIndicial

import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.Meromorphic
import TauCeti.Analysis.Meromorphic.Order
import TauCeti.Topology.ContinuousOn.PuncturedNhds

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
* `MeromorphicOn.monicCoefficient_eq_div_on_nhdsNE` and
  `TauCeti.monicCoefficient_of_not_meromorphicOn`: for a meromorphic raw quotient, the quotient
  agrees with it on punctured neighbourhoods; otherwise the quotient is zero.
* `MeromorphicOn.meromorphicOrderAt_monicCoefficient`: for a meromorphic raw quotient,
  normalization preserves its order.
* `TauCeti.monicCoefficient_slash_eq`: common-multiplier laws give
  weight-`w` invariance of the normal-form quotient, including when it has poles.
* `MDifferentiable.mdifferentiable_monicCoefficient`: local divisibility of holomorphic
  `W` and `h` makes the quotient holomorphic.
* `MDifferentiable.mul_monicCoefficient`: for holomorphic `W` and `h`, multiplying the quotient
  by `W` gives `h` at every point where `h` vanishes if `W` does.
* `MDifferentiable.eq_monicCoefficient_of_mul_eq`: if `W` is holomorphic and nonzero somewhere,
  any holomorphic `b` with `W * b = h` is the quotient.
* `MDifferentiable.exists_modularForm_coe_eq_monicCoefficient`: for holomorphic `W` and `h` with `W`
  dividing `h` locally at each zero of `W`, a common multiplier and a quotient bounded at
  the cusps give a modular form.
* `TauCeti.ModularCovariantDifferentialEquations.monicSerreOperator_eq_zero_of_ne_zero` and
  `MDifferentiable.monicSerreOperator_eq_zero`: the cofactor identity
  gives annihilation off the zeros of `W`, and on all of `ℍ` when the monic operator is continuous
  on the jet and `W` is holomorphic and not identically zero; the identities are needed only off
  the zeros of `W`.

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
`h` are holomorphic, it equals `h / W` wherever `W ≠ 0`
(`MDifferentiable.monicCoefficient_eq_div`). It is holomorphic if `W` divides `h` locally at
each zero of `W`
(`MDifferentiable.mdifferentiable_monicCoefficient`). -/
noncomputable def monicCoefficient (W h : ℍ → ℂ) : ℍ → ℂ := fun τ ↦
  toMeromorphicNFOn ((h ∘ ofComplex) / (W ∘ ofComplex)) upperHalfPlaneSet τ

/-- The value of `TauCeti.monicCoefficient W h` at `τ` is the value at `τ` of the meromorphic
normal form of `(h ∘ ofComplex) / (W ∘ ofComplex)` on the upper half-plane. -/
theorem monicCoefficient_apply (W h : ℍ → ℂ) (τ : ℍ) :
    monicCoefficient W h τ =
      toMeromorphicNFOn ((h ∘ ofComplex) / (W ∘ ofComplex)) upperHalfPlaneSet τ :=
  (rfl)

/-- The totalized quotient is meromorphic in normal form on the upper half-plane for any
inputs. This includes the zero normal form when the raw quotient is not meromorphic. -/
theorem meromorphicNFOn_monicCoefficient (W h : ℍ → ℂ) :
    MeromorphicNFOn (monicCoefficient W h ∘ ofComplex) upperHalfPlaneSet := by
  intro z hz
  refine (meromorphicNFAt_congr ?_).mp
    (meromorphicNFOn_toMeromorphicNFOn ((h ∘ ofComplex) / (W ∘ ofComplex)) upperHalfPlaneSet hz)
  exact ((eventuallyEq_coe_comp_ofComplex hz).fun_comp
    (toMeromorphicNFOn ((h ∘ ofComplex) / (W ∘ ofComplex)) upperHalfPlaneSet)).symm

/-- If the raw quotient is meromorphic on the upper half-plane, then near each `τ`, but not
necessarily at `τ`, the quotient `TauCeti.monicCoefficient W h` agrees with `h / W`. -/
theorem _root_.MeromorphicOn.monicCoefficient_eq_div_on_nhdsNE
    (hm : MeromorphicOn ((h ∘ ofComplex) / (W ∘ ofComplex)) upperHalfPlaneSet) (τ : ℍ) :
    monicCoefficient W h =ᶠ[𝓝[≠] τ] h / W := by
  have he := hm.toMeromorphicNFOn_eq_self_on_nhdsNE τ.im_pos
  rw [← UpperHalfPlane.isOpenEmbedding_coe.map_nhdsNE_eq τ, Filter.eventuallyEq_map] at he
  filter_upwards [he] with z hz
  simpa only [monicCoefficient_apply, Pi.div_apply, comp_apply, ofComplex_apply] using hz

/-- If the raw quotient is not meromorphic on the upper half-plane, then the quotient
`TauCeti.monicCoefficient W h` is the zero function. -/
@[simp]
theorem monicCoefficient_of_not_meromorphicOn
    (hm : ¬ MeromorphicOn ((h ∘ ofComplex) / (W ∘ ofComplex)) upperHalfPlaneSet) :
    monicCoefficient W h = 0 :=
  funext fun τ ↦ by
    simp only [monicCoefficient_apply, toMeromorphicNFOn_of_not_meromorphicOn hm, Pi.zero_apply]

/-- Normalizing a meromorphic quotient preserves its order at every point of the upper
half-plane. -/
@[simp]
theorem _root_.MeromorphicOn.meromorphicOrderAt_monicCoefficient
    (hmer : MeromorphicOn ((h ∘ ofComplex) / (W ∘ ofComplex)) upperHalfPlaneSet) (τ : ℍ) :
    meromorphicOrderAt (monicCoefficient W h ∘ ofComplex) (τ : ℂ) =
      meromorphicOrderAt ((h ∘ ofComplex) / (W ∘ ofComplex)) (τ : ℂ) := by
  have heq : (monicCoefficient W h ∘ ofComplex) =ᶠ[𝓝 (τ : ℂ)]
      toMeromorphicNFOn ((h ∘ ofComplex) / (W ∘ ofComplex)) upperHalfPlaneSet :=
    (eventuallyEq_coe_comp_ofComplex τ.im_pos).fun_comp _
  exact (meromorphicOrderAt_congr (heq.filter_mono nhdsWithin_le_nhds)).trans
    (meromorphicOrderAt_toMeromorphicNFOn hmer τ.im_pos)

/-- For holomorphic `W` and `h`, off the zeros of `W` the quotient `TauCeti.monicCoefficient W h`
is the ordinary quotient. -/
theorem _root_.MDifferentiable.monicCoefficient_eq_div (hW : MDiff W) (hh : MDiff h)
    {τ : ℍ} (hτ : W τ ≠ 0) :
    monicCoefficient W h τ = h τ / W τ := by
  have han : AnalyticAt ℂ ((h ∘ ofComplex) / (W ∘ ofComplex)) τ :=
    (TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex hh τ.im_pos).div
      (TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex hW τ.im_pos) (by simpa using hτ)
  rw [monicCoefficient_apply,
    toMeromorphicNFOn_eq_toMeromorphicNFAt
      (hh.meromorphicOn_div hW) τ.im_pos,
    toMeromorphicNFAt_eq_self.2 han.meromorphicNFAt]
  simp

/-- For holomorphic `W` and `h`, `W * TauCeti.monicCoefficient W h = h` at every point `τ` where
`h` vanishes if `W` does. -/
theorem _root_.MDifferentiable.mul_monicCoefficient (hW : MDiff W) (hh : MDiff h)
    {τ : ℍ} (hτ : W τ = 0 → h τ = 0) :
    W τ * monicCoefficient W h τ = h τ := by
  by_cases hWτ : W τ = 0
  · simp [hWτ, hτ hWτ]
  · rw [hW.monicCoefficient_eq_div hh hWτ, mul_div_cancel₀ _ hWτ]

/-- If `W` and `h` are holomorphic on `ℍ` and, near each zero `τ` of `W`, `h = W * q` for a germ
`q` analytic at `τ`, then the quotient `TauCeti.monicCoefficient W h` is holomorphic on `ℍ`. -/
theorem _root_.MDifferentiable.mdifferentiable_monicCoefficient (hW : MDiff W) (hh : MDiff h)
    (hdiv : ∀ τ : ℍ, W τ = 0 → ∃ q : ℂ → ℂ, AnalyticAt ℂ q τ ∧
      ∀ᶠ z in 𝓝 (τ : ℂ), W (ofComplex z) * q z = h (ofComplex z)) :
    MDiff (monicCoefficient W h) := by
  intro τ
  refine UpperHalfPlane.mdifferentiableAt_iff.mpr (AnalyticAt.differentiableAt ?_)
  apply (meromorphicNFOn_monicCoefficient W h τ.im_pos).meromorphicOrderAt_nonneg_iff_analyticAt.1
  rw [(hh.meromorphicOn_div hW).meromorphicOrderAt_monicCoefficient τ]
  by_cases h0 : W τ = 0
  · obtain ⟨q, hq, hWq⟩ := hdiv τ h0
    exact meromorphicOrderAt_div_nonneg_of_mul_eventuallyEq hq.meromorphicOrderAt_nonneg
      (hWq.filter_mono nhdsWithin_le_nhds)
  · exact ((TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex hh τ.im_pos).div
      (TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex hW τ.im_pos)
      (by simpa using h0)).meromorphicOrderAt_nonneg

/-- A holomorphic function `b` on `ℍ` with `W * b = h`, for a holomorphic `W` that is not
identically zero, is the quotient `TauCeti.monicCoefficient W h`. -/
theorem _root_.MDifferentiable.eq_monicCoefficient_of_mul_eq {b : ℍ → ℂ}
    (hW : MDiff W) (hb : MDiff b) {τ₀ : ℍ} (hτ₀ : W τ₀ ≠ 0) (hWb : W * b = h) :
    b = monicCoefficient W h := by
  subst hWb
  have hh : MDiff (W * b) := hW.mul hb
  have hb' : MDiff (monicCoefficient W (W * b)) :=
    hW.mdifferentiable_monicCoefficient hh fun τ _ ↦
      ⟨b ∘ ofComplex, TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex hb τ.im_pos,
        .of_forall fun _ ↦ rfl⟩
  have hmul : W * (b - monicCoefficient W (W * b)) = 0 := by
    rw [mul_sub, sub_eq_zero]
    exact (funext fun τ ↦ hW.mul_monicCoefficient hh fun hτ ↦ by simp [hτ]).symm
  rcases (UpperHalfPlane.mul_eq_zero_iff hW (hb.sub hb')).mp hmul with hzero | hzero
  · exact (hτ₀ (congrFun hzero τ₀)).elim
  · exact sub_eq_zero.mp hzero

/-- A common multiplier for the slash of the numerator and denominator gives the
weight-`w` slash law for the normal-form quotient, including at poles. -/
theorem monicCoefficient_slash_eq {k w : ℤ} {γ : SL(2, ℤ)} {c : ℂ}
    (hWslash : W ∣[k] γ = c • W) (hhslash : h ∣[k + w] γ = c • h) :
    monicCoefficient W h ∣[w] γ = monicCoefficient W h := by
  have hraw : (h / W) ∣[w] γ = h / W := by
    by_cases hc : c = 0
    · have hW0 := (SlashAction.slash_eq_zero_iff k γ W).mp
        (by simpa only [hc, zero_smul] using hWslash)
      have hdiv : h / W = 0 := funext fun τ ↦ by simp [hW0, Pi.div_apply]
      rw [hdiv, SlashAction.zero_slash]
    · calc
        (h / W) ∣[w] γ = h ∣[k + w] γ / W ∣[k] γ := by
          simpa only [add_sub_cancel_left] using div_slash_SL2 (k + w) k γ h W
        _ = h / W := by
          rw [hhslash, hWslash]
          funext τ
          simp only [Pi.div_apply, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]
  by_cases hm : MeromorphicOn ((h ∘ ofComplex) / (W ∘ ofComplex)) upperHalfPlaneSet
  · funext τ
    let move : ℍ ≃ₜ ℍ := Homeomorph.smul (Matrix.SpecialLinearGroup.mapGL ℝ γ)
    have hmove : Tendsto (fun z : ℍ ↦ γ • z) (𝓝[≠] τ) (𝓝[≠] (γ • τ)) := by
      simp only [MulAction.compHom_smul_def]
      exact (move.isOpenEmbedding.map_nhdsNE_eq τ).le
    have he : monicCoefficient W h ∣[w] γ =ᶠ[𝓝[≠] τ] monicCoefficient W h := by
      filter_upwards [hm.monicCoefficient_eq_div_on_nhdsNE τ,
        hmove.eventually (hm.monicCoefficient_eq_div_on_nhdsNE (γ • τ))] with z hz hgz
      rw [ModularForm.SL_slash_apply, hgz, ← ModularForm.SL_slash_apply, hraw, hz]
    have hnf := meromorphicNFOn_monicCoefficient W h
    have hnfSlash : MeromorphicNFAt
        ((monicCoefficient W h ∣[w] γ) ∘ ofComplex) (τ : ℂ) := by
      simpa only [Matrix.SpecialLinearGroup.coe_GL_eq_mapGL,
        MulAction.compHom_smul_def, ModularForm.SL_slash] using
        (hnf (Matrix.SpecialLinearGroup.mapGL ℝ γ • τ).im_pos).slash w
    have he' : ((monicCoefficient W h ∣[w] γ) ∘ ofComplex) =ᶠ[𝓝[≠] (τ : ℂ)]
        monicCoefficient W h ∘ ofComplex := by
      rw [← UpperHalfPlane.isOpenEmbedding_coe.map_nhdsNE_eq τ, Filter.eventuallyEq_map]
      filter_upwards [he] with z hz
      simpa only [comp_apply, ofComplex_apply] using hz
    simpa only [comp_apply, ofComplex_apply] using
      ((hnfSlash.eventuallyEq_nhdsNE_iff_eventuallyEq_nhds (hnf τ.im_pos)).mp he').self_of_nhds
  · rw [monicCoefficient_of_not_meromorphicOn hm, SlashAction.zero_slash]

/-- **Holomorphic monic coefficients are modular forms.** Let `W` and `h` be holomorphic on `ℍ`,
with `h = W * q` near each zero `τ` of `W` for a germ `q` analytic at `τ`. Suppose that `W` and `h`
transform under `Γ` in weights `k` and `k + w` with a common multiplier `c`, that is,
`W ∣[k] γ = c γ • W` and `h ∣[k + w] γ = c γ • h` for `γ ∈ Γ` (for invariant `W` and `h`, take
`c = 1`). If the normalized quotient `TauCeti.monicCoefficient W h` is bounded at each cusp of
`Γ`, it is the function of a modular form of weight `w` on `Γ`. -/
theorem _root_.MDifferentiable.exists_modularForm_coe_eq_monicCoefficient
    {Γ : Subgroup SL(2, ℤ)} {k w : ℤ} {c : SL(2, ℤ) → ℂ} (hW : MDiff W) (hh : MDiff h)
    (hdiv : ∀ τ : ℍ, W τ = 0 → ∃ q : ℂ → ℂ, AnalyticAt ℂ q τ ∧
      ∀ᶠ z in 𝓝 (τ : ℂ), W (ofComplex z) * q z = h (ofComplex z))
    (hWΓ : ∀ γ ∈ Γ, W ∣[k] γ = c γ • W) (hhΓ : ∀ γ ∈ Γ, h ∣[k + w] γ = c γ • h)
    (hcusp : ∀ a : OnePoint ℝ, IsCusp a Γ → a.IsBoundedAt (monicCoefficient W h) w) :
    ∃ B : ModularForm Γ w, ⇑B = monicCoefficient W h := by
  set b := monicCoefficient W h
  have hb : MDiff b := hW.mdifferentiable_monicCoefficient hh hdiv
  have hslash : ∀ γ ∈ Γ, b ∣[w] γ = b :=
    fun γ hγ ↦ monicCoefficient_slash_eq (hWΓ γ hγ) (hhΓ γ hγ)
  refine ⟨{ toFun := b
            slash_action_eq' := ?_
            holo' := hb
            bdd_at_cusps' := fun hc ↦ hcusp _ hc }, rfl⟩
  · rintro _ ⟨γ, hγ, rfl⟩
    rw [← Matrix.SpecialLinearGroup.coe_GL_eq_mapGL, ← ModularForm.SL_slash]
    exact hslash γ hγ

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
`W τ * jet s τ + ∑ₗ h l τ * jet l τ = 0` and `W τ * b l τ = h l τ` for all `l` hold at every `τ`
with `W τ ≠ 0`, and the monic operator with coefficients `b` is continuous on the jet `jet`, then
it annihilates `jet` on all of `ℍ`. No identity is required at the zeros of `W`, where the
coefficients `b` may have poles. -/
theorem _root_.MDifferentiable.monicSerreOperator_eq_zero
    {s : ℕ} {W : ℍ → ℂ} {h b : Fin s → ℍ → ℂ}
    {jet : ℕ → ℍ → ℂ} (hW : MDiff W) {τ₀ : ℍ} (hτ₀ : W τ₀ ≠ 0)
    (hcof : ∀ τ, W τ ≠ 0 → W τ * jet s τ + ∑ l : Fin s, h l τ * jet l τ = 0)
    (hb : ∀ τ, W τ ≠ 0 → ∀ l, W τ * b l τ = h l τ)
    (hL : Continuous (monicSerreOperator s b jet)) (τ : ℍ) :
    monicSerreOperator s b jet τ = 0 := by
  have hW0 : W ≠ 0 := fun hzero ↦ hτ₀ (congrFun hzero τ₀)
  have hfreq : ∃ᶠ σ in 𝓝 τ, W σ ≠ 0 :=
    (not_frequently.mp (mt (UpperHalfPlane.eq_zero_of_frequently hW) hW0)).frequently
      |>.filter_mono nhdsWithin_le_nhds
  exact tendsto_nhds_unique_of_frequently_eq (hL.tendsto τ) tendsto_const_nhds
    (hfreq.mono fun σ hσ ↦ monicSerreOperator_eq_zero_of_ne_zero (hcof σ hσ) (hb σ hσ) hσ)

end TauCeti

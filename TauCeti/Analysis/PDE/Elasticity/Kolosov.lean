/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import TauCeti.Analysis.Complex.RealDeriv

/-!
# Kolosov's formulas

Identify `ℝ²` with `ℂ` and a plane displacement field `u = (u₁, u₂)` with `u₁ + iu₂ : ℂ → ℂ`. Its
divergence is `TauCeti.planeDiv u = ∂₁u₁ + ∂₂u₂`, and the plane Lamé operator with Lamé constants
`λ`, `μ` is `TauCeti.planeLameOperator λ μ u = μΔu + (λ + μ)∇ div u`, with the Laplacian
`Δu = ∂₁₁u + ∂₂₂u` and the gradient `∇ div u = ∂₁ div u + i ∂₂ div u` written through real
derivatives.

**Kolosov's formulas** (`TauCeti.planeLameOperator_kolosov`): for `λ + μ ≠ 0` (in elasticity
`μ > 0` and `λ + μ > 0`), `κ = (λ + 3μ)/(λ + μ)` and holomorphic `φ`, `ψ` on an open set `Ω`, the
displacement `2μ(u₁ + iu₂) = κφ(z) − z conj(φ′(z)) − conj(ψ(z))` solves the homogeneous plane Lamé
system on `Ω`.

The proof goes through the Wirtinger form of the operator
(`TauCeti.planeLameOperator_eq_of_fderiv_eq`): if near `z` the real derivative of `u` is
`v ↦ A v + B conj v`, and `DA(z) v = a₁ v + a₂ conj v`, `DB(z) v = b₁ v + b₂ conj v`, then
`Δu(z) = 2a₂ + 2b₁` and `∇ div u(z) = 2 conj a₁ + 2a₂`, since `div u = 2 Re A` near `z`. For
Kolosov's displacement `2μA = κφ′ − conj φ′` and `2μB = −(z conj φ'' + conj ψ′)`, so
`2μa₁ = κφ''` and `2μa₂ = 2μb₁ = −conj φ''`, and the operator is
`−2 conj φ'' + (λ + μ)(κ − 1) conj φ'' / μ = 0`.

## Main definitions

* `TauCeti.planeDiv u`: the divergence of a plane vector field.
* `TauCeti.kolosovDisplacement λ μ φ ψ`: the displacement determined by two complex potentials.
* `TauCeti.planeLameOperator λ μ u`: the plane Lamé operator `μΔu + (λ + μ)∇ div u`.

The defining formulas are `TauCeti.planeDiv_def`, `TauCeti.kolosovDisplacement_apply` and
`TauCeti.planeLameOperator_def`.

## Main statements

* `TauCeti.planeLameOperator_eq_of_fderiv_eq`: the Lamé operator in Wirtinger form.
* `TauCeti.planeLameOperator_kolosov` shows that `TauCeti.kolosovDisplacement` solves the
  plane Lamé system.
* `TauCeti.kolosovDisplacement_gauge` computes the rigid motion induced by the gauge
  change `φ(z) ↦ φ(z) + iεz + a`, `ψ(z) ↦ ψ(z) + b` at points of complex differentiability of `φ`.
* `TauCeti.kolosovDisplacement_add_const` gives the cancellation of constant shifts.
* `TauCeti.kolosovDisplacement_gauge_eqOn_iff` assumes `μ ≠ 0`, `λ + 2μ ≠ 0` and two distinct
  points of complex differentiability of `φ` in `Ω`. The displacement is fixed on `Ω` exactly
  when `ε = 0` and `b = κ conj a`.

## References

* N. I. Muskhelishvili, *Some Basic Problems of the Mathematical Theory of Elasticity*,
  Noordhoff, 1953, Chapter 5, §§ 32–33.
-/

public section

noncomputable section

open Complex ComplexConjugate Filter Topology

namespace TauCeti

/-- The divergence `∂₁u₁ + ∂₂u₂` of a plane vector field `u = u₁ + iu₂ : ℂ → ℂ`. -/
def planeDiv (u : ℂ → ℂ) (z : ℂ) : ℝ :=
  (fderiv ℝ u z 1).re + (fderiv ℝ u z I).im

/-- The defining formula of the divergence of a plane vector field. -/
theorem planeDiv_def (u : ℂ → ℂ) (z : ℂ) :
    planeDiv u z = (fderiv ℝ u z 1).re + (fderiv ℝ u z I).im := (rfl)

/-- The plane Lamé operator `μΔu + (λ + μ)∇ div u` of `u = u₁ + iu₂ : ℂ → ℂ`, with values in
`ℂ = ℝ²`. -/
def planeLameOperator (lam mu : ℝ) (u : ℂ → ℂ) (z : ℂ) : ℂ :=
  mu * (iteratedFDeriv ℝ 2 u z ![1, 1] + iteratedFDeriv ℝ 2 u z ![I, I]) +
    (lam + mu) * ((fderiv ℝ (planeDiv u) z 1 : ℂ) + I * (fderiv ℝ (planeDiv u) z I : ℂ))

/-- The defining formula of the plane Lamé operator. -/
theorem planeLameOperator_def (lam mu : ℝ) (u : ℂ → ℂ) (z : ℂ) :
    planeLameOperator lam mu u z =
      mu * (iteratedFDeriv ℝ 2 u z ![1, 1] + iteratedFDeriv ℝ 2 u z ![I, I]) +
        (lam + mu) * ((fderiv ℝ (planeDiv u) z 1 : ℂ) + I * (fderiv ℝ (planeDiv u) z I : ℂ)) :=
  (rfl)

/-- **The plane Lamé operator in Wirtinger form.** Suppose that near `z` the real derivative of `u`
is `v ↦ A w v + B w conj v`, where `A` and `B` are real differentiable at `z` with
`DA(z) v = a₁ v + a₂ conj v` and `DB(z) v = b₁ v + b₂ conj v`. Then `Δu(z) = 2 a₂ + 2 b₁`,
`∂₁ div u + i ∂₂ div u = 2 conj a₁ + 2 a₂`, and the plane Lamé operator is
`μ (2 a₂ + 2 b₁) + (λ + μ) (2 conj a₁ + 2 a₂)`. -/
theorem planeLameOperator_eq_of_fderiv_eq (lam mu : ℝ) {u A B : ℂ → ℂ} {z a₁ a₂ b₁ b₂ : ℂ}
    (hAB : ∀ᶠ w in 𝓝 z, ∀ v, fderiv ℝ u w v = A w * v + B w * conj v)
    (hA : HasFDerivAt A ((a₁ • ContinuousLinearMap.id ℝ ℂ) +
      a₂ • (Complex.conjCLE : ℂ →L[ℝ] ℂ)) z)
    (hB : HasFDerivAt B ((b₁ • ContinuousLinearMap.id ℝ ℂ) +
      b₂ • (Complex.conjCLE : ℂ →L[ℝ] ℂ)) z) :
    planeLameOperator lam mu u z =
      mu * (2 * a₂ + 2 * b₁) + (lam + mu) * (2 * conj a₁ + 2 * a₂) := by
  -- near `z`, `Du(w) = A w • id + B w • conj`, which is differentiable at `z`
  have hd : DifferentiableAt ℝ (fderiv ℝ u) z :=
    (hA.differentiableAt.smul_const (ContinuousLinearMap.id ℝ ℂ)).add
      (hB.differentiableAt.smul_const (Complex.conjCLE : ℂ →L[ℝ] ℂ)) |>.congr_of_eventuallyEq
        (hAB.mono fun w hw ↦ ContinuousLinearMap.ext fun v ↦ by simp [hw v])
  -- second derivatives along `v`
  have h2 (v : ℂ) : iteratedFDeriv ℝ 2 u z ![v, v] =
      (a₁ * v + a₂ * conj v) * v + (b₁ * v + b₂ * conj v) * conj v := by
    have e₁ := (ContinuousLinearMap.apply ℝ ℂ v).hasFDerivAt.comp z hd.hasFDerivAt
    have e₂ : HasFDerivAt (fun w ↦ fderiv ℝ u w v) _ z :=
      ((hA.mul_const v).add (hB.mul_const (conj v))).congr_of_eventuallyEq
        (hAB.mono fun w hw ↦ hw v)
    have h : fderiv ℝ (fderiv ℝ u) z v v =
        v * (a₁ * v + a₂ * conj v) + conj v * (b₁ * v + b₂ * conj v) := by
      simpa [mul_add] using congrArg (fun L ↦ L v) (e₁.unique e₂)
    rw [iteratedFDeriv_two_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, h]
    ring
  -- the divergence is `2 Re A` near `z`
  have hdiv : HasFDerivAt (planeDiv u) ((2 : ℝ) • (reCLM.comp ((a₁ • ContinuousLinearMap.id ℝ ℂ) +
      a₂ • (Complex.conjCLE : ℂ →L[ℝ] ℂ)))) z := by
    refine ((reCLM.hasFDerivAt.comp z hA).const_smul (2 : ℝ)).congr_of_eventuallyEq
      (hAB.mono fun w hw ↦ ?_)
    simp only [planeDiv_def, hw]
    simp
    ring
  -- `∂₁ div u = 2 Re (a₁ + a₂)` and `∂₂ div u = -2 Im a₁ + 2 Im a₂`
  have hd1 : fderiv ℝ (planeDiv u) z 1 = 2 * (a₁.re + a₂.re) := by
    simp [hdiv.fderiv, mul_add]
  have hdI : fderiv ℝ (planeDiv u) z I = 2 * (a₂.im - a₁.im) := by
    simp [hdiv.fderiv]
    ring
  have hgrad : ((2 * (a₁.re + a₂.re) : ℝ) : ℂ) + I * ((2 * (a₂.im - a₁.im) : ℝ) : ℂ) =
      2 * conj a₁ + 2 * a₂ := by
    apply Complex.ext <;> simp <;> ring
  rw [planeLameOperator_def, h2, h2, hd1, hdI, hgrad, map_one, conj_I]
  linear_combination (mu : ℂ) * (a₁ - a₂ - b₁ + b₂) * I_mul_I

/-- The Kolosov displacement associated to the complex potentials `φ` and `ψ`. -/
def kolosovDisplacement (lam mu : ℝ) (φ ψ : ℂ → ℂ) (z : ℂ) : ℂ :=
  (((lam + 3 * mu) / (lam + mu) : ℝ) * φ z - z * conj (deriv φ z) - conj (ψ z)) /
    (2 * (mu : ℂ))

/-- The pointwise formula for the Kolosov displacement. -/
theorem kolosovDisplacement_apply (lam mu : ℝ) (φ ψ : ℂ → ℂ) (z : ℂ) :
    kolosovDisplacement lam mu φ ψ z =
      (((lam + 3 * mu) / (lam + mu) : ℝ) * φ z - z * conj (deriv φ z) - conj (ψ z)) /
        (2 * (mu : ℂ)) := (rfl)

/-- **Kolosov gauge transformation.** Adding `iεz + a` to `φ` and `b` to `ψ` changes the
displacement by a rigid motion. The rotation coefficient is `(κ + 1) ε / (2μ)` and the translation
is `(κa − conj b) / (2μ)`. -/
theorem kolosovDisplacement_gauge (lam mu ε : ℝ) (a b : ℂ) {φ : ℂ → ℂ} (ψ : ℂ → ℂ)
    {z : ℂ} (hφ : DifferentiableAt ℂ φ z) :
    kolosovDisplacement lam mu (fun w ↦ φ w + I * ε * w + a) (fun w ↦ ψ w + b) z =
      kolosovDisplacement lam mu φ ψ z +
        (I * (((lam + 3 * mu) / (lam + mu) + 1) * ε / (2 * mu) : ℝ) * z +
          (((lam + 3 * mu) / (lam + mu) : ℝ) * a - conj b) / (2 * (mu : ℂ))) := by
  have hd := (hφ.hasDerivAt.fun_add ((hasDerivAt_id' z).const_mul (I * ε))).add_const a
  rw [kolosovDisplacement_apply, kolosovDisplacement_apply, hd.deriv]
  simp only [map_add, map_mul, conj_I, conj_ofReal, mul_one, ofReal_div, ofReal_mul, ofReal_add,
    ofReal_one, ofReal_ofNat]
  ring

/-- A constant change `φ ↦ φ + a` is canceled by `ψ ↦ ψ + κ conj a`, where
`κ = (λ + 3μ) / (λ + μ)`. This holds even where the potentials are not differentiable. -/
theorem kolosovDisplacement_add_const (lam mu : ℝ) (φ ψ : ℂ → ℂ) (a : ℂ) :
    kolosovDisplacement lam mu (fun w ↦ φ w + a)
      (fun w ↦ ψ w + ((lam + 3 * mu) / (lam + mu) : ℝ) * conj a) =
    kolosovDisplacement lam mu φ ψ := by
  funext z
  simp only [kolosovDisplacement_apply, deriv_add_const, map_add, map_mul, conj_ofReal,
    starRingEnd_self_apply]
  ring

/-- Assume `μ ≠ 0` and `λ + 2μ ≠ 0`. If `Ω` contains two distinct points where `φ` is complex
differentiable, the gauge change fixes the displacement on `Ω` exactly when `ε = 0` and
`b = κ conj a`, where `κ = (λ + 3μ)/(λ + μ)`. The reverse implication needs no regularity. -/
theorem kolosovDisplacement_gauge_eqOn_iff {Ω : Set ℂ} {φ : ℂ → ℂ}
    (hΩ : {z ∈ Ω | DifferentiableAt ℂ φ z}.Nontrivial)
    {lam mu : ℝ} (hmu : mu ≠ 0) (hden : lam + 2 * mu ≠ 0) (ε : ℝ) (a b : ℂ) (ψ : ℂ → ℂ) :
    Ω.EqOn (kolosovDisplacement lam mu (fun w ↦ φ w + I * ε * w + a) (fun w ↦ ψ w + b))
      (kolosovDisplacement lam mu φ ψ) ↔
    ε = 0 ∧ b = ((lam + 3 * mu) / (lam + mu) : ℝ) * conj a := by
  constructor
  · intro hu
    set κ := (lam + 3 * mu) / (lam + mu)
    have hk : κ + 1 ≠ 0 := by
      by_cases hl : lam + mu = 0
      · simp [κ, hl]
      intro he
      dsimp only [κ] at he
      field_simp at he
      apply hden
      linear_combination he / 2
    have rigid (z : ℂ) (hz : z ∈ Ω) (hd : DifferentiableAt ℂ φ z) :
        I * ((κ + 1) * ε / (2 * mu) : ℝ) * z + (κ * a - conj b) / (2 * (mu : ℂ)) = 0 := by
      have eq := hu hz
      rw [kolosovDisplacement_gauge lam mu ε a b ψ hd, add_eq_left] at eq
      exact eq
    obtain ⟨z, ⟨hz, hdz⟩, w, ⟨hw, hdw⟩, hzw⟩ := hΩ
    have hr : I * ((κ + 1) * ε / (2 * mu) : ℝ) * (z - w) = 0 := by
      linear_combination rigid z hz hdz - rigid w hw hdw
    have hε : ε = 0 := by
      have hk' : (κ : ℂ) + 1 ≠ 0 := by exact_mod_cast hk
      simpa [div_eq_zero_iff, sub_ne_zero.mpr hzw, hmu, hk'] using hr
    have hb : (κ : ℂ) * a = conj b := by
      simpa [hε, div_eq_zero_iff, hmu, sub_eq_zero] using rigid z hz hdz
    exact ⟨hε, by simpa using congrArg (starRingEnd ℂ) hb.symm⟩
  · rintro ⟨rfl, rfl⟩
    simp only [ofReal_zero, mul_zero, zero_mul, add_zero, kolosovDisplacement_add_const]
    exact Set.eqOn_refl _ _

/-- **Kolosov's formulas.** For `λ + μ ≠ 0` (in elasticity `μ > 0` and `λ + μ > 0`),
`κ = (λ + 3μ)/(λ + μ)` and holomorphic `φ`, `ψ` on an open set `Ω ⊆ ℂ`, the displacement
`u = kolosovDisplacement λ μ φ ψ` given by `2μ(u₁ + iu₂) = κφ(z) − z conj(φ′(z)) − conj(ψ(z))`
solves the homogeneous plane Lamé system `μΔu + (λ + μ)∇ div u = 0` on `Ω`.
For `μ = 0` the displacement is `0` with Lean's division. -/
theorem planeLameOperator_kolosov {Ω : Set ℂ} (hΩ : IsOpen Ω) {lam mu : ℝ}
    (hlam : lam + mu ≠ 0) {φ ψ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ Ω)
    (hψ : DifferentiableOn ℂ ψ Ω) {z : ℂ} (hz : z ∈ Ω) :
    planeLameOperator lam mu (kolosovDisplacement lam mu φ ψ) z = 0 := by
  rw [show kolosovDisplacement lam mu φ ψ = _ from funext (kolosovDisplacement_apply lam mu φ ψ)]
  set κ : ℂ := (((lam + 3 * mu) / (lam + mu) : ℝ) : ℂ) with hκ
  have hφ1 := hφ.deriv hΩ
  have hφ2 := hφ1.deriv hΩ
  have hψ1 := hψ.deriv hΩ
  have hd {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f Ω) {w : ℂ} (hw : w ∈ Ω) :
      HasDerivAt f (deriv f w) w :=
    hf.hasDerivAt (hΩ.mem_nhds hw)
  simp only [div_eq_inv_mul]
  set c : ℂ := (2 * (mu : ℂ))⁻¹
  rw [planeLameOperator_eq_of_fderiv_eq lam mu
    (A := fun w ↦ c * (κ * deriv φ w - conj (deriv φ w)))
    (B := fun w ↦ c * -(w * conj (deriv (deriv φ) w) + conj (deriv ψ w)))
    (a₁ := c * (κ * deriv (deriv φ) z)) (a₂ := c * -conj (deriv (deriv φ) z))
    (b₁ := c * -conj (deriv (deriv φ) z))
    (b₂ := c * -(z * conj (deriv (deriv (deriv φ)) z) + conj (deriv (deriv ψ) z)))]
  · have h2 : (lam : ℂ) + mu ≠ 0 := by exact_mod_cast hlam
    simp only [c, hκ, map_mul, map_inv₀, map_ofNat, conj_ofReal]
    simp only [ofReal_div, ofReal_add, ofReal_mul, ofReal_ofNat]
    rcases eq_or_ne (mu : ℂ) 0 with h1 | h1
    · simp [h1]
    field_simp
    ring
  · filter_upwards [hΩ.mem_nhds hz] with w hw v
    have H : HasFDerivAt (fun w ↦ c * (κ * φ w - w * conj (deriv φ w) - conj (ψ w))) _ w :=
      ((hd hφ hw).complexToReal_fderiv.const_mul κ |>.fun_sub
        ((hasFDerivAt_id (𝕜 := ℝ) w).fun_mul (hd hφ1 hw).complexToReal_fderiv_conj) |>.fun_sub
          (hd hψ hw).complexToReal_fderiv_conj).const_mul c
    rw [H.fderiv]
    simp
    ring
  · convert ((hd hφ1 hz).complexToReal_fderiv.const_mul κ |>.fun_sub
      (hd hφ1 hz).complexToReal_fderiv_conj).const_mul c using 1
    exact ContinuousLinearMap.ext fun v ↦ by simp; ring
  · have H : HasFDerivAt (fun w ↦ c * -(w * conj (deriv (deriv φ) w) + conj (deriv ψ w))) _ z :=
      (((hasFDerivAt_id (𝕜 := ℝ) z).fun_mul (hd hφ2 hz).complexToReal_fderiv_conj).fun_add
        (hd hψ1 hz).complexToReal_fderiv_conj).fun_neg.const_mul c
    convert H using 1
    exact ContinuousLinearMap.ext fun v ↦ by simp; ring

end TauCeti

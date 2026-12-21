/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Analysis.Calculus.Deriv.Inv
import TauCeti.Analysis.Calculus.FDeriv.MaurerCartan
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transvection

/-!
# Examples of the right Maurer–Cartan form

A normalized gauge change gives the sum of the gauge coefficient and the transformed
frame coefficient.
A rank-one family at `q = 1/2` satisfies the continuous-time q-Lax equation. A product of two
matrix transvections gives a noncommuting zero-curvature example.
-/

open ContinuousLinearMap Filter Matrix
open scoped Matrix.Norms.Operator Ring Topology

namespace TauCeti

/- Concrete rank-one `q = 1/2` example: `B(z, s) = z² / (z² - s)`,
`A(z, s) = (z² - s) / (z² - 4s)`, and `Ω(z, s) = 1 / (z² - s)` satisfy the horizontal equation,
the formula for the right Maurer–Cartan form, and the continuous-time `q`-Lax equation. -/
example {z s : ℂ} (hz0 : z ≠ 0) (hz : z ^ 2 - s ≠ 0)
    (hz4 : z ^ 2 - 4 * s ≠ 0) :
    let B (w t : ℂ) : ℂ := w ^ 2 / (w ^ 2 - t)
    let A (w t : ℂ) : ℂ := (w ^ 2 - t) / (w ^ 2 - 4 * t)
    let Ω (w t : ℂ) : ℂ := (w ^ 2 - t)⁻¹
    A z s * B z s = B (z / 2) s * A z 0 ∧
      rightMaurerCartan ℂ (B z) s 1 = Ω z s ∧
      fderiv ℂ (A z) s 1 = Ω (z / 2) s * A z s - A z s * Ω z s := by
  intro B A Ω
  have hz_half : (z / 2) ^ 2 - s ≠ 0 := fun h ↦ hz4 (by linear_combination 4 * h)
  have hhor : ∀ᶠ t in 𝓝 s, A z t * B z t = B (z / 2) t * A z 0 := by
    have hb : ContinuousAt (fun t : ℂ ↦ z ^ 2 - t) s := by fun_prop
    have hc : ContinuousAt (fun t : ℂ ↦ z ^ 2 - 4 * t) s := by fun_prop
    filter_upwards [hb.eventually_ne hz, hc.eventually_ne hz4] with t ht ht4
    have hhalf : (z / 2) ^ 2 - t ≠ 0 := fun h ↦ ht4 (by linear_combination 4 * h)
    simp only [A, B, mul_zero, sub_zero]
    field_simp [ht, ht4, hhalf]
    ring
  have frame (w : ℂ) (hw : w ≠ 0) (hs : w ^ 2 - s ≠ 0) :
      DifferentiableAt ℂ (B w) s ∧ IsUnit (B w s) ∧
        rightMaurerCartan ℂ (B w) s 1 = Ω w s := by
    have hd : DifferentiableAt ℂ (fun t ↦ w ^ 2 - t) s :=
      ((hasDerivAt_id s).const_sub (w ^ 2)).differentiableAt
    refine ⟨(differentiableAt_const _).div hd hs, (div_ne_zero (pow_ne_zero 2 hw) hs).isUnit, ?_⟩
    rw [rightMaurerCartan_apply, fderiv_apply_one_eq_deriv, Ring.inverse_eq_inv']
    simp only [B, Ω, deriv_const_div _ hd hs, deriv_const_sub_id]
    field_simp [hs, pow_ne_zero 2 hw]
  obtain ⟨hB, hu, hω⟩ := frame z hz0 hz
  obtain ⟨hB₂, hu₂, hω₂⟩ := frame (z / 2) (by positivity) hz_half
  refine ⟨hhor.self_of_nhds, hω, ?_⟩
  rw [hB.fderiv_apply_eq_rightMaurerCartan_apply_mul_sub_mul hB₂ hu hu₂ hhor, hω, hω₂]

/- Concrete noncommuting `2 × 2` zero-curvature check: for
`B(s, t) = (1 + s • E₁₂) * (1 + t • E₂₁)`, the right Maurer–Cartan components are
`Ωₛ = E₁₂` and `Ωₜ = !![s, -s²; 1, -s]`, and the Maurer–Cartan flatness equation gives
`∂ₛ Ωₜ - ∂ₜ Ωₛ = [Ωₛ, Ωₜ] = !![1, -2s; 0, -1]`. -/
example (p : ℂ × ℂ) :
    let E₁₂ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 1 1
    let E₂₁ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 1 0 1
    let B (q : ℂ × ℂ) : Matrix (Fin 2) (Fin 2) ℂ := (1 + q.1 • E₁₂) * (1 + q.2 • E₂₁)
    rightMaurerCartan ℂ B p (1, 0) = E₁₂ ∧
      rightMaurerCartan ℂ B p (0, 1) = !![p.1, -p.1 ^ 2; 1, -p.1] ∧
      ⁅rightMaurerCartan ℂ B p (1, 0), rightMaurerCartan ℂ B p (0, 1)⁆ =
        !![1, -2 * p.1; 0, -1] ∧
      fderiv ℂ (fun q ↦ rightMaurerCartan ℂ B q (0, 1)) p (1, 0) -
        fderiv ℂ (fun q ↦ rightMaurerCartan ℂ B q (1, 0)) p (0, 1) =
        !![1, -2 * p.1; 0, -1] := by
  intro E₁₂ E₂₁ B
  have hE₁₂ : E₁₂ * E₁₂ = 0 :=
    Matrix.single_mul_single_of_ne (c := (1 : ℂ)) 0 (1 : Fin 2) 0 (by decide) 1
  have hE₂₁ : E₂₁ * E₂₁ = 0 :=
    Matrix.single_mul_single_of_ne (c := (1 : ℂ)) 1 (0 : Fin 2) 1 (by decide) 1
  have h1 : ContDiff ℂ 2 (fun q : ℂ × ℂ ↦ 1 + q.1 • E₁₂) :=
    contDiff_const.add (contDiff_fst.smul contDiff_const)
  have h2 : ContDiff ℂ 2 (fun q : ℂ × ℂ ↦ 1 + q.2 • E₂₁) :=
    contDiff_const.add (contDiff_snd.smul contDiff_const)
  have tr (i j : Fin 2) (h : i ≠ j) (t : ℂ) :
      1 + t • Matrix.single i j (1 : ℂ) = (transvectionUnit h t).val := by
    rw [coe_transvectionUnit_eq_one_add_single, Matrix.smul_single, smul_eq_mul, mul_one]
  have hu (q : ℂ × ℂ) : IsUnit (B q) := by
    unfold B E₁₂ E₂₁
    rw [tr 0 1 (by decide), tr 1 0 (by decide)]
    exact Units.isUnit _ |>.mul (Units.isUnit _)
  have hu2 : IsUnit (1 + p.2 • E₂₁) := by
    rw [tr 1 0 (by decide)]
    exact Units.isUnit _
  have hinv : (1 + p.1 • E₁₂)⁻¹ʳ = 1 - p.1 • E₁₂ := by
    rw [tr 0 1 (by decide), Ring.inverse_unit, transvectionUnit_inv, ← tr, neg_smul, sub_eq_add_neg]
  have hω_formula (v : ℂ × ℂ) : rightMaurerCartan ℂ B p v =
      v.1 • E₁₂ + (1 + p.1 • E₁₂) * (v.2 • E₂₁) * (1 - p.1 • E₁₂) := by
    rw [rightMaurerCartan_mul (h1.contDiffAt.differentiableAt two_ne_zero)
      (h2.contDiffAt.differentiableAt two_ne_zero) hu2,
      differentiableAt_fst.rightMaurerCartan_one_add_smul_const hE₁₂,
      differentiableAt_snd.rightMaurerCartan_one_add_smul_const hE₂₁,
      hinv, fderiv_fst, fderiv_snd]
    simp only [add_apply, ContinuousLinearMap.comp_apply, mulLeftRight_apply, smulRight_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
  have hωs : rightMaurerCartan ℂ B p (1, 0) = E₁₂ := by simp [hω_formula]
  have hωt : rightMaurerCartan ℂ B p (0, 1) = !![p.1, -p.1 ^ 2; 1, -p.1] := by
    rw [hω_formula, zero_smul, zero_add, one_smul,
      Matrix.eta_fin_two (1 + p.1 • E₁₂), Matrix.eta_fin_two E₂₁,
      Matrix.eta_fin_two (1 - p.1 • E₁₂), Matrix.mul_fin_two, Matrix.mul_fin_two]
    simp [E₁₂, E₂₁, pow_two]
  have hcomm : ⁅rightMaurerCartan ℂ B p (1, 0), rightMaurerCartan ℂ B p (0, 1)⁆ =
      !![1, -2 * p.1; 0, -1] := by
    rw [hωs, hωt, Ring.lie_def, Matrix.eta_fin_two E₁₂, Matrix.mul_fin_two, Matrix.mul_fin_two]
    simp [E₁₂, two_mul, sub_eq_add_neg]
  exact ⟨hωs, hωt, hcomm,
    ((h1.mul h2).contDiffAt.fderiv_rightMaurerCartan_apply_sub_swap (by simp)
      (Filter.Eventually.of_forall hu)
      (1, 0) (0, 1)).trans hcomm⟩

/- For differentiable `G` and `B` at `x` with `B x` and the constant `G₀` invertible,
the right Maurer–Cartan form of `G B G₀⁻¹` is independent of the reference gauge `G₀`. -/
example {𝕜 E 𝔸 : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [NormedRing 𝔸] [NormedAlgebra 𝕜 𝔸]
    {G B : E → 𝔸} {G₀ : 𝔸} {x : E}
    (hG : DifferentiableAt 𝕜 G x) (hB : DifferentiableAt 𝕜 B x)
    (hu : IsUnit (B x)) (h₀ : IsUnit G₀) :
    rightMaurerCartan 𝕜 (fun y ↦ G y * B y * G₀⁻¹ʳ) x =
      rightMaurerCartan 𝕜 G x + mulLeftRight 𝕜 𝔸 (G x) (G x)⁻¹ʳ ∘L rightMaurerCartan 𝕜 B x := by
  rw [h₀.ringInverse.rightMaurerCartan_mul_const, rightMaurerCartan_mul hG hB hu]

end TauCeti

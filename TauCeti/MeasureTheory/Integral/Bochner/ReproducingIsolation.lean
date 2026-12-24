/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith

/-!
# Fubini reproducing-kernel isolation estimates

Let `(Θ, ρ)` be a probability space and `(H, μ)` an `SFinite` measure space. Suppose a family of
bounded functions `W : Θ → H → 𝕜` has `ρ`-mean `∫ θ, W θ h ∂ρ = m h * a` for a kernel `m : H → 𝕜`
and a nonzero scalar `a : 𝕜`, and suppose a target function `K₀ : H → 𝕜` is approximated at every
`θ : Θ` by a perturbation `K θ` (`‖K θ h - K₀ h‖ ≤ δ * w h`) that is orthogonal to `W θ * ψ`
against `μ`. If a single slice `K θ₀ * ψ` satisfies the reproducing identity
`∫ h, (K θ₀ h * ψ h) * m h ∂μ = I • K θ₀ h₀` (`I > 0`) and `∫ h, w h * ‖ψ h‖ ∂μ ≤ C * I` with
`w h₀ ≤ 1`, then Fubini's theorem isolates the point value `K₀ h₀`:
`‖K₀ h₀‖ ≤ (2 * B * C / ‖a‖ + 1) * δ`.

## Main results

* `TauCeti.norm_integral_mul_le_of_mean`: Fubini mean bound `‖∫ h, G h * m h ∂μ‖ ≤ M` from
  a uniform slice bound `‖∫ h, G h * W θ h ∂μ‖ ≤ M` for a probability-averaged family `W`.
* `TauCeti.norm_integral_mul_le_of_orth_and_close`: perturbation bound
  `‖∫ h, K₁ h * ψ h * W h ∂μ‖ ≤ 2 * δ * B * ∫ h, w h * ‖ψ h‖ ∂μ` when `K₁`, `K₂` are both within
  `δ * w` of `K₀` and `K₂` is orthogonal to `W * ψ`.
* `TauCeti.norm_apply_le_of_forall_orth_reproducing`: the combined isolation estimate
  `‖K₀ h₀‖ ≤ (2 * B * C / ‖a‖ + 1) * δ`.

## Provenance

Adapted from `New.Data.norm_apply_one_le_of_forall_isPeak` (and its helpers
`integral_mul_norm_apply_one_mul_le` and `norm_integral_mul_holMinorsPi_mul_le`) in
`grh/src/New/OneLift/ComparisonOperator/ThetaKernelEstimates.lean` of
[grh-lean](https://github.com/lsernau/grh-lean) at revision `72fead1`
(Apache 2.0, Copyright 2026 Anthropic, PBC), generalized from `UnitAddCircle`, `GInf D.E s`,
`holMinorsPi`, and `ℂ` to an arbitrary probability space `(Θ, ρ)`, an arbitrary `SFinite` measure
space `(H, μ)`, and an arbitrary normed field `𝕜` that is a normed `ℝ`-algebra.
-/

public section

open MeasureTheory

namespace TauCeti

section Perturbation

variable {H 𝕜 : Type*} [MeasurableSpace H] {μ : Measure H}
  [NormedCommRing 𝕜] [NormedAlgebra ℝ 𝕜]

/-- **Orthogonal perturbation bound.** If `K₁` and `K₂` are both within `δ * w` of `K₀`,
`‖W h‖ ≤ B`, and `∫ h, W h * K₂ h * ψ h ∂μ = 0`, then
`‖∫ h, K₁ h * ψ h * W h ∂μ‖ ≤ 2 * δ * B * ∫ h, w h * ‖ψ h‖ ∂μ`. -/
theorem norm_integral_mul_le_of_orth_and_close
    {K₀ K₁ K₂ ψ W : H → 𝕜} {w : H → ℝ} {B δ : ℝ}
    (hW : ∀ h : H, ‖W h‖ ≤ B)
    (hK₁ : ∀ h : H, ‖K₁ h - K₀ h‖ ≤ δ * w h)
    (hK₂ : ∀ h : H, ‖K₂ h - K₀ h‖ ≤ δ * w h)
    (horth : ∫ h : H, W h * K₂ h * ψ h ∂μ = 0)
    (hint₂ : Integrable (fun h : H ↦ K₂ h * ψ h * W h) μ)
    (hint_w : Integrable (fun h : H ↦ w h * ‖ψ h‖) μ) :
    ‖∫ h : H, K₁ h * ψ h * W h ∂μ‖ ≤ 2 * δ * B * ∫ h : H, w h * ‖ψ h‖ ∂μ := by
  -- Case split on the integrability of `K₁ * ψ * W` (the dropped `hint₁`).
  by_cases hint₁ : Integrable (fun h : H ↦ K₁ h * ψ h * W h) μ
  · have horth' : ∫ h : H, K₂ h * ψ h * W h ∂μ = 0 := by
      have heq : (fun h : H ↦ K₂ h * ψ h * W h) = fun h : H ↦ W h * K₂ h * ψ h := by
        funext h
        ring
      rw [heq, horth]
    have hsub_eq : ∫ h : H, K₁ h * ψ h * W h ∂μ = ∫ h : H, (K₁ h - K₂ h) * ψ h * W h ∂μ := by
      have hsplit : (fun h : H ↦ (K₁ h - K₂ h) * ψ h * W h) =
          fun h : H ↦ K₁ h * ψ h * W h - K₂ h * ψ h * W h := by
        funext h
        ring
      rw [hsplit, integral_sub hint₁ hint₂, horth', sub_zero]
    -- Bound the difference integral by the pointwise perturbation estimate.
    rw [hsub_eq, ← integral_const_mul]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
      (hint_w.const_mul (2 * δ * B)) (.of_forall fun h ↦ ?_)
    have hdiff : ‖K₁ h - K₂ h‖ ≤ 2 * δ * w h := by
      have htri : ‖K₁ h - K₂ h‖ ≤ ‖K₁ h - K₀ h‖ + ‖K₂ h - K₀ h‖ := by
        have : K₁ h - K₂ h = (K₁ h - K₀ h) - (K₂ h - K₀ h) := by ring
        rw [this]
        exact norm_sub_le _ _
      linarith [hK₁ h, hK₂ h]
    calc ‖(K₁ h - K₂ h) * ψ h * W h‖
      _ ≤ ‖(K₁ h - K₂ h) * ψ h‖ * ‖W h‖ := norm_mul_le _ _
      _ ≤ (‖K₁ h - K₂ h‖ * ‖ψ h‖) * ‖W h‖ :=
          mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ (2 * δ * w h) * ‖ψ h‖ * B := by
          have h1 : ‖K₁ h - K₂ h‖ * ‖ψ h‖ ≤ (2 * δ * w h) * ‖ψ h‖ :=
            mul_le_mul_of_nonneg_right hdiff (norm_nonneg _)
          exact mul_le_mul h1 (hW h) (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)
            |>.trans h1)
      _ = 2 * δ * B * (w h * ‖ψ h‖) := by ring
  · -- Without `hint₁`, the Bochner integral on the left is `0` by convention
    -- (`integral_undef`), and the right-hand side is nonnegative: `hW` gives
    -- `B ≥ 0` at any point of `H`, and `δ * ∫ h, w h * ‖ψ h‖ ∂μ ≥ 0` since
    -- `δ * w h ≥ ‖K₁ h - K₀ h‖ ≥ 0` pointwise; if `H` is empty, the integral
    -- on the right vanishes outright.
    rw [integral_undef hint₁, norm_zero]
    have hδI : 0 ≤ δ * ∫ h : H, w h * ‖ψ h‖ ∂μ := by
      rw [← integral_const_mul]
      refine integral_nonneg fun h ↦ ?_
      have hδw : 0 ≤ δ * w h := (norm_nonneg _).trans (hK₁ h)
      calc (0 : ℝ) ≤ (δ * w h) * ‖ψ h‖ := mul_nonneg hδw (norm_nonneg _)
        _ = δ * (w h * ‖ψ h‖) := by ring
    by_cases hne : Nonempty H
    · obtain ⟨h₀⟩ := hne
      have hB : 0 ≤ B := (norm_nonneg _).trans (hW h₀)
      calc (0 : ℝ) ≤ 2 * B * (δ * ∫ h : H, w h * ‖ψ h‖ ∂μ) :=
            mul_nonneg (mul_nonneg (by norm_num) hB) hδI
        _ = 2 * δ * B * ∫ h : H, w h * ‖ψ h‖ ∂μ := by ring
    · have hfun : (fun h : H ↦ w h * ‖ψ h‖) = 0 := by
        funext h
        exact absurd ⟨h⟩ hne
      rw [hfun]
      simp

end Perturbation

section FubiniMean

variable {Θ H 𝕜 : Type*} [MeasurableSpace Θ] [MeasurableSpace H]
  {ρ : Measure Θ} [IsProbabilityMeasure ρ] {μ : Measure H} [SFinite μ]
  [NormedDivisionRing 𝕜] [NormedAlgebra ℝ 𝕜]

/-- **Fubini probability-mean bound.** If `W : Θ → H → 𝕜` has `ρ`-mean `∫ θ, W θ h ∂ρ = m h`,
`G h * W θ h` is jointly integrable on `ρ.prod μ`, and every integrable slice satisfies
`‖∫ h, G h * W θ h ∂μ‖ ≤ M`, then `‖∫ h, G h * m h ∂μ‖ ≤ M`. -/
theorem norm_integral_mul_le_of_mean {G m : H → 𝕜} {W : Θ → H → 𝕜} {M : ℝ}
    (hW_mean : ∀ h : H, ∫ θ : Θ, W θ h ∂ρ = m h)
    (hprod : Integrable (Function.uncurry fun θ h ↦ G h * W θ h) (ρ.prod μ))
    (hslice : ∀ θ : Θ, Integrable (fun h : H ↦ G h * W θ h) μ →
      ‖∫ h : H, G h * W θ h ∂μ‖ ≤ M) :
    ‖∫ h : H, G h * m h ∂μ‖ ≤ M := by
  have hswap : ∫ h : H, G h * m h ∂μ = ∫ θ : Θ, ∫ h : H, G h * W θ h ∂μ ∂ρ := by
    calc ∫ h : H, G h * m h ∂μ
      _ = ∫ h : H, G h * ∫ θ : Θ, W θ h ∂ρ ∂μ := by simp_rw [hW_mean]
      _ = ∫ h : H, ∫ θ : Θ, G h * W θ h ∂ρ ∂μ := by
          congr 1
          funext h
          simpa only [smul_eq_mul] using (integral_smul (G h) (fun θ : Θ ↦ W θ h)).symm
      _ = ∫ θ : Θ, ∫ h : H, G h * W θ h ∂μ ∂ρ := integral_integral_swap hprod.swap
  rw [hswap]
  have hae : ∀ᵐ θ ∂ρ, ‖∫ h : H, G h * W θ h ∂μ‖ ≤ M := by
    filter_upwards [hprod.prod_right_ae] with θ hθ
    exact hslice θ hθ
  calc ‖∫ θ : Θ, ∫ h : H, G h * W θ h ∂μ ∂ρ‖
    _ ≤ ∫ θ : Θ, ‖∫ h : H, G h * W θ h ∂μ‖ ∂ρ := norm_integral_le_integral_norm _
    _ ≤ ∫ _ : Θ, M ∂ρ :=
        integral_mono_ae hprod.integral_prod_left.norm (integrable_const M) hae
    _ = M := by rw [integral_const, probReal_univ, one_smul]

end FubiniMean

section FubiniIsolation

variable {Θ H 𝕜 : Type*} [MeasurableSpace Θ] [MeasurableSpace H]
  {ρ : Measure Θ} [IsProbabilityMeasure ρ] {μ : Measure H} [SFinite μ]
  [NormedField 𝕜] [NormedAlgebra ℝ 𝕜]

/-- **Reproducing-kernel isolation estimate.** Let `(Θ, ρ)` be a probability space and `(H, μ)` an
`SFinite` measure space. Suppose `W : Θ → H → 𝕜` satisfies `‖W θ h‖ ≤ B` and
`∫ θ, W θ h ∂ρ = m h * a` (`a ≠ 0`), and at every `θ` there is `K θ` within `δ * w` of `K₀`
orthogonal to `W θ * ψ`. If a slice `θ₀` satisfies the reproducing identity
`∫ h, (K θ₀ h * ψ h) * m h ∂μ = I • K θ₀ h₀` (`0 < I`), `∫ h, w h * ‖ψ h‖ ∂μ ≤ C * I`, and
`w h₀ ≤ 1`, then `‖K₀ h₀‖ ≤ (2 * B * C / ‖a‖ + 1) * δ`. -/
theorem norm_apply_le_of_forall_orth_reproducing
    {K₀ ψ m : H → 𝕜} {W K : Θ → H → 𝕜} {w : H → ℝ} {a : 𝕜} {I B C δ : ℝ}
    (hI : 0 < I) (ha : a ≠ 0) (hδ : 0 ≤ δ) (θ₀ : Θ) (h₀ : H)
    (hW_mean : ∀ h : H, ∫ θ : Θ, W θ h ∂ρ = m h * a)
    (hW_le : ∀ θ : Θ, ∀ h : H, ‖W θ h‖ ≤ B)
    (hK_close : ∀ θ : Θ, ∀ h : H, ‖K θ h - K₀ h‖ ≤ δ * w h)
    (hK_orth : ∀ θ : Θ, ∫ h : H, W θ h * K θ h * ψ h ∂μ = 0)
    (hrepro : ∫ h : H, (K θ₀ h * ψ h) * m h ∂μ = I • K θ₀ h₀)
    (hprod : Integrable (Function.uncurry fun θ h ↦ (K θ₀ h * ψ h) * W θ h) (ρ.prod μ))
    (hint_K : ∀ θ : Θ, Integrable (fun h : H ↦ K θ h * ψ h * W θ h) μ)
    (hint_w : Integrable (fun h : H ↦ w h * ‖ψ h‖) μ)
    (hw_int : ∫ h : H, w h * ‖ψ h‖ ∂μ ≤ C * I)
    (hw₀ : w h₀ ≤ 1) :
    ‖K₀ h₀‖ ≤ (2 * B * C / ‖a‖ + 1) * δ := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (hW_le θ₀ h₀)
  -- Step 1: bound each slice integral via `norm_integral_mul_le_of_orth_and_close`.
  have hslice (θ : Θ) (_hθ : Integrable (fun h : H ↦ (K θ₀ h * ψ h) * W θ h) μ) :
      ‖∫ h : H, (K θ₀ h * ψ h) * W θ h ∂μ‖ ≤ 2 * δ * B * (C * I) := by
    have h1 := norm_integral_mul_le_of_orth_and_close (hW_le θ) (hK_close θ₀) (hK_close θ)
      (hK_orth θ) (hint_K θ) hint_w
    exact h1.trans (mul_le_mul_of_nonneg_left hw_int (by positivity))
  -- Step 2: average over `θ` via Fubini and evaluate the mean using `hrepro`.
  have hmean := norm_integral_mul_le_of_mean hW_mean hprod hslice
  have heval : ∫ h : H, (K θ₀ h * ψ h) * (m h * a) ∂μ = (I • K θ₀ h₀) * a := by
    calc ∫ h : H, (K θ₀ h * ψ h) * (m h * a) ∂μ
      _ = ∫ h : H, a * ((K θ₀ h * ψ h) * m h) ∂μ := by
          congr 1
          funext h
          ring
      _ = a * ∫ h : H, (K θ₀ h * ψ h) * m h ∂μ := by
          simpa only [smul_eq_mul] using integral_smul a (fun h : H ↦ (K θ₀ h * ψ h) * m h)
      _ = (I • K θ₀ h₀) * a := by rw [hrepro, mul_comm]
  rw [heval, norm_mul, norm_smul, Real.norm_of_nonneg hI.le] at hmean
  -- Step 3: divide by `I * ‖a‖` and apply the triangle inequality at `h₀`.
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.2 ha
  have hK₀_bound : ‖K θ₀ h₀‖ ≤ 2 * B * C / ‖a‖ * δ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ ha_pos]
    have hmul : I * (‖K θ₀ h₀‖ * ‖a‖) ≤ I * (2 * B * C * δ) := by linarith
    exact le_of_mul_le_mul_left hmul hI
  have hdiff : ‖K θ₀ h₀ - K₀ h₀‖ ≤ δ :=
    (hK_close θ₀ h₀).trans (by nlinarith)
  have htri : ‖K₀ h₀‖ ≤ ‖K θ₀ h₀‖ + ‖K θ₀ h₀ - K₀ h₀‖ := by
    simpa only [sub_sub_cancel] using norm_sub_le (K θ₀ h₀) (K θ₀ h₀ - K₀ h₀)
  linarith

end FubiniIsolation

end TauCeti

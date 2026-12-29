/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.RieszPotential.Composition
public import TauCeti.MeasureTheory.Integral.RieszPotential.Energy

import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# The energy principle for Riesz kernels: nonnegativity

Let `E` be a real inner product space of finite dimension `n` and `0 < α < n`. For measures `μ`
and `ν` on `E`, write `U^μ_β` for the Riesz potential of order `β` of `μ`
(`TauCeti.rieszPotential μ β 1`) and `I_α(μ, ν)` for the mutual energy
`TauCeti.rieszMutualEnergy α μ ν`. By Tonelli's theorem, the composition formula for Riesz kernels
gives `∫ U^μ_β U^ν_γ dz = A(n, β + γ) / (A(n, β) A(n, γ)) I_{β+γ}(μ, ν)`, with Landkof's constant
`A(n, α)` (`TauCeti.rieszPotentialConst`). With `β = γ = α/2` it writes the mutual energy as an
`L²` inner product of potentials of half the order:

`I_α(μ, ν) = A(n, α/2)² / A(n, α) ∫ U^μ_{α/2} U^ν_{α/2} dz`.

Three consequences follow.

* The **Cauchy–Schwarz inequality** `I_α(μ, ν)² ≤ I_α(μ) I_α(ν)`, so the mutual energy of two
  measures of finite energy is finite.
* For measures `μ₁`, `μ₂` of finite energy, the energy of the signed measure `μ₁ - μ₂` is the
  square form `I_α(μ₁ - μ₂) = A(n, α/2)² / A(n, α) ∫ (U^{μ₁}_{α/2} - U^{μ₂}_{α/2})² dz`.
* Hence the **energy principle** in its nonnegativity form: `I_α(μ₁ - μ₂) ≥ 0`, that is, the
  energy is a positive semidefinite quadratic form on signed measures of finite energy.

The other half of the energy principle, that `I_α(μ₁ - μ₂) = 0` forces `μ₁ = μ₂`, rests in
addition on the uniqueness theorem for Riesz potentials.

All measures are only assumed s-finite: the identities are Tonelli's theorem in `ℝ≥0∞`.

## Main declarations

* `TauCeti.lintegral_rieszPotential_mul_rieszPotential`: the mutual energy through the potentials
  of lower orders.
* `TauCeti.rieszMutualEnergy_sq_le_mul`: the Cauchy–Schwarz inequality for mutual energies.
* `TauCeti.rieszMutualEnergy_ne_top`: measures of finite energy have finite mutual energy.
* `TauCeti.rieszEnergyDiff_eq_integral_sq`: the energy of a difference as the integral of the
  square of a difference of potentials.
* `TauCeti.rieszEnergyDiff_nonneg`: the energy of a difference of measures of finite energy is
  nonnegative.

## References

* N. S. Landkof, *Foundations of Modern Potential Theory*, Chapter I, §4, Theorem 1.15, p. 79.
-/

public section

noncomputable section

open MeasureTheory Module Real
open scoped ENNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Mutual energies through potentials** ([L, Theorem 1.15], p. 79): for `β, γ > 0` with
`β + γ < n` and s-finite measures `μ` and `ν`,

`∫ U^μ_β U^ν_γ dz = A(n, β + γ) / (A(n, β) A(n, γ)) I_{β+γ}(μ, ν)`,

where `U^μ_β` is the Riesz potential of order `β` of `μ`, `I_{β+γ}(μ, ν)` is
`TauCeti.rieszMutualEnergy (β + γ) μ ν`, `n = finrank ℝ E` and `A(n, β)` is
`TauCeti.rieszPotentialConst`. Both sides may be `∞`. With `β = γ = α/2` it writes the mutual
energy of order `α` as an `L²` inner product of potentials of half the order. -/
theorem lintegral_rieszPotential_mul_rieszPotential {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    (hβγ : β + γ < finrank ℝ E) (μ ν : Measure E) [SFinite μ] [SFinite ν] :
    ∫⁻ z, rieszPotential μ β (fun _ : E ↦ (1 : ℝ)) z *
        rieszPotential ν γ (fun _ : E ↦ (1 : ℝ)) z =
      ENNReal.ofReal (rieszPotentialConst (finrank ℝ E) (β + γ) /
        (rieszPotentialConst (finrank ℝ E) β * rieszPotentialConst (finrank ℝ E) γ)) *
        rieszMutualEnergy (β + γ) μ ν := by
  set n := finrank ℝ E
  set K : E → E → E → ℝ≥0∞ := fun z x y ↦ ‖z - x‖ₑ ^ (β - n) * ‖z - y‖ₑ ^ (γ - n) with hK
  have hKm : Measurable fun p : (E × E) × E ↦ K p.1.1 p.1.2 p.2 := by
    simp only [hK]
    fun_prop
  have hkernel : ∀ x y : E, ∫⁻ z, K z x y = ENNReal.ofReal (rieszPotentialConst n (β + γ) /
      (rieszPotentialConst n β * rieszPotentialConst n γ)) * ‖x - y‖ₑ ^ (β + γ - n) :=
    lintegral_enorm_sub_rpow_mul_enorm_sub_rpow hβ hγ hβγ
  simp only [rieszPotential_def, eNorm_one, mul_one, rieszMutualEnergy_def]
  -- Expand the product, move the Lebesgue integral inside by Tonelli's theorem, and apply the
  -- composition formula with two centres.
  calc ∫⁻ z, (∫⁻ x, ‖z - x‖ₑ ^ (β - n) ∂μ) * ∫⁻ y, ‖z - y‖ₑ ^ (γ - n) ∂ν
      = ∫⁻ z, ∫⁻ x, ∫⁻ y, K z x y ∂ν ∂μ :=
        lintegral_congr fun z ↦ (lintegral_lintegral_mul (by fun_prop) (by fun_prop)).symm
    _ = ∫⁻ x, ∫⁻ z, ∫⁻ y, K z x y ∂ν ∂volume ∂μ :=
        lintegral_lintegral_swap hKm.lintegral_prod_right'.aemeasurable
    _ = ∫⁻ x, ∫⁻ y, ∫⁻ z, K z x y ∂volume ∂ν ∂μ := lintegral_congr fun x ↦ lintegral_lintegral_swap
        (by simp only [hK]; fun_prop : Measurable fun p : E × E ↦ K p.1 x p.2).aemeasurable
    _ = _ := by
        simp_rw [hkernel]
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact lintegral_congr fun x ↦ lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- The case `β = γ = α/2` of `TauCeti.lintegral_rieszPotential_mul_rieszPotential`. -/
private theorem lintegral_rieszPotential_half_mul_rieszPotential_half {α : ℝ} (hα : 0 < α)
    (hαn : α < finrank ℝ E) (μ ν : Measure E) [SFinite μ] [SFinite ν] :
    ∫⁻ z, rieszPotential μ (α / 2) (fun _ : E ↦ (1 : ℝ)) z *
        rieszPotential ν (α / 2) (fun _ : E ↦ (1 : ℝ)) z =
      ENNReal.ofReal (rieszPotentialConst (finrank ℝ E) α /
        rieszPotentialConst (finrank ℝ E) (α / 2) ^ 2) * rieszMutualEnergy α μ ν := by
  have h := lintegral_rieszPotential_mul_rieszPotential (half_pos hα) (half_pos hα)
    (by rwa [add_halves]) μ ν
  rwa [add_halves, ← sq] at h

/-- **The Cauchy–Schwarz inequality for mutual energies**: for `0 < α < n` and s-finite measures
`μ` and `ν`, `I_α(μ, ν)² ≤ I_α(μ) I_α(ν)`, where `I_α(μ, ν)` is `TauCeti.rieszMutualEnergy α μ ν`,
`I_α(μ)` is the energy `TauCeti.energy (n - α) μ` and `n = finrank ℝ E`. -/
theorem rieszMutualEnergy_sq_le_mul {α : ℝ} (hα : 0 < α) (hαn : α < finrank ℝ E)
    (μ ν : Measure E) [SFinite μ] [SFinite ν] :
    rieszMutualEnergy α μ ν ^ 2 ≤
      energy ((finrank ℝ E : ℝ) - α) μ * energy ((finrank ℝ E : ℝ) - α) ν := by
  set n := finrank ℝ E
  set U : E → ℝ≥0∞ := rieszPotential μ (α / 2) (fun _ : E ↦ (1 : ℝ))
  set V : E → ℝ≥0∞ := rieszPotential ν (α / 2) (fun _ : E ↦ (1 : ℝ))
  set c : ℝ≥0∞ := ENNReal.ofReal (rieszPotentialConst n α / rieszPotentialConst n (α / 2) ^ 2)
  have hc : c ≠ 0 := (ENNReal.ofReal_pos.2 (div_pos (rieszPotentialConst_pos hα hαn)
    (pow_pos (rieszPotentialConst_pos (half_pos hα) (by linarith)) 2))).ne'
  have hU : Measurable U := measurable_rieszPotential (by fun_prop)
  have hV : Measurable V := measurable_rieszPotential (by fun_prop)
  -- Hölder's inequality with exponents `2, 2` for the potentials of half the order.
  have hsq : ∀ W : E → ℝ≥0∞, ∫⁻ z, W z ^ (2 : ℝ) = ∫⁻ z, W z * W z := fun W ↦
    lintegral_congr fun z ↦ by rw [ENNReal.rpow_two, sq]
  have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two
    hU.aemeasurable hV.aemeasurable
  rw [Pi.mul_def, hsq U, hsq V, ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)] at hholder
  have key : (c * rieszMutualEnergy α μ ν) ^ 2 ≤
      (c * rieszMutualEnergy α μ μ) * (c * rieszMutualEnergy α ν ν) := by
    rw [← lintegral_rieszPotential_half_mul_rieszPotential_half hα hαn,
      ← lintegral_rieszPotential_half_mul_rieszPotential_half hα hαn,
      ← lintegral_rieszPotential_half_mul_rieszPotential_half hα hαn]
    calc (∫⁻ z, U z * V z) ^ 2
        ≤ (((∫⁻ z, U z * U z) * ∫⁻ z, V z * V z) ^ (1 / 2 : ℝ)) ^ 2 := by gcongr
      _ = (∫⁻ z, U z * U z) * ∫⁻ z, V z * V z := by
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        norm_num
  rw [mul_pow, mul_mul_mul_comm, ← sq] at key
  rw [← rieszMutualEnergy_self, ← rieszMutualEnergy_self]
  exact (ENNReal.mul_le_mul_iff_right (pow_ne_zero 2 hc) (by finiteness)).1 key

/-- **Measures of finite energy have finite mutual energy** ([L], p. 79): for `0 < α < n` and
s-finite measures `μ` and `ν` whose energies `TauCeti.energy (n - α)` are finite, the mutual energy
`TauCeti.rieszMutualEnergy α μ ν` is finite, where `n = finrank ℝ E`. -/
theorem rieszMutualEnergy_ne_top {α : ℝ} (hα : 0 < α) (hαn : α < finrank ℝ E)
    {μ ν : Measure E} [SFinite μ] [SFinite ν] (hμ : energy ((finrank ℝ E : ℝ) - α) μ ≠ ∞)
    (hν : energy ((finrank ℝ E : ℝ) - α) ν ≠ ∞) : rieszMutualEnergy α μ ν ≠ ∞ := by
  have h := (rieszMutualEnergy_sq_le_mul hα hαn μ ν).trans_lt (ENNReal.mul_lt_top hμ.lt_top
    hν.lt_top)
  exact ((ENNReal.pow_lt_top_iff.1 h).resolve_right two_ne_zero).ne

/-- For `0 < α < n` and s-finite measures `μ` and `ν` of finite mutual energy, the product of the
real parts of the potentials of order `α/2` is integrable, with integral `A(n, α) / A(n, α/2)²`
times the mutual energy. -/
private theorem integrable_and_integral_toReal_mul_toReal {α : ℝ} (hα : 0 < α)
    (hαn : α < finrank ℝ E) (μ ν : Measure E) [SFinite μ] [SFinite ν]
    (h : rieszMutualEnergy α μ ν ≠ ∞) :
    Integrable (fun z ↦ (rieszPotential μ (α / 2) (fun _ : E ↦ (1 : ℝ)) z).toReal *
      (rieszPotential ν (α / 2) (fun _ : E ↦ (1 : ℝ)) z).toReal) ∧
    ∫ z, (rieszPotential μ (α / 2) (fun _ : E ↦ (1 : ℝ)) z).toReal *
        (rieszPotential ν (α / 2) (fun _ : E ↦ (1 : ℝ)) z).toReal =
      rieszPotentialConst (finrank ℝ E) α / rieszPotentialConst (finrank ℝ E) (α / 2) ^ 2 *
        (rieszMutualEnergy α μ ν).toReal := by
  set n := finrank ℝ E
  have hm : AEMeasurable (fun z ↦ rieszPotential μ (α / 2) (fun _ : E ↦ (1 : ℝ)) z *
      rieszPotential ν (α / 2) (fun _ : E ↦ (1 : ℝ)) z) volume :=
    ((measurable_rieszPotential (by fun_prop)).mul
      (measurable_rieszPotential (by fun_prop))).aemeasurable
  have hfin := lintegral_rieszPotential_half_mul_rieszPotential_half hα hαn μ ν
  have hne : ∫⁻ z, rieszPotential μ (α / 2) (fun _ : E ↦ (1 : ℝ)) z *
      rieszPotential ν (α / 2) (fun _ : E ↦ (1 : ℝ)) z ≠ ∞ := by
    rw [hfin]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top h
  have hC : 0 ≤ rieszPotentialConst n α / rieszPotentialConst n (α / 2) ^ 2 :=
    div_nonneg (rieszPotentialConst_pos hα hαn).le (sq_nonneg _)
  simp_rw [← ENNReal.toReal_mul]
  exact ⟨integrable_toReal_of_lintegral_ne_top hm hne, by
    rw [integral_toReal hm (ae_lt_top' hm hne), hfin, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hC]⟩

/-- **The energy of a difference as a square** ([L, Theorem 1.15], p. 79): for `0 < α < n` and
s-finite measures `μ₁` and `μ₂` of finite energy,

`I_α(μ₁ - μ₂) = A(n, α/2)² / A(n, α) ∫ (U^{μ₁}_{α/2} - U^{μ₂}_{α/2})² dz`,

where `I_α(μ₁ - μ₂)` is `TauCeti.rieszEnergyDiff α μ₁ μ₂`, `U^μ_{α/2}` is the Riesz potential of
order `α/2` of `μ` (finite almost everywhere under these hypotheses), `n = finrank ℝ E` and
`A(n, α)` is `TauCeti.rieszPotentialConst`. -/
theorem rieszEnergyDiff_eq_integral_sq {α : ℝ} (hα : 0 < α) (hαn : α < finrank ℝ E)
    {μ₁ μ₂ : Measure E} [SFinite μ₁] [SFinite μ₂] (h₁ : energy ((finrank ℝ E : ℝ) - α) μ₁ ≠ ∞)
    (h₂ : energy ((finrank ℝ E : ℝ) - α) μ₂ ≠ ∞) :
    rieszEnergyDiff α μ₁ μ₂ =
      rieszPotentialConst (finrank ℝ E) (α / 2) ^ 2 / rieszPotentialConst (finrank ℝ E) α *
        ∫ z, ((rieszPotential μ₁ (α / 2) (fun _ : E ↦ (1 : ℝ)) z).toReal -
          (rieszPotential μ₂ (α / 2) (fun _ : E ↦ (1 : ℝ)) z).toReal) ^ 2 := by
  set n := finrank ℝ E
  set u : E → ℝ := fun z ↦ (rieszPotential μ₁ (α / 2) (fun _ : E ↦ (1 : ℝ)) z).toReal
  set v : E → ℝ := fun z ↦ (rieszPotential μ₂ (α / 2) (fun _ : E ↦ (1 : ℝ)) z).toReal
  set C : ℝ := rieszPotentialConst n α / rieszPotentialConst n (α / 2) ^ 2
  have hC : C ≠ 0 := (div_pos (rieszPotentialConst_pos hα hαn)
    (pow_pos (rieszPotentialConst_pos (half_pos hα) (by linarith)) 2)).ne'
  have h₁₁ : Integrable (fun z ↦ u z * u z) ∧
      ∫ z, u z * u z = C * (rieszMutualEnergy α μ₁ μ₁).toReal :=
    integrable_and_integral_toReal_mul_toReal hα hαn μ₁ μ₁ (by rwa [rieszMutualEnergy_self])
  have h₁₂ : Integrable (fun z ↦ u z * v z) ∧
      ∫ z, u z * v z = C * (rieszMutualEnergy α μ₁ μ₂).toReal :=
    integrable_and_integral_toReal_mul_toReal hα hαn μ₁ μ₂ (rieszMutualEnergy_ne_top hα hαn h₁ h₂)
  have h₂₂ : Integrable (fun z ↦ v z * v z) ∧
      ∫ z, v z * v z = C * (rieszMutualEnergy α μ₂ μ₂).toReal :=
    integrable_and_integral_toReal_mul_toReal hα hαn μ₂ μ₂ (by rwa [rieszMutualEnergy_self])
  -- Expand the square and integrate term by term.
  have hexp : ∫ z, (u z - v z) ^ 2 = C * rieszEnergyDiff α μ₁ μ₂ := by
    calc ∫ z, (u z - v z) ^ 2 = ∫ z, (u z * u z - 2 * (u z * v z) + v z * v z) :=
          integral_congr_ae (ae_of_all _ fun z ↦ by ring)
      _ = (∫ z, u z * u z) - 2 * (∫ z, u z * v z) + ∫ z, v z * v z := by
          have h : Integrable fun z ↦ u z * u z - 2 * (u z * v z) :=
            h₁₁.1.sub (h₁₂.1.const_mul 2)
          rw [integral_add h h₂₂.1, integral_sub h₁₁.1 (h₁₂.1.const_mul 2), integral_const_mul]
      _ = C * rieszEnergyDiff α μ₁ μ₂ := by
          rw [h₁₁.2, h₁₂.2, h₂₂.2, rieszEnergyDiff_def]
          ring
  rw [hexp, ← mul_assoc, ← inv_div, inv_mul_cancel₀ hC, one_mul]

/-- **The energy principle**, nonnegativity ([L, Theorem 1.15], p. 79): for `0 < α < n` and
s-finite measures `μ₁` and `μ₂` of finite energy, the energy
`I_α(μ₁ - μ₂) = I_α(μ₁) - 2 I_α(μ₁, μ₂) + I_α(μ₂)` of their difference
(`TauCeti.rieszEnergyDiff α μ₁ μ₂`) is nonnegative, where `n = finrank ℝ E`. -/
theorem rieszEnergyDiff_nonneg {α : ℝ} (hα : 0 < α) (hαn : α < finrank ℝ E)
    {μ₁ μ₂ : Measure E} [SFinite μ₁] [SFinite μ₂] (h₁ : energy ((finrank ℝ E : ℝ) - α) μ₁ ≠ ∞)
    (h₂ : energy ((finrank ℝ E : ℝ) - α) μ₂ ≠ ∞) :
    0 ≤ rieszEnergyDiff α μ₁ μ₂ := by
  rw [rieszEnergyDiff_eq_integral_sq hα hαn h₁ h₂]
  exact mul_nonneg (div_nonneg (sq_nonneg _) (rieszPotentialConst_pos hα hαn).le)
    (integral_nonneg fun _ ↦ sq_nonneg _)

end TauCeti

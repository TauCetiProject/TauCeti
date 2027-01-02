/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import TauCeti.MeasureTheory.Integral.RieszPotential.Composition
public import TauCeti.MeasureTheory.Integral.RieszPotential.Energy

import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.MeanInequalities

/-!
# Riesz energy as the square of a potential, and its positivity

Let `E` be a real inner product space of finite dimension `n`, let `0 < α < n`, and write
`U^μ_α(x) = ∫ ‖x - y‖ ^ (α - n) dμ(y)` for the Riesz potential of a positive measure `μ`. The
composition formula for Riesz kernels turns the mutual energy of two measures into the pairing
of potentials of lower order: for `α, β > 0` with `α + β < n`,

`∫ U^μ_α(z) U^ν_β(z) dz = A(n, α + β) / (A(n, α) A(n, β)) I_{α+β}(μ, ν)`.

For equal orders the energy is therefore a squared `L²` norm. If `μ₁` and `μ₂` have finite energy
of order `α`, then their potentials of order `α/2` lie in `L²`, the mutual energy `I_α(μ₁, μ₂)` is
finite, and

`I_α(μ₁ - μ₂) = A(n, α/2) ^ 2 / A(n, α) ∫ (U^{μ₁}_{α/2}(z) - U^{μ₂}_{α/2}(z)) ^ 2 dz ≥ 0`.

The energy of the difference vanishes exactly when the potentials of order `α/2` agree almost
everywhere. The measures are only assumed s-finite; this covers every locally finite measure on
`E`.

## Main declarations

* `TauCeti.lintegral_rieszPotential_mul_rieszPotential`: the pairing of two potentials is a
  mutual energy.
* `TauCeti.rieszMutualEnergy_sq_le`: the Cauchy–Schwarz inequality for mutual energies.
* `TauCeti.rieszMutualEnergy_ne_top`: measures of finite energy have finite mutual energy.
* `TauCeti.memLp_two_toReal_rieszPotential_half`: the potential of order `α/2` of a measure of
  finite energy of order `α` is square integrable.
* `TauCeti.rieszEnergyDiff_eq_integral_sq`: the energy of a difference as the square of a potential.
* `TauCeti.rieszEnergyDiff_nonneg`, `TauCeti.rieszEnergyDiff_eq_zero_iff_ae_eq`: positivity of the
  energy, with its equality case in terms of potentials.
* `TauCeti.sqrt_rieszEnergyDiff_eq_mul_norm_sub`: the square root of the energy of a difference as
  an `L²` distance between potentials.
* `TauCeti.sqrt_rieszEnergyDiff_le_add`: the triangle inequality for the square root of the energy.

## References

* N. S. Landkof, *Foundations of Modern Potential Theory*, Chapter I, §4, Theorem 1.15, p. 79.
-/

public section

noncomputable section

open MeasureTheory Module
open scoped ENNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {α β : ℝ} {μ ν μ₁ μ₂ : Measure E}
  [SFinite μ] [SFinite ν] [SFinite μ₁] [SFinite μ₂]

/-- **The pairing of two Riesz potentials is a mutual energy**: for `α, β > 0` with `α + β < n`,

`∫ U^μ_α(z) U^ν_β(z) dz = A(n, α + β) / (A(n, α) A(n, β)) I_{α+β}(μ, ν)`,

where `n = finrank ℝ E` and `A(n, α)` is `TauCeti.rieszPotentialConst`. Both sides may be `∞`. -/
theorem lintegral_rieszPotential_mul_rieszPotential (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α + β < finrank ℝ E) :
    ∫⁻ z, rieszPotential μ α (fun _ : E ↦ (1 : ℝ)) z * rieszPotential ν β (fun _ : E ↦ (1 : ℝ)) z =
      ENNReal.ofReal (rieszPotentialConst (finrank ℝ E) (α + β) /
        (rieszPotentialConst (finrank ℝ E) α * rieszPotentialConst (finrank ℝ E) β)) *
        rieszMutualEnergy (α + β) μ ν := by
  have hU : Measurable (rieszPotential ν β fun _ : E ↦ (1 : ℝ)) :=
    measurable_rieszPotential aemeasurable_const
  rw [rieszMutualEnergy_eq_lintegral_rieszPotential,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  simp_rw [← rieszPotential_rieszPotential (μ := ν) (f := fun _ : E ↦ (1 : ℝ))
    aemeasurable_const hα hβ hαβ, rieszPotential_def volume, eNorm_eq_self]
  rw [lintegral_lintegral_swap (by fun_prop)]
  refine lintegral_congr fun z ↦ ?_
  rw [lintegral_mul_const _ (by fun_prop), rieszPotential_def μ]
  simp only [eNorm_one, mul_one, eNorm_sub_rev z]

/-- The pairing of two Riesz potentials as a Bochner integral: if the mutual energy of order
`α + β` is finite, then `∫ U^μ_α(z) U^ν_β(z) dz = A(n, α + β) / (A(n, α) A(n, β)) I_{α+β}(μ, ν)`. -/
theorem integral_toReal_rieszPotential_mul_rieszPotential (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α + β < finrank ℝ E) (h : rieszMutualEnergy (α + β) μ ν ≠ ∞) :
    ∫ z, (rieszPotential μ α (fun _ : E ↦ (1 : ℝ)) z).toReal *
        (rieszPotential ν β (fun _ : E ↦ (1 : ℝ)) z).toReal =
      rieszPotentialConst (finrank ℝ E) (α + β) /
        (rieszPotentialConst (finrank ℝ E) α * rieszPotentialConst (finrank ℝ E) β) *
        (rieszMutualEnergy (α + β) μ ν).toReal := by
  have hm : Measurable fun z ↦ rieszPotential μ α (fun _ : E ↦ (1 : ℝ)) z *
      rieszPotential ν β (fun _ : E ↦ (1 : ℝ)) z :=
    (measurable_rieszPotential aemeasurable_const).mul
      (measurable_rieszPotential aemeasurable_const)
  have key := lintegral_rieszPotential_mul_rieszPotential (μ := μ) (ν := ν) hα hβ hαβ
  simp_rw [← ENNReal.toReal_mul]
  rw [integral_toReal hm.aemeasurable (ae_lt_top hm (by rw [key]; finiteness)), key,
    ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (rieszPotentialConst_add_div_mul_pos hα hβ hαβ).le]

/-- The pairing formula for two potentials of the same order `α/2`. -/
private theorem lintegral_rieszPotential_half_mul (hα : 0 < α) (hαn : α < finrank ℝ E) :
    ∫⁻ z, rieszPotential μ (α / 2) (fun _ : E ↦ (1 : ℝ)) z *
        rieszPotential ν (α / 2) (fun _ : E ↦ (1 : ℝ)) z =
      ENNReal.ofReal (rieszPotentialConst (finrank ℝ E) α /
        (rieszPotentialConst (finrank ℝ E) (α / 2) * rieszPotentialConst (finrank ℝ E) (α / 2))) *
        rieszMutualEnergy α μ ν := by
  simpa only [add_halves] using lintegral_rieszPotential_mul_rieszPotential (μ := μ) (ν := ν)
    (half_pos hα) (half_pos hα) (by rwa [add_halves])

/-- **The Cauchy–Schwarz inequality for mutual Riesz energies**:
`I_α(μ, ν) ^ 2 ≤ I_α(μ) I_α(ν)` for `0 < α < n`. -/
theorem rieszMutualEnergy_sq_le (hα : 0 < α) (hαn : α < finrank ℝ E) :
    rieszMutualEnergy α μ ν ^ 2 ≤
      energy ((finrank ℝ E : ℝ) - α) μ * energy ((finrank ℝ E : ℝ) - α) ν := by
  have hm (ρ : Measure E) :
      AEMeasurable (fun z ↦ rieszPotential ρ (α / 2) (fun _ : E ↦ (1 : ℝ)) z ^ 2) :=
    ((measurable_rieszPotential aemeasurable_const).pow_const 2).aemeasurable
  have h := sq_lintegral_le (hm μ) (hm ν) (ae_of_all _ fun z ↦ (mul_pow _ _ 2).le)
  simp only [sq, lintegral_rieszPotential_half_mul hα hαn, rieszMutualEnergy_self] at h
  set C := ENNReal.ofReal (rieszPotentialConst (finrank ℝ E) α /
    (rieszPotentialConst (finrank ℝ E) (α / 2) * rieszPotentialConst (finrank ℝ E) (α / 2)))
  have hC : C ≠ 0 := by
    have hpos := rieszPotentialConst_add_div_mul_pos (half_pos hα) (half_pos hα)
      (by rwa [add_halves])
    rw [add_halves] at hpos
    exact (ENNReal.ofReal_pos.2 hpos).ne'
  have hC' : C ≠ ∞ := ENNReal.ofReal_ne_top
  rw [mul_mul_mul_comm, mul_mul_mul_comm C (energy _ μ)] at h
  rw [sq]
  exact (ENNReal.mul_le_mul_iff_right (mul_ne_zero hC hC) (ENNReal.mul_ne_top hC' hC')).1 h

/-- Two measures of finite Riesz energy of order `α`, `0 < α < n`, have finite mutual energy. -/
theorem rieszMutualEnergy_ne_top (hα : 0 < α) (hαn : α < finrank ℝ E)
    (h₁ : energy ((finrank ℝ E : ℝ) - α) μ₁ ≠ ∞) (h₂ : energy ((finrank ℝ E : ℝ) - α) μ₂ ≠ ∞) :
    rieszMutualEnergy α μ₁ μ₂ ≠ ∞ := by
  have h := ne_top_of_le_ne_top (ENNReal.mul_ne_top h₁ h₂)
    (rieszMutualEnergy_sq_le (μ := μ₁) (ν := μ₂) hα hαn)
  simpa using h

/-- For `0 < α < n`, adding a common measure `ν` to both arguments does not change the energy of
their difference, when `μ₁`, `μ₂` and `ν` have finite energy. -/
theorem rieszEnergyDiff_add_right_cancel_of_energy_ne_top (hα : 0 < α) (hαn : α < finrank ℝ E)
    (h₁ : energy ((finrank ℝ E : ℝ) - α) μ₁ ≠ ∞) (h₂ : energy ((finrank ℝ E : ℝ) - α) μ₂ ≠ ∞)
    (hν : energy ((finrank ℝ E : ℝ) - α) ν ≠ ∞) :
    rieszEnergyDiff α (μ₁ + ν) (μ₂ + ν) = rieszEnergyDiff α μ₁ μ₂ := by
  apply rieszEnergyDiff_add_right_cancel <;> apply rieszMutualEnergy_ne_top hα hαn <;> assumption

/-- If `μ` has finite Riesz energy of order `α`, `0 < α < n`, then its potential of order `α/2` is
finite almost everywhere. -/
theorem ae_rieszPotential_half_lt_top (hα : 0 < α) (hαn : α < finrank ℝ E)
    (h : energy ((finrank ℝ E : ℝ) - α) μ ≠ ∞) :
    ∀ᵐ z, rieszPotential μ (α / 2) (fun _ : E ↦ (1 : ℝ)) z < ∞ := by
  have hm : Measurable (rieszPotential μ (α / 2) fun _ : E ↦ (1 : ℝ)) :=
    measurable_rieszPotential aemeasurable_const
  have hfin := lintegral_rieszPotential_half_mul (μ := μ) (ν := μ) hα hαn
  rw [rieszMutualEnergy_self] at hfin
  filter_upwards [ae_lt_top (hm.mul hm) (by simp only [Pi.mul_apply]; rw [hfin]; finiteness)]
    with z hz
  by_contra htop
  simp [not_lt_top_iff.1 htop] at hz

/-- If `μ` has finite Riesz energy of order `α`, `0 < α < n`, then its potential of order `α/2` is
square integrable. -/
theorem memLp_two_toReal_rieszPotential_half (hα : 0 < α) (hαn : α < finrank ℝ E)
    (h : energy ((finrank ℝ E : ℝ) - α) μ ≠ ∞) :
    MemLp (fun z ↦ (rieszPotential μ (α / 2) (fun _ : E ↦ (1 : ℝ)) z).toReal) 2 volume := by
  have hm : Measurable (rieszPotential μ (α / 2) fun _ : E ↦ (1 : ℝ)) :=
    measurable_rieszPotential aemeasurable_const
  rw [memLp_two_iff_integrable_sq hm.ennreal_toReal.aestronglyMeasurable]
  simp only [sq, ← ENNReal.toReal_mul]
  refine integrable_toReal_of_lintegral_ne_top (hm.mul hm).aemeasurable ?_
  rw [lintegral_rieszPotential_half_mul hα hαn, rieszMutualEnergy_self]
  finiteness

/-- **The energy of a difference is the square of a potential** (Landkof, Theorem 1.15, p. 79): if
`μ₁` and `μ₂` have finite Riesz energy of order `α`, `0 < α < n`, then

`I_α(μ₁ - μ₂) = A(n, α/2) ^ 2 / A(n, α) ∫ (U^{μ₁}_{α/2}(z) - U^{μ₂}_{α/2}(z)) ^ 2 dz`,

where `n = finrank ℝ E` and `A(n, α)` is `TauCeti.rieszPotentialConst`. -/
theorem rieszEnergyDiff_eq_integral_sq (hα : 0 < α) (hαn : α < finrank ℝ E)
    (h₁ : energy ((finrank ℝ E : ℝ) - α) μ₁ ≠ ∞) (h₂ : energy ((finrank ℝ E : ℝ) - α) μ₂ ≠ ∞) :
    rieszEnergyDiff α μ₁ μ₂ =
      rieszPotentialConst (finrank ℝ E) (α / 2) ^ 2 / rieszPotentialConst (finrank ℝ E) α *
        ∫ z, ((rieszPotential μ₁ (α / 2) (fun _ : E ↦ (1 : ℝ)) z).toReal -
          (rieszPotential μ₂ (α / 2) (fun _ : E ↦ (1 : ℝ)) z).toReal) ^ 2 := by
  have hpair {μ ν : Measure E} [SFinite μ] [SFinite ν]
      (hμ : energy ((finrank ℝ E : ℝ) - α) μ ≠ ∞) (hν : energy ((finrank ℝ E : ℝ) - α) ν ≠ ∞) :=
    integral_toReal_rieszPotential_mul_rieszPotential (μ := μ) (ν := ν) (half_pos hα) (half_pos hα)
      (by rwa [add_halves]) (by rw [add_halves]; exact rieszMutualEnergy_ne_top hα hαn hμ hν)
  simp only [add_halves] at hpair
  set U₁ : E → ℝ := fun z ↦ (rieszPotential μ₁ (α / 2) (fun _ : E ↦ (1 : ℝ)) z).toReal
  set U₂ : E → ℝ := fun z ↦ (rieszPotential μ₂ (α / 2) (fun _ : E ↦ (1 : ℝ)) z).toReal
  have hL₁ : MemLp U₁ 2 volume := memLp_two_toReal_rieszPotential_half hα hαn h₁
  have hL₂ : MemLp U₂ 2 volume := memLp_two_toReal_rieszPotential_half hα hαn h₂
  -- Expand the square into the three pairings of the two potentials.
  have hexp := hL₁.integral_add_sq hL₂.neg
  simp only [Pi.neg_apply, ← sub_eq_add_neg, neg_sq, mul_neg, integral_neg] at hexp
  simp only [sq (U₁ _), sq (U₂ _)] at hexp
  rw [hexp, hpair h₁ h₁, hpair h₁ h₂, hpair h₂ h₂, rieszEnergyDiff_def]
  have hA := (rieszPotentialConst_pos hα hαn).ne'
  have hA' := (rieszPotentialConst_pos (half_pos hα) ((half_lt_self hα).trans hαn)).ne'
  field_simp
  ring

/-- **Positivity of the Riesz energy** (Landkof, Theorem 1.15, p. 79): for `0 < α < n`, the energy
of the difference of two measures of finite energy is nonnegative. -/
theorem rieszEnergyDiff_nonneg (hα : 0 < α) (hαn : α < finrank ℝ E)
    (h₁ : energy ((finrank ℝ E : ℝ) - α) μ₁ ≠ ∞) (h₂ : energy ((finrank ℝ E : ℝ) - α) μ₂ ≠ ∞) :
    0 ≤ rieszEnergyDiff α μ₁ μ₂ := by
  rw [rieszEnergyDiff_eq_integral_sq hα hαn h₁ h₂]
  exact mul_nonneg (div_nonneg (sq_nonneg _) (rieszPotentialConst_pos hα hαn).le)
    (integral_nonneg fun _ ↦ sq_nonneg _)

/-- For `0 < α < n`, the energy of the difference of two measures of finite energy vanishes exactly
when their potentials of order `α/2` agree almost everywhere. -/
theorem rieszEnergyDiff_eq_zero_iff_ae_eq (hα : 0 < α) (hαn : α < finrank ℝ E)
    (h₁ : energy ((finrank ℝ E : ℝ) - α) μ₁ ≠ ∞) (h₂ : energy ((finrank ℝ E : ℝ) - α) μ₂ ≠ ∞) :
    rieszEnergyDiff α μ₁ μ₂ = 0 ↔
      rieszPotential μ₁ (α / 2) (fun _ : E ↦ (1 : ℝ)) =ᵐ[volume]
        rieszPotential μ₂ (α / 2) (fun _ : E ↦ (1 : ℝ)) := by
  have hA := rieszPotentialConst_pos hα hαn
  have hA' := rieszPotentialConst_pos (half_pos hα) ((half_lt_self hα).trans hαn)
  have hint := ((memLp_two_toReal_rieszPotential_half hα hαn h₁).sub
    (memLp_two_toReal_rieszPotential_half hα hαn h₂)).integrable_sq
  simp only [Pi.sub_apply] at hint
  rw [rieszEnergyDiff_eq_integral_sq hα hαn h₁ h₂, mul_eq_zero_iff_left (by positivity),
    integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint]
  refine Filter.eventually_congr ?_
  filter_upwards [ae_rieszPotential_half_lt_top hα hαn h₁, ae_rieszPotential_half_lt_top hα hαn h₂]
    with z hz₁ hz₂
  simp [sub_eq_zero, ENNReal.toReal_eq_toReal_iff' hz₁.ne hz₂.ne]

/-- **The energy norm as an `L²` norm**: for `0 < α < n` and measures of finite energy,

`I_α(μ₁ - μ₂) ^ (1/2) = (A(n, α/2) ^ 2 / A(n, α)) ^ (1/2) ‖U^{μ₁}_{α/2} - U^{μ₂}_{α/2}‖`,

where the norm is that of `L²`, `n = finrank ℝ E` and `A(n, α)` is `TauCeti.rieszPotentialConst`.
Convergence and Cauchy estimates in energy thus transfer to `L²`. -/
theorem sqrt_rieszEnergyDiff_eq_mul_norm_sub (hα : 0 < α) (hαn : α < finrank ℝ E)
    (h₁ : energy ((finrank ℝ E : ℝ) - α) μ₁ ≠ ∞) (h₂ : energy ((finrank ℝ E : ℝ) - α) μ₂ ≠ ∞) :
    √(rieszEnergyDiff α μ₁ μ₂) =
      √(rieszPotentialConst (finrank ℝ E) (α / 2) ^ 2 / rieszPotentialConst (finrank ℝ E) α) *
        ‖(memLp_two_toReal_rieszPotential_half hα hαn h₁).toLp _ -
          (memLp_two_toReal_rieszPotential_half hα hαn h₂).toLp _‖ := by
  rw [rieszEnergyDiff_eq_integral_sq hα hαn h₁ h₂,
    Real.sqrt_mul (div_nonneg (sq_nonneg _) (rieszPotentialConst_pos hα hαn).le),
    ← MemLp.toLp_sub, Lp.norm_toLp, MemLp.eLpNorm_two_eq_ofReal_sqrt_integral
      ((memLp_two_toReal_rieszPotential_half hα hαn h₁).sub
        (memLp_two_toReal_rieszPotential_half hα hαn h₂)), ENNReal.toReal_ofReal (by positivity)]
  simp

omit [SFinite μ₁] [SFinite μ₂] in
/-- **The triangle inequality for the energy norm**: for `0 < α < n` and measures of finite energy,
`I_α(μ₁ - μ₃) ^ (1/2) ≤ I_α(μ₁ - μ₂) ^ (1/2) + I_α(μ₂ - μ₃) ^ (1/2)`. -/
theorem sqrt_rieszEnergyDiff_le_add {μ₃ : Measure E} (hα : 0 < α) (hαn : α < finrank ℝ E)
    (h₁ : energy ((finrank ℝ E : ℝ) - α) μ₁ ≠ ∞)
    (h₂ : energy ((finrank ℝ E : ℝ) - α) μ₂ ≠ ∞) (h₃ : energy ((finrank ℝ E : ℝ) - α) μ₃ ≠ ∞) :
    √(rieszEnergyDiff α μ₁ μ₃) ≤ √(rieszEnergyDiff α μ₁ μ₂) + √(rieszEnergyDiff α μ₂ μ₃) := by
  have := isLocallyFiniteMeasure_of_energy_ne_top (sub_nonneg.2 hαn.le) h₁
  have := isLocallyFiniteMeasure_of_energy_ne_top (sub_nonneg.2 hαn.le) h₂
  have := isLocallyFiniteMeasure_of_energy_ne_top (sub_nonneg.2 hαn.le) h₃
  rw [sqrt_rieszEnergyDiff_eq_mul_norm_sub hα hαn h₁ h₃,
    sqrt_rieszEnergyDiff_eq_mul_norm_sub hα hαn h₁ h₂,
    sqrt_rieszEnergyDiff_eq_mul_norm_sub hα hαn h₂ h₃, ← mul_add]
  gcongr
  exact norm_sub_le_norm_sub_add_norm_sub _ _ _

end TauCeti

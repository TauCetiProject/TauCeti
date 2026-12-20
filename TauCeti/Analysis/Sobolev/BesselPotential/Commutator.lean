/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.FunctionalSpaces.BesselPotentialSpace
public import TauCeti.Analysis.Sobolev.BesselPotential.Inclusion
public import TauCeti.Analysis.Sobolev.BesselPotential.Multiplication
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Convolution
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Distribution.TemperedDistribution.FourierMultiplier
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Distribution.TemperedDistribution.SmulLeft
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Difference

/-!
# The commutator of the Bessel potential with multiplication by a Schwartz function

Let `E` be a finite-dimensional real inner product space, `F` a complex Hilbert space and `φ` a
scalar Schwartz function. For every real `s`, the commutator

`[J^s, φ] = J^s ∘ φ - φ ∘ J^s`

of the Bessel potential `J^s` (Mathlib's `TemperedDistribution.besselPotential`, the Fourier
multiplier with symbol `⟨ξ⟩ ^ s`, `⟨ξ⟩ = (1 + ‖ξ‖ ^ 2) ^ (1 / 2)`) with multiplication by `φ` is of
order `s - 1`: it maps `H^{s-1}(E, F)` boundedly into `L²(E, F)`, with

`‖φ J^s u - J^s (φ u)‖_{L²} ≤ C_{s,φ} ‖u‖_{H^{s-1}}`,
`C_{s,φ} = |s| 2 ^ (|s - 1| / 2) ∫ ⟨ζ⟩ ^ (|s - 1| + 1) ‖𝓕 φ ζ‖ dζ`

(`TemperedDistribution.exists_smulLeftCLM_besselPotential_sub_eq_and_norm_le`). Since
multiplication by `φ` is bounded on `L²` by any bound `G` of `|φ|`, this gives the multiplication
estimate with leading coefficient `G`:

`‖φ u‖_{H^s} ≤ G ‖u‖_{H^s} + C_{s,φ} ‖u‖_{H^{s-1}}`

(`TemperedDistribution.exists_besselPotential_smulLeftCLM_eq_and_norm_le_add`,
`BesselPotentialSpace.norm_smulLeftCLM_apply_le_mul_add`). Unlike the bound
`2 ^ (|s| / 2) (∫ ⟨ζ⟩ ^ |s| ‖𝓕 φ ζ‖ dζ) ‖u‖_{H^s}` of
`BesselPotentialSpace.norm_smulLeftCLM_apply_le`, the coefficient of the top-order norm is the
supremum of `|φ|` itself, not a weighted `L¹` norm of `𝓕 φ`; only the lower-order term depends on
the derivatives of `φ`. This is what lets a small coefficient be absorbed in elliptic estimates on
small charts, the remaining lower-order term being absorbed by interpolation.

## The Fourier argument

On the Fourier side, multiplication by `φ` is convolution with `𝓕 φ`, and a Fourier multiplier
with symbol `g` multiplies by `g`; so for a Schwartz function `f`

`𝓕 (φ J f - J (φ f)) ξ = ∫ 𝓕 φ (ξ - y) (g y - g ξ) 𝓕 f y dy`

(`SchwartzMap.fourier_smulLeftCLM_fourierMultiplierCLM_sub_apply`, for any symbol `g` of temperate
growth). For `g = ⟨·⟩ ^ s` the difference of the symbols is one order lower than the symbols:

`|⟨ξ⟩ ^ s - ⟨y⟩ ^ s| ≤ |s| 2 ^ (|s - 1| / 2) ⟨y⟩ ^ (s - 1) ⟨ξ - y⟩ ^ (|s - 1| + 1)`

(`TauCeti.abs_one_add_norm_sq_rpow_sub_le`, the mean value theorem and Peetre's inequality). So the
integrand is dominated by the convolution of the integrable kernel
`|s| 2 ^ (|s - 1| / 2) ⟨·⟩ ^ (|s - 1| + 1) ‖𝓕 φ‖` with `⟨·⟩ ^ (s - 1) ‖𝓕 f‖`, and Schur's test
(`SchwartzMap.eLpNorm_rpow_smul_fourier_le_of_eq_integral`) bounds its `L²` norm
(`SchwartzMap.norm_toLp_smulLeftCLM_fourierMultiplierCLM_sub_le`). The estimate passes from
Schwartz functions to `H^{s-1}` by density
(`TemperedDistribution.exists_besselPotential_apply_eq_and_norm_le_of_norm_toLp_le`).

## Main declarations

* `SchwartzMap.fourier_smulLeftCLM_fourierMultiplierCLM_sub_apply`: the Fourier transform of the
  commutator of a Fourier multiplier with multiplication by a Schwartz function.
* `SchwartzMap.norm_toLp_smulLeftCLM_fourierMultiplierCLM_sub_le`: the commutator estimate for
  Schwartz functions.
* `TemperedDistribution.exists_smulLeftCLM_besselPotential_sub_eq_and_norm_le`: the commutator
  `φ J^s u - J^s (φ u)` of an element `u` of `H^{s-1}` lies in `L²`, with the bound above.
* `TemperedDistribution.exists_besselPotential_smulLeftCLM_eq_and_norm_le_add`,
  `BesselPotentialSpace.norm_smulLeftCLM_apply_le_mul_add`: the multiplication estimate
  `‖φ u‖_{H^s} ≤ G ‖u‖_{H^s} + C_{s,φ} ‖u‖_{H^{s-1}}` for `|φ| ≤ G`.

## References

* G. B. Folland, *Introduction to Partial Differential Equations*, 2nd ed., Princeton University
  Press, 1995, Chapter 6 (Sobolev spaces on `ℝⁿ`; the commutator of `Λ^s` with multiplication by a
  Schwartz function has order `s - 1`).
* M. E. Taylor, *Partial Differential Equations I*, 2nd ed., Springer, 2011, Chapter 4, §1.
-/

public section

noncomputable section

open MeasureTheory FourierTransform
open scoped ENNReal SchwartzMap BesselPotentialSpace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F]

namespace SchwartzMap

section NormedSpace

variable [NormedSpace ℂ F]

private theorem integrable_fourier_sub_smul_fourier (φ : 𝓢(E, ℂ)) (f : 𝓢(E, F)) (ξ : E) :
    Integrable (fun y ↦ 𝓕 φ (ξ - y) • 𝓕 f y) :=
  ((𝓕 φ).integrable.comp_sub_left ξ).smul_of_top_left ((𝓕 f).memLp ⊤ ENNReal.top_ne_zero)

/-- **The Fourier transform of a commutator with multiplication.** For a Fourier multiplier `J`
with symbol `g` of temperate growth and a scalar Schwartz function `φ`, the commutator
`φ J f - J (φ f)` has Fourier transform

`𝓕 (φ J f - J (φ f)) ξ = ∫ 𝓕 φ (ξ - y) (g y - g ξ) 𝓕 f y dy`. -/
theorem fourier_smulLeftCLM_fourierMultiplierCLM_sub_apply (φ : 𝓢(E, ℂ)) {g : E → ℂ}
    (hg : g.HasTemperateGrowth) (f : 𝓢(E, F)) (ξ : E) :
    𝓕 (smulLeftCLM F (φ : E → ℂ) (fourierMultiplierCLM F g f) -
        fourierMultiplierCLM F g (smulLeftCLM F (φ : E → ℂ) f)) ξ =
      ∫ y, 𝓕 φ (ξ - y) • ((g y - g ξ) • 𝓕 f y) := by
  by_cases hF : CompleteSpace F
  swap
  · simp [fourier_eq_zero_of_not_completeSpace hF]
  have hJ (v : 𝓢(E, F)) (x : E) : 𝓕 (fourierMultiplierCLM F g v) x = g x • 𝓕 v x := by
    rw [fourierMultiplierCLM_apply, fourier_fourierInv_eq, smulLeftCLM_apply_apply hg]
  have h := integral_sub
    (integrable_fourier_sub_smul_fourier φ (fourierMultiplierCLM F g f) ξ)
    ((integrable_fourier_sub_smul_fourier φ f ξ).smul (g ξ))
  simp only [Pi.smul_apply, integral_smul] at h
  rw [fourier_sub, sub_apply, fourier_smulLeftCLM_apply_eq_integral_sub, hJ,
    fourier_smulLeftCLM_apply_eq_integral_sub, ← h]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  simp only [hJ]
  module

/-- **The commutator of `J^s` with multiplication by `φ`, on the weighted Fourier side**, for
Schwartz functions:

`‖𝓕 (φ J^s f - J^s (φ f))‖_{L²} ≤ C_{s,φ} ‖⟨ξ⟩ ^ (s - 1) 𝓕 f‖_{L²}`

with `C_{s,φ} = |s| 2 ^ (|s - 1| / 2) ∫ ⟨ζ⟩ ^ (|s - 1| + 1) ‖𝓕 φ ζ‖ dζ`, where `J^s` is the Fourier
multiplier with symbol `⟨ξ⟩ ^ s`. The weight `⟨ξ⟩ ^ 0 = 1` on the left is that of `L² = H⁰`. -/
private theorem eLpNorm_fourier_smulLeftCLM_fourierMultiplierCLM_sub_le (s : ℝ) (φ : 𝓢(E, ℂ))
    (f : 𝓢(E, F)) :
    eLpNorm (fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ ((0 : ℝ) / 2) : ℝ) : ℂ) •
        𝓕 (smulLeftCLM F (φ : E → ℂ)
            (fourierMultiplierCLM F (fun x : E ↦ (((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) f) -
          fourierMultiplierCLM F (fun x : E ↦ (((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ) : ℂ))
            (smulLeftCLM F (φ : E → ℂ) f)) ξ) 2 volume ≤
      ENNReal.ofReal
          (|s| * 2 ^ (|s - 1| / 2) * ∫ ζ, (1 + ‖ζ‖ ^ 2) ^ ((|s - 1| + 1) / 2) * ‖𝓕 φ ζ‖) *
        eLpNorm (fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ ((s - 1) / 2) : ℝ) : ℂ) • 𝓕 f ξ) 2 volume := by
  by_cases hF : CompleteSpace F
  swap
  · simp [fourier_eq_zero_of_not_completeSpace hF]
  have hg : (fun x : E ↦ (((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)).HasTemperateGrowth := by fun_prop
  rw [← integral_const_mul]
  refine eLpNorm_rpow_smul_fourier_le_of_eq_integral
    (((𝓕 φ).integrable_one_add_norm_sq_rpow_mul_norm ((|s - 1| + 1) / 2)).const_mul _)
    (by fun_prop) (fun ζ ↦ by positivity)
    (fourier_smulLeftCLM_fourierMultiplierCLM_sub_apply φ hg f) fun ξ y ↦ ?_
  -- The difference of the symbols is one order lower: this is the gained derivative.
  have hd := TauCeti.abs_one_add_norm_sq_rpow_sub_le s ξ y
  rw [zero_div, Real.rpow_zero, one_mul, norm_smul, norm_smul, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
  calc ‖𝓕 φ (ξ - y)‖ * (|(1 + ‖ξ‖ ^ 2) ^ (s / 2) - (1 + ‖y‖ ^ 2) ^ (s / 2)| * ‖𝓕 f y‖)
      ≤ ‖𝓕 φ (ξ - y)‖ * ((|s| * 2 ^ (|s - 1| / 2) * (1 + ‖y‖ ^ 2) ^ ((s - 1) / 2) *
          (1 + ‖ξ - y‖ ^ 2) ^ ((|s - 1| + 1) / 2)) * ‖𝓕 f y‖) := by gcongr
    _ = _ := by ring

end NormedSpace

section InnerProductSpace

variable [InnerProductSpace ℂ F] [CompleteSpace F]

/-- **The commutator of the Bessel potential with multiplication by a Schwartz function**, for
Schwartz functions: for every real `s`,

`‖φ J^s f - J^s (φ f)‖_{L²} ≤ C_{s,φ} ‖J^{s-1} f‖_{L²}`,

where `J^r` is the Fourier multiplier with symbol `⟨ξ⟩ ^ r` and
`C_{s,φ} = |s| 2 ^ (|s - 1| / 2) ∫ ⟨ζ⟩ ^ (|s - 1| + 1) ‖𝓕 φ ζ‖ dζ`. -/
theorem norm_toLp_smulLeftCLM_fourierMultiplierCLM_sub_le (s : ℝ) (φ : 𝓢(E, ℂ))
    (f : 𝓢(E, F)) :
    ‖(smulLeftCLM F (φ : E → ℂ)
          (fourierMultiplierCLM F (fun x : E ↦ (((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) f) -
        fourierMultiplierCLM F (fun x : E ↦ (((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ) : ℂ))
          (smulLeftCLM F (φ : E → ℂ) f)).toLp 2‖ ≤
      (|s| * 2 ^ (|s - 1| / 2) * ∫ ζ, (1 + ‖ζ‖ ^ 2) ^ ((|s - 1| + 1) / 2) * ‖𝓕 φ ζ‖) *
        ‖(fourierMultiplierCLM F (fun x : E ↦ (((1 + ‖x‖ ^ 2) ^ ((s - 1) / 2) : ℝ) : ℂ))
          f).toLp 2‖ := by
  have h := norm_toLp_fourierMultiplierCLM_le_of_eLpNorm_le
    (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ by positivity))
    (eLpNorm_fourier_smulLeftCLM_fourierMultiplierCLM_sub_le s φ f)
  -- The weight `⟨ξ⟩ ^ 0 = 1` on the left is the identity multiplier.
  simpa only [zero_div, Real.rpow_zero, Complex.ofReal_one, fourierMultiplierCLM_const, one_smul,
    ContinuousLinearMap.id_apply] using h

end InnerProductSpace

end SchwartzMap

section InnerProductSpace

variable [InnerProductSpace ℂ F] [CompleteSpace F]

namespace TemperedDistribution

/-- **The commutator of the Bessel potential with multiplication by a Schwartz function** has
order `s - 1`, for every real `s`. If the tempered distribution `u` lies in `H^{s-1}`, with
`J^{s-1} u = v ∈ L²`, then `φ J^s u - J^s (φ u) = v'` for some `v' ∈ L²` with
`‖v'‖ ≤ C_{s,φ} ‖v‖`, where `C_{s,φ} = |s| 2 ^ (|s - 1| / 2) ∫ ⟨ζ⟩ ^ (|s - 1| + 1) ‖𝓕 φ ζ‖ dζ`. -/
theorem exists_smulLeftCLM_besselPotential_sub_eq_and_norm_le (s : ℝ) (φ : 𝓢(E, ℂ))
    {u : 𝓢'(E, F)} {v : Lp F 2 (volume : Measure E)} (hv : besselPotential E F (s - 1) u = v) :
    ∃ v' : Lp F 2 (volume : Measure E),
      smulLeftCLM F (φ : E → ℂ) (besselPotential E F s u) -
          besselPotential E F s (smulLeftCLM F (φ : E → ℂ) u) = v' ∧
        ‖v'‖ ≤ (|s| * 2 ^ (|s - 1| / 2) *
          ∫ ζ, (1 + ‖ζ‖ ^ 2) ^ ((|s - 1| + 1) / 2) * ‖𝓕 φ ζ‖) * ‖v‖ := by
  obtain ⟨v', hv', hle⟩ := exists_besselPotential_apply_eq_and_norm_le_of_norm_toLp_le (t := 0)
    (smulLeftCLM F (φ : E → ℂ) ∘L besselPotential E F s -
      besselPotential E F s ∘L smulLeftCLM F (φ : E → ℂ))
    (SchwartzMap.smulLeftCLM F (φ : E → ℂ) ∘L
        SchwartzMap.fourierMultiplierCLM F (fun x : E ↦ (((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) -
      SchwartzMap.fourierMultiplierCLM F (fun x : E ↦ (((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) ∘L
        SchwartzMap.smulLeftCLM F (φ : E → ℂ))
    (fun f ↦ by
      simp only [_root_.sub_apply, ContinuousLinearMap.comp_apply, map_sub,
        smulLeftCLM_toTemperedDistributionCLM_eq, besselPotential_toTemperedDistributionCLM_eq])
    (fun f ↦ by
      simpa only [zero_div, Real.rpow_zero, Complex.ofReal_one,
        SchwartzMap.fourierMultiplierCLM_const, one_smul, ContinuousLinearMap.id_apply,
        _root_.sub_apply, ContinuousLinearMap.comp_apply] using
        SchwartzMap.norm_toLp_smulLeftCLM_fourierMultiplierCLM_sub_le s φ f) hv
  refine ⟨v', ?_, hle⟩
  simpa only [besselPotential_zero, ContinuousLinearMap.id_apply, _root_.sub_apply,
    ContinuousLinearMap.comp_apply] using hv'

/-- **Multiplication by a Schwartz function on `H^s`, with leading coefficient `sup |φ|`.** Let
`|φ| ≤ G`. If the tempered distribution `u` lies in `H^s`, with `J^s u = v ∈ L²` and
`J^{s-1} u = w ∈ L²`, then `J^s (φ u) = v'` for some `v' ∈ L²` with

`‖v'‖ ≤ G ‖v‖ + C_{s,φ} ‖w‖`,

where `C_{s,φ} = |s| 2 ^ (|s - 1| / 2) ∫ ⟨ζ⟩ ^ (|s - 1| + 1) ‖𝓕 φ ζ‖ dζ`. That is,
`‖φ u‖_{H^s} ≤ G ‖u‖_{H^s} + C_{s,φ} ‖u‖_{H^{s-1}}`. -/
theorem exists_besselPotential_smulLeftCLM_eq_and_norm_le_add (s : ℝ) (φ : 𝓢(E, ℂ)) {G : ℝ}
    (hG : ∀ x, ‖φ x‖ ≤ G) {u : 𝓢'(E, F)} {v w : Lp F 2 (volume : Measure E)}
    (hv : besselPotential E F s u = v) (hw : besselPotential E F (s - 1) u = w) :
    ∃ v' : Lp F 2 (volume : Measure E),
      besselPotential E F s (smulLeftCLM F (φ : E → ℂ) u) = v' ∧
        ‖v'‖ ≤ G * ‖v‖ + (|s| * 2 ^ (|s - 1| / 2) *
          ∫ ζ, (1 + ‖ζ‖ ^ 2) ^ ((|s - 1| + 1) / 2) * ‖𝓕 φ ζ‖) * ‖w‖ := by
  -- `J^s (φ u) = φ (J^s u) - [φ, J^s] u`, with `φ (J^s u) = φ v` bounded by `G ‖v‖`.
  obtain ⟨a, ha, ha_le⟩ :=
    Lp.exists_smulLeftCLM_toTemperedDistribution_eq_and_norm_le (g := (φ : E → ℂ))
      (.of_forall hG) v
  obtain ⟨c, hc, hc_le⟩ := exists_smulLeftCLM_besselPotential_sub_eq_and_norm_le s φ hw
  refine ⟨a - c, ?_, (norm_sub_le a c).trans (add_le_add ha_le hc_le)⟩
  rw [Lp.toTemperedDistribution_sub, ← ha, ← hc, hv]
  abel

end TemperedDistribution

namespace BesselPotentialSpace

/-- **Multiplication by a Schwartz function on `H^s`, with leading coefficient `sup |φ|`.** For
`|φ| ≤ G` and every `u ∈ H^s(E, F)`,

`‖φ u‖_{H^s} ≤ G ‖u‖_{H^s} + C_{s,φ} ‖u‖_{H^{s-1}}`,

where `C_{s,φ} = |s| 2 ^ (|s - 1| / 2) ∫ ⟨ζ⟩ ^ (|s - 1| + 1) ‖𝓕 φ ζ‖ dζ` and `u` is read in
`H^{s-1}(E, F)` through the inclusion `H^s ⊆ H^{s-1}`. -/
theorem norm_smulLeftCLM_apply_le_mul_add (s : ℝ) (φ : 𝓢(E, ℂ)) {G : ℝ} (hG : ∀ x, ‖φ x‖ ≤ G)
    (u : H^{s, 2}(E, F)) :
    ‖smulLeftCLM s φ u‖ ≤ G * ‖u‖ + (|s| * 2 ^ (|s - 1| / 2) *
      ∫ ζ, (1 + ‖ζ‖ ^ 2) ^ ((|s - 1| + 1) / 2) * ‖𝓕 φ ζ‖) *
        ‖inclusion (sub_le_self s zero_le_one) u‖ := by
  have hw := (inclusion (sub_le_self s zero_le_one) u).bessel_toDistr_eq_toLp
  rw [toDistr_inclusion] at hw
  obtain ⟨v', hv', hle⟩ :=
    TemperedDistribution.exists_besselPotential_smulLeftCLM_eq_and_norm_le_add s φ hG
      u.bessel_toDistr_eq_toLp hw
  -- Both `v'` and the `L²` field of `φ u` are `J^s (φ u)`, so they agree.
  have h : (smulLeftCLM s φ u).toLp = v' := by
    refine Lp.toTemperedDistribution_injective ?_
    dsimp only
    rw [← (smulLeftCLM s φ u).bessel_toDistr_eq_toLp, toDistr_smulLeftCLM, hv']
  rw [← norm_toLp_eq, h, ← norm_toLp_eq u, ← norm_toLp_eq (inclusion _ u)]
  exact hle

end BesselPotentialSpace

end InnerProductSpace

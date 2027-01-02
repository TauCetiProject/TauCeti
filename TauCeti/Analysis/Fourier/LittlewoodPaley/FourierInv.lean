/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.LittlewoodPaley
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn
import TauCeti.Analysis.Fourier.L2Multiplier.SquareIntegrableSymbol

/-!
# Continuous representatives of Littlewood–Paley blocks

The inverse Fourier integral of a Littlewood–Paley block of a square-integrable function gives a
continuous representative. The supremum of these blocks, weighted by `2 ^ (-j (d - 2) / 2)`, is
the critical homogeneous Besov expression used in the refined Sobolev inequality.

## Main definitions

* `ContDiffBump.littlewoodPaleyFourierInv`: the continuous Littlewood–Paley block.
* `ContDiffBump.littlewoodPaleyBesovSup`: the supremum of the weighted blocks, which vanishes at
  zero, is absolutely homogeneous and is subadditive.
-/

public section

noncomputable section

open MeasureTheory FourierTransform Filter
open scoped ENNReal NNReal FourierTransform

namespace ContDiffBump

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- The continuous representative of the j-th homogeneous Littlewood–Paley block of a
square-integrable function, given by the inverse Fourier integral of its multiplied Fourier
transform. -/
def littlewoodPaleyFourierInv (φ : ContDiffBump (0 : V)) (j : ℤ)
    (f : Lp F 2 (volume : Measure V)) (x : V) : F :=
  𝓕⁻ (fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ) • (𝓕 f : Lp F 2 (volume : Measure V)) ξ) x

/-- Evaluate the continuous Littlewood–Paley block by its defining inverse Fourier integral. -/
theorem littlewoodPaleyFourierInv_apply (φ : ContDiffBump (0 : V)) (j : ℤ)
    (f : Lp F 2 (volume : Measure V)) (x : V) :
    littlewoodPaleyFourierInv φ j f x =
      𝓕⁻ (fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ) • (𝓕 f : Lp F 2 (volume : Measure V)) ξ) x :=
  (rfl)

/-- The Fourier transform of a square-integrable function, multiplied by a Littlewood–Paley
symbol, is integrable. -/
theorem integrable_littlewoodPaley_smul_fourier
    (φ : ContDiffBump (0 : V)) (j : ℤ)
    (f : Lp F 2 (volume : Measure V)) :
    Integrable (fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ) •
      (𝓕 f : Lp F 2 (volume : Measure V)) ξ) volume :=
  memLp_one_iff_integrable.1
    ((φ.memLp_ofReal_littlewoodPaley j 2 (by simp)).smul (r := 1) (Lp.memLp _))

/-- The Littlewood–Paley multiplier agrees almost everywhere with its continuous representative.
The multiplier symbol agrees almost everywhere with `fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)`. -/
theorem coeFn_fourierMultiplierCLM_ae_eq_littlewoodPaleyFourierInv
    (φ : ContDiffBump (0 : V)) (j : ℤ)
    {m : Lp ℂ ∞ (volume : Measure V)}
    (hm : m =ᵐ[volume] fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ))
    (f : Lp F 2 (volume : Measure V)) :
    Lp.fourierMultiplierCLM F m f =ᵐ[volume] littlewoodPaleyFourierInv φ j f :=
  Lp.coeFn_fourierMultiplierCLM_of_integrable hm
    (ContDiffBump.integrable_littlewoodPaley_smul_fourier φ j f)

/-- The inverse Fourier integral defining a Littlewood–Paley block is continuous. -/
@[fun_prop]
theorem continuous_littlewoodPaleyFourierInv (φ : ContDiffBump (0 : V)) (j : ℤ)
    (f : Lp F 2 (volume : Measure V)) :
    Continuous (littlewoodPaleyFourierInv φ j f) :=
  (ContDiffBump.integrable_littlewoodPaley_smul_fourier φ j f).continuous_fourierInv

/-- The continuous Littlewood–Paley blocks are additive in the function. -/
@[simp]
theorem littlewoodPaleyFourierInv_add (φ : ContDiffBump (0 : V)) (j : ℤ)
    (f g : Lp F 2 (volume : Measure V)) (x : V) :
    littlewoodPaleyFourierInv φ j (f + g) x =
      littlewoodPaleyFourierInv φ j f x + littlewoodPaleyFourierInv φ j g x := by
  let m : Lp ℂ ∞ (volume : Measure V) :=
    (φ.memLp_ofReal_littlewoodPaley j ∞ (by simp)).toLp _
  have hm : m =ᵐ[volume] fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ) := MemLp.coeFn_toLp _
  have hae : littlewoodPaleyFourierInv φ j (f + g) =ᵐ[volume]
      fun y ↦ littlewoodPaleyFourierInv φ j f y + littlewoodPaleyFourierInv φ j g y := by
    filter_upwards [coeFn_fourierMultiplierCLM_ae_eq_littlewoodPaleyFourierInv φ j hm (f + g),
      coeFn_fourierMultiplierCLM_ae_eq_littlewoodPaleyFourierInv φ j hm f,
      coeFn_fourierMultiplierCLM_ae_eq_littlewoodPaleyFourierInv φ j hm g,
      Lp.coeFn_add (Lp.fourierMultiplierCLM F m f) (Lp.fourierMultiplierCLM F m g)]
      with y h₁ h₂ h₃ h₄
    rw [← h₁, ← h₂, ← h₃, map_add, h₄, Pi.add_apply]
  exact congrFun (Measure.eq_of_ae_eq hae (continuous_littlewoodPaleyFourierInv φ j _)
    ((continuous_littlewoodPaleyFourierInv φ j f).add
      (continuous_littlewoodPaleyFourierInv φ j g))) x

/-- The continuous Littlewood–Paley blocks commute with complex scalar multiplication. -/
@[simp]
theorem littlewoodPaleyFourierInv_smul (φ : ContDiffBump (0 : V)) (j : ℤ) (c : ℂ)
    (f : Lp F 2 (volume : Measure V)) (x : V) :
    littlewoodPaleyFourierInv φ j (c • f) x = c • littlewoodPaleyFourierInv φ j f x := by
  let m : Lp ℂ ∞ (volume : Measure V) :=
    (φ.memLp_ofReal_littlewoodPaley j ∞ (by simp)).toLp _
  have hm : m =ᵐ[volume] fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ) := MemLp.coeFn_toLp _
  have hae : littlewoodPaleyFourierInv φ j (c • f) =ᵐ[volume]
      fun y ↦ c • littlewoodPaleyFourierInv φ j f y := by
    filter_upwards [coeFn_fourierMultiplierCLM_ae_eq_littlewoodPaleyFourierInv φ j hm (c • f),
      coeFn_fourierMultiplierCLM_ae_eq_littlewoodPaleyFourierInv φ j hm f,
      Lp.coeFn_smul c (Lp.fourierMultiplierCLM F m f)] with y h₁ h₂ h₃
    rw [← h₁, ← h₂, map_smul, h₃, Pi.smul_apply]
  exact congrFun (Measure.eq_of_ae_eq hae (continuous_littlewoodPaleyFourierInv φ j _)
    ((continuous_littlewoodPaleyFourierInv φ j f).const_smul c)) x

/-- The continuous Littlewood–Paley block of the zero input vanishes at every point. -/
@[simp]
theorem littlewoodPaleyFourierInv_zero (φ : ContDiffBump (0 : V)) (j : ℤ) (x : V) :
    littlewoodPaleyFourierInv φ j (0 : Lp F 2 (volume : Measure V)) x = 0 := by
  simpa using littlewoodPaleyFourierInv_smul φ j 0 (0 : Lp F 2 (volume : Measure V)) x

/-- The continuous Littlewood–Paley block is bounded pointwise by the essential supremum of the
corresponding Fourier multiplier.
The symbol agrees almost everywhere with `fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)`.
The bound is the essential supremum of the extended norm of the multiplier applied to `f`. -/
theorem eNorm_littlewoodPaleyFourierInv_le_eLpNorm_top (φ : ContDiffBump (0 : V)) (j : ℤ)
    {m : Lp ℂ ∞ (volume : Measure V)}
    (hm : m =ᵐ[volume] fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ))
    (f : Lp F 2 (volume : Measure V)) (x : V) :
    ‖littlewoodPaleyFourierInv φ j f x‖ₑ ≤
      eLpNorm (Lp.fourierMultiplierCLM F m f) ∞ volume := by
  rw [eLpNorm_congr_ae (coeFn_fourierMultiplierCLM_ae_eq_littlewoodPaleyFourierInv φ j hm f)]
  exact (continuous_littlewoodPaleyFourierInv φ j f).continuousAt.eNorm_le_eLpNorm_top

/-- The supremum over all scales and points of the continuous Littlewood–Paley blocks weighted by
`2 ^ (-j (d - 2) / 2)`, where `d` is the dimension. This is the expression for the homogeneous
Besov norm `\dot B^s_{∞,∞}` with `s = -(d - 2) / 2`. -/
def littlewoodPaleyBesovSup (φ : ContDiffBump (0 : V))
    (f : Lp F 2 (volume : Measure V)) : ℝ≥0∞ :=
  ⨆ (j : ℤ) (x : V), ENNReal.ofReal
    (((2 : ℝ) ^ j) ^ (-(((Module.finrank ℝ V : ℝ) - 2) / 2)) *
      ‖littlewoodPaleyFourierInv φ j f x‖)

/-- Unfold the Besov supremum as the extended supremum of the weighted pointwise block norms. -/
theorem littlewoodPaleyBesovSup_def (φ : ContDiffBump (0 : V))
    (f : Lp F 2 (volume : Measure V)) :
    littlewoodPaleyBesovSup φ f =
      ⨆ (j : ℤ) (x : V), ENNReal.ofReal
        (((2 : ℝ) ^ j) ^ (-(((Module.finrank ℝ V : ℝ) - 2) / 2)) *
          ‖littlewoodPaleyFourierInv φ j f x‖) :=
  (rfl)

/-- Each weighted continuous Littlewood–Paley block is bounded by the Besov supremum. -/
theorem le_littlewoodPaleyBesovSup (φ : ContDiffBump (0 : V))
    (f : Lp F 2 (volume : Measure V)) (j : ℤ) (x : V) :
    ENNReal.ofReal (((2 : ℝ) ^ j) ^ (-(((Module.finrank ℝ V : ℝ) - 2) / 2)) *
      ‖littlewoodPaleyFourierInv φ j f x‖) ≤ littlewoodPaleyBesovSup φ f := by
  rw [littlewoodPaleyBesovSup_def]
  exact le_iSup_of_le j (le_iSup (fun y : V ↦ ENNReal.ofReal
    (((2 : ℝ) ^ j) ^ (-(((Module.finrank ℝ V : ℝ) - 2) / 2)) *
      ‖littlewoodPaleyFourierInv φ j f y‖)) x)

/-- The Besov supremum is at most `c` if and only if every weighted continuous
Littlewood–Paley block is at most `c`. -/
theorem littlewoodPaleyBesovSup_le_iff (φ : ContDiffBump (0 : V))
    (f : Lp F 2 (volume : Measure V)) (c : ℝ≥0∞) :
    littlewoodPaleyBesovSup φ f ≤ c ↔
      ∀ (j : ℤ) (x : V), ENNReal.ofReal
        (((2 : ℝ) ^ j) ^ (-(((Module.finrank ℝ V : ℝ) - 2) / 2)) *
          ‖littlewoodPaleyFourierInv φ j f x‖) ≤ c := by
  simp only [littlewoodPaleyBesovSup_def, iSup_le_iff]

/-- The Besov supremum vanishes on the zero function. -/
@[simp]
theorem littlewoodPaleyBesovSup_zero (φ : ContDiffBump (0 : V)) :
    littlewoodPaleyBesovSup φ (0 : Lp F 2 (volume : Measure V)) = 0 := by
  simp [littlewoodPaleyBesovSup_def]

/-- The Besov supremum is absolutely homogeneous under complex scalar multiplication. -/
@[simp]
theorem littlewoodPaleyBesovSup_smul (φ : ContDiffBump (0 : V)) (c : ℂ)
    (f : Lp F 2 (volume : Measure V)) :
    littlewoodPaleyBesovSup φ (c • f) = ‖c‖ₑ * littlewoodPaleyBesovSup φ f := by
  simp only [littlewoodPaleyBesovSup_def, littlewoodPaleyFourierInv_smul, norm_smul,
    ENNReal.mul_iSup]
  refine iSup_congr fun j ↦ iSup_congr fun x ↦ ?_
  rw [mul_left_comm, ENNReal.ofReal_mul (norm_nonneg c), ofReal_norm]

/-- The Besov supremum is subadditive. -/
theorem littlewoodPaleyBesovSup_add_le (φ : ContDiffBump (0 : V))
    (f g : Lp F 2 (volume : Measure V)) :
    littlewoodPaleyBesovSup φ (f + g) ≤
      littlewoodPaleyBesovSup φ f + littlewoodPaleyBesovSup φ g := by
  refine (littlewoodPaleyBesovSup_le_iff φ _ _).2 fun j x ↦ ?_
  set w : ℝ := ((2 : ℝ) ^ j) ^ (-(((Module.finrank ℝ V : ℝ) - 2) / 2))
  have hw : 0 ≤ w := by positivity
  have hle : w * ‖littlewoodPaleyFourierInv φ j (f + g) x‖ ≤
      w * ‖littlewoodPaleyFourierInv φ j f x‖ +
        w * ‖littlewoodPaleyFourierInv φ j g x‖ := by
    rw [littlewoodPaleyFourierInv_add, ← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) hw
  refine (ENNReal.ofReal_le_ofReal hle).trans ?_
  rw [ENNReal.ofReal_add (mul_nonneg hw (norm_nonneg _)) (mul_nonneg hw (norm_nonneg _))]
  exact add_le_add (le_littlewoodPaleyBesovSup φ f j x) (le_littlewoodPaleyBesovSup φ g j x)

end ContDiffBump

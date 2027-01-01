/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.FourierMultiplier
public import Mathlib.Analysis.Distribution.Support
public import TauCeti.Analysis.Distribution.SchwartzSpace.Dilation
import TauCeti.Analysis.Distribution.SchwartzSpace.BandLimited
import TauCeti.Analysis.Distribution.TemperedDistribution.Convolution
import TauCeti.Analysis.Distribution.TemperedDistribution.FourierMultiplier
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.ChangeOfVariables

/-!
# Fourier multipliers with dilated symbols near the edge of their spectrum

Let `σ` be a Schwartz symbol supported in the closed ball of radius `R`, and let `c > 0`. The
Fourier multiplier with the dilated symbol `σ (c⁻¹ ·)` maps an `Lᵖ` function `f` to a function with
spectrum in the closed ball of radius `c R`. As `σ` is smooth, it is flat on the boundary sphere, so
the part of this function with frequencies close to the sphere is small: for `M : ℕ` and
`0 < t ≤ 1 / 2`,

`σ (c⁻¹ D) f = g + h`, with `‖g‖_p ≤ C P(σ) t ^ M ‖f‖_p` and
`supp 𝓕 h ⊆ {‖ξ‖ ≤ c R / (1 + t)}`,

where `C` depends only on `M` and `P(σ)` is the maximum of finitely many Schwartz seminorms of `σ`
(`TemperedDistribution.exists_fourierMultiplierCLM_dilate_eq_add_and_norm_le`). The bound does not
depend on `c`, `R` or `1 ≤ p ≤ ∞`, because the `L¹` norm of the kernel of a symbol does not change
under dilation. It applies uniformly to the low-frequency truncations of a bump function and to the
blocks of a dyadic family, whose rescaled symbols have bounded Schwartz seminorms.

The corresponding decomposition of the symbol is
`SchwartzMap.exists_eq_add_integral_norm_fourierInv_le_of_support_subset`.
-/

public section

noncomputable section

open MeasureTheory Metric Distribution FourierTransform
open scoped ENNReal Pointwise SchwartzMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

namespace TemperedDistribution

/-- **Fourier multipliers with dilated symbols near the edge of their spectrum.** Let `M` be a
natural number. There are `C ≥ 0` and a finite set `s` of Schwartz seminorms with the following
property. Let `σ` be a Schwartz symbol supported in the closed ball of radius `R`, let `c > 0`,
`1 ≤ p ≤ ∞`, `f ∈ Lᵖ` and `0 < t ≤ 1 / 2`. Then the Fourier multiplier with the dilated symbol
`σ (c⁻¹ ·)` maps `f` to a sum `g + h` of two `Lᵖ` functions, where `‖g‖_p ≤ C P(σ) t ^ M ‖f‖_p`,
with `P` the maximum of the seminorms in `s`, and the Fourier transform of `h` vanishes outside the
closed ball of radius `c R / (1 + t)`. -/
theorem exists_fourierMultiplierCLM_dilate_eq_add_and_norm_le (M : ℕ) :
    ∃ (C : ℝ) (s : Finset (ℕ × ℕ)), 0 ≤ C ∧ ∀ (σ : 𝓢(E, ℂ)) {R : ℝ},
      Function.support σ ⊆ closedBall 0 R → ∀ {c : ℝ} (hc : 0 < c) {p : ℝ≥0∞} [Fact (1 ≤ p)]
      (f : Lp F p (volume : Measure E)) (t : ℝ), 0 < t → t ≤ 1 / 2 →
      ∃ g h : Lp F p (volume : Measure E),
        fourierMultiplierCLM F (σ.dilate (inv_ne_zero hc.ne')) (f : 𝓢'(E, F)) =
          ((g + h : Lp F p (volume : Measure E)) : 𝓢'(E, F)) ∧
        ‖g‖ ≤ C * s.sup (schwartzSeminormFamily ℝ E ℂ) σ * t ^ M * ‖f‖ ∧
        IsVanishingOn (𝓕 (h : 𝓢'(E, F)) : 𝓢'(E, F)) (closedBall 0 (c * (R / (1 + t))))ᶜ := by
  obtain ⟨C, s, hC, hsplit⟩ :=
    SchwartzMap.exists_eq_add_integral_norm_fourierInv_le_of_support_subset (V := E) (H := ℂ) M
  refine ⟨C, s, hC, fun σ R hσ c hc p _ f t ht ht' ↦ ?_⟩
  obtain ⟨τ, ρ, hτρ, hτ, hρ⟩ := hsplit σ hσ t ht ht'
  have hm : c⁻¹ ≠ 0 := inv_ne_zero hc.ne'
  -- Rescale the decomposition of the symbol `σ` to the frequency `c`.
  obtain ⟨g, hg, hgn⟩ := exists_fourierMultiplierCLM_eq_and_norm_le (τ.dilate hm) f
  obtain ⟨h, hh, -⟩ := exists_fourierMultiplierCLM_eq_and_norm_le (ρ.dilate hm) f
  refine ⟨g, h, ?_, ?_, ?_⟩
  · have hsym : ⇑(σ.dilate hm) = ⇑(τ.dilate hm) + ⇑(ρ.dilate hm) := by
      ext ξ
      simp [hτρ, SchwartzMap.dilate_apply]
    rw [hsym, fourierMultiplierCLM_add (τ.dilate hm).hasTemperateGrowth
      (ρ.dilate hm).hasTemperateGrowth, add_apply, hg, hh, Lp.toTemperedDistribution_add]
  · rw [SchwartzMap.coe_dilate, TauCeti.integral_norm_fourierInv_comp_smul _ hm] at hgn
    exact hgn.trans (by gcongr)
  · have hρm : Function.support (ρ.dilate hm) ⊆ closedBall 0 (c * (R / (1 + t))) := by
      rw [SchwartzMap.support_dilate, inv_inv]
      refine (Set.smul_set_mono hρ).trans_eq ?_
      rw [smul_closedBall' hc.ne', smul_zero, Real.norm_of_nonneg hc.le]
    rw [← hh]
    refine isVanishingOn_fourier_fourierMultiplierCLM (fun ξ hξ ↦ ?_) _
    exact Function.notMem_support.1 fun h ↦ hξ (hρm h)

end TemperedDistribution

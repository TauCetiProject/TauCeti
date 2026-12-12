/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Basic
public import TauCeti.Analysis.PDE.HeatKernel.Semigroup
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import TauCeti.Analysis.PDE.HeatKernel.HomogeneousSobolev
import TauCeti.Analysis.PDE.HeatKernel.Smoothing
import TauCeti.MeasureTheory.Function.Lp.Basic

/-!
# The gradient of the heat flow of real functions

At a positive time `t` the heat flow `e^{tΔ} f` of a function `f ∈ Lᵖ(E; F)`, `1 ≤ p < ∞`, has a
weak gradient in `Lᵖ`. This file records that fact for values in a Banach space, and for `p = 2`
and values in a real Hilbert space it proves two quantitative statements with explicit constants,
using the Fourier transform. Here `‖∇u‖₂` is the `L²` norm of the pointwise
Hilbert–Schmidt norm of a weak derivative `∇u` on the whole space. It does not depend on the choice
of the weak derivative, which is unique almost everywhere.

* The smoothing estimate `‖∇e^{tΔ} f‖₂ ≤ (2et)^{-1/2} ‖f‖₂` for `t > 0`. The constant is the
  maximum of `ρ exp(-tρ²)` over `ρ ≥ 0` (`TauCeti.isGreatest_rpow_mul_exp_neg_mul_sq`).
* The energy identity `∫₀^∞ ‖∇e^{νtΔ} f‖₂² dt = ‖f‖₂² / (2ν)` for `ν > 0`, in dimension at least
  one. On the Fourier side it is `∫₀^∞ 4π²‖ξ‖² exp(-8π²ν‖ξ‖²t) dt = 1/(2ν)` for `ξ ≠ 0`.

Both follow from the corresponding statements for functions with values in a complex Hilbert space,
in terms of the homogeneous Sobolev seminorms `|f|_{\dot H^0}` and `|f|_{\dot H^1}`, applied to the
complexification of `f`. With `F = E` they apply to velocity fields.

## Main declarations

* `TauCeti.exists_hasWeakFDerivOn_heatSemigroup`: the weak gradient of `e^{tΔ} f`, in `Lᵖ`.
* `TauCeti.eLpNorm_hilbertSchmidtNorm_le_of_hasWeakFDerivOn_heatSemigroup`: the smoothing estimate.
* `TauCeti.lintegral_eLpNorm_hilbertSchmidtNorm_sq_eq_of_hasWeakFDerivOn_heatSemigroup`: the energy
  identity.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., Section 2.3 (the heat equation).
* T. Tao, *254A, Notes 1: Local well-posedness of the Navier–Stokes equations*, 2018 (the energy
  estimates for the heat equation).
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Real Set
open scoped ENNReal NNReal

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F]

/-- **The weak gradient of the heat flow.** At a positive time `t`, the heat flow `e^{tΔ} f` of
`f ∈ Lᵖ(E; F)`, `1 ≤ p < ∞`, has a weak derivative in `Lᵖ` on the whole space. -/
theorem exists_hasWeakFDerivOn_heatSemigroup [NormedSpace ℝ F] [CompleteSpace F] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : p ≠ ∞) {t : ℝ≥0} (ht : t ≠ 0) (f : Lp F p (volume : Measure E)) :
    ∃ D : E → E →L[ℝ] F, MemLp D p volume ∧
      HasWeakFDerivOn volume ⊤ (heatSemigroup hp t f) D := by
  obtain ⟨u, hu, hfu⟩ := exists_contDiff_ae_eq_heatSemigroup hp ht f
  have hu₁ : ContDiff ℝ 1 u := hu.of_le (by exact_mod_cast le_top)
  obtain ⟨C, -, hC⟩ :=
    exists_eLpNorm_iteratedFDeriv_le_of_ae_eq_heatSemigroup (E := E) (F := F) 1
  refine ⟨fderiv ℝ u, ?_, hu₁.contDiffOn.hasWeakFDerivOn_fderiv.congr_ae (by simpa using hfu.symm)⟩
  have hmeas : AEStronglyMeasurable (fderiv ℝ u) volume :=
    (hu₁.continuous_fderiv one_ne_zero).aestronglyMeasurable
  have hnorm : eLpNorm (fderiv ℝ u) p volume = eLpNorm (iteratedFDeriv ℝ 1 u) p volume :=
    eLpNorm_congr_norm_ae hmeas
      (hu₁.continuous_iteratedFDeriv le_rfl).aestronglyMeasurable
      (ae_of_all _ fun x ↦ (norm_iteratedFDeriv_one u).symm)
  exact (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le Fact.out).ne').2
    (hnorm.trans_lt ((hC hp ht f hu₁.continuous hfu).trans_lt (by finiteness)))

variable [InnerProductSpace ℝ F] [CompleteSpace F]

/-- For a weak derivative `D` of the heat flow `e^{tΔ} f` of `f ∈ L²(E; F)` at a positive time, the
`L²` norm of `x ↦ ‖D x‖_HS` is the seminorm `|e^{tΔ} f_ℂ|_{\dot H^1}`, where `f_ℂ` is the
complexification of `f`. -/
private theorem eHomogeneousSobolevNorm_heatSemigroup_one_eq {t : ℝ≥0} (ht : t ≠ 0)
    {f : Lp F 2 (volume : Measure E)} {D : E → E →L[ℝ] F}
    (hD : HasWeakFDerivOn volume ⊤ (heatSemigroup (p := 2) ENNReal.ofNat_ne_top t f) D) :
    eLpNorm (fun x ↦ (D x).hilbertSchmidtNorm) 2 volume =
      Lp.eHomogeneousSobolevNorm (heatSemigroup (p := 2) ENNReal.ofNat_ne_top t
        ((WithLp.complexificationOfRealₗᵢ F).compLpₗᵢ 2 volume f)) 1 := by
  obtain ⟨D', hD'₂, hD'⟩ := exists_hasWeakFDerivOn_heatSemigroup ENNReal.ofNat_ne_top ht f
  have hD₂ : MemLp D 2 volume := (memLp_congr_ae (by simpa using hD.ae_eq hD')).2 hD'₂
  rw [← hD.eHomogeneousSobolevNorm_one_eq_eLpNorm_hilbertSchmidtNorm hD₂]
  have h := compLpL_heatSemigroup (p := 2) ENNReal.ofNat_ne_top t
    (WithLp.complexificationOfRealₗᵢ F).toContinuousLinearMap f
  simp only [← LinearIsometry.toContinuousLinearMap_compLpₗᵢ,
    LinearIsometry.coe_toContinuousLinearMap] at h
  rw [h]

/-- **The gradient estimate for the heat flow on `L²`.** For `t > 0` and `f ∈ L²(E; F)`, with `F` a
real Hilbert space, every weak derivative `∇e^{tΔ} f` of the heat flow
satisfies `‖∇e^{tΔ} f‖₂ ≤ (2et)^{-1/2} ‖f‖₂`, with the pointwise Hilbert–Schmidt norm. -/
theorem eLpNorm_hilbertSchmidtNorm_le_of_hasWeakFDerivOn_heatSemigroup {t : ℝ≥0} (ht : t ≠ 0)
    {f : Lp F 2 (volume : Measure E)} {D : E → E →L[ℝ] F}
    (hD : HasWeakFDerivOn volume ⊤ (heatSemigroup (p := 2) ENNReal.ofNat_ne_top t f) D) :
    eLpNorm (fun x ↦ (D x).hilbertSchmidtNorm) 2 volume ≤
      ENNReal.ofReal ((2 * exp 1 * t) ^ (-(1 / 2) : ℝ)) * ‖f‖ₑ := by
  have h := eHomogeneousSobolevNorm_heatSemigroup_add_le le_rfl zero_le_one ht
    ((WithLp.complexificationOfRealₗᵢ F).compLpₗᵢ 2 volume f)
  rw [zero_add, ← eHomogeneousSobolevNorm_heatSemigroup_one_eq ht hD,
    Lp.eHomogeneousSobolevNorm_zero, LinearIsometry.eNorm_map, one_div, inv_rpow (by positivity),
    ← rpow_neg (by positivity)] at h
  exact h

/-- **The energy identity of the heat flow on `L²`.** Let `ν > 0` and `f ∈ L²(E; F)`, with `F` a
real Hilbert space and `E` of dimension at least one. If `D t` is a weak derivative of `e^{νtΔ} f`
for every `t > 0`, then `∫₀^∞ ‖D t‖₂² dt = ‖f‖₂² / (2ν)`, with the pointwise Hilbert–Schmidt
norm. -/
theorem lintegral_eLpNorm_hilbertSchmidtNorm_sq_eq_of_hasWeakFDerivOn_heatSemigroup [Nontrivial E]
    {ν : ℝ} (hν : 0 < ν) {f : Lp F 2 (volume : Measure E)} {D : ℝ → E → E →L[ℝ] F}
    (hD : ∀ t, 0 < t → HasWeakFDerivOn volume ⊤
      (heatSemigroup (p := 2) ENNReal.ofNat_ne_top (ν * t).toNNReal f) (D t)) :
    ∫⁻ t in Ioi 0, eLpNorm (fun x ↦ (D t x).hilbertSchmidtNorm) 2 volume ^ 2 =
      ENNReal.ofReal (2 * ν)⁻¹ * ‖f‖ₑ ^ 2 := by
  have h := lintegral_eHomogeneousSobolevNorm_heatSemigroup_sq_eq hν le_rfl
    ((WithLp.complexificationOfRealₗᵢ F).compLpₗᵢ 2 (volume : Measure E) f)
  rw [zero_add, Lp.eHomogeneousSobolevNorm_zero, LinearIsometry.eNorm_map] at h
  rw [← h]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  rw [eHomogeneousSobolevNorm_heatSemigroup_one_eq
    (Real.toNNReal_pos.2 (mul_pos hν ht)).ne' (hD t ht)]

end TauCeti

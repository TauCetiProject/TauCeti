/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.StochasticHeatEquation.MildSolution.Line

/-!
# Solutions of the stochastic heat equation with heat-kernel second moments

Let `κ > 0`. A mild solution of the stochastic heat equation `∂_t Z = (κ/2) ∂²_x Z + β Z ξ` on the
line, up to a time `T > 0`, that starts from a point mass `δ_{x₀}` cannot have bounded second
moments (`TauCeti.IsLineWalshMildSolution.not_hasSecondMomentBigO_one_of_dirac`). The class of
fields that takes the place of the fields with bounded second moments consists of the fields with

`E Z(r, y)² ≤ C p_r(y, x₀)²` for all `r ∈ (0, T]` and `y ∈ ℝ`

for some constant `C`, where `p_r(y, x₀) = (2πκr)^(-1/2) exp (-(y - x₀)² / (2κr))` is the heat
kernel. This file defines the class and shows that it controls the stochastic integral in the mild
equation: its integrand has finite mean energy, so that a solution from `δ_{x₀}` in the class has
the mean `p_r(y, x₀)`, and its second moment is `p_r(y, x₀)²` plus `β²` times the mean energy. In
particular `C ≥ 1` for every solution, and `C = 1` is attained for `β = 0`, by the heat kernel.

## Main definitions

* `TauCeti.HasHeatKernelSecondMoment κ P T x₀ Z`: the second moments of the field `Z` are at most a
  constant times the squared heat kernel from `x₀`, up to the time `T`.

## Main results

* `TauCeti.HasHeatKernelSecondMoment.add`, `TauCeti.HasHeatKernelSecondMoment.const_smul`: the
  class is closed under sums and multiples.
* `TauCeti.HasHeatKernelSecondMoment.lintegral_fieldEnergy_duhamelField_ne_top`: the integrand of
  the stochastic integral has finite mean energy.
* `TauCeti.IsLineWalshMildSolution.integral_eq_heatKernel`,
  `TauCeti.IsLineWalshMildSolution.lintegral_enorm_sq_eq_heatKernel`: the mean and the second
  moment of a solution from a point mass in the class.

## References

* T. Alberts, K. Khanin, J. Quastel, *The continuum directed random polymer*, J. Stat. Phys. 154
  (2014), arXiv:1202.4403, (18), for `κ = T = 1`.
-/

public section

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal NNReal

namespace TauCeti

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {κ β t₀ : ℝ} {W : Lp ℝ 2 ((volume : Measure ℝ).prod (volume : Measure ℝ)) → Ω → ℝ}
  {r T : ℝ≥0} {x x₀ : ℝ} {Z Z' : ℝ≥0 → ℝ → Ω → ℝ}

/-- The second moments of the random field `Z` are **bounded by the squared heat kernel** from the
point `x₀` up to the time `T`: for some constant `C`, `E Z(r, y)² ≤ C p_r(y, x₀)²` for all
`r ∈ (0, T]` and `y ∈ ℝ`, where `p` is the kernel of `∂_t = (κ/2) ∂²_x`. This is
`TauCeti.HasSecondMomentBigO` for the squared heat kernel as the weight. -/
def HasHeatKernelSecondMoment (κ : ℝ) (P : Measure Ω) (T : ℝ≥0) (x₀ : ℝ) (Z : ℝ≥0 → ℝ → Ω → ℝ) :
    Prop :=
  HasSecondMomentBigO P T univ (fun r y ↦ ‖heatKernel (κ * r / 2) (y - x₀)‖ₑ ^ 2) Z

/-- The class is `TauCeti.HasSecondMomentBigO` on the whole line, with the squared heat kernel as
the weight. -/
theorem hasHeatKernelSecondMoment_iff_hasSecondMomentBigO : HasHeatKernelSecondMoment κ P T x₀ Z ↔
    HasSecondMomentBigO P T univ (fun r y ↦ ‖heatKernel (κ * r / 2) (y - x₀)‖ₑ ^ 2) Z :=
  (Iff.rfl)

/-- The defining bound. -/
theorem hasHeatKernelSecondMoment_iff : HasHeatKernelSecondMoment κ P T x₀ Z ↔
    ∃ C : ℝ≥0, ∀ r ∈ Ioc 0 T, ∀ y,
      ∫⁻ ω, ‖Z r y ω‖ₑ ^ 2 ∂P ≤ C * ‖heatKernel (κ * r / 2) (y - x₀)‖ₑ ^ 2 := by
  simp only [hasHeatKernelSecondMoment_iff_hasSecondMomentBigO, hasSecondMomentBigO_iff, mem_univ,
    true_imp_iff]

/-- The heat kernel itself, as a deterministic field, is in the class. -/
theorem hasHeatKernelSecondMoment_heatKernel [IsFiniteMeasure P] (κ : ℝ) (T : ℝ≥0) (x₀ : ℝ) :
    HasHeatKernelSecondMoment κ P T x₀ fun r y _ ↦ heatKernel (κ * r / 2) (y - x₀) :=
  hasHeatKernelSecondMoment_iff.2 ⟨(P univ).toNNReal, fun r _ y ↦ by simp [mul_comm]⟩

namespace HasHeatKernelSecondMoment

/-- The bound up to the time `T` holds up to every earlier time. -/
theorem mono (h : HasHeatKernelSecondMoment κ P T x₀ Z) {S : ℝ≥0} (hS : S ≤ T) :
    HasHeatKernelSecondMoment κ P S x₀ Z :=
  hasHeatKernelSecondMoment_iff_hasSecondMomentBigO.2 <|
    (hasHeatKernelSecondMoment_iff_hasSecondMomentBigO.1 h).mono hS Subset.rfl

/-- The class only depends on the values of the field at each time and point up to null events. -/
theorem congr (h : HasHeatKernelSecondMoment κ P T x₀ Z)
    (hZ : ∀ r ∈ Ioc 0 T, ∀ y, Z r y =ᵐ[P] Z' r y) : HasHeatKernelSecondMoment κ P T x₀ Z' :=
  hasHeatKernelSecondMoment_iff_hasSecondMomentBigO.2 <|
    (hasHeatKernelSecondMoment_iff_hasSecondMomentBigO.1 h).congr fun r hr y _ ↦ hZ r hr y

/-- Multiples of a field in the class are in the class. -/
theorem const_smul (h : HasHeatKernelSecondMoment κ P T x₀ Z) (c : ℝ) :
    HasHeatKernelSecondMoment κ P T x₀ (c • Z) :=
  hasHeatKernelSecondMoment_iff_hasSecondMomentBigO.2 <|
    (hasHeatKernelSecondMoment_iff_hasSecondMomentBigO.1 h).const_smul c

/-- Sums of two fields in the class are in the class. -/
theorem add (h : HasHeatKernelSecondMoment κ P T x₀ Z) (h' : HasHeatKernelSecondMoment κ P T x₀ Z')
    (hZ : ∀ r ∈ Ioc 0 T, ∀ y, AEMeasurable (Z r y) P) :
    HasHeatKernelSecondMoment κ P T x₀ (Z + Z') :=
  hasHeatKernelSecondMoment_iff_hasSecondMomentBigO.2 <|
    (hasHeatKernelSecondMoment_iff_hasSecondMomentBigO.1 h).add
      (hasHeatKernelSecondMoment_iff_hasSecondMomentBigO.1 h') fun r hr y _ ↦ hZ r hr y

/-- **The mean energy of the integrand.** For a field in the class, the integrand of the stochastic
integral in the heat equation on the line has finite mean energy. -/
theorem lintegral_fieldEnergy_duhamelField_ne_top [SFinite P]
    (h : HasHeatKernelSecondMoment κ P T x₀ Z)
    (hZ : AEMeasurable (fun p : (ℝ≥0 × Ω) × ℝ ↦ Z p.1.1 p.2 p.1.2)
      (((Probability.timeMeasure r).prod P).prod volume)) (hr : r ≤ T) (x : ℝ) :
    ∫⁻ ω, (volume : Measure ℝ).fieldEnergy
      (duhamelField (fun t x y ↦ heatKernel (κ * t / 2) (x - y)) r x Z) r ω ∂P ≠ ∞ := by
  have hK : Measurable fun z : ℝ≥0 × ℝ ↦ heatKernel (κ * (r - z.1) / 2) (x - z.2) :=
    .heatKernel_sub (by fun_prop) (by fun_prop) (by fun_prop)
  have h := hasHeatKernelSecondMoment_iff_hasSecondMomentBigO.1 h
  refine h.lintegral_fieldEnergy_duhamelField_ne_top (.of_forall mem_univ) hZ hK.aemeasurable hr ?_
  simp only [← mul_pow, ← eNorm_mul, mul_comm (heatKernel (κ * _ / 2) (_ - x₀))]
  rw [lintegral_enorm_heatKernel_mul_heatKernel_sq_timeMeasure]
  finiteness

end HasHeatKernelSecondMoment

namespace IsLineWalshMildSolution

/-- **The mean of a solution from a point mass.** If the second moments of a solution with initial
datum `δ_{x₀}` are bounded by the squared heat kernel, then `E Z(r, x) = p_r(x, x₀)`. -/
theorem integral_eq_heatKernel (hZ : IsLineWalshMildSolution κ β ℱ t₀ W P T (fun _ ↦ .dirac x₀) Z)
    (hW : IsSpaceTimeWhiteNoise ℱ t₀ W P) (h : HasHeatKernelSecondMoment κ P T x₀ Z)
    (hr : r ∈ Ioc 0 T) : ∫ ω, Z r x ω ∂P = heatKernel (κ * r / 2) (x - x₀) := by
  have := hW.isProbabilityMeasure
  rw [hZ.integral_eq_integral_gaussWeierstrass hW hr (h.lintegral_fieldEnergy_duhamelField_ne_top
    hZ.isPredictableField.measurable.aemeasurable hr.2 x)]
  simp

/-- **The second moment of a solution from a point mass.** If the second moments of a solution with
initial datum `δ_{x₀}` are bounded by the squared heat kernel, then `E Z(r, x)²` is `p_r(x, x₀)²`
plus `β²` times the mean energy `E ∫_(0,r) ∫ p_(r-s)(x, y)² Z(s, y)² dy ds`. -/
theorem lintegral_enorm_sq_eq_heatKernel
    (hZ : IsLineWalshMildSolution κ β ℱ t₀ W P T (fun _ ↦ .dirac x₀) Z)
    (hW : IsSpaceTimeWhiteNoise ℱ t₀ W P) (h : HasHeatKernelSecondMoment κ P T x₀ Z)
    (hr : r ∈ Ioc 0 T) :
    ∫⁻ ω, ‖Z r x ω‖ₑ ^ 2 ∂P = ‖heatKernel (κ * r / 2) (x - x₀)‖ₑ ^ 2 +
      ‖β‖ₑ ^ 2 * ∫⁻ ω, (volume : Measure ℝ).fieldEnergy
        (duhamelField (fun t x y ↦ heatKernel (κ * t / 2) (x - y)) r x Z) r ω ∂P := by
  have := hW.isProbabilityMeasure
  rw [hZ.toIsWalshMildSolution.lintegral_enorm_sq_eq hW hr (mem_univ x)
    (h.lintegral_fieldEnergy_duhamelField_ne_top
      hZ.isPredictableField.measurable.aemeasurable hr.2 x), integral_dirac]

/-- The second moment of a solution from a point mass, bounded by the squared heat kernel up to a
constant, is at least the squared heat kernel. So for `κ > 0` and `T > 0` the constant is at least
`1`. -/
theorem enorm_heatKernel_sq_le_lintegral_enorm_sq
    (hZ : IsLineWalshMildSolution κ β ℱ t₀ W P T (fun _ ↦ .dirac x₀) Z)
    (hW : IsSpaceTimeWhiteNoise ℱ t₀ W P) (h : HasHeatKernelSecondMoment κ P T x₀ Z)
    (hr : r ∈ Ioc 0 T) :
    ‖heatKernel (κ * r / 2) (x - x₀)‖ₑ ^ 2 ≤ ∫⁻ ω, ‖Z r x ω‖ₑ ^ 2 ∂P :=
  le_self_add.trans_eq (hZ.lintegral_enorm_sq_eq_heatKernel hW h hr).symm

end IsLineWalshMildSolution

end TauCeti

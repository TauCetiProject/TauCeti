/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.StochasticHeatEquation.MildSolution.Line
import TauCeti.MeasureTheory.Integral.Lebesgue.Norm

/-!
# Solutions of the stochastic heat equation with heat-kernel second moments

Let `κ > 0`. A mild solution of the stochastic heat equation `∂_t Z = (κ/2) ∂²_x Z + β Z ξ` on the
line, up to a time `T > 0`, that starts from a point mass `δ_{x₀}` cannot have bounded second
moments (`TauCeti.IsLineWalshMildSolution.not_forall_lintegral_enorm_sq_le_of_dirac`). The class of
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
`r ∈ (0, T]` and `y ∈ ℝ`, where `p` is the kernel of `∂_t = (κ/2) ∂²_x`. -/
def HasHeatKernelSecondMoment (κ : ℝ) (P : Measure Ω) (T : ℝ≥0) (x₀ : ℝ) (Z : ℝ≥0 → ℝ → Ω → ℝ) :
    Prop :=
  ∃ C : ℝ≥0, ∀ r ∈ Ioc 0 T, ∀ y,
    ∫⁻ ω, ‖Z r y ω‖ₑ ^ 2 ∂P ≤ C * ‖heatKernel (κ * r / 2) (y - x₀)‖ₑ ^ 2

/-- The defining bound. -/
theorem hasHeatKernelSecondMoment_iff : HasHeatKernelSecondMoment κ P T x₀ Z ↔
    ∃ C : ℝ≥0, ∀ r ∈ Ioc 0 T, ∀ y,
      ∫⁻ ω, ‖Z r y ω‖ₑ ^ 2 ∂P ≤ C * ‖heatKernel (κ * r / 2) (y - x₀)‖ₑ ^ 2 :=
  Iff.rfl

/-- The heat kernel itself, as a deterministic field, is in the class. -/
theorem hasHeatKernelSecondMoment_heatKernel [IsFiniteMeasure P] (κ : ℝ) (T : ℝ≥0) (x₀ : ℝ) :
    HasHeatKernelSecondMoment κ P T x₀ fun r y _ ↦ heatKernel (κ * r / 2) (y - x₀) :=
  ⟨(P univ).toNNReal, fun r _ y ↦ by simp [mul_comm]⟩

namespace HasHeatKernelSecondMoment

/-- The bound up to the time `T` holds up to every earlier time. -/
theorem mono (h : HasHeatKernelSecondMoment κ P T x₀ Z) {S : ℝ≥0} (hS : S ≤ T) :
    HasHeatKernelSecondMoment κ P S x₀ Z :=
  h.imp fun _ hC r hr ↦ hC r (Ioc_subset_Ioc_right hS hr)

/-- The class only depends on the values of the field at each time and point up to null events. -/
theorem congr (h : HasHeatKernelSecondMoment κ P T x₀ Z)
    (hZ : ∀ r ∈ Ioc 0 T, ∀ y, Z r y =ᵐ[P] Z' r y) : HasHeatKernelSecondMoment κ P T x₀ Z' :=
  h.imp fun _ hC r hr y ↦
    (lintegral_congr_ae ((hZ r hr y).mono fun ω hω ↦ by simp only [hω])).symm.trans_le (hC r hr y)

/-- Multiples of a field in the class are in the class. -/
theorem const_smul (h : HasHeatKernelSecondMoment κ P T x₀ Z) (c : ℝ) :
    HasHeatKernelSecondMoment κ P T x₀ (c • Z) := by
  obtain ⟨C, hC⟩ := h
  refine ⟨‖c‖₊ ^ 2 * C, fun r hr y ↦ ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, eNorm_mul, mul_pow]
  rw [lintegral_const_mul' _ _ (by finiteness), ENNReal.coe_mul, ENNReal.coe_pow, mul_assoc]
  exact mul_le_mul_right (hC r hr y) _

/-- Sums of two fields in the class are in the class. -/
theorem add (h : HasHeatKernelSecondMoment κ P T x₀ Z) (h' : HasHeatKernelSecondMoment κ P T x₀ Z')
    (hZ : ∀ r ∈ Ioc 0 T, ∀ y, AEMeasurable (Z r y) P) :
    HasHeatKernelSecondMoment κ P T x₀ (Z + Z') := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨C', hC'⟩ := h'
  refine ⟨2 * (C + C'), fun r hr y ↦ ?_⟩
  calc ∫⁻ ω, ‖(Z + Z') r y ω‖ₑ ^ 2 ∂P
      ≤ 2 * (∫⁻ ω, ‖Z r y ω‖ₑ ^ 2 ∂P + ∫⁻ ω, ‖Z' r y ω‖ₑ ^ 2 ∂P) := by
        simpa using lintegral_enorm_sub_sq_le_two_mul (μ := P) (f := Z r y) (g := -Z' r y) (h := 0)
          (by simpa using (hZ r hr y).eNorm.pow_const 2)
    _ ≤ 2 * (C * ‖heatKernel (κ * r / 2) (y - x₀)‖ₑ ^ 2 +
          C' * ‖heatKernel (κ * r / 2) (y - x₀)‖ₑ ^ 2) := by
        gcongr
        exacts [hC r hr y, hC' r hr y]
    _ = _ := by push_cast; ring

/-- **The mean energy of the integrand.** For a field in the class, the integrand of the stochastic
integral in the heat equation on the line has finite mean energy. -/
theorem lintegral_fieldEnergy_duhamelField_ne_top [SFinite P]
    (h : HasHeatKernelSecondMoment κ P T x₀ Z)
    (hZ : AEMeasurable (fun p : (ℝ≥0 × Ω) × ℝ ↦ Z p.1.1 p.2 p.1.2)
      (((Probability.timeMeasure r).prod P).prod volume)) (hr : r ≤ T) (x : ℝ) :
    ∫⁻ ω, (volume : Measure ℝ).fieldEnergy
      (duhamelField (fun t x y ↦ heatKernel (κ * t / 2) (x - y)) r x Z) r ω ∂P ≠ ∞ := by
  obtain ⟨C, hC⟩ := h
  have hK : Measurable fun z : ℝ≥0 × ℝ ↦ heatKernel (κ * (r - z.1) / 2) (x - z.2) :=
    .heatKernel_sub (by fun_prop) (by fun_prop) (by fun_prop)
  refine ne_top_of_le_ne_top ?_ (lintegral_fieldEnergy_duhamelField_le
    (M := fun s y ↦ C * ‖heatKernel (κ * s / 2) (y - x₀)‖ₑ ^ 2) hZ hK.aemeasurable
    ((Probability.ae_mem_Ioc_timeMeasure_prod volume r).mono fun z hz ↦
      hC _ (Ioc_subset_Ioc_right hr hz) _))
  simp only [mul_assoc, ← mul_pow, ← eNorm_mul]
  rw [lintegral_const_mul' _ _ (by finiteness)]
  simp only [mul_comm (heatKernel (κ * _ / 2) (_ - x₀))]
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

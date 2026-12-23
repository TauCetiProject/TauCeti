/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.Basic
public import TauCeti.MeasureTheory.Function.Lp.Operator.LpMultiplication

/-!
# The projection-valued measure of indicator multiplication on `L²`

For a measure `ν` on a measurable space `α` and a complex Hilbert space `E`, multiplication by the
indicator of a measurable set `B ⊆ α` is an orthogonal projection on `L²(ν; E)`
(`MeasureTheory.Lp.indicatorMultiplication`). These projections form a projection-valued measure
`TauCeti.ProjValMeasure.indicatorMultiplication ν E` on `α`, whose diagonal measure at `g` is the
measure `‖g‖² ν` with density `x ↦ ‖g x‖ₑ ^ 2` with respect to `ν`.

Pushing it forward along a measurable function `h : α → Y` gives the projection-valued measure
`B ↦ M_{1_{h⁻¹(B)}}`, with diagonal measure the image of `‖g‖² ν` under `h`. For a real `h` this
is the spectral measure of the multiplication operator by `h`
(`MeasureTheory.Lp.spectralPVM_maximalMultiplication`).

## Main definitions

* `TauCeti.ProjValMeasure.indicatorMultiplication ν E`: the projection-valued measure
  `B ↦ M_{1_B}` on `α`, acting on `L²(ν; E)`.

## Main results

* `TauCeti.ProjValMeasure.indicatorMultiplication_proj`: its projections are the indicator
  multiplications.
* `TauCeti.ProjValMeasure.indicatorMultiplication_diag`: its diagonal measure at `g` is
  `ν.withDensity fun x ↦ ‖g x‖ₑ ^ 2`.

## References

* G. Teschl, *Mathematical Methods in Quantum Mechanics*, (3.7), p. 88.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace TauCeti.ProjValMeasure

variable {α : Type*} [MeasurableSpace α] (ν : Measure α)
  (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
variable {ν E} in
/-- The diagonal identity of indicator multiplication: `⟪g, 1_B g⟫ = ∫_B ‖g‖² dν`, the mass of `B`
under the measure with density `‖g‖ₑ ^ 2`. -/
private theorem inner_indicatorMultiplication_self {B : Set α} (hB : MeasurableSet B)
    (g : Lp E 2 ν) :
    ⟪g, Lp.indicatorMultiplication ℂ 2 hB g⟫_ℂ =
      (((ν.withDensity fun x ↦ ‖g x‖ₑ ^ 2) B).toReal : ℂ) := by
  have hpt : (fun x ↦ ⟪g x, (Lp.indicatorMultiplication ℂ 2 hB g : Lp E 2 ν) x⟫_ℂ) =ᵐ[ν]
      B.indicator fun x ↦ ((‖g x‖ ^ 2 : ℝ) : ℂ) := by
    filter_upwards [Lp.indicatorMultiplication_ae (𝕜 := ℂ) hB g] with x hx
    rw [hx]
    by_cases hxB : x ∈ B
    · simp [hxB, inner_self_eq_norm_sq_to_K]
    · simp [hxB]
  have hm : AEStronglyMeasurable (fun x ↦ ‖g x‖ ^ 2) (ν.restrict B) :=
    ((Lp.aestronglyMeasurable g).norm.pow 2).restrict
  rw [L2.inner_def, integral_congr_ae hpt, integral_indicator hB, integral_complex_ofReal,
    withDensity_apply _ hB,
    integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ by positivity) hm]
  congr 3
  ext x
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- **The projection-valued measure of indicator multiplication.** On `L²(ν; E)`, the measurable
set `B ⊆ α` is sent to multiplication by its indicator, and the diagonal measure at `g` is the
measure with density `x ↦ ‖g x‖ₑ ^ 2` with respect to `ν`. -/
def indicatorMultiplication : ProjValMeasure α (Lp E 2 ν) where
  proj B hB := Lp.indicatorMultiplication ℂ 2 hB
  diag g := ν.withDensity fun x ↦ ‖g x‖ₑ ^ 2
  diag_finite g := by
    refine isFiniteMeasure_withDensity (ne_of_lt ?_)
    have hfin := ((Lp.memLp g).integrable_norm_pow two_ne_zero).hasFiniteIntegral
    simpa only [HasFiniteIntegral, eNorm_pow, eNorm_norm] using hfin
  inner_proj _ hB g := inner_indicatorMultiplication_self hB g
  proj_univ := Lp.indicatorMultiplication_univ
  proj_inter _ _ hB₁ hB₂ := Lp.indicatorMultiplication_comp_indicatorMultiplication hB₁ hB₂

/-- The projections of `TauCeti.ProjValMeasure.indicatorMultiplication ν E` are the indicator
multiplications. -/
@[simp]
theorem indicatorMultiplication_proj (B : Set α) (hB : MeasurableSet B) :
    (indicatorMultiplication ν E).proj B hB = Lp.indicatorMultiplication ℂ 2 hB :=
  (rfl)

/-- The diagonal measure of `TauCeti.ProjValMeasure.indicatorMultiplication ν E` at `g` is the
measure with density `x ↦ ‖g x‖ₑ ^ 2` with respect to `ν`. -/
@[simp]
theorem indicatorMultiplication_diag (g : Lp E 2 ν) :
    (indicatorMultiplication ν E).diag g = ν.withDensity fun x ↦ ‖g x‖ₑ ^ 2 :=
  (rfl)

end TauCeti.ProjValMeasure

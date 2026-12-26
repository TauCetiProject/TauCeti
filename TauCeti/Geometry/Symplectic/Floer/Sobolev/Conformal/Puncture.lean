/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Section
import TauCeti.Analysis.Calculus.FDeriv.Puncture.Finite

/-!
# The conformal Floer section off finitely many punctures

Let `ρ (ds² + dt²)` be a conformal metric of bounded geometry on an open set `U ⊆ ℝ × ℝ` with finite
complement, as for the pair of pants `ℂ ∖ {0, 1}`. The conformal Floer section and the linearized
operator around a map `w` read `w` and its derivative at every point of the plane, while a map on
`U` is only controlled on `U`: at the punctures it need not be differentiable, nor its derivative
bounded. This file removes the punctures from the reference map.

The map `w` is replaced by one equal to it on `U` whose derivative vanishes at the punctures
(`TauCeti.exists_eqOn_and_fderiv_eq_zero_of_finite_compl`), obtained by changing `w` at the
punctures one at a time. On `U` the two maps have the same germs, hence the same linearized
operator, the same defect and the same conformal Floer section
(`TauCeti.SymplecticForm.floerConformalSection_congr_ae`), and the area measure of the metric is
carried by `U`.

## Main results

* `TauCeti.SymplecticForm.exists_floerConformal_eq_of_finite_compl`: a map with a bound on
  `ρ^(-1/2) ∂t w` on `U` agrees on `U` with a map `w'` for which `ρ^(-1/2) ∂t w'` is bounded on the
  whole plane, with the same linearized operator, defect and conformal Floer section.
* `TauCeti.SymplecticForm.ae_floerConformal_add_congr`: the Floer equation in jet form for an
  increment is the same along two such maps.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Chapter 10,
  on gluing by the Newton iteration near an approximate solution.
-/

public section

open Filter Set Topology MeasureTheory ContinuousLinearMap TauCeti.ConformalSobolev
open scoped ENNReal

namespace TauCeti.SymplecticForm

open Real

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {U : Set (ℝ × ℝ)} {ρ : ℝ × ℝ → ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {ω : SymplecticForm V}
  {J : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : ℝ × ℝ → V → ℝ} {w : ℝ × ℝ → V}

/-- **Removing the punctures from the reference map.** Let `ρ` have bounded geometry on `U`, with
`Uᶜ` finite. For a map `w` of the plane, measurable for the area measure and with `ρ^(-1/2) ∂t w`
bounded by `B` on `U`, there is a map `w'`, equal to `w` on `U`, with `ρ^(-1/2) ∂t w'` bounded by
`max B 0` on the whole plane, which agrees with `w` together with its derivative almost everywhere
for the area measure, and with the same linearized operator, the same defect `ρ^(-1/2) F(w)`
almost everywhere and the same conformal Floer section as `w`. -/
theorem exists_floerConformal_eq_of_finite_compl (hρ : HasBoundedGeometry U ρ)
    (hU : Uᶜ.Finite) (hw : AEStronglyMeasurable w (areaMeasure U ρ)) {B : ℝ}
    (hwB : ∀ z ∈ U, ‖(√(ρ z))⁻¹ • fderiv ℝ w z (0, 1)‖ ≤ B) :
    ∃ w' : ℝ × ℝ → V, EqOn w' w U ∧
      (∀ z, ‖(√(ρ z))⁻¹ • fderiv ℝ w' z (0, 1)‖ ≤ max B 0) ∧
      AEStronglyMeasurable w' (areaMeasure U ρ) ∧
      (∀ᵐ z ∂(areaMeasure U ρ), w' z = w z ∧ fderiv ℝ w' z = fderiv ℝ w z) ∧
      ω.floerConformalW1pOperator U ρ p J Ks Kt w' = ω.floerConformalW1pOperator U ρ p J Ks Kt w ∧
      (fun z ↦ (√(ρ z))⁻¹ • ω.floerOperator J Ks Kt w' z) =ᵐ[areaMeasure U ρ]
        (fun z ↦ (√(ρ z))⁻¹ • ω.floerOperator J Ks Kt w z) ∧
      ω.floerConformalSection ρ (continuousValue (V := V) p hρ) J Ks Kt w' =
        ω.floerConformalSection ρ (continuousValue (V := V) p hρ) J Ks Kt w := by
  have hUm : MeasurableSet U := hρ.isWeight.isOpen.measurableSet
  -- Change `w` at the punctures so that its derivative vanishes there. On `U` the two maps have
  -- the same germs, and the area measure is carried by `U`.
  obtain ⟨w', hw'U, hw'0⟩ := exists_eqOn_and_fderiv_eq_zero_of_finite_compl (𝕜 := ℝ) hU w
  have hgerm (z : ℝ × ℝ) (hz : z ∈ U) : w' =ᶠ[𝓝 z] w :=
    eventuallyEq_of_mem (hρ.isWeight.isOpen.mem_nhds hz) hw'U
  have hae : ∀ᵐ z ∂(areaMeasure U ρ), w' z = w z ∧ fderiv ℝ w' z = fderiv ℝ w z := by
    filter_upwards [ae_areaMeasure_mem hUm] with z hz
    exact ⟨hw'U hz, (hgerm z hz).fderiv_eq⟩
  refine ⟨w', hw'U, fun z ↦ ?_, hw.congr (hae.mono fun z hz ↦ hz.1.symm), hae, ?_,
    hae.mono fun z hz ↦ by simp only [floerOperator_def, hz.1, hz.2], ?_⟩
  · by_cases hz : z ∈ U
    · rw [(hgerm z hz).fderiv_eq]
      exact (hwB z hz).trans (le_max_left _ _)
    · rw [hw'0 z hz, zero_apply, smul_zero, norm_zero]
      exact le_max_right _ _
  · rw [floerConformalW1pOperator_def, floerConformalW1pOperator_def, jetOperator_congr_ae]
    filter_upwards [ae_areaMeasure_mem hUm] with z hz
    exact ω.floerConformalJetCoeff_congr_of_eventuallyEq ρ J Ks Kt (hgerm z hz)
  · exact floerConformalSection_congr_ae ω _ _ J Ks Kt (hae.mono fun z hz ↦ hz.1)
      (hae.mono fun z hz ↦ by rw [hz.2])

/-- Along maps `w`, `w'` that agree together with their derivatives almost everywhere for the area
measure, the Floer equation in jet form for the increment `ξ` holds for one exactly when it holds
for the other. -/
theorem ae_floerConformal_add_congr (hρ : HasBoundedGeometry U ρ) {w' : ℝ × ℝ → V}
    (h : ∀ᵐ z ∂(areaMeasure U ρ), w' z = w z ∧ fderiv ℝ w' z = fderiv ℝ w z) (ξ : W1p V U ρ p) :
    (∀ᵐ z ∂(areaMeasure U ρ),
      (√(ρ z))⁻¹ • fderiv ℝ w' z (1, 0) + ((ξ : Lp (V × V × V) p (areaMeasure U ρ)) z).2.1 +
          J z (w' z + continuousValue p hρ ξ z)
            ((√(ρ z))⁻¹ • fderiv ℝ w' z (0, 1) +
              ((ξ : Lp (V × V × V) p (areaMeasure U ρ)) z).2.2) +
        ω.floerConformalZerothOrder ρ J Ks Kt z (w' z + continuousValue p hρ ξ z) = 0) ↔
    ∀ᵐ z ∂(areaMeasure U ρ),
      (√(ρ z))⁻¹ • fderiv ℝ w z (1, 0) + ((ξ : Lp (V × V × V) p (areaMeasure U ρ)) z).2.1 +
          J z (w z + continuousValue p hρ ξ z)
            ((√(ρ z))⁻¹ • fderiv ℝ w z (0, 1) +
              ((ξ : Lp (V × V × V) p (areaMeasure U ρ)) z).2.2) +
        ω.floerConformalZerothOrder ρ J Ks Kt z (w z + continuousValue p hρ ξ z) = 0 :=
  Filter.eventually_congr (h.mono fun z hz ↦ by rw [hz.1, hz.2])

end TauCeti.SymplecticForm

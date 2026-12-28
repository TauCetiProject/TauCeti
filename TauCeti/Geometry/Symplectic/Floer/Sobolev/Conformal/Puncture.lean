/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Section
import TauCeti.Analysis.Calculus.FDeriv.Indicator
import TauCeti.Analysis.Calculus.FDeriv.Puncture.Finite
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Fredholm.LevelSet.Basic
import TauCeti.Analysis.Normed.Group.Indicator
import TauCeti.Topology.UniformSpace.Equicontinuity

/-!
# The conformal Floer section off finitely many punctures

Let `ρ (ds² + dt²)` be a conformal metric of bounded geometry on an open set `U ⊆ ℝ × ℝ` with finite
complement, as for the pair of pants `ℂ ∖ {0, 1}`. The conformal Floer section and the linearized
operator around a map `w` read `w` and its derivative at every point of the plane, while a map on
`U` is only controlled on `U`: at the punctures it need not be differentiable, nor its derivative
bounded. The same holds for the Floer data. This file removes the punctures from the reference map
and from the data.

The map `w` is replaced by one equal to it on `U` whose derivative vanishes at the punctures
(`TauCeti.exists_eqOn_and_fderiv_eq_zero_of_finite_compl`), obtained by changing `w` at the
punctures one at a time. On `U` the two maps have the same germs, hence the same linearized
operator, the same defect and the same conformal Floer section
(`TauCeti.SymplecticForm.floerConformalSection_congr_ae`), and the area measure of the metric is
carried by `U`.

The data are replaced by zero at the punctures, which changes neither the linearized operator nor
the weak solutions. So the results on the conformal Floer section hold for data controlled over `U`
only: near a solution, the weak solutions are the zeros of a map strictly differentiable at `0` with
derivative the linearized operator, and near a regular solution they are parametrized by `ℝⁿ`.

## Main results

* `TauCeti.SymplecticForm.exists_floerConformal_eq_of_finite_compl`: a map with a bound on
  `ρ^(-1/2) ∂t w` on `U` agrees on `U` with a map `w'` for which `ρ^(-1/2) ∂t w'` is bounded on the
  whole plane, with the same linearized operator, defect and conformal Floer section.
* `TauCeti.SymplecticForm.ae_floerConformal_add_congr`: the Floer equation in jet form for an
  increment is the same along two such maps.
* `TauCeti.SymplecticForm.exists_hasStrictFDerivAt_and_eq_zero_iff_ae_floerConformal`: the weak
  solutions near a solution on `U` are the zeros of a strictly differentiable map.
* `TauCeti.SymplecticForm.exists_openPartialHomeomorph_setOf_ae_floerConformal_of_finite_compl`: a
  chart of the set of weak solutions near a regular solution on `U`.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Chapter 10,
  on gluing by the Newton iteration near an approximate solution, and Section 3.1 and Appendix A.3,
  on moduli spaces near regular solutions as zero sets of Fredholm sections.
-/

public section

open Filter Function Set Topology MeasureTheory ContinuousLinearMap TauCeti.ConformalSobolev
open scoped ENNReal NNReal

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

variable {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}

/-- Replacing the Floer data by zero off `U` replaces the zeroth-order term in the orthonormal frame
by zero off `U`. -/
private theorem floerConformalZerothOrder_indicator :
    ω.floerConformalZerothOrder ρ (U.indicator J) (U.indicator Ks) (U.indicator Kt) =
      U.indicator (ω.floerConformalZerothOrder ρ J Ks Kt) := by
  funext z y
  by_cases hz : z ∈ U
  · simp only [floerConformalZerothOrder_def, floerZerothOrder_def, indicator_of_mem hz]
  · have h0 : ω.hamiltonianVectorField (0 : V → ℝ) = 0 := ω.hamiltonianVectorField_const 0
    simp [floerConformalZerothOrder_def, floerZerothOrder_def, indicator_of_notMem hz, h0]

/-- The version of `exists_hasStrictFDerivAt_and_eq_zero_iff_ae_floerConformal` for Floer data
controlled at every point of the plane, the punctures included. -/
private theorem exists_hasStrictFDerivAt_and_eq_zero_iff_of_forall
    (hρ : HasBoundedGeometry U ρ) (hU : Uᶜ.Finite) (hp : 2 < p) (hpt : p ≠ ∞)
    (hJc : ContinuousOn (uncurry J) (U ×ˢ univ))
    (hGc : ContinuousOn (uncurry (ω.floerConformalZerothOrder ρ J Ks Kt)) (U ×ˢ univ))
    (hJ'c : ContinuousOn (uncurry J') (U ×ˢ univ)) (hG'c : ContinuousOn (uncurry G') (U ×ˢ univ))
    {B C : ℝ} {K L : ℝ≥0} (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y) (hJ'K : ∀ z y, ‖J' z y‖ ≤ K)
    (hJ'u : UniformEquicontinuous J')
    (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder ρ J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'u : UniformEquicontinuous G')
    (hKs : ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks z)) y)
    (hKt : ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt z)) y)
    {u : ℝ × ℝ → V} (hu : ContinuousOn u U)
    (huB : ∀ z ∈ U, ‖(√(ρ z))⁻¹ • fderiv ℝ u z (0, 1)‖ ≤ B)
    (huF : ∀ z ∈ U, ω.floerOperator J Ks Kt u z = 0) :
    ∃ F : W1p V U ρ p → Lp V p (areaMeasure U ρ),
      F 0 = 0 ∧ HasStrictFDerivAt F (ω.floerConformalW1pOperator U ρ p J Ks Kt u) 0 ∧
      ∀ x, F x = 0 ↔ ∀ᵐ z ∂areaMeasure U ρ,
        (√(ρ z))⁻¹ • fderiv ℝ u z (1, 0) + ((x : Lp (V × V × V) p (areaMeasure U ρ)) z).2.1 +
            J z (u z + continuousValue p hρ x z)
              ((√(ρ z))⁻¹ • fderiv ℝ u z (0, 1) +
                ((x : Lp (V × V × V) p (areaMeasure U ρ)) z).2.2) +
          ω.floerConformalZerothOrder ρ J Ks Kt z (u z + continuousValue p hρ x z) = 0 := by
  have hUae := ae_areaMeasure_mem (ρ := ρ) hρ.isWeight.isOpen.measurableSet
  -- Change `u` at the punctures so that its derivative vanishes there.
  obtain ⟨u', -, hu'B, hu'm, hae, hD, hF, -⟩ :=
    exists_floerConformal_eq_of_finite_compl (ω := ω) (J := J) (Ks := Ks) (Kt := Kt) (p := p) hρ hU
      ((hu.aestronglyMeasurable hρ.isWeight.isOpen.measurableSet).mono_ac
        areaMeasure_absolutelyContinuous) huB
  refine ⟨ω.floerConformalSection ρ (continuousValue p hρ) J Ks Kt u',
    floerConformalSection_zero ..,
    hD ▸ hasStrictFDerivAt_floerConformalSection_zero hρ hp hpt hJc hGc hJ'c hG'c hu'm hu'B hJC hJ
      hJ'K hJ'u hG hG'K hG'u (fun z ↦ hKs z _) (fun z ↦ hKt z _), fun x ↦ ?_⟩
  -- The zeros of the section are the weak solutions, since the defect of `u'` vanishes.
  have hJL (z : ℝ × ℝ) : LipschitzWith K (J z) :=
    lipschitzWith_of_norm_hasFDerivAt_le (hJ z) (hJ'K z)
  have hGL (z : ℝ × ℝ) : LipschitzWith L (ω.floerConformalZerothOrder ρ J Ks Kt z) :=
    lipschitzWith_of_norm_hasFDerivAt_le (hG z) (hG'K z)
  rw [← zero_add (ω.floerConformalSection _ _ _ _ _ _ _),
    ← ae_floerConformal_add_congr hρ hae x]
  refine add_floerConformalSection_eq_zero_iff (fst_ae_eq_continuousValue hρ hp hpt) hUae hJc
    hGc hρ.isWeight.aemeasurable hu'm hu'B hJC hJL hGL ?_ x
  filter_upwards [Lp.coeFn_zero V p (areaMeasure U ρ), hF, hUae] with z h₁ h₂ hz
  rw [h₁, h₂, huF z hz, smul_zero, Pi.zero_apply]

/-- **Weak Floer solutions near a solution as zeros of a strictly differentiable map, off finitely
many punctures.** Let the weight `ρ` have bounded geometry on an open set `U` with finite
complement, let `2 < p < ∞`, and let the Floer data satisfy over the points of `U` the hypotheses of
`TauCeti.SymplecticForm.hasStrictFDerivAt_floerConformalSection_zero`, with the Hamiltonian vector
fields of `K_s(z)` and `K_t(z)` differentiable on all of `V`. Let `u`, continuous on `U` with
`ρ^(-1/2) ∂t u` bounded there, solve the Floer equation on `U`. Then there is a map
`F : W^{1,p}_0(U, V) → Lᵖ(U, ρ ds dt; V)`, strictly differentiable at `0` with `F(0) = 0` and
derivative the linearized operator `D_u`, whose zeros are the elements `x = (ξ, ξ_s, ξ_t)` for which
`u + ξ` solves the Floer equation in the orthonormal frame,
`ρ^(-1/2) ∂s u + ξ_s + J(u + ξ) (ρ^(-1/2) ∂t u + ξ_t) + ρ^(-1/2) G(u + ξ) = 0`, almost everywhere.
The values of `u` and of the Floer data at the
punctures do not matter. -/
theorem exists_hasStrictFDerivAt_and_eq_zero_iff_ae_floerConformal
    (hρ : HasBoundedGeometry U ρ) (hU : Uᶜ.Finite) (hp : 2 < p) (hpt : p ≠ ∞)
    (hJc : ContinuousOn (uncurry J) (U ×ˢ univ))
    (hGc : ContinuousOn (uncurry (ω.floerConformalZerothOrder ρ J Ks Kt)) (U ×ˢ univ))
    (hJ'c : ContinuousOn (uncurry J') (U ×ˢ univ)) (hG'c : ContinuousOn (uncurry G') (U ×ˢ univ))
    {B C : ℝ} {K L : ℝ≥0} (hJC : ∀ z ∈ U, ∀ y, ‖J z y‖ ≤ C)
    (hJ : ∀ z ∈ U, ∀ y, HasFDerivAt (J z) (J' z y) y) (hJ'K : ∀ z ∈ U, ∀ y, ‖J' z y‖ ≤ K)
    (hJ'u : UniformEquicontinuous fun z : U ↦ J' z)
    (hG : ∀ z ∈ U, ∀ y, HasFDerivAt (ω.floerConformalZerothOrder ρ J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z ∈ U, ∀ y, ‖G' z y‖ ≤ L) (hG'u : UniformEquicontinuous fun z : U ↦ G' z)
    (hKs : ∀ z ∈ U, ∀ y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks z)) y)
    (hKt : ∀ z ∈ U, ∀ y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt z)) y)
    {u : ℝ × ℝ → V} (hu : ContinuousOn u U)
    (huB : ∀ z ∈ U, ‖(√(ρ z))⁻¹ • fderiv ℝ u z (0, 1)‖ ≤ B)
    (huF : ∀ z ∈ U, ω.floerOperator J Ks Kt u z = 0) :
    ∃ F : W1p V U ρ p → Lp V p (areaMeasure U ρ),
      F 0 = 0 ∧ HasStrictFDerivAt F (ω.floerConformalW1pOperator U ρ p J Ks Kt u) 0 ∧
      ∀ x, F x = 0 ↔ ∀ᵐ z ∂areaMeasure U ρ,
        (√(ρ z))⁻¹ • fderiv ℝ u z (1, 0) + ((x : Lp (V × V × V) p (areaMeasure U ρ)) z).2.1 +
            J z (u z + continuousValue p hρ x z)
              ((√(ρ z))⁻¹ • fderiv ℝ u z (0, 1) +
                ((x : Lp (V × V × V) p (areaMeasure U ρ)) z).2.2) +
          ω.floerConformalZerothOrder ρ J Ks Kt z (u z + continuousValue p hρ x z) = 0 := by
  have hUae := ae_areaMeasure_mem (ρ := ρ) hρ.isWeight.isOpen.measurableSet
  -- Replace the Floer data by zero at the punctures. This does not change the linearized operator.
  have hD : ω.floerConformalW1pOperator U ρ p (U.indicator J) (U.indicator Ks) (U.indicator Kt) u =
      ω.floerConformalW1pOperator U ρ p J Ks Kt u := by
    rw [floerConformalW1pOperator_def, floerConformalW1pOperator_def, jetOperator_congr_ae]
    filter_upwards [hUae] with z hz
    exact ω.floerConformalJetCoeff_congr_data ρ u (indicator_of_mem hz J) (indicator_of_mem hz Ks)
      (indicator_of_mem hz Kt)
  have h0 : ω.hamiltonianVectorField (0 : V → ℝ) = 0 := ω.hamiltonianVectorField_const 0
  have hcongr {F : Type _} [TopologicalSpace F] [Zero F] {f : ℝ × ℝ → V → F}
      (hf : ContinuousOn (uncurry f) (U ×ˢ univ)) :
      ContinuousOn (uncurry (U.indicator f)) (U ×ˢ univ) :=
    hf.congr fun q hq ↦ congrFun (indicator_of_mem hq.1 f) q.2
  -- The conditions on the data, now at every point of the plane: off `U` the data vanish.
  have hG₀ (z : ℝ × ℝ) (y : V) :
      HasFDerivAt (ω.floerConformalZerothOrder ρ (U.indicator J) (U.indicator Ks) (U.indicator Kt)
        z) (U.indicator G' z y) y := by
    rw [floerConformalZerothOrder_indicator]
    exact hasFDerivAt_indicator_apply (hG z · y)
  have hK₀ {K' : ℝ × ℝ → V → ℝ} (hK' : ∀ z ∈ U, ∀ y, DifferentiableAt ℝ
      (ω.hamiltonianVectorField (K' z)) y) (z : ℝ × ℝ) (y : V) :
      DifferentiableAt ℝ (ω.hamiltonianVectorField (U.indicator K' z)) y := by
    by_cases hz : z ∈ U
    · simpa only [indicator_of_mem hz] using hK' z hz y
    · rw [indicator_of_notMem hz, h0]
      exact differentiableAt_const 0
  have huF' : ∀ z ∈ U, ω.floerOperator (U.indicator J) (U.indicator Ks) (U.indicator Kt) u z = 0 :=
    fun z hz ↦ by simpa only [floerOperator_def, indicator_of_mem hz] using huF z hz
  obtain ⟨F, hF0, hF, h⟩ := exists_hasStrictFDerivAt_and_eq_zero_iff_of_forall (ω := ω)
    (J := U.indicator J) (Ks := U.indicator Ks) (Kt := U.indicator Kt) (J' := U.indicator J')
    (G' := U.indicator G') (B := B) hρ hU hp hpt (hcongr hJc)
    (floerConformalZerothOrder_indicator (ω := ω) ▸ hcongr hGc) (hcongr hJ'c) (hcongr hG'c)
    (fun z y ↦ norm_indicator_apply_le (hJC z · y))
    (fun z y ↦ hasFDerivAt_indicator_apply (hJ z · y))
    (fun z y ↦ (norm_indicator_apply_le (f := J') (hJ'K z · y)).trans_eq
      (max_eq_left K.coe_nonneg))
    hJ'u.indicator hG₀
    (fun z y ↦ (norm_indicator_apply_le (f := G') (hG'K z · y)).trans_eq
      (max_eq_left L.coe_nonneg))
    hG'u.indicator (hK₀ hKs) (hK₀ hKt) hu huB huF'
  refine ⟨F, hF0, hD ▸ hF, fun x ↦ (h x).trans (eventually_congr ?_)⟩
  filter_upwards [hUae] with z hz
  rw [floerConformalZerothOrder_indicator, indicator_of_mem hz, indicator_of_mem hz]

/-- **Near a regular solution the weak solutions are parametrized by `ℝⁿ`, off finitely many
punctures.** Under the hypotheses of
`TauCeti.SymplecticForm.exists_hasStrictFDerivAt_and_eq_zero_iff_ae_floerConformal`, let the
linearized operator `D_u : W^{1,p}_0(U, V) → Lᵖ(U, ρ ds dt; V)` be Fredholm and onto, of index `n`.
Then a neighbourhood of `0` in the set of the `x = (ξ, ξ_s, ξ_t) ∈ W^{1,p}_0(U, V)` for which
`u + ξ` solves the Floer equation in the orthonormal frame almost everywhere is homeomorphic to an
open subset of `ℝⁿ`. This is a version of
`TauCeti.SymplecticForm.exists_openPartialHomeomorph_setOf_ae_floerConformal` with the conditions on
the data and on `u` required only over `U`. Unlike that theorem, it does not assert that the chart
sends `0` to `0`, and it needs the Hamiltonian vector fields of `K_s(z)` and `K_t(z)` to be
differentiable on all of `V` rather than only along `u`. -/
theorem exists_openPartialHomeomorph_setOf_ae_floerConformal_of_finite_compl
    (hρ : HasBoundedGeometry U ρ) (hU : Uᶜ.Finite) (hp : 2 < p) (hpt : p ≠ ∞)
    (hJc : ContinuousOn (uncurry J) (U ×ˢ univ))
    (hGc : ContinuousOn (uncurry (ω.floerConformalZerothOrder ρ J Ks Kt)) (U ×ˢ univ))
    (hJ'c : ContinuousOn (uncurry J') (U ×ˢ univ)) (hG'c : ContinuousOn (uncurry G') (U ×ˢ univ))
    {B C : ℝ} {K L : ℝ≥0} (hJC : ∀ z ∈ U, ∀ y, ‖J z y‖ ≤ C)
    (hJ : ∀ z ∈ U, ∀ y, HasFDerivAt (J z) (J' z y) y) (hJ'K : ∀ z ∈ U, ∀ y, ‖J' z y‖ ≤ K)
    (hJ'u : UniformEquicontinuous fun z : U ↦ J' z)
    (hG : ∀ z ∈ U, ∀ y, HasFDerivAt (ω.floerConformalZerothOrder ρ J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z ∈ U, ∀ y, ‖G' z y‖ ≤ L) (hG'u : UniformEquicontinuous fun z : U ↦ G' z)
    (hKs : ∀ z ∈ U, ∀ y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks z)) y)
    (hKt : ∀ z ∈ U, ∀ y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt z)) y)
    {u : ℝ × ℝ → V} (hu : ContinuousOn u U)
    (huB : ∀ z ∈ U, ‖(√(ρ z))⁻¹ • fderiv ℝ u z (0, 1)‖ ≤ B)
    (huF : ∀ z ∈ U, ω.floerOperator J Ks Kt u z = 0)
    (hFred : (ω.floerConformalW1pOperator U ρ p J Ks Kt u).IsFredholm)
    (hsurj : Surjective (ω.floerConformalW1pOperator U ρ p J Ks Kt u)) {n : ℕ}
    (hn : (ω.floerConformalW1pOperator U ρ p J Ks Kt u).index = n) :
    ∃ φ : OpenPartialHomeomorph {x : W1p V U ρ p | ∀ᵐ z ∂areaMeasure U ρ,
        (√(ρ z))⁻¹ • fderiv ℝ u z (1, 0) + ((x : Lp (V × V × V) p (areaMeasure U ρ)) z).2.1 +
            J z (u z + continuousValue p hρ x z)
              ((√(ρ z))⁻¹ • fderiv ℝ u z (0, 1) +
                ((x : Lp (V × V × V) p (areaMeasure U ρ)) z).2.2) +
          ω.floerConformalZerothOrder ρ J Ks Kt z (u z + continuousValue p hρ x z) = 0} (Fin n → ℝ),
      ∃ h0, ⟨0, h0⟩ ∈ φ.source := by
  obtain ⟨F, hF0, hF, hiff⟩ := exists_hasStrictFDerivAt_and_eq_zero_iff_ae_floerConformal hρ hU
    hp hpt hJc hGc hJ'c hG'c hJC hJ hJ'K hJ'u hG hG'K hG'u hKs hKt hu huB huF
  have hk := ((ω.floerConformalW1pOperator U ρ p J Ks Kt u).finrank_ker_eq_iff_index_eq hsurj).2 hn
  have hφ : ∃ φ : OpenPartialHomeomorph {x | F x = 0} (Fin n → ℝ), ∃ h0, ⟨0, h0⟩ ∈ φ.source :=
    ⟨levelSetChartModel hF (LinearMap.range_eq_top.2 hsurj) hFred.closedComplemented_ker
      hFred.finite_ker hk hF0, hF0, mem_levelSetChartModel_source ..⟩
  refine Eq.subst (motive := fun S : Set (W1p V U ρ p) ↦
    ∃ φ : OpenPartialHomeomorph S (Fin n → ℝ), ∃ h0, ⟨0, h0⟩ ∈ φ.source) ?_ hφ
  exact Set.ext hiff

end TauCeti.SymplecticForm

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.W1p
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Newton
import TauCeti.Analysis.Calculus.FDeriv.Puncture

/-!
# The Newton iteration on the pair of pants

The Newton iteration for the Floer equation in a conformal metric
(`TauCeti.SymplecticForm.exists_mem_range_norm_le_ae_floerConformal_add`) requires a bound on
`ρ^(-1/2) ∂t w` at every point of the plane. For the cylindrical metric `ρ (ds² + dt²)` of the
pair of pants `S = ℂ ∖ {0, 1}` (`ρ = TauCeti.Floer.cylindricalWeight`) this includes the two
punctures `0` and `1`, where an approximate solution need not be differentiable, nor its derivative
bounded. This file removes that requirement, so that the iteration needs the bound on `S` only,
and does the same for the other statements of
`TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Newton`: the right inverses of the derivative
of the conformal Floer section near the reference map, the comparison of two solutions through their
kernel components, and the solution with a prescribed kernel component.

The iteration is applied to a map equal to `w` on `S` whose derivative vanishes at the punctures
(`TauCeti.Floer.exists_eqOn_thricePuncturedSphereReal_and_fderiv_eq_zero`), obtained by changing
`w` at the punctures (`TauCeti.exists_fderiv_update_eq_zero`). On `S` the two maps have the same
germs, hence the same linearized operator, the same defect and the same conformal Floer section
(`TauCeti.SymplecticForm.floerConformalSection_congr_ae`), and the area measure of the metric is
carried by `S`.

## Main results

* `TauCeti.Floer.exists_eqOn_thricePuncturedSphereReal_and_fderiv_eq_zero`: every map of the
  plane agrees on `S` with a map whose derivative vanishes at the punctures.
* `TauCeti.SymplecticForm.exists_norm_le_ae_floerConformal_add_of_thricePuncturedSphereReal`: the
  Newton iteration on the pair of pants, for a map with the bound on `ρ^(-1/2) ∂t w` on `S`.
* `TauCeti.SymplecticForm.`
  `exists_rightInverse_fderiv_floerConformalSection_of_thricePuncturedSphereReal`: near the
  reference map the derivative of the conformal Floer section has right inverses.
* `TauCeti.SymplecticForm.`
  `one_sub_mul_norm_sub_le_norm_sub_sub_of_ae_floerConformal_add_of_thricePuncturedSphereReal`:
  solutions near the reference map are determined by their kernel components.
* `TauCeti.SymplecticForm.`
  `exists_norm_sub_le_ae_floerConformal_add_and_sub_apply_eq_of_thricePuncturedSphereReal`: every
  small element of the kernel is the kernel component of a solution.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Chapter 10,
  on gluing by the Newton iteration near an approximate solution.
-/

public section

open Filter Set Topology Function MeasureTheory ContinuousLinearMap TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture TauCeti.ConformalSobolev
open scoped ENNReal NNReal

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

namespace Floer

/-- **Removing the punctures.** Every map `w` of the plane agrees on the pair of pants `S` with a
map whose derivative vanishes at the two punctures `0` and `1`, the points of the plane off `S`,
obtained by changing `w` at the punctures (`TauCeti.exists_fderiv_update_eq_zero`). -/
theorem exists_eqOn_thricePuncturedSphereReal_and_fderiv_eq_zero (w : ℝ × ℝ → V) :
    ∃ w' : ℝ × ℝ → V, EqOn w' w thricePuncturedSphereReal ∧
      ∀ z ∉ thricePuncturedSphereReal, fderiv ℝ w' z = 0 := by
  set c₀ : ℝ × ℝ := Complex.equivRealProdCLM 0
  set c₁ : ℝ × ℝ := Complex.equivRealProdCLM 1
  have hc : c₀ ≠ c₁ := fun h ↦ zero_ne_one (Complex.equivRealProdCLM.injective h)
  obtain ⟨a₀, ha₀⟩ := exists_fderiv_update_eq_zero (𝕜 := ℝ) w c₀
  obtain ⟨a₁, ha₁⟩ := exists_fderiv_update_eq_zero (𝕜 := ℝ) (update w c₀ a₀) c₁
  refine ⟨update (update w c₀ a₀) c₁ a₁, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · obtain ⟨h₀, h₁⟩ := mem_thricePuncturedSphereReal_iff.1 hz
    have hz₀ : z ≠ c₀ := by
      rintro rfl
      exact h₀ (Complex.equivRealProdCLM.symm_apply_apply 0)
    have hz₁ : z ≠ c₁ := by
      rintro rfl
      exact h₁ (Complex.equivRealProdCLM.symm_apply_apply 1)
    rw [update_of_ne hz₁, update_of_ne hz₀]
  · rw [mem_thricePuncturedSphereReal_iff, not_and_or, not_not, not_not] at hz
    rcases hz with h | h
    · have hz : z = c₀ := by rw [← Complex.equivRealProdCLM.apply_symm_apply z, h]
      subst hz
      rw [fderiv_update_of_ne hc]
      exact ha₀
    · have hz : z = c₁ := by rw [← Complex.equivRealProdCLM.apply_symm_apply z, h]
      subst hz
      exact ha₁

end Floer

namespace SymplecticForm

open Floer Real

variable [FiniteDimensional ℝ V] {p : ℝ≥0∞} [Fact (1 ≤ p)] {ω : SymplecticForm V}
  {J : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : ℝ × ℝ → V → ℝ} {w : ℝ × ℝ → V}
  {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}

/-- **Removing the punctures from the reference map.** For a map `w` of the plane, measurable for
the area measure of the pair of pants `S` and with `ρ^(-1/2) ∂t w` bounded by `B` on `S`, there is
a map `w'`, equal to `w` on `S`, with `ρ^(-1/2) ∂t w'` bounded by `max B 0` on the whole plane,
which agrees with `w` together with its derivative almost everywhere for the area measure, and
with the same linearized operator and the same conformal Floer section as `w`. -/
private theorem exists_floerConformal_eq_of_thricePuncturedSphereReal
    (hw : AEStronglyMeasurable w (areaMeasure thricePuncturedSphereReal cylindricalWeight))
    {B : ℝ} (hwB : ∀ z ∈ thricePuncturedSphereReal,
      ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ w z (0, 1)‖ ≤ B) :
    ∃ w' : ℝ × ℝ → V,
      (∀ z, ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ w' z (0, 1)‖ ≤ max B 0) ∧
      AEStronglyMeasurable w' (areaMeasure thricePuncturedSphereReal cylindricalWeight) ∧
      (∀ᵐ z ∂(areaMeasure thricePuncturedSphereReal cylindricalWeight),
        w' z = w z ∧ fderiv ℝ w' z = fderiv ℝ w z) ∧
      ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p J Ks Kt w' =
        ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p J Ks Kt w ∧
      ω.floerConformalSection cylindricalWeight
          (continuousValue (V := V) p hasBoundedGeometry_cylindricalWeight) J Ks Kt w' =
        ω.floerConformalSection cylindricalWeight
          (continuousValue (V := V) p hasBoundedGeometry_cylindricalWeight) J Ks Kt w := by
  have hSm : MeasurableSet thricePuncturedSphereReal :=
    isOpen_thricePuncturedSphereReal.measurableSet
  -- Change `w` at the punctures so that its derivative vanishes there. On `S` the two maps have
  -- the same germs, and the area measure is carried by `S`.
  obtain ⟨w', hw'S, hw'0⟩ := exists_eqOn_thricePuncturedSphereReal_and_fderiv_eq_zero w
  have hgerm (z : ℝ × ℝ) (hz : z ∈ thricePuncturedSphereReal) : w' =ᶠ[𝓝 z] w :=
    eventuallyEq_of_mem (isOpen_thricePuncturedSphereReal.mem_nhds hz) hw'S
  have hae : ∀ᵐ z ∂(areaMeasure thricePuncturedSphereReal cylindricalWeight),
      w' z = w z ∧ fderiv ℝ w' z = fderiv ℝ w z := by
    filter_upwards [ae_areaMeasure_mem hSm] with z hz
    exact ⟨hw'S hz, (hgerm z hz).fderiv_eq⟩
  refine ⟨w', fun z ↦ ?_, hw.congr (hae.mono fun z hz ↦ hz.1.symm), hae, ?_, ?_⟩
  · by_cases hz : z ∈ thricePuncturedSphereReal
    · rw [(hgerm z hz).fderiv_eq]
      exact (hwB z hz).trans (le_max_left _ _)
    · rw [hw'0 z hz, zero_apply, smul_zero, norm_zero]
      exact le_max_right _ _
  · rw [floerConformalW1pOperator_def, floerConformalW1pOperator_def, jetOperator_congr_ae]
    filter_upwards [ae_areaMeasure_mem hSm] with z hz
    exact ω.floerConformalJetCoeff_congr_of_eventuallyEq cylindricalWeight J Ks Kt (hgerm z hz)
  · exact floerConformalSection_congr_ae ω _ _ J Ks Kt (hae.mono fun z hz ↦ hz.1)
      (hae.mono fun z hz ↦ by rw [hz.2])

/-- Along maps `w`, `w'` that agree together with their derivatives almost everywhere for the area
measure, the Floer equation in jet form for the increment `ξ` holds for one exactly when it holds
for the other. -/
private theorem ae_floerConformal_add_congr {w' : ℝ × ℝ → V}
    (h : ∀ᵐ z ∂(areaMeasure thricePuncturedSphereReal cylindricalWeight),
      w' z = w z ∧ fderiv ℝ w' z = fderiv ℝ w z)
    (ξ : W1p V thricePuncturedSphereReal cylindricalWeight p) :
    (∀ᵐ z ∂(areaMeasure thricePuncturedSphereReal cylindricalWeight),
      (√(cylindricalWeight z))⁻¹ • fderiv ℝ w' z (1, 0) +
          ((ξ : Lp (V × V × V) p (areaMeasure thricePuncturedSphereReal cylindricalWeight))
            z).2.1 +
        J z (w' z + continuousValue p hasBoundedGeometry_cylindricalWeight ξ z)
          ((√(cylindricalWeight z))⁻¹ • fderiv ℝ w' z (0, 1) +
            ((ξ : Lp (V × V × V) p (areaMeasure thricePuncturedSphereReal cylindricalWeight))
              z).2.2) +
        ω.floerConformalZerothOrder cylindricalWeight J Ks Kt z
          (w' z + continuousValue p hasBoundedGeometry_cylindricalWeight ξ z) = 0) ↔
    ∀ᵐ z ∂(areaMeasure thricePuncturedSphereReal cylindricalWeight),
      (√(cylindricalWeight z))⁻¹ • fderiv ℝ w z (1, 0) +
          ((ξ : Lp (V × V × V) p (areaMeasure thricePuncturedSphereReal cylindricalWeight))
            z).2.1 +
        J z (w z + continuousValue p hasBoundedGeometry_cylindricalWeight ξ z)
          ((√(cylindricalWeight z))⁻¹ • fderiv ℝ w z (0, 1) +
            ((ξ : Lp (V × V × V) p (areaMeasure thricePuncturedSphereReal cylindricalWeight))
              z).2.2) +
        ω.floerConformalZerothOrder cylindricalWeight J Ks Kt z
          (w z + continuousValue p hasBoundedGeometry_cylindricalWeight ξ z) = 0 :=
  Filter.eventually_congr (h.mono fun z hz ↦ by rw [hz.1, hz.2])

/-- **Floer solutions near an approximate solution on the pair of pants.** This is the Newton
iteration `TauCeti.SymplecticForm.exists_mem_range_norm_le_ae_floerConformal_add` for the
cylindrical metric `ρ (ds² + dt²)` of `S = ℂ ∖ {0, 1}`, with the bound `B` on `ρ^(-1/2) ∂t w`
required only on `S`, for an almost everywhere strongly measurable map `w`, and the
differentiability of the Hamiltonian vector fields at every target point. Let `Q` be a right
inverse of the realization `D_w` of the linearized Floer operator on `W^{1,p}_0(S)`,
`2 < p < ∞`, and let the defect `ρ^(-1/2) F(w)` lie in `Lᵖ(S, ρ ds dt)` with
`2 ‖Q‖² Λ ‖ρ^(-1/2) F(w)‖ < 1`, where `Λ = ‖e‖ (2 K + M B + N)` with `e` the Sobolev embedding.
Then some `ξ`, of norm at most `2 ‖Q‖ ‖ρ^(-1/2) F(w)‖`, makes `w + ξ` a solution of the Floer
equation in jet form, read in the orthonormal frame, almost everywhere on `S`. The values of `w`
at the punctures do not matter. -/
theorem exists_norm_le_ae_floerConformal_add_of_thricePuncturedSphereReal (hp : 2 < p)
    (hpt : p ≠ ∞) (hJc : ContinuousOn (uncurry J) (thricePuncturedSphereReal ×ˢ univ))
    (hGc : ContinuousOn (uncurry (ω.floerConformalZerothOrder cylindricalWeight J Ks Kt))
      (thricePuncturedSphereReal ×ˢ univ))
    (hJ'c : ContinuousOn (uncurry J') (thricePuncturedSphereReal ×ˢ univ))
    (hG'c : ContinuousOn (uncurry G') (thricePuncturedSphereReal ×ˢ univ))
    (hw : AEStronglyMeasurable w (areaMeasure thricePuncturedSphereReal cylindricalWeight))
    {B C : ℝ} {K L M N : ℝ≥0}
    (hwB : ∀ z ∈ thricePuncturedSphereReal,
      ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y) (hJ'K : ∀ z y, ‖J' z y‖ ≤ K)
    (hJ'L : ∀ z, LipschitzWith M (J' z))
    (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder cylindricalWeight J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'L : ∀ z, LipschitzWith N (G' z))
    (hKs : ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks z)) y)
    (hKt : ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt z)) y)
    {Q : Lp V p (areaMeasure thricePuncturedSphereReal cylindricalWeight) →L[ℝ]
      W1p V thricePuncturedSphereReal cylindricalWeight p}
    (hQ : (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p J Ks Kt
      w).comp Q = ContinuousLinearMap.id ℝ _)
    (hF : MemLp (fun z ↦ (√(cylindricalWeight z))⁻¹ • ω.floerOperator J Ks Kt w z) p
      (areaMeasure thricePuncturedSphereReal cylindricalWeight))
    (hsmall : 2 * ‖Q‖ ^ 2 *
        (‖continuousValue (V := V) p hasBoundedGeometry_cylindricalWeight‖ *
          (2 * K + M * max B 0 + N)) *
      (eLpNorm (fun z ↦ (√(cylindricalWeight z))⁻¹ • ω.floerOperator J Ks Kt w z) p
        (areaMeasure thricePuncturedSphereReal cylindricalWeight)).toReal < 1) :
    ∃ ξ : W1p V thricePuncturedSphereReal cylindricalWeight p,
      ‖ξ‖ ≤ 2 * ‖Q‖ * (eLpNorm (fun z ↦ (√(cylindricalWeight z))⁻¹ • ω.floerOperator J Ks Kt w z)
        p (areaMeasure thricePuncturedSphereReal cylindricalWeight)).toReal ∧
      ∀ᵐ z ∂(areaMeasure thricePuncturedSphereReal cylindricalWeight),
        (√(cylindricalWeight z))⁻¹ • fderiv ℝ w z (1, 0) +
            ((ξ : Lp (V × V × V) p (areaMeasure thricePuncturedSphereReal cylindricalWeight))
              z).2.1 +
          J z (w z + continuousValue p hasBoundedGeometry_cylindricalWeight ξ z)
            ((√(cylindricalWeight z))⁻¹ • fderiv ℝ w z (0, 1) +
              ((ξ : Lp (V × V × V) p (areaMeasure thricePuncturedSphereReal cylindricalWeight))
                z).2.2) +
          ω.floerConformalZerothOrder cylindricalWeight J Ks Kt z
            (w z + continuousValue p hasBoundedGeometry_cylindricalWeight ξ z) = 0 := by
  -- The iteration reads the derivative of the map at every point of the plane, so apply it to a
  -- map equal to `w` on `S` whose derivative vanishes at the punctures.
  obtain ⟨w', hw'B, hw'm, hae, hD, -⟩ :=
    exists_floerConformal_eq_of_thricePuncturedSphereReal (ω := ω) (J := J) (Ks := Ks) (Kt := Kt)
      (p := p) hw hwB
  have hFae : (fun z ↦ (√(cylindricalWeight z))⁻¹ • ω.floerOperator J Ks Kt w' z) =ᵐ[
      areaMeasure thricePuncturedSphereReal cylindricalWeight]
      fun z ↦ (√(cylindricalWeight z))⁻¹ • ω.floerOperator J Ks Kt w z := by
    filter_upwards [hae] with z hz
    simp only [floerOperator_def, hz.1, hz.2]
  obtain ⟨ξ, -, hξn, hξ⟩ := exists_mem_range_norm_le_ae_floerConformal_add
    hasBoundedGeometry_cylindricalWeight hp hpt hJc hGc hJ'c hG'c hw'm hw'B hJC hJ hJ'K hJ'L hG
    hG'K hG'L (fun z ↦ hKs z _) (fun z ↦ hKt z _) (Q := Q) (by rwa [hD])
    ((memLp_congr_ae hFae).2 hF) (by rwa [eLpNorm_congr_ae hFae])
  exact ⟨ξ, by rwa [eLpNorm_congr_ae hFae] at hξn, (ae_floerConformal_add_congr hae ξ).1 hξ⟩

/-- **The derivative of the conformal Floer section is onto near the reference map, on the pair of
pants.** This is
`TauCeti.SymplecticForm.exists_rightInverse_fderiv_floerConformalSection_of_mul_norm_le` for the
cylindrical metric `ρ (ds² + dt²)` of `S = ℂ ∖ {0, 1}`, with the bound `B` on
`ρ^(-1/2) ∂t w` required only on `S`, under the hypotheses of
`TauCeti.SymplecticForm.exists_norm_le_ae_floerConformal_add_of_thricePuncturedSphereReal`. Let `Q`
be a right inverse of the realization `D_w` of the linearized Floer operator on `W^{1,p}_0(S)`. At
every `x` with `2 ‖Q‖ Λ ‖x‖ ≤ 1`, where `Λ = ‖e‖ (2 K + M max(B, 0) + N)` with `e` the Sobolev
embedding, the derivative of the conformal Floer section around `w` has a right inverse of norm at
most `2 ‖Q‖`. -/
theorem exists_rightInverse_fderiv_floerConformalSection_of_thricePuncturedSphereReal
    (hp : 2 < p)
    (hpt : p ≠ ∞) (hJc : ContinuousOn (uncurry J) (thricePuncturedSphereReal ×ˢ univ))
    (hGc : ContinuousOn (uncurry (ω.floerConformalZerothOrder cylindricalWeight J Ks Kt))
      (thricePuncturedSphereReal ×ˢ univ))
    (hJ'c : ContinuousOn (uncurry J') (thricePuncturedSphereReal ×ˢ univ))
    (hG'c : ContinuousOn (uncurry G') (thricePuncturedSphereReal ×ˢ univ))
    (hw : AEStronglyMeasurable w (areaMeasure thricePuncturedSphereReal cylindricalWeight))
    {B C : ℝ} {K L M N : ℝ≥0}
    (hwB : ∀ z ∈ thricePuncturedSphereReal,
      ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y) (hJ'K : ∀ z y, ‖J' z y‖ ≤ K)
    (hJ'L : ∀ z, LipschitzWith M (J' z))
    (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder cylindricalWeight J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'L : ∀ z, LipschitzWith N (G' z))
    (hKs : ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks z)) y)
    (hKt : ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt z)) y)
    {Q : Lp V p (areaMeasure thricePuncturedSphereReal cylindricalWeight) →L[ℝ]
      W1p V thricePuncturedSphereReal cylindricalWeight p}
    (hQ : (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p J Ks Kt
      w).comp Q = ContinuousLinearMap.id ℝ _)
    {x : W1p V thricePuncturedSphereReal cylindricalWeight p}
    (hx : 2 * ‖Q‖ * (‖continuousValue (V := V) p hasBoundedGeometry_cylindricalWeight‖ *
          (2 * K + M * max B 0 + N)) * ‖x‖ ≤ 1) :
    ∃ Q' : Lp V p (areaMeasure thricePuncturedSphereReal cylindricalWeight) →L[ℝ]
        W1p V thricePuncturedSphereReal cylindricalWeight p,
      (fderiv ℝ (ω.floerConformalSection cylindricalWeight
          (continuousValue p hasBoundedGeometry_cylindricalWeight) J Ks Kt w) x).comp Q' =
        ContinuousLinearMap.id ℝ _ ∧ ‖Q'‖ ≤ 2 * ‖Q‖ := by
  obtain ⟨w', hw'B, hw'm, -, hD, hS⟩ :=
    exists_floerConformal_eq_of_thricePuncturedSphereReal (ω := ω) (J := J) (Ks := Ks) (Kt := Kt)
      (p := p) hw hwB
  rw [← hS]
  exact exists_rightInverse_fderiv_floerConformalSection_of_mul_norm_le
    hasBoundedGeometry_cylindricalWeight hp hpt hJc hGc hJ'c hG'c hw'm hw'B hJC hJ hJ'K hJ'L hG
    hG'K hG'L (fun z ↦ hKs z _) (fun z ↦ hKt z _) (by rwa [hD]) hx

/-- **Solutions in jet form near an approximate solution on the pair of pants are determined by
their kernel components.** This is
`TauCeti.SymplecticForm.one_sub_mul_norm_sub_le_norm_sub_sub_of_ae_floerConformal_add` for the
cylindrical metric of `S = ℂ ∖ {0, 1}`, with the bound `B` on `ρ^(-1/2) ∂t w` required only on `S`.
For any bounded linear map `Q : Lᵖ → W^{1,p}_0(S)`, typically a right inverse of `D_w`, if `w + ξ`
and `w + η` solve the Floer equation in jet form with `‖ξ‖, ‖η‖ ≤ r`, then
`(1 - ‖Q‖ Λ r) ‖ξ - η‖ ≤ ‖(ξ - Q (D_w ξ)) - (η - Q (D_w η))‖`, where
`Λ = ‖e‖ (2 K + M max(B, 0) + N)`. -/
theorem one_sub_mul_norm_sub_le_norm_sub_sub_of_ae_floerConformal_add_of_thricePuncturedSphereReal
    (hp : 2 < p)
    (hpt : p ≠ ∞) (hJc : ContinuousOn (uncurry J) (thricePuncturedSphereReal ×ˢ univ))
    (hGc : ContinuousOn (uncurry (ω.floerConformalZerothOrder cylindricalWeight J Ks Kt))
      (thricePuncturedSphereReal ×ˢ univ))
    (hJ'c : ContinuousOn (uncurry J') (thricePuncturedSphereReal ×ˢ univ))
    (hG'c : ContinuousOn (uncurry G') (thricePuncturedSphereReal ×ˢ univ))
    (hw : AEStronglyMeasurable w (areaMeasure thricePuncturedSphereReal cylindricalWeight))
    {B C : ℝ} {K L M N : ℝ≥0}
    (hwB : ∀ z ∈ thricePuncturedSphereReal,
      ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y) (hJ'K : ∀ z y, ‖J' z y‖ ≤ K)
    (hJ'L : ∀ z, LipschitzWith M (J' z))
    (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder cylindricalWeight J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'L : ∀ z, LipschitzWith N (G' z))
    (hKs : ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks z)) y)
    (hKt : ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt z)) y)
    (Q : Lp V p (areaMeasure thricePuncturedSphereReal cylindricalWeight) →L[ℝ]
      W1p V thricePuncturedSphereReal cylindricalWeight p)
    {r : ℝ} {ξ η : W1p V thricePuncturedSphereReal cylindricalWeight p} (hξ : ‖ξ‖ ≤ r)
    (hη : ‖η‖ ≤ r)
    (hξF : ∀ᵐ z ∂(areaMeasure thricePuncturedSphereReal cylindricalWeight),
        (√(cylindricalWeight z))⁻¹ • fderiv ℝ w z (1, 0) +
            ((ξ : Lp (V × V × V) p (areaMeasure thricePuncturedSphereReal cylindricalWeight))
              z).2.1 +
          J z (w z + continuousValue p hasBoundedGeometry_cylindricalWeight ξ z)
            ((√(cylindricalWeight z))⁻¹ • fderiv ℝ w z (0, 1) +
              ((ξ : Lp (V × V × V) p (areaMeasure thricePuncturedSphereReal cylindricalWeight))
                z).2.2) +
          ω.floerConformalZerothOrder cylindricalWeight J Ks Kt z
            (w z + continuousValue p hasBoundedGeometry_cylindricalWeight ξ z) = 0)
    (hηF : ∀ᵐ z ∂(areaMeasure thricePuncturedSphereReal cylindricalWeight),
        (√(cylindricalWeight z))⁻¹ • fderiv ℝ w z (1, 0) +
            ((η : Lp (V × V × V) p (areaMeasure thricePuncturedSphereReal cylindricalWeight))
              z).2.1 +
          J z (w z + continuousValue p hasBoundedGeometry_cylindricalWeight η z)
            ((√(cylindricalWeight z))⁻¹ • fderiv ℝ w z (0, 1) +
              ((η : Lp (V × V × V) p (areaMeasure thricePuncturedSphereReal cylindricalWeight))
                z).2.2) +
          ω.floerConformalZerothOrder cylindricalWeight J Ks Kt z
            (w z + continuousValue p hasBoundedGeometry_cylindricalWeight η z) = 0) :
    (1 - ‖Q‖ * (‖continuousValue (V := V) p hasBoundedGeometry_cylindricalWeight‖ *
          (2 * K + M * max B 0 + N)) * r) * ‖ξ - η‖ ≤
      ‖(ξ - Q (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p J Ks Kt
          w ξ)) -
        (η - Q (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p J Ks Kt
          w η))‖ := by
  obtain ⟨w', hw'B, hw'm, hae, hD, -⟩ :=
    exists_floerConformal_eq_of_thricePuncturedSphereReal (ω := ω) (J := J) (Ks := Ks) (Kt := Kt)
      (p := p) hw hwB
  rw [← hD]
  exact one_sub_mul_norm_sub_le_norm_sub_sub_of_ae_floerConformal_add
    hasBoundedGeometry_cylindricalWeight hp hpt hJc hGc hJ'c hG'c hw'm hw'B hJC hJ hJ'K hJ'L hG
    hG'K hG'L (fun z ↦ hKs z _) (fun z ↦ hKt z _) Q hξ hη
    ((ae_floerConformal_add_congr hae ξ).2 hξF) ((ae_floerConformal_add_congr hae η).2 hηF)

/-- **A solution in jet form near an approximate solution on the pair of pants with a prescribed
kernel component.** This is
`TauCeti.SymplecticForm.exists_norm_sub_le_ae_floerConformal_add_and_sub_apply_eq` for the
cylindrical metric of `S = ℂ ∖ {0, 1}`, with the bound `B` on `ρ^(-1/2) ∂t w` required only on `S`.
Let `Q` be a right inverse of `D_w`, let `Λ = ‖e‖ (2 K + M max(B, 0) + N)`, and let `k` lie in the
kernel of `D_w` with `‖k‖ ≤ κ`. If `2 ‖Q‖ Λ (κ + r) ≤ 1` and
`2 ‖Q‖ ‖ρ^(-1/2) F(w)‖ + ‖Q‖ Λ κ² ≤ r`, then some `ξ ∈ W^{1,p}_0(S)` with `‖ξ - k‖ ≤ r` and kernel
component `ξ - Q (D_w ξ) = k` makes `w + ξ` a solution of the Floer equation in jet form. -/
theorem exists_norm_sub_le_ae_floerConformal_add_and_sub_apply_eq_of_thricePuncturedSphereReal
    (hp : 2 < p)
    (hpt : p ≠ ∞) (hJc : ContinuousOn (uncurry J) (thricePuncturedSphereReal ×ˢ univ))
    (hGc : ContinuousOn (uncurry (ω.floerConformalZerothOrder cylindricalWeight J Ks Kt))
      (thricePuncturedSphereReal ×ˢ univ))
    (hJ'c : ContinuousOn (uncurry J') (thricePuncturedSphereReal ×ˢ univ))
    (hG'c : ContinuousOn (uncurry G') (thricePuncturedSphereReal ×ˢ univ))
    (hw : AEStronglyMeasurable w (areaMeasure thricePuncturedSphereReal cylindricalWeight))
    {B C : ℝ} {K L M N : ℝ≥0}
    (hwB : ∀ z ∈ thricePuncturedSphereReal,
      ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y) (hJ'K : ∀ z y, ‖J' z y‖ ≤ K)
    (hJ'L : ∀ z, LipschitzWith M (J' z))
    (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder cylindricalWeight J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'L : ∀ z, LipschitzWith N (G' z))
    (hKs : ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks z)) y)
    (hKt : ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt z)) y)
    {Q : Lp V p (areaMeasure thricePuncturedSphereReal cylindricalWeight) →L[ℝ]
      W1p V thricePuncturedSphereReal cylindricalWeight p}
    (hQ : (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p J Ks Kt
      w).comp Q = ContinuousLinearMap.id ℝ _)
    (hF : MemLp (fun z ↦ (√(cylindricalWeight z))⁻¹ • ω.floerOperator J Ks Kt w z) p
      (areaMeasure thricePuncturedSphereReal cylindricalWeight))
    {k : W1p V thricePuncturedSphereReal cylindricalWeight p}
    (hk : ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p J Ks Kt w k = 0)
    {κ r : ℝ} (hkκ : ‖k‖ ≤ κ)
    (hκr : 2 * ‖Q‖ * (‖continuousValue (V := V) p hasBoundedGeometry_cylindricalWeight‖ *
      (2 * K + M * max B 0 + N)) * (κ + r) ≤ 1)
    (hr : 2 * ‖Q‖ * (eLpNorm (fun z ↦ (√(cylindricalWeight z))⁻¹ • ω.floerOperator J Ks Kt w z)
        p (areaMeasure thricePuncturedSphereReal cylindricalWeight)).toReal +
      ‖Q‖ * (‖continuousValue (V := V) p hasBoundedGeometry_cylindricalWeight‖ *
          (2 * K + M * max B 0 + N)) * κ ^ 2 ≤ r) :
    ∃ ξ : W1p V thricePuncturedSphereReal cylindricalWeight p, ‖ξ - k‖ ≤ r ∧
      (∀ᵐ z ∂(areaMeasure thricePuncturedSphereReal cylindricalWeight),
        (√(cylindricalWeight z))⁻¹ • fderiv ℝ w z (1, 0) +
            ((ξ : Lp (V × V × V) p (areaMeasure thricePuncturedSphereReal cylindricalWeight))
              z).2.1 +
          J z (w z + continuousValue p hasBoundedGeometry_cylindricalWeight ξ z)
            ((√(cylindricalWeight z))⁻¹ • fderiv ℝ w z (0, 1) +
              ((ξ : Lp (V × V × V) p (areaMeasure thricePuncturedSphereReal cylindricalWeight))
                z).2.2) +
          ω.floerConformalZerothOrder cylindricalWeight J Ks Kt z
            (w z + continuousValue p hasBoundedGeometry_cylindricalWeight ξ z) = 0) ∧
      ξ - Q (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p J Ks Kt
        w ξ) = k := by
  obtain ⟨w', hw'B, hw'm, hae, hD, -⟩ :=
    exists_floerConformal_eq_of_thricePuncturedSphereReal (ω := ω) (J := J) (Ks := Ks) (Kt := Kt)
      (p := p) hw hwB
  have hFae : (fun z ↦ (√(cylindricalWeight z))⁻¹ • ω.floerOperator J Ks Kt w' z) =ᵐ[
      areaMeasure thricePuncturedSphereReal cylindricalWeight]
      fun z ↦ (√(cylindricalWeight z))⁻¹ • ω.floerOperator J Ks Kt w z := by
    filter_upwards [hae] with z hz
    simp only [floerOperator_def, hz.1, hz.2]
  obtain ⟨ξ, hξk, hξF, hξ⟩ := exists_norm_sub_le_ae_floerConformal_add_and_sub_apply_eq
    hasBoundedGeometry_cylindricalWeight hp hpt hJc hGc hJ'c hG'c hw'm hw'B hJC hJ hJ'K hJ'L hG
    hG'K hG'L (fun z ↦ hKs z _) (fun z ↦ hKt z _) (by rwa [hD])
    ((memLp_congr_ae hFae).2 hF) (by rwa [hD]) hkκ hκr (by rwa [eLpNorm_congr_ae hFae])
  exact ⟨ξ, hξk, (ae_floerConformal_add_congr hae ξ).1 hξF, by rwa [hD] at hξ⟩

end SymplecticForm

end TauCeti

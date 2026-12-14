/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Newton
import TauCeti.Analysis.Calculus.FDeriv.Puncture.Finite

/-!
# The Newton iteration for a conformal metric off finitely many punctures

The Newton iteration for the Floer equation in a conformal metric `ρ (ds² + dt²)` on an open set
`U ⊆ ℝ × ℝ` (`TauCeti.SymplecticForm.exists_mem_range_norm_le_ae_floerConformal_add`) requires a
bound on `ρ^(-1/2) ∂t w` at every point of the plane. When `U` is the plane minus finitely many
punctures, as for the pair of pants `ℂ ∖ {0, 1}`, the capped surface `ℂ ∖ {1}` or a sphere with
moving input ends, this includes the punctures, where an approximate solution need not be
differentiable, nor its derivative bounded. This file removes that requirement, so that the
iteration needs the bound on `U` only, and does the same for the other statements of
`TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Newton`: the right inverses of the derivative
of the conformal Floer section near the reference map, the comparison of two solutions through their
kernel components, and the solution with a prescribed kernel component.

The iteration is applied to a map equal to `w` on `U` whose derivative vanishes at the punctures
(`TauCeti.exists_eqOn_and_fderiv_eq_zero_of_finite_compl`), obtained by changing `w` at the
punctures one at a time. On `U` the two maps have the same germs, hence the same linearized
operator, the same defect and the same conformal Floer section
(`TauCeti.SymplecticForm.floerConformalSection_congr_ae`), and the area measure of the metric is
carried by `U`.

## Main results

In the namespace `TauCeti.SymplecticForm`, for a weight `ρ` of bounded geometry on `U` with `Uᶜ`
finite:

* `exists_norm_le_ae_floerConformal_add_of_finite_compl`: the Newton iteration, for a map with the
  bound on `ρ^(-1/2) ∂t w` on `U`.
* `exists_rightInverse_fderiv_floerConformalSection_of_finite_compl`: near the reference map the
  derivative of the conformal Floer section has right inverses.
* `one_sub_mul_norm_sub_le_norm_sub_sub_of_ae_floerConformal_add_of_finite_compl`: solutions near
  the reference map are determined by their kernel components.
* `exists_norm_sub_le_ae_floerConformal_add_and_sub_apply_eq_of_finite_compl`: every small element
  of the kernel is the kernel component of a solution.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Chapter 10,
  on gluing by the Newton iteration near an approximate solution.
-/

public section

open Filter Set Topology Function MeasureTheory ContinuousLinearMap TauCeti.ConformalSobolev
open scoped ENNReal NNReal

namespace TauCeti
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

namespace SymplecticForm

open Real

variable [FiniteDimensional ℝ V] {U : Set (ℝ × ℝ)} {ρ : ℝ × ℝ → ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {ω : SymplecticForm V} {J : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : ℝ × ℝ → V → ℝ} {w : ℝ × ℝ → V}
  {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}

/-- **Removing the punctures from the reference map.** Let `ρ` have bounded geometry on `U`, with
`Uᶜ` finite. For a map `w` of the plane, measurable for the area measure and with `ρ^(-1/2) ∂t w`
bounded by `B` on `U`, there is a map `w'`, equal to `w` on `U`, with `ρ^(-1/2) ∂t w'` bounded by
`max B 0` on the whole plane, which agrees with `w` together with its derivative almost everywhere
for the area measure, and with the same linearized operator, the same defect `ρ^(-1/2) F(w)`
almost everywhere and the same conformal Floer section as `w`. -/
private theorem exists_floerConformal_eq_of_finite_compl (hρ : HasBoundedGeometry U ρ)
    (hU : Uᶜ.Finite) (hw : AEStronglyMeasurable w (areaMeasure U ρ)) {B : ℝ}
    (hwB : ∀ z ∈ U, ‖(√(ρ z))⁻¹ • fderiv ℝ w z (0, 1)‖ ≤ B) :
    ∃ w' : ℝ × ℝ → V,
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
  refine ⟨w', fun z ↦ ?_, hw.congr (hae.mono fun z hz ↦ hz.1.symm), hae, ?_,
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
private theorem ae_floerConformal_add_congr (hρ : HasBoundedGeometry U ρ) {w' : ℝ × ℝ → V}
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

/-- **Floer solutions near an approximate solution off finitely many punctures.** This is the
Newton iteration `TauCeti.SymplecticForm.exists_mem_range_norm_le_ae_floerConformal_add` for a
weight `ρ` of bounded geometry on an open set `U` with finite complement, with the bound `B` on
`ρ^(-1/2) ∂t w` required only on `U`, for an almost everywhere strongly measurable map `w`, and
the differentiability of the Hamiltonian vector fields at every target point. Let `Q` be a right
inverse of the realization `D_w` of the linearized Floer operator on `W^{1,p}_0(U)`, `2 < p < ∞`,
and let the defect `ρ^(-1/2) F(w)` lie in `Lᵖ(U, ρ ds dt)` with `2 ‖Q‖² Λ ‖ρ^(-1/2) F(w)‖ < 1`,
where `Λ = ‖e‖ (2 K + M max(B, 0) + N)` with `e` the Sobolev embedding. Then some `ξ`, of norm at
most `2 ‖Q‖ ‖ρ^(-1/2) F(w)‖`, makes `w + ξ` a solution of the Floer equation in jet form, read in
the orthonormal frame, almost everywhere on `U`. The values of `w` at the punctures do not
matter. -/
theorem exists_norm_le_ae_floerConformal_add_of_finite_compl (hρ : HasBoundedGeometry U ρ)
    (hU : Uᶜ.Finite) (hp : 2 < p) (hpt : p ≠ ∞) (hJc : ContinuousOn (uncurry J) (U ×ˢ univ))
    (hGc : ContinuousOn (uncurry (ω.floerConformalZerothOrder ρ J Ks Kt)) (U ×ˢ univ))
    (hJ'c : ContinuousOn (uncurry J') (U ×ˢ univ)) (hG'c : ContinuousOn (uncurry G') (U ×ˢ univ))
    (hw : AEStronglyMeasurable w (areaMeasure U ρ)) {B C : ℝ} {K L M N : ℝ≥0}
    (hwB : ∀ z ∈ U, ‖(√(ρ z))⁻¹ • fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y) (hJ'K : ∀ z y, ‖J' z y‖ ≤ K)
    (hJ'L : ∀ z, LipschitzWith M (J' z))
    (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder ρ J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'L : ∀ z, LipschitzWith N (G' z))
    (hKs : ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks z)) y)
    (hKt : ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt z)) y)
    {Q : Lp V p (areaMeasure U ρ) →L[ℝ] W1p V U ρ p}
    (hQ : (ω.floerConformalW1pOperator U ρ p J Ks Kt w).comp Q = ContinuousLinearMap.id ℝ _)
    (hF : MemLp (fun z ↦ (√(ρ z))⁻¹ • ω.floerOperator J Ks Kt w z) p (areaMeasure U ρ))
    (hsmall : 2 * ‖Q‖ ^ 2 * (‖continuousValue (V := V) p hρ‖ * (2 * K + M * max B 0 + N)) *
      (eLpNorm (fun z ↦ (√(ρ z))⁻¹ • ω.floerOperator J Ks Kt w z) p
        (areaMeasure U ρ)).toReal < 1) :
    ∃ ξ : W1p V U ρ p,
      ‖ξ‖ ≤ 2 * ‖Q‖ * (eLpNorm (fun z ↦ (√(ρ z))⁻¹ • ω.floerOperator J Ks Kt w z) p
        (areaMeasure U ρ)).toReal ∧
      ∀ᵐ z ∂(areaMeasure U ρ),
        (√(ρ z))⁻¹ • fderiv ℝ w z (1, 0) + ((ξ : Lp (V × V × V) p (areaMeasure U ρ)) z).2.1 +
            J z (w z + continuousValue p hρ ξ z)
              ((√(ρ z))⁻¹ • fderiv ℝ w z (0, 1) +
                ((ξ : Lp (V × V × V) p (areaMeasure U ρ)) z).2.2) +
          ω.floerConformalZerothOrder ρ J Ks Kt z (w z + continuousValue p hρ ξ z) = 0 := by
  -- The iteration reads the derivative of the map at every point of the plane, so apply it to a
  -- map equal to `w` on `U` whose derivative vanishes at the punctures.
  obtain ⟨w', hw'B, hw'm, hae, hD, hFae, -⟩ :=
    exists_floerConformal_eq_of_finite_compl (ω := ω) (J := J) (Ks := Ks) (Kt := Kt) (p := p) hρ
      hU hw hwB
  obtain ⟨ξ, -, hξn, hξ⟩ := exists_mem_range_norm_le_ae_floerConformal_add hρ hp hpt hJc hGc hJ'c
    hG'c hw'm hw'B hJC hJ hJ'K hJ'L hG hG'K hG'L (fun z ↦ hKs z _) (fun z ↦ hKt z _) (Q := Q)
    (by rwa [hD]) ((memLp_congr_ae hFae).2 hF) (by rwa [eLpNorm_congr_ae hFae])
  exact ⟨ξ, by rwa [eLpNorm_congr_ae hFae] at hξn, (ae_floerConformal_add_congr hρ hae ξ).1 hξ⟩

/-- **The derivative of the conformal Floer section is onto near the reference map, off finitely
many punctures.** This is
`TauCeti.SymplecticForm.exists_rightInverse_fderiv_floerConformalSection_of_mul_norm_le` for a
weight `ρ` of bounded geometry on an open set `U` with finite complement, with the bound `B` on
`ρ^(-1/2) ∂t w` required only on `U`, under the hypotheses of
`TauCeti.SymplecticForm.exists_norm_le_ae_floerConformal_add_of_finite_compl`. Let `Q` be a right
inverse of the realization `D_w` of the linearized Floer operator on `W^{1,p}_0(U)`. At every `x`
with `2 ‖Q‖ Λ ‖x‖ ≤ 1`, where `Λ = ‖e‖ (2 K + M max(B, 0) + N)` with `e` the Sobolev embedding, the
derivative of the conformal Floer section around `w` has a right inverse of norm at most
`2 ‖Q‖`. -/
theorem exists_rightInverse_fderiv_floerConformalSection_of_finite_compl
    (hρ : HasBoundedGeometry U ρ) (hU : Uᶜ.Finite) (hp : 2 < p) (hpt : p ≠ ∞)
    (hJc : ContinuousOn (uncurry J) (U ×ˢ univ))
    (hGc : ContinuousOn (uncurry (ω.floerConformalZerothOrder ρ J Ks Kt)) (U ×ˢ univ))
    (hJ'c : ContinuousOn (uncurry J') (U ×ˢ univ)) (hG'c : ContinuousOn (uncurry G') (U ×ˢ univ))
    (hw : AEStronglyMeasurable w (areaMeasure U ρ)) {B C : ℝ} {K L M N : ℝ≥0}
    (hwB : ∀ z ∈ U, ‖(√(ρ z))⁻¹ • fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y) (hJ'K : ∀ z y, ‖J' z y‖ ≤ K)
    (hJ'L : ∀ z, LipschitzWith M (J' z))
    (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder ρ J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'L : ∀ z, LipschitzWith N (G' z))
    (hKs : ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks z)) y)
    (hKt : ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt z)) y)
    {Q : Lp V p (areaMeasure U ρ) →L[ℝ] W1p V U ρ p}
    (hQ : (ω.floerConformalW1pOperator U ρ p J Ks Kt w).comp Q = ContinuousLinearMap.id ℝ _)
    {x : W1p V U ρ p}
    (hx : 2 * ‖Q‖ * (‖continuousValue (V := V) p hρ‖ * (2 * K + M * max B 0 + N)) * ‖x‖ ≤ 1) :
    ∃ Q' : Lp V p (areaMeasure U ρ) →L[ℝ] W1p V U ρ p,
      (fderiv ℝ (ω.floerConformalSection ρ (continuousValue p hρ) J Ks Kt w) x).comp Q' =
        ContinuousLinearMap.id ℝ _ ∧ ‖Q'‖ ≤ 2 * ‖Q‖ := by
  obtain ⟨w', hw'B, hw'm, -, hD, -, hS⟩ :=
    exists_floerConformal_eq_of_finite_compl (ω := ω) (J := J) (Ks := Ks) (Kt := Kt) (p := p) hρ
      hU hw hwB
  rw [← hS]
  exact exists_rightInverse_fderiv_floerConformalSection_of_mul_norm_le hρ hp hpt hJc hGc hJ'c
    hG'c hw'm hw'B hJC hJ hJ'K hJ'L hG hG'K hG'L (fun z ↦ hKs z _) (fun z ↦ hKt z _)
    (by rwa [hD]) hx

/-- **Solutions in jet form near an approximate solution off finitely many punctures are determined
by their kernel components.** This is
`TauCeti.SymplecticForm.one_sub_mul_norm_sub_le_norm_sub_sub_of_ae_floerConformal_add` for a
weight `ρ` of bounded geometry on an open set `U` with finite complement, with the bound `B` on
`ρ^(-1/2) ∂t w` required only on `U`. For any bounded linear map `Q : Lᵖ → W^{1,p}_0(U)`, typically
a right inverse of `D_w`, if `w + ξ` and `w + η` solve the Floer equation in jet form with
`‖ξ‖, ‖η‖ ≤ r`, then `(1 - ‖Q‖ Λ r) ‖ξ - η‖ ≤ ‖(ξ - Q (D_w ξ)) - (η - Q (D_w η))‖`, where
`Λ = ‖e‖ (2 K + M max(B, 0) + N)`. -/
theorem one_sub_mul_norm_sub_le_norm_sub_sub_of_ae_floerConformal_add_of_finite_compl
    (hρ : HasBoundedGeometry U ρ) (hU : Uᶜ.Finite) (hp : 2 < p) (hpt : p ≠ ∞)
    (hJc : ContinuousOn (uncurry J) (U ×ˢ univ))
    (hGc : ContinuousOn (uncurry (ω.floerConformalZerothOrder ρ J Ks Kt)) (U ×ˢ univ))
    (hJ'c : ContinuousOn (uncurry J') (U ×ˢ univ)) (hG'c : ContinuousOn (uncurry G') (U ×ˢ univ))
    (hw : AEStronglyMeasurable w (areaMeasure U ρ)) {B C : ℝ} {K L M N : ℝ≥0}
    (hwB : ∀ z ∈ U, ‖(√(ρ z))⁻¹ • fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y) (hJ'K : ∀ z y, ‖J' z y‖ ≤ K)
    (hJ'L : ∀ z, LipschitzWith M (J' z))
    (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder ρ J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'L : ∀ z, LipschitzWith N (G' z))
    (hKs : ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks z)) y)
    (hKt : ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt z)) y)
    (Q : Lp V p (areaMeasure U ρ) →L[ℝ] W1p V U ρ p) {r : ℝ} {ξ η : W1p V U ρ p} (hξ : ‖ξ‖ ≤ r)
    (hη : ‖η‖ ≤ r)
    (hξF : ∀ᵐ z ∂(areaMeasure U ρ),
      (√(ρ z))⁻¹ • fderiv ℝ w z (1, 0) + ((ξ : Lp (V × V × V) p (areaMeasure U ρ)) z).2.1 +
          J z (w z + continuousValue p hρ ξ z)
            ((√(ρ z))⁻¹ • fderiv ℝ w z (0, 1) +
              ((ξ : Lp (V × V × V) p (areaMeasure U ρ)) z).2.2) +
        ω.floerConformalZerothOrder ρ J Ks Kt z (w z + continuousValue p hρ ξ z) = 0)
    (hηF : ∀ᵐ z ∂(areaMeasure U ρ),
      (√(ρ z))⁻¹ • fderiv ℝ w z (1, 0) + ((η : Lp (V × V × V) p (areaMeasure U ρ)) z).2.1 +
          J z (w z + continuousValue p hρ η z)
            ((√(ρ z))⁻¹ • fderiv ℝ w z (0, 1) +
              ((η : Lp (V × V × V) p (areaMeasure U ρ)) z).2.2) +
        ω.floerConformalZerothOrder ρ J Ks Kt z (w z + continuousValue p hρ η z) = 0) :
    (1 - ‖Q‖ * (‖continuousValue (V := V) p hρ‖ * (2 * K + M * max B 0 + N)) * r) * ‖ξ - η‖ ≤
      ‖(ξ - Q (ω.floerConformalW1pOperator U ρ p J Ks Kt w ξ)) -
        (η - Q (ω.floerConformalW1pOperator U ρ p J Ks Kt w η))‖ := by
  obtain ⟨w', hw'B, hw'm, hae, hD, -, -⟩ :=
    exists_floerConformal_eq_of_finite_compl (ω := ω) (J := J) (Ks := Ks) (Kt := Kt) (p := p) hρ
      hU hw hwB
  rw [← hD]
  exact one_sub_mul_norm_sub_le_norm_sub_sub_of_ae_floerConformal_add hρ hp hpt hJc hGc hJ'c hG'c
    hw'm hw'B hJC hJ hJ'K hJ'L hG hG'K hG'L (fun z ↦ hKs z _) (fun z ↦ hKt z _) Q hξ hη
    ((ae_floerConformal_add_congr hρ hae ξ).2 hξF) ((ae_floerConformal_add_congr hρ hae η).2 hηF)

/-- **A solution in jet form near an approximate solution off finitely many punctures with a
prescribed kernel component.** This is
`TauCeti.SymplecticForm.exists_norm_sub_le_ae_floerConformal_add_and_sub_apply_eq` for a weight
`ρ` of bounded geometry on an open set `U` with finite complement, with the bound `B` on
`ρ^(-1/2) ∂t w` required only on `U`. Let `Q` be a right inverse of `D_w`, let
`Λ = ‖e‖ (2 K + M max(B, 0) + N)`, and let `k` lie in the kernel of `D_w` with `‖k‖ ≤ κ`. If
`2 ‖Q‖ Λ (κ + r) ≤ 1` and `2 ‖Q‖ ‖ρ^(-1/2) F(w)‖ + ‖Q‖ Λ κ² ≤ r`, then some `ξ ∈ W^{1,p}_0(U)`
with `‖ξ - k‖ ≤ r` and kernel component `ξ - Q (D_w ξ) = k` makes `w + ξ` a solution of the Floer
equation in jet form. -/
theorem exists_norm_sub_le_ae_floerConformal_add_and_sub_apply_eq_of_finite_compl
    (hρ : HasBoundedGeometry U ρ) (hU : Uᶜ.Finite) (hp : 2 < p) (hpt : p ≠ ∞)
    (hJc : ContinuousOn (uncurry J) (U ×ˢ univ))
    (hGc : ContinuousOn (uncurry (ω.floerConformalZerothOrder ρ J Ks Kt)) (U ×ˢ univ))
    (hJ'c : ContinuousOn (uncurry J') (U ×ˢ univ)) (hG'c : ContinuousOn (uncurry G') (U ×ˢ univ))
    (hw : AEStronglyMeasurable w (areaMeasure U ρ)) {B C : ℝ} {K L M N : ℝ≥0}
    (hwB : ∀ z ∈ U, ‖(√(ρ z))⁻¹ • fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y) (hJ'K : ∀ z y, ‖J' z y‖ ≤ K)
    (hJ'L : ∀ z, LipschitzWith M (J' z))
    (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder ρ J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'L : ∀ z, LipschitzWith N (G' z))
    (hKs : ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks z)) y)
    (hKt : ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt z)) y)
    {Q : Lp V p (areaMeasure U ρ) →L[ℝ] W1p V U ρ p}
    (hQ : (ω.floerConformalW1pOperator U ρ p J Ks Kt w).comp Q = ContinuousLinearMap.id ℝ _)
    (hF : MemLp (fun z ↦ (√(ρ z))⁻¹ • ω.floerOperator J Ks Kt w z) p (areaMeasure U ρ))
    {k : W1p V U ρ p} (hk : ω.floerConformalW1pOperator U ρ p J Ks Kt w k = 0) {κ r : ℝ}
    (hkκ : ‖k‖ ≤ κ)
    (hκr : 2 * ‖Q‖ * (‖continuousValue (V := V) p hρ‖ * (2 * K + M * max B 0 + N)) * (κ + r) ≤ 1)
    (hr : 2 * ‖Q‖ * (eLpNorm (fun z ↦ (√(ρ z))⁻¹ • ω.floerOperator J Ks Kt w z) p
        (areaMeasure U ρ)).toReal +
      ‖Q‖ * (‖continuousValue (V := V) p hρ‖ * (2 * K + M * max B 0 + N)) * κ ^ 2 ≤ r) :
    ∃ ξ : W1p V U ρ p, ‖ξ - k‖ ≤ r ∧
      (∀ᵐ z ∂(areaMeasure U ρ),
        (√(ρ z))⁻¹ • fderiv ℝ w z (1, 0) + ((ξ : Lp (V × V × V) p (areaMeasure U ρ)) z).2.1 +
            J z (w z + continuousValue p hρ ξ z)
              ((√(ρ z))⁻¹ • fderiv ℝ w z (0, 1) +
                ((ξ : Lp (V × V × V) p (areaMeasure U ρ)) z).2.2) +
          ω.floerConformalZerothOrder ρ J Ks Kt z (w z + continuousValue p hρ ξ z) = 0) ∧
      ξ - Q (ω.floerConformalW1pOperator U ρ p J Ks Kt w ξ) = k := by
  obtain ⟨w', hw'B, hw'm, hae, hD, hFae, -⟩ :=
    exists_floerConformal_eq_of_finite_compl (ω := ω) (J := J) (Ks := Ks) (Kt := Kt) (p := p) hρ
      hU hw hwB
  obtain ⟨ξ, hξk, hξF, hξ⟩ := exists_norm_sub_le_ae_floerConformal_add_and_sub_apply_eq hρ hp hpt
    hJc hGc hJ'c hG'c hw'm hw'B hJC hJ hJ'K hJ'L hG hG'K hG'L (fun z ↦ hKs z _) (fun z ↦ hKt z _)
    (by rwa [hD]) ((memLp_congr_ae hFae).2 hF) (by rwa [hD]) hkκ hκr
    (by rwa [eLpNorm_congr_ae hFae])
  exact ⟨ξ, hξk, (ae_floerConformal_add_congr hρ hae ξ).1 hξF, by rwa [hD] at hξ⟩

end SymplecticForm

end TauCeti

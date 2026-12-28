/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Newton.Family
import TauCeti.Analysis.SpecialFunctions.Exp.Limits

/-!
# Unique solutions near families of approximate solutions with invertible linearization

Let `w_R` be maps on open sets `U_R` of the plane, with finite complements and weights `ρ_R` of
bounded geometry, which solve the Floer equation of data `(J_R, K_s^R, K_t^R)` up to an error
`O(e^{-κ R})` in `Lᵖ`. If the linearized operators `D_{w_R} : W^{1,p}_0(U_R) → Lᵖ(U_R, ρ_R ds dt)`
have right inverses bounded independently of `R`, the Newton iteration gives a solution `w_R + ξ_R`
with `ξ_R = O(e^{-κ R})`, and the solutions `w_R + ξ` with `ξ` small form a graph over the kernel of
`D_{w_R}` (`TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Newton.Family`). This file treats
the case in which the operators are also bounded below, `‖ξ‖ ≤ C₂ ‖D_{w_R} ξ‖`. The kernels then
vanish and the graph is a point: `w_R + ξ_R` is the only solution within a radius of `w_R` which
does not depend on `R`.

This is the analytic input for counting rigid solutions near a broken configuration, whose
pre-glued maps have invertible linearized operators when its pieces are rigid and regular.

## Main results

* `TauCeti.SymplecticForm.exists_pos_eventually_ae_floerConformal_add_iff_eq_of_forall`: near
  approximate solutions whose linearized operators are uniformly invertible there is exactly one
  solution, within a radius independent of the parameter.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Appendix A.3 and Chapter 10.
-/

public section

open Filter Set Topology Function MeasureTheory ContinuousLinearMap
open scoped ENNReal NNReal

namespace TauCeti.SymplecticForm

open Real ConformalSobolev

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- A right inverse of an operator which is bounded below is also a left inverse. -/
private theorem sub_apply_eq_zero_of_comp_eq_id {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {D : E →L[ℝ] F} {Q : F →L[ℝ] E}
    {C : ℝ} (hQ : D.comp Q = ContinuousLinearMap.id ℝ F) (hD : ∀ y, ‖y‖ ≤ C * ‖D y‖) (y : E) :
    y - Q (D y) = 0 := by
  have h : D (Q (D y)) = D y := congr($hQ (D y))
  simpa only [map_sub, h, sub_self, norm_zero, mul_zero, norm_le_zero_iff] using hD (y - Q (D y))

/-- **Near a family of approximate solutions with uniformly invertible linearizations there is
exactly one solution.** Under the hypotheses of `TauCeti.SymplecticForm.`
`exists_eventually_exists_norm_le_ae_floerConformal_add_of_forall_hasBoundedGeometry`, for open
sets `U_R` of the plane with finite complements and weights `ρ_R` of bounded geometry on them whose
Sobolev embeddings `W^{1,p}_0(U_R) → C⁰_b` have norms at most `E`, suppose that for every large `R`
the linearized operator `D_{w_R}` of the data at `R` has a right inverse of norm at most `C₁`, and
that `‖ξ‖ ≤ C₂ ‖D_{w_R} ξ‖` for all `ξ ∈ W^{1,p}_0(U_R)`. Then there are a radius `r > 0`, a
constant `C'` and sections `ξ_R` such that for every large `R`

* `‖ξ_R‖ ≤ C' e^{-κ R}` and `‖ξ_R‖ ≤ r`;
* for `‖η‖ ≤ r` the map `w_R + η` solves the Floer equation of the data at `R` in jet form if and
  only if `η = ξ_R`.

The radius does not depend on `R`. -/
theorem exists_pos_eventually_ae_floerConformal_add_iff_eq_of_forall
    (ω : SymplecticForm V) {U : ℝ → Set (ℝ × ℝ)} {ρ : ℝ → ℝ × ℝ → ℝ}
    (hρ : ∀ R, HasBoundedGeometry (U R) (ρ R)) (hU : ∀ᶠ R in atTop, (U R)ᶜ.Finite)
    {J : ℝ → ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt : ℝ → ℝ × ℝ → V → ℝ}
    {w : ℝ → ℝ × ℝ → V} {B' CF κ E : ℝ} (hκ : 0 < κ) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p)
    (hpt : p ≠ ∞) (hE : ∀ᶠ R in atTop, ‖continuousValue (V := V) p (hρ R)‖ ≤ E)
    (hw : ∀ᶠ R in atTop, ContinuousOn (w R) (U R))
    (hwB : ∀ᶠ R in atTop, ∀ z ∈ U R, ‖(√(ρ R z))⁻¹ • fderiv ℝ (w R) z (0, 1)‖ ≤ B')
    (hF : ∀ᶠ R in atTop,
      MemLp (fun z ↦ (√(ρ R z))⁻¹ •
          ω.floerOperator (fun z y ↦ (J R z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R)
            (w R) z) p
          (areaMeasure (U R) (ρ R)) ∧
        (eLpNorm (fun z ↦ (√(ρ R z))⁻¹ •
          ω.floerOperator (fun z y ↦ (J R z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R)
            (w R) z) p (areaMeasure (U R) (ρ R))).toReal ≤ CF * exp (-(κ * R)))
    {J' : ℝ → ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ → ℝ × ℝ → V → V →L[ℝ] V}
    (hJc : ∀ᶠ R in atTop, ContinuousOn
      (uncurry fun z y ↦ (J R z y).toLinearMap.toContinuousLinearMap) (U R ×ˢ univ))
    (hGc : ∀ᶠ R in atTop, ContinuousOn (uncurry (ω.floerConformalZerothOrder (ρ R)
      (fun z y ↦ (J R z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R))) (U R ×ˢ univ))
    (hJ'c : ∀ᶠ R in atTop, ContinuousOn (uncurry (J' R)) (U R ×ˢ univ))
    (hG'c : ∀ᶠ R in atTop, ContinuousOn (uncurry (G' R)) (U R ×ˢ univ))
    {CJ : ℝ} {K L M N : ℝ≥0}
    (hJC : ∀ᶠ R in atTop, ∀ z y, ‖(J R z y).toLinearMap.toContinuousLinearMap‖ ≤ CJ)
    (hJ : ∀ᶠ R in atTop, ∀ z y,
      HasFDerivAt (fun y ↦ (J R z y).toLinearMap.toContinuousLinearMap) (J' R z y) y)
    (hJ'K : ∀ᶠ R in atTop, ∀ z y, ‖J' R z y‖ ≤ K)
    (hJ'L : ∀ᶠ R in atTop, ∀ z, LipschitzWith M (J' R z))
    (hG : ∀ᶠ R in atTop, ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder (ρ R)
      (fun z y ↦ (J R z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R) z) (G' R z y) y)
    (hG'K : ∀ᶠ R in atTop, ∀ z y, ‖G' R z y‖ ≤ L)
    (hG'L : ∀ᶠ R in atTop, ∀ z, LipschitzWith N (G' R z))
    (hKs : ∀ᶠ R in atTop, ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks R z)) y)
    (hKt : ∀ᶠ R in atTop, ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt R z)) y)
    {C₁ : ℝ}
    (hQ : ∀ᶠ R in atTop, ∃ Q : Lp V p (areaMeasure (U R) (ρ R)) →L[ℝ] W1p V (U R) (ρ R) p,
      (ω.floerConformalW1pOperator (U R) (ρ R) p
        (fun z y ↦ (J R z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R) (w R)).comp Q =
          ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁)
    {C₂ : ℝ}
    (hD : ∀ᶠ R in atTop, ∀ ξ, ‖ξ‖ ≤ C₂ * ‖ω.floerConformalW1pOperator (U R) (ρ R) p
      (fun z y ↦ (J R z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R) (w R) ξ‖) :
    ∃ r > 0, ∃ C', ∃ ξ : (R : ℝ) → W1p V (U R) (ρ R) p,
      ∀ᶠ R in atTop, ‖ξ R‖ ≤ C' * exp (-(κ * R)) ∧ ‖ξ R‖ ≤ r ∧
        ∀ η : W1p V (U R) (ρ R) p, ‖η‖ ≤ r →
          ((∀ᵐ z ∂(areaMeasure (U R) (ρ R)),
            (√(ρ R z))⁻¹ • fderiv ℝ (w R) z (1, 0) +
                ((η : Lp (V × V × V) p (areaMeasure (U R) (ρ R))) z).2.1 +
              (J R z (w R z + continuousValue p (hρ R) η z)).toLinearMap
                ((√(ρ R z))⁻¹ • fderiv ℝ (w R) z (0, 1) +
                  ((η : Lp (V × V × V) p (areaMeasure (U R) (ρ R))) z).2.2) +
              ω.floerConformalZerothOrder (ρ R)
                (fun z y ↦ (J R z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R) z
                (w R z + continuousValue p (hρ R) η z) = 0) ↔ η = ξ R) := by
  obtain ⟨C', hξ⟩ :=
    ω.exists_eventually_exists_norm_le_ae_floerConformal_add_of_forall_hasBoundedGeometry hρ hU hκ
      hp hpt hE hw hwB hF hJc hGc hJ'c hG'c hJC hJ hJ'K hJ'L hG hG'K hG'L hKs hKt hQ
  obtain ⟨r, hr, hη⟩ :=
    ω.exists_pos_eventually_exists_rightInverse_ae_floerConformal_add_sub_apply_eq_of_forall hρ hU
      hκ hp hpt hE hw hwB hF hJc hGc hJ'c hG'c hJC hJ hJ'K hJ'L hG hG'K hG'L hKs hKt hQ
  obtain ⟨ξ, hξ⟩ := skolem.1 hξ
  refine ⟨r, hr, C', ξ, ?_⟩
  filter_upwards [hξ, hη, hD, (tendsto_const_mul_exp_neg_mul_atTop C' hκ).eventually_le_const hr]
    with R ⟨hξn, hξF⟩ ⟨Q, hQ, _, huniq, _⟩ hDR hC'
  refine ⟨hξn, hξn.trans hC', fun η hηn ↦ ⟨fun hηF ↦ ?_, fun h ↦ h ▸ hξF⟩⟩
  -- The kernel components vanish, as the linearized operator along `w_R` is injective.
  have h := huniq η (ξ R) hηn (hξn.trans hC') hηF hξF
  rw [sub_apply_eq_zero_of_comp_eq_id hQ hDR, sub_apply_eq_zero_of_comp_eq_id hQ hDR, sub_zero,
    norm_zero, mul_zero] at h
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h)

end TauCeti.SymplecticForm

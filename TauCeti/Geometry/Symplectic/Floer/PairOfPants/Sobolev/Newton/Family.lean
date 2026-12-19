/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.W1p
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Newton.Puncture
import TauCeti.Analysis.Normed.Operator.ApproximateInverse
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Exhaustion
import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Newton.Family
import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Regularity

/-!
# Surjectivity of gluing along a family of approximate solutions on the pair of pants

Gluing on the pair of pants `S = ℂ ∖ {0, 1}`, in the real coordinates `ℝ × ℝ ≃ ℂ`, corrects a
family of approximate solutions `w_R` of the Floer equation, indexed by a gluing parameter `R`, to
actual solutions by the Newton iteration along the family, for the cylindrical metric
`ρ (ds² + dt²)` of `S` (`TauCeti.Floer.cylindricalWeight`) and `2 < p < ∞`. Near `w_R` these
solutions are transversal and form a graph over a ball of radius `r` in `ker D_{w_R}`, uniformly in
`R` (in the namespace `TauCeti.SymplecticForm`,
`exists_pos_eventually_exists_rightInverse_ae_floerConformal_add_sub_apply_eq`, in
`TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Newton.Family`, applied to `S` with
`TauCeti.Floer.finite_compl_thricePuncturedSphereReal`).

Solutions converging to the family enter that graph. If `u_k` are solutions of the data at `R_k`,
of class `C²` on `S`, with `R_k → ∞`, and the orthonormal jets of `u_k - w_{R_k}` tend to zero in
`Lᵖ(S, ρ ds dt)`, then eventually the class `ξ_k ∈ W^{1,p}_0(S)` of that jet and its kernel
component are as small as we like, and `ξ_k` is the only solution in the ball of radius `r` with
its kernel component: `u_k` is the solution that the gluing construction attaches to a small
kernel element. This is the surjectivity of the gluing construction along the family; it uses that
`D_{w_R}` is bounded uniformly in `R`, by the bound on `ρ^(-1/2) ∂t w_R`
(`TauCeti.SymplecticForm.norm_floerConformalW1pOperator_apply_le`).

The pre-glued pair of pants (`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.Gluing`), also
with a continuation cylinder on its end
(`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Continuation.Pregluing.Gluing`), and the map
pre-glued at the recentred output end of the input-exchange family
(`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Exchange.Pregluing.Gluing`) are such families.

## Main results

In the namespace `TauCeti.SymplecticForm`:

* `exists_pos_forall_eventually_exists_rightInverse_ae_eq_orthonormalJet_sub`: solutions
  converging to the family in `W^{1,p}` are eventually glued solutions.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Chapter 10,
  on gluing by the Newton iteration near an approximate solution and on the surjectivity of the
  gluing map.
-/

public section

open Filter Set Topology Function MeasureTheory ContinuousLinearMap TauCeti.ThricePuncturedSphere
open scoped ENNReal NNReal

namespace TauCeti.SymplecticForm

open Floer Real ConformalSobolev

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt : ℝ → ℝ × ℝ → V → ℝ}

/-- The linearized operators along a family of approximate solutions are bounded uniformly in the
gluing parameter, for Floer data `(J, K_s^R, K_t^R)` whose Hamiltonians may depend on it: their
coefficient fields are bounded by the bounds on `J`, on the derivatives `J'` and `G'_R`, and on
`ρ^(-1/2) ∂t w_R`. -/
private theorem eventually_norm_floerConformalW1pOperator_apply_le (ω : SymplecticForm V)
    {w : ℝ → ℝ × ℝ → V} {B' : ℝ}
    (hw : ∀ᶠ R in atTop, ContinuousOn (w R) thricePuncturedSphereReal)
    (hwB : ∀ᶠ R in atTop, ∀ z ∈ thricePuncturedSphereReal,
      ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ (w R) z (0, 1)‖ ≤ B')
    (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ → ℝ × ℝ → V → V →L[ℝ] V}
    (hJc : ContinuousOn (uncurry fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (thricePuncturedSphereReal ×ˢ univ))
    (hJ'c : ContinuousOn (uncurry J') (thricePuncturedSphereReal ×ˢ univ))
    (hG'c : ∀ R, ContinuousOn (uncurry (G' R)) (thricePuncturedSphereReal ×ˢ univ))
    {CJ : ℝ} {K L : ℝ≥0}
    (hJC : ∀ z y, ‖(J z y).toLinearMap.toContinuousLinearMap‖ ≤ CJ)
    (hJ : ∀ z y, HasFDerivAt (fun y ↦ (J z y).toLinearMap.toContinuousLinearMap) (J' z y) y)
    (hJ'K : ∀ z y, ‖J' z y‖ ≤ K)
    (hG : ∀ R z y, HasFDerivAt (ω.floerConformalZerothOrder cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R) z) (G' R z y) y)
    (hG'K : ∀ R z y, ‖G' R z y‖ ≤ L)
    (hKs : ∀ R z y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks R z)) y)
    (hKt : ∀ R z y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt R z)) y) :
    ∀ᶠ R in atTop, ∀ y : W1p V thricePuncturedSphereReal cylindricalWeight p,
      ‖ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R) (w R) y‖ ≤
        (1 + max CJ 0 + (K * max B' 0 + L)) * ‖y‖ := by
  have hS := ae_areaMeasure_mem (ρ := cylindricalWeight)
    isOpen_thricePuncturedSphereReal.measurableSet
  filter_upwards [hw, hwB] with R hwR hBR y
  exact ω.norm_floerConformalW1pOperator_apply_le isWeight_cylindricalWeight hJc hJ'c (hG'c R)
    ((hwR.aestronglyMeasurable isOpen_thricePuncturedSphereReal.measurableSet).mono_ac
      areaMeasure_absolutelyContinuous)
    (fun z y ↦ (hJC z y).trans (le_max_left _ _)) hJ hJ'K (hG R) (hG'K R) (hKs R) (hKt R)
    (hS.mono fun z hz ↦ (hBR z hz).trans (le_max_left _ _)) y

/-- **Solutions converging to a family of approximate solutions are eventually glued solutions.**
Let `2 < p < ∞`, and let `w_R` be a family of approximate solutions of the Floer data
`(J, K_s^R, K_t^R)` on the pair of pants `S`, under the hypotheses of `TauCeti.SymplecticForm.`
`exists_pos_eventually_exists_rightInverse_ae_floerConformal_add_sub_apply_eq`, with `w_R` of class
`C²` on `S` for every large `R`. Let `u_k` be maps of class `C²` on `S` and `R_k → ∞` gluing
parameters such that each `u_k` solves the Floer equation of the data at `R_k` on `S`, and the
orthonormal jets of `u_k - w_{R_k}` eventually lie in `Lᵖ(S, ρ ds dt)` for the cylindrical weight
`ρ`, with `Lᵖ` norms tending to zero.

Then there is `r > 0`, the radius of the local surjectivity of gluing, such that for every `ε > 0`
and every large `k` the following holds for some right inverse `Q` of the linearized operator
`D_{w_{R_k}}` of the data at `R_k`, of norm at most `C₁`. The class `ξ ∈ W^{1,p}_0(S)` of the
orthonormal jet of `u_k - w_{R_k}` has norm at most `ε`, its kernel component
`ξ - Q (D_{w_{R_k}} ξ)` has norm at most `ε`, `w_{R_k} + ξ` solves the Floer equation of the data at
`R_k` in the orthonormal frame, and `ξ` is the only such solution of norm at most `r` with that
kernel component. For `ε ≤ r / 2`, `u_k` is thus the solution that the gluing construction attaches
to a kernel element of norm at most `r / 2`. -/
theorem exists_pos_forall_eventually_exists_rightInverse_ae_eq_orthonormalJet_sub
    (ω : SymplecticForm V) {w : ℝ → ℝ × ℝ → V} {B' CF κ : ℝ} (hκ : 0 < κ)
    (hw : ∀ᶠ R in atTop, ContDiffOn ℝ 2 (w R) thricePuncturedSphereReal)
    (hwB : ∀ᶠ R in atTop, ∀ z ∈ thricePuncturedSphereReal,
      ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ (w R) z (0, 1)‖ ≤ B')
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hpt : p ≠ ∞)
    (hF : ∀ᶠ R in atTop,
      MemLp (fun z ↦ (√(cylindricalWeight z))⁻¹ •
          ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R)
            (w R) z) p
          (areaMeasure thricePuncturedSphereReal cylindricalWeight) ∧
        (eLpNorm (fun z ↦ (√(cylindricalWeight z))⁻¹ •
          ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R)
            (w R) z) p
          (areaMeasure thricePuncturedSphereReal cylindricalWeight)).toReal ≤
          CF * exp (-(κ * R)))
    {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ → ℝ × ℝ → V → V →L[ℝ] V}
    (hJc : ContinuousOn (uncurry fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (thricePuncturedSphereReal ×ˢ univ))
    (hGc : ∀ R, ContinuousOn (uncurry (ω.floerConformalZerothOrder cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R)))
      (thricePuncturedSphereReal ×ˢ univ))
    (hJ'c : ContinuousOn (uncurry J') (thricePuncturedSphereReal ×ˢ univ))
    (hG'c : ∀ R, ContinuousOn (uncurry (G' R)) (thricePuncturedSphereReal ×ˢ univ))
    {CJ : ℝ} {K L M N : ℝ≥0}
    (hJC : ∀ z y, ‖(J z y).toLinearMap.toContinuousLinearMap‖ ≤ CJ)
    (hJ : ∀ z y, HasFDerivAt (fun y ↦ (J z y).toLinearMap.toContinuousLinearMap) (J' z y) y)
    (hJ'K : ∀ z y, ‖J' z y‖ ≤ K) (hJ'L : ∀ z, LipschitzWith M (J' z))
    (hG : ∀ R z y, HasFDerivAt (ω.floerConformalZerothOrder cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R) z) (G' R z y) y)
    (hG'K : ∀ R z y, ‖G' R z y‖ ≤ L) (hG'L : ∀ R z, LipschitzWith N (G' R z))
    (hKs : ∀ R z y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks R z)) y)
    (hKt : ∀ R z y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt R z)) y) {C₁ : ℝ}
    (hQ : ∀ᶠ R in atTop, ∃ Q : Lp V p (areaMeasure thricePuncturedSphereReal cylindricalWeight)
        →L[ℝ] W1p V thricePuncturedSphereReal cylindricalWeight p,
      (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks R) (Kt R) (w R)).comp Q =
          ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁)
    {ι : Type*} {l : Filter ι} {u : ι → ℝ × ℝ → V} {R : ι → ℝ} (hR : Tendsto R l atTop)
    (hu : ∀ k, ContDiffOn ℝ 2 (u k) thricePuncturedSphereReal)
    (huF : ∀ k, ∀ z ∈ thricePuncturedSphereReal,
      ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks (R k)) (Kt (R k))
        (u k) z = 0)
    (huj : ∀ᶠ k in l, MemLp (orthonormalJet cylindricalWeight (u k - w (R k))) p
      (areaMeasure thricePuncturedSphereReal cylindricalWeight))
    (hulim : Tendsto (fun k ↦ eLpNorm (orthonormalJet cylindricalWeight (u k - w (R k))) p
      (areaMeasure thricePuncturedSphereReal cylindricalWeight)) l (𝓝 0)) :
    ∃ r : ℝ, 0 < r ∧ ∀ ε > 0, ∀ᶠ k in l,
      ∃ Q : Lp V p (areaMeasure thricePuncturedSphereReal cylindricalWeight) →L[ℝ]
          W1p V thricePuncturedSphereReal cylindricalWeight p,
        (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks (R k)) (Kt (R k))
            (w (R k))).comp Q = ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁ ∧
        ∃ ξ : W1p V thricePuncturedSphereReal cylindricalWeight p,
          (ξ : Lp (V × V × V) p (areaMeasure thricePuncturedSphereReal cylindricalWeight))
              =ᵐ[areaMeasure thricePuncturedSphereReal cylindricalWeight]
            orthonormalJet cylindricalWeight (u k - w (R k)) ∧
          ‖ξ‖ ≤ ε ∧
          ‖ξ - Q (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks (R k)) (Kt (R k))
            (w (R k)) ξ)‖ ≤ ε ∧
          (∀ᵐ z ∂(areaMeasure thricePuncturedSphereReal cylindricalWeight),
            (√(cylindricalWeight z))⁻¹ • fderiv ℝ (w (R k)) z (1, 0) +
                ((ξ : Lp (V × V × V) p
                  (areaMeasure thricePuncturedSphereReal cylindricalWeight)) z).2.1 +
              (J z (w (R k) z +
                  continuousValue p hasBoundedGeometry_cylindricalWeight ξ z)).toLinearMap
                ((√(cylindricalWeight z))⁻¹ • fderiv ℝ (w (R k)) z (0, 1) +
                  ((ξ : Lp (V × V × V) p
                    (areaMeasure thricePuncturedSphereReal cylindricalWeight)) z).2.2) +
              ω.floerConformalZerothOrder cylindricalWeight
                (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks (R k)) (Kt (R k)) z
                (w (R k) z + continuousValue p hasBoundedGeometry_cylindricalWeight ξ z) = 0) ∧
          ∀ η : W1p V thricePuncturedSphereReal cylindricalWeight p, ‖η‖ ≤ r →
            (∀ᵐ z ∂(areaMeasure thricePuncturedSphereReal cylindricalWeight),
              (√(cylindricalWeight z))⁻¹ • fderiv ℝ (w (R k)) z (1, 0) +
                  ((η : Lp (V × V × V) p
                    (areaMeasure thricePuncturedSphereReal cylindricalWeight)) z).2.1 +
                (J z (w (R k) z +
                    continuousValue p hasBoundedGeometry_cylindricalWeight η z)).toLinearMap
                  ((√(cylindricalWeight z))⁻¹ • fderiv ℝ (w (R k)) z (0, 1) +
                    ((η : Lp (V × V × V) p
                      (areaMeasure thricePuncturedSphereReal cylindricalWeight)) z).2.2) +
                ω.floerConformalZerothOrder cylindricalWeight
                  (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks (R k)) (Kt (R k)) z
                  (w (R k) z + continuousValue p hasBoundedGeometry_cylindricalWeight η z) = 0) →
            η - Q (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
                (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks (R k)) (Kt (R k))
                (w (R k)) η) =
              ξ - Q (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
                (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks (R k)) (Kt (R k))
                (w (R k)) ξ) →
            η = ξ := by
  have hwc : ∀ᶠ R in atTop, ContinuousOn (w R) thricePuncturedSphereReal :=
    hw.mono fun _ h ↦ h.continuousOn
  -- The radius `r` and the right inverses of the local surjectivity of gluing.
  obtain ⟨r, hr, hev⟩ :=
    ω.exists_pos_eventually_exists_rightInverse_ae_floerConformal_add_sub_apply_eq
      hasBoundedGeometry_cylindricalWeight finite_compl_thricePuncturedSphereReal hκ hwc hwB hp
      hpt hF hJc hGc hJ'c hG'c hJC hJ hJ'K hJ'L hG hG'K hG'L hKs hKt hQ
  -- The operators `D_{w_R}` are bounded uniformly in `R`, by `b`.
  have hb := ω.eventually_norm_floerConformalW1pOperator_apply_le hwc hwB p hJc hJ'c hG'c hJC hJ
    hJ'K hG hG'K hKs hKt
  set b := 1 + max CJ 0 + (K * max B' 0 + L)
  have hb0 : 0 ≤ b := by positivity
  -- Beyond `R₀` every `w_R` is `C²` on `S`.
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.1 hw
  have hmax : ∀ᶠ k in l, max R₀ (R k) = R k :=
    (hR.eventually (eventually_ge_atTop R₀)).mono fun k hk ↦ max_eq_right hk
  refine ⟨r, hr, fun ε hε ↦ ?_⟩
  set c := 1 + max C₁ 0 * b with hc
  have hc1 : 1 ≤ c := by rw [hc]; nlinarith [le_max_right C₁ 0]
  set δ := min r (ε / c)
  have hδ : 0 < δ := lt_min hr (div_pos hε (by linarith))
  -- The classes `ξ_k ∈ W^{1,p}_0(S)` of the jets of `u_k - w_{R_k}` eventually have `‖ξ_k‖ ≤ δ`.
  have hsmall := eventually_exists_ae_eq_orthonormalJet_and_norm_le
    (f := fun k ↦ u k - w (max R₀ (R k)))
    (fun k ↦ toLp_orthonormalJet_mem_W1p_thricePuncturedSphereReal hpt
      ((hu k).sub (hR₀ _ (le_max_left _ _))))
    ((huj.and hmax).mono fun k ⟨h, hk⟩ ↦ by simpa only [hk] using h)
    (hulim.congr' (hmax.mono fun k hk ↦ by simp only [hk])) hδ
  filter_upwards [hsmall, hmax, hR.eventually hev, hR.eventually hb] with k ⟨ξk, hkae, hk⟩ hkm
    ⟨Q, hQR, hQn, hinj, _⟩ hbk
  simp only [hkm] at hkae
  -- `u_k` is the solution `w_{R_k} + ξ_k` in the orthonormal frame.
  have hwd (f : ℝ × ℝ → V) (hf : ContDiffOn ℝ 2 f thricePuncturedSphereReal) :
      ∀ z ∈ thricePuncturedSphereReal, DifferentiableAt ℝ f z := fun z hz ↦
    (hf.contDiffAt (isOpen_thricePuncturedSphereReal.mem_nhds hz)).differentiableAt two_ne_zero
  have hξF := ae_floerConformal_add_of_floerOperator_eq_zero hasBoundedGeometry_cylindricalWeight
    hp hpt (hwd _ (hR₀ _ (hkm ▸ le_max_left _ _))) (hwd _ (hu k)) (huF k) hkae
  refine ⟨Q, hQR, hQn, ξk, hkae, ?_, ?_, hξF, fun η hη hηF hηk ↦ ?_⟩
  · exact hk.trans ((min_le_right _ _).trans (div_le_self hε.le hc1))
  · -- The kernel component is at most `(1 + ‖Q‖ b) ‖ξ_k‖ ≤ c δ ≤ ε`.
    calc _ ≤ c * ‖ξk‖ :=
          norm_sub_apply_le_of_opNorm_le_of_norm_le Q (hQn.trans (le_max_left _ _)) (hbk _)
      _ ≤ c * δ := mul_le_mul_of_nonneg_left hk (by linarith)
      _ ≤ c * (ε / c) := mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith)
      _ = ε := mul_div_cancel₀ ε (by linarith)
  · -- Two solutions in the ball of radius `r` with equal kernel components agree.
    have hle := hinj η ξk hη (hk.trans (min_le_left _ _)) hηF hξF
    rw [hηk, sub_self, norm_zero, mul_zero] at hle
    exact sub_eq_zero.1 (norm_le_zero_iff.1 hle)

end TauCeti.SymplecticForm

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Plane.Pregluing.Gluing
import TauCeti.Analysis.SpecialFunctions.Exp.Limits

/-!
# The glued PSS planes are transversal and locally unique

Let `u` be a Floer plane on the positive PSS plane `ℂ`, in the real coordinates `ℝ × ℝ ≃ ℂ`, whose
end converges exponentially to a one-periodic orbit `x`, and `v` a Floer cylinder breaking off that
end at `x`, as in `TauCeti.Geometry.Symplectic.Floer.Plane.Pregluing.Gluing`, and suppose that for
every large gluing parameter `R` the linearized operator `D_{w_R} : W^{1,p}(ℂ) → Lᵖ(ℂ, ρ ds dt)`
along the pre-glued plane `w_R = preglueEnd x u v R`, `2 < p < ∞`, has a right inverse of norm at
most `C₁`. Then for every large `R` the Newton iteration corrects `w_R` to a solution `w_R + ξ` of
the Floer equation in jet form, with `‖ξ‖ ≤ C' e^{-κ R}`
(`TauCeti.Floer.PSSPlane.exists_eventually_exists_norm_le_ae_floerConformal_preglueEnd_add`), and
these solutions are classical
(`TauCeti.Floer.PSSPlane.exists_eventually_exists_floerOperator_eq_zero_preglueEnd`). This file
proves the two further properties of the glued planes that the gluing theorem needs, each uniformly
in `R`, in the namespace `TauCeti.Floer.PSSPlane`:

* **Transversality.** There is `r > 0`, independent of `R`, such that the derivative of the
  conformal Floer section around `w_R` (`TauCeti.SymplecticForm.floerConformalSection`) has a right
  inverse of norm at most `2 C₁` at every `y` with `‖y‖ ≤ r`, and the glued correction `ξ` lies in
  that ball
  (`exists_eventually_forall_norm_le_exists_rightInverse_fderiv_floerConformalSection_preglueEnd`).
  So the glued plane is a transversal zero, and so is every zero within `r` of `w_R`.
* **Local surjectivity.** There is `r > 0`, independent of `R`, such that for every large `R` some
  right inverse `Q` of `D_{w_R}` of norm at most `C₁` parametrizes the solutions `w_R + ξ` with
  `‖ξ‖ ≤ r` by their kernel components `ξ - Q (D_{w_R} ξ) ∈ ker D_{w_R}`: two of them satisfy
  `‖ξ - η‖ ≤ 2 ‖(ξ - Q (D_{w_R} ξ)) - (η - Q (D_{w_R} η))‖`, and every `k ∈ ker D_{w_R}` with
  `‖k‖ ≤ r / 2` is the kernel component of one of them
  (`exists_pos_eventually_exists_rightInverse_ae_floerConformal_preglueEnd_add_sub_apply_eq`). So
  every solution within `r` of `w_R` whose kernel component has norm at most `r / 2` is reached
  from the solution with kernel component `0` by moving its kernel component.

These are the statements that
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.GluedSolution` proves for the pair of
pants. The plane has no puncture in the real coordinates, so the Newton step for the cylindrical
metric of the plane
(`TauCeti.SymplecticForm.exists_rightInverse_fderiv_floerConformalSection_of_mul_norm_le`,
`TauCeti.SymplecticForm.one_sub_mul_norm_sub_le_norm_sub_sub_of_ae_floerConformal_add`,
`TauCeti.SymplecticForm.exists_norm_sub_le_ae_floerConformal_add_and_sub_apply_eq`) applies as it
stands, with the bound on `ρ^(-1/2) ∂t w_R` that
`TauCeti.Floer.PSSPlane.exists_eventually_forall_norm_inv_sqrt_smul_fderiv_preglueEnd_apply_le`
gives uniformly in `R`. The uniform right inverses on `W^{1,p}(ℂ)` are a hypothesis here, as in
the Newton step; they hold when `u` and `v` are regular (in the namespace
`TauCeti.Floer.PSSPlane`,
`exists_eventually_exists_rightInverse_floerConformalW1pOperator_preglueEnd`).

## Main results

* `TauCeti.Floer.PSSPlane.`
  `exists_eventually_forall_norm_le_exists_rightInverse_fderiv_floerConformalSection_preglueEnd`:
  the glued planes are transversal, uniformly in `R`.
* `TauCeti.Floer.PSSPlane.`
  `exists_pos_eventually_exists_rightInverse_ae_floerConformal_preglueEnd_add_sub_apply_eq`:
  near `w_R` the solutions form a graph over a ball in `ker D_{w_R}`, uniformly in `R`.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  gluing of Floer cylinders to the ends of the PSS planes.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Chapter 10,
  on gluing by the Newton iteration near a pre-glued curve.
-/

public section

open Filter Set Topology Function MeasureTheory ContinuousLinearMap Real TauCeti.ConformalSobolev
open TauCeti.Complex (realChart)
open scoped ENNReal NNReal

namespace TauCeti.Floer.PSSPlane

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The uniform setup of the Newton step around the pre-glued planes `w_R = preglueEnd x u v R`.
There are a bound `B' ≥ 0` and a radius `r > 0`, independent of `R`, such that `2 c Λ r ≤ 1` for
every `c ≤ C₁`, where `Λ = ‖e‖ (2 K + M B' + N)` with `e` the Sobolev embedding, and such that for
every large `R` the map `w_R` is measurable for the area measure and `ρ^(-1/2) ∂t w_R` is bounded
by `B'` on the plane. -/
private theorem exists_pos_eventually_aestronglyMeasurable_preglueEnd_and_norm_le
    {x X : ℝ → V} (hx : ∀ t, HasDerivAt x (X t) t) (hxp : Periodic x 1) {u v : ℝ × ℝ → V}
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1) {B C κ : ℝ} (hκ : 0 < κ)
    (huB : ∀ z, ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ u z‖ ≤ B)
    (hvB : ∀ z, ‖fderiv ℝ v z‖ ≤ B)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ realChart positive.cylindricalEndLift) (s, t) - x t‖ ≤ C * exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ realChart positive.cylindricalEndLift) (s, t) - (snd ℝ ℝ ℝ).smulRight (X t)‖ ≤
        C * exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * exp (κ * s))
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (K M N : ℝ≥0) (C₁ : ℝ) :
    ∃ B' r : ℝ, 0 ≤ B' ∧ 0 < r ∧
      (∀ c ≤ C₁, 2 * c * (‖continuousValue (V := V) p hasBoundedGeometry_cylindricalWeight‖ *
        (2 * K + M * B' + N)) * r ≤ 1) ∧
      ∀ᶠ R in atTop,
        AEStronglyMeasurable (preglueEnd x u v R) (areaMeasure univ cylindricalWeight) ∧
          ∀ z, ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ (preglueEnd x u v R) z (0, 1)‖ ≤ B' := by
  obtain ⟨B', hB'⟩ := exists_eventually_forall_norm_inv_sqrt_smul_fderiv_preglueEnd_apply_le hx
    hxp (hu.differentiable one_ne_zero) (hv.differentiable one_ne_zero) hvp hκ.le huB hvB hux hdux
    hvx
  set Λ := ‖continuousValue (V := V) p hasBoundedGeometry_cylindricalWeight‖ *
    (2 * K + M * max B' 0 + N)
  have hxc : Continuous x := continuous_iff_continuousAt.2 fun t ↦ (hx t).continuousAt
  refine ⟨max B' 0, 1 / (2 * max C₁ 0 * Λ + 1), le_max_right _ _, by positivity, fun c hc ↦ ?_,
    ?_⟩
  · calc 2 * c * Λ * (1 / (2 * max C₁ 0 * Λ + 1))
        ≤ 2 * max C₁ 0 * Λ * (1 / (2 * max C₁ 0 * Λ + 1)) := by
          gcongr
          exact hc.trans (le_max_left _ _)
      _ ≤ 1 := by
          rw [mul_one_div]
          exact div_le_one_of_le₀ (by linarith) (by positivity)
  · filter_upwards [hB', eventually_ge_atTop 1] with R hBR hR1
    exact ⟨(contDiff_preglueEnd (n := 0) (contDiff_zero.2 hxc) hxp (hu.of_le (by norm_num))
      (hv.of_le (by norm_num)) hvp hR1).continuous.aestronglyMeasurable,
      fun z ↦ (hBR z).trans (le_max_left _ _)⟩

variable {H : ℝ → V → ℝ} {J : ℝ × ℝ → V → AlmostComplexStructure V}
  {Je : ℝ → V → AlmostComplexStructure V} {r : ℝ} {Ks Kt : ℝ × ℝ → V → ℝ}

/-- **The glued PSS planes are transversal.** Under the hypotheses of
`TauCeti.Floer.PSSPlane.exists_eventually_exists_norm_le_ae_floerConformal_preglueEnd_add`, there
are `C'` and `r > 0` such that for every large gluing parameter `R` the following hold, for the
conformal Floer section `S_R` around the pre-glued plane `w_R = preglueEnd x u v R`
(`TauCeti.SymplecticForm.floerConformalSection`):

* at every `y ∈ W^{1,p}(ℂ)` with `‖y‖ ≤ r`, the derivative of `S_R` has a bounded linear right
  inverse of norm at most `2 C₁`, so it is onto;
* some `ξ ∈ W^{1,p}(ℂ)` with `‖ξ‖ ≤ C' e^{-κ R}` and `‖ξ‖ ≤ r` makes `w_R + ξ` a solution of the
  Floer equation in jet form, as in
  `TauCeti.Floer.PSSPlane.exists_eventually_exists_norm_le_ae_floerConformal_preglueEnd_add`.

The solutions `w_R + y` in jet form are the zeros of `y ↦ c_R + S_R(y)`, with `c_R` the defect of
`w_R` (`TauCeti.SymplecticForm.add_floerConformalSection_eq_zero_iff`), whose derivative is that of
`S_R`. So the glued plane is a transversal zero, and so is every zero within `r` of `0`; the radius
`r` and the bound on the right inverses do not depend on `R`. -/
theorem exists_eventually_forall_norm_le_exists_rightInverse_fderiv_floerConformalSection_preglueEnd
    (ω : SymplecticForm V)
    (hH : Periodic H 1) (hHs : ContDiff ℝ 2 (uncurry H))
    (hJeq : ∀ ζ : ℝ × ℝ, r < ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    (hK : ∀ ζ : ℝ × ℝ, r < ζ.1 →
      Ks (realChart positive.cylindricalEndLift ζ) = (fun y ↦ positive.perturbation H
        (Complex.equivRealProdCLM.symm (realChart positive.cylindricalEndLift ζ)) y 1) ∧
      Kt (realChart positive.cylindricalEndLift ζ) = (fun y ↦ positive.perturbation H
        (Complex.equivRealProdCLM.symm (realChart positive.cylindricalEndLift ζ)) y Complex.I))
    (hJe : Continuous (uncurry fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap))
    {x : ℝ → V} (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiff ℝ 1 u)
    (huF : ∀ z, ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u z = 0)
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H p.2) v z = 0)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ realChart positive.cylindricalEndLift) (s, t) - x t‖ ≤ C * exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ realChart positive.cylindricalEndLift) (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (H t) (x t))‖ ≤ C * exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (H t) (x t))‖ ≤ C * exp (κ * s))
    {B : ℝ} (huB : ∀ z, ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ u z‖ ≤ B)
    (hvB : ∀ z, ‖fderiv ℝ v z‖ ≤ B)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hpt : p ≠ ∞)
    {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}
    (hJc : Continuous (uncurry fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap))
    (hGc : Continuous (uncurry (ω.floerConformalZerothOrder cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt)))
    (hJ'c : Continuous (uncurry J')) (hG'c : Continuous (uncurry G'))
    {CJ : ℝ} {K L M N : ℝ≥0}
    (hJC : ∀ z y, ‖(J z y).toLinearMap.toContinuousLinearMap‖ ≤ CJ)
    (hJ : ∀ z y, HasFDerivAt (fun y ↦ (J z y).toLinearMap.toContinuousLinearMap) (J' z y) y)
    (hJ'K : ∀ z y, ‖J' z y‖ ≤ K) (hJ'L : ∀ z, LipschitzWith M (J' z))
    (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'L : ∀ z, LipschitzWith N (G' z))
    (hKs : ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks z)) y)
    (hKt : ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt z)) y) {C₁ : ℝ}
    (hQ : ∀ᶠ R in atTop, ∃ Q : Lp V p (areaMeasure univ cylindricalWeight) →L[ℝ]
        W1p V univ cylindricalWeight p,
      (ω.floerConformalW1pOperator univ cylindricalWeight p
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
        (preglueEnd x u v R)).comp Q = ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁) :
    ∃ C' r : ℝ, 0 < r ∧ ∀ᶠ R in atTop,
      (∀ y : W1p V univ cylindricalWeight p, ‖y‖ ≤ r →
        ∃ Q : Lp V p (areaMeasure univ cylindricalWeight) →L[ℝ] W1p V univ cylindricalWeight p,
          (fderiv ℝ (ω.floerConformalSection cylindricalWeight
              (continuousValue p hasBoundedGeometry_cylindricalWeight)
              (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
              (preglueEnd x u v R)) y).comp Q = ContinuousLinearMap.id ℝ _ ∧
            ‖Q‖ ≤ 2 * C₁) ∧
      ∃ ξ : W1p V univ cylindricalWeight p,
        ‖ξ‖ ≤ C' * exp (-(κ * R)) ∧ ‖ξ‖ ≤ r ∧
        ∀ᵐ z ∂(areaMeasure univ cylindricalWeight),
        (√(cylindricalWeight z))⁻¹ • fderiv ℝ (preglueEnd x u v R) z (1, 0) +
            ((ξ : Lp (V × V × V) p (areaMeasure univ cylindricalWeight)) z).2.1 +
          (J z (preglueEnd x u v R z +
              continuousValue p hasBoundedGeometry_cylindricalWeight ξ z)).toLinearMap
            ((√(cylindricalWeight z))⁻¹ • fderiv ℝ (preglueEnd x u v R) z (0, 1) +
              ((ξ : Lp (V × V × V) p (areaMeasure univ cylindricalWeight)) z).2.2) +
          ω.floerConformalZerothOrder cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt z
            (preglueEnd x u v R z + continuousValue p hasBoundedGeometry_cylindricalWeight ξ z) =
          0 := by
  -- Uniformly in `R`: the glued solutions of norm `O(e^{-κ R})`, and a bound `B'` on the
  -- `t`-derivative of `w_R` in the cylindrical metric.
  obtain ⟨C', hC'⟩ := exists_eventually_exists_norm_le_ae_floerConformal_preglueEnd_add ω hH hHs
    hJeq hK hJe hx hxp hu huF hv hvp hvF hκ hux hdux hvx hdvx huB hvB hp hpt hJc hGc hJ'c hG'c hJC
    hJ hJ'K hJ'L hG hG'K hG'L hKs hKt hQ
  obtain ⟨B', r, hB'0, hr0, hrΛ, hR⟩ :=
    exists_pos_eventually_aestronglyMeasurable_preglueEnd_and_norm_le hx hxp hu hv hvp hκ huB hvB
      hux hdux hvx p K M N C₁
  have hexp := tendsto_const_mul_exp_neg_mul_atTop C' hκ
  refine ⟨C', r, hr0, ?_⟩
  filter_upwards [hC', hQ, hR, hexp.eventually (gt_mem_nhds hr0)]
    with R ⟨ξ, hξn, hξ⟩ ⟨Q, hQR, hQn⟩ ⟨hw, hBR⟩ hRr
  refine ⟨fun y hy ↦ ?_, ξ, hξn, hξn.trans hRr.le, hξ⟩
  -- `‖y‖ ≤ r` is small against `‖Q‖ ≤ C₁` and the coefficient bounds.
  have hsmall := (mul_le_mul_of_nonneg_left hy (by positivity)).trans (hrΛ ‖Q‖ hQn)
  -- The right inverse `Q` of `D_{w_R}` gives one of the derivative of the section at `y`.
  obtain ⟨Q', hQ', hQ'n⟩ :=
    SymplecticForm.exists_rightInverse_fderiv_floerConformalSection_of_mul_norm_le
    hasBoundedGeometry_cylindricalWeight hp hpt hJc.continuousOn hGc.continuousOn
    hJ'c.continuousOn hG'c.continuousOn hw hBR hJC hJ hJ'K hJ'L hG hG'K hG'L (fun z ↦ hKs z _)
    (fun z ↦ hKt z _) hQR hsmall
  exact ⟨Q', hQ', hQ'n.trans (by gcongr)⟩

/-- **Near the pre-glued PSS plane, the solutions form a graph over the kernel.** Under the
hypotheses of
`TauCeti.Floer.PSSPlane.exists_eventually_exists_norm_le_ae_floerConformal_preglueEnd_add`, there is
`r > 0` such that for every large gluing parameter `R` the linearized operator `D_{w_R}` along the
pre-glued plane `w_R = preglueEnd x u v R` has a right inverse `Q` of norm at most `C₁` for which
the solutions `w_R + ξ` of the Floer equation in jet form with `‖ξ‖ ≤ r` are parametrized by their
kernel components `ξ - Q (D_{w_R} ξ) ∈ ker D_{w_R}`:

* two such solutions `w_R + ξ` and `w_R + η` satisfy
  `‖ξ - η‖ ≤ 2 ‖(ξ - Q (D_{w_R} ξ)) - (η - Q (D_{w_R} η))‖`, so a solution is determined by its
  kernel component;
* every `k ∈ ker D_{w_R}` with `‖k‖ ≤ r / 2` is the kernel component of such a solution.

The radius `r` does not depend on `R`. So every solution within `r` of `w_R` whose kernel component
has norm at most `r / 2` is reached from the solution with kernel component `0` by moving its kernel
component in `ker D_{w_R}`: this is the local form of the surjectivity of the gluing map. -/
theorem exists_pos_eventually_exists_rightInverse_ae_floerConformal_preglueEnd_add_sub_apply_eq
    (ω : SymplecticForm V)
    (hH : Periodic H 1) (hHs : ContDiff ℝ 2 (uncurry H))
    (hJeq : ∀ ζ : ℝ × ℝ, r < ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    (hK : ∀ ζ : ℝ × ℝ, r < ζ.1 →
      Ks (realChart positive.cylindricalEndLift ζ) = (fun y ↦ positive.perturbation H
        (Complex.equivRealProdCLM.symm (realChart positive.cylindricalEndLift ζ)) y 1) ∧
      Kt (realChart positive.cylindricalEndLift ζ) = (fun y ↦ positive.perturbation H
        (Complex.equivRealProdCLM.symm (realChart positive.cylindricalEndLift ζ)) y Complex.I))
    (hJe : Continuous (uncurry fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap))
    {x : ℝ → V} (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiff ℝ 1 u)
    (huF : ∀ z, ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u z = 0)
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H p.2) v z = 0)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ realChart positive.cylindricalEndLift) (s, t) - x t‖ ≤ C * exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ realChart positive.cylindricalEndLift) (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (H t) (x t))‖ ≤ C * exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (H t) (x t))‖ ≤ C * exp (κ * s))
    {B : ℝ} (huB : ∀ z, ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ u z‖ ≤ B)
    (hvB : ∀ z, ‖fderiv ℝ v z‖ ≤ B)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hpt : p ≠ ∞)
    {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}
    (hJc : Continuous (uncurry fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap))
    (hGc : Continuous (uncurry (ω.floerConformalZerothOrder cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt)))
    (hJ'c : Continuous (uncurry J')) (hG'c : Continuous (uncurry G'))
    {CJ : ℝ} {K L M N : ℝ≥0}
    (hJC : ∀ z y, ‖(J z y).toLinearMap.toContinuousLinearMap‖ ≤ CJ)
    (hJ : ∀ z y, HasFDerivAt (fun y ↦ (J z y).toLinearMap.toContinuousLinearMap) (J' z y) y)
    (hJ'K : ∀ z y, ‖J' z y‖ ≤ K) (hJ'L : ∀ z, LipschitzWith M (J' z))
    (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'L : ∀ z, LipschitzWith N (G' z))
    (hKs : ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks z)) y)
    (hKt : ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt z)) y) {C₁ : ℝ}
    (hQ : ∀ᶠ R in atTop, ∃ Q : Lp V p (areaMeasure univ cylindricalWeight) →L[ℝ]
        W1p V univ cylindricalWeight p,
      (ω.floerConformalW1pOperator univ cylindricalWeight p
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
        (preglueEnd x u v R)).comp Q = ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ R in atTop,
      ∃ Q : Lp V p (areaMeasure univ cylindricalWeight) →L[ℝ] W1p V univ cylindricalWeight p,
        (ω.floerConformalW1pOperator univ cylindricalWeight p
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
            (preglueEnd x u v R)).comp Q = ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁ ∧
        (∀ ξ η : W1p V univ cylindricalWeight p, ‖ξ‖ ≤ r → ‖η‖ ≤ r →
          (∀ᵐ z ∂(areaMeasure univ cylindricalWeight),
            (√(cylindricalWeight z))⁻¹ • fderiv ℝ (preglueEnd x u v R) z (1, 0) +
                ((ξ : Lp (V × V × V) p (areaMeasure univ cylindricalWeight)) z).2.1 +
              (J z (preglueEnd x u v R z +
                  continuousValue p hasBoundedGeometry_cylindricalWeight ξ z)).toLinearMap
                ((√(cylindricalWeight z))⁻¹ • fderiv ℝ (preglueEnd x u v R) z (0, 1) +
                  ((ξ : Lp (V × V × V) p (areaMeasure univ cylindricalWeight)) z).2.2) +
              ω.floerConformalZerothOrder cylindricalWeight
                (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt z
                (preglueEnd x u v R z +
                  continuousValue p hasBoundedGeometry_cylindricalWeight ξ z) =
              0) →
          (∀ᵐ z ∂(areaMeasure univ cylindricalWeight),
            (√(cylindricalWeight z))⁻¹ • fderiv ℝ (preglueEnd x u v R) z (1, 0) +
                ((η : Lp (V × V × V) p (areaMeasure univ cylindricalWeight)) z).2.1 +
              (J z (preglueEnd x u v R z +
                  continuousValue p hasBoundedGeometry_cylindricalWeight η z)).toLinearMap
                ((√(cylindricalWeight z))⁻¹ • fderiv ℝ (preglueEnd x u v R) z (0, 1) +
                  ((η : Lp (V × V × V) p (areaMeasure univ cylindricalWeight)) z).2.2) +
              ω.floerConformalZerothOrder cylindricalWeight
                (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt z
                (preglueEnd x u v R z +
                  continuousValue p hasBoundedGeometry_cylindricalWeight η z) =
              0) →
          ‖ξ - η‖ ≤ 2 * ‖(ξ - Q (ω.floerConformalW1pOperator univ cylindricalWeight p
              (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
              (preglueEnd x u v R) ξ)) -
            (η - Q (ω.floerConformalW1pOperator univ cylindricalWeight p
              (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
              (preglueEnd x u v R) η))‖) ∧
        ∀ k : W1p V univ cylindricalWeight p,
          ω.floerConformalW1pOperator univ cylindricalWeight p
              (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
              (preglueEnd x u v R) k = 0 →
          ‖k‖ ≤ r / 2 →
          ∃ ξ : W1p V univ cylindricalWeight p, ‖ξ‖ ≤ r ∧
            (∀ᵐ z ∂(areaMeasure univ cylindricalWeight),
              (√(cylindricalWeight z))⁻¹ • fderiv ℝ (preglueEnd x u v R) z (1, 0) +
                  ((ξ : Lp (V × V × V) p (areaMeasure univ cylindricalWeight)) z).2.1 +
                (J z (preglueEnd x u v R z +
                    continuousValue p hasBoundedGeometry_cylindricalWeight ξ z)).toLinearMap
                  ((√(cylindricalWeight z))⁻¹ • fderiv ℝ (preglueEnd x u v R) z (0, 1) +
                    ((ξ : Lp (V × V × V) p (areaMeasure univ cylindricalWeight)) z).2.2) +
                ω.floerConformalZerothOrder cylindricalWeight
                  (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt z
                  (preglueEnd x u v R z +
                  continuousValue p hasBoundedGeometry_cylindricalWeight ξ z) =
                0) ∧
            ξ - Q (ω.floerConformalW1pOperator univ cylindricalWeight p
              (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
              (preglueEnd x u v R) ξ) = k := by
  -- Uniformly in `R`: a defect `O(e^{-κ R})` in `Lᵖ`, and a bound `B'` on the `t`-derivative of
  -- `w_R` in the cylindrical metric.
  obtain ⟨CF, hCF⟩ := exists_eventually_memLp_and_eLpNorm_inv_sqrt_smul_floerOperator_preglueEnd_le
    ω hH hHs hJeq hK hJe hx hxp hu huF hv hvp hvF hκ hux hdux hvx hdvx hp.le hpt
  -- The radius `r` makes the contraction constant `‖Q‖ Λ r` at most `1 / 2`.
  obtain ⟨B', r, -, hr0, hrΛ, hR⟩ :=
    exists_pos_eventually_aestronglyMeasurable_preglueEnd_and_norm_le hx hxp hu hv hvp hκ huB hvB
      hux hdux hvx p K M N C₁
  have hexp := tendsto_const_mul_exp_neg_mul_atTop (8 * max C₁ 0 * CF) hκ
  refine ⟨r, hr0, ?_⟩
  filter_upwards [hCF, hQ, hR, hexp.eventually (gt_mem_nhds hr0)]
    with R ⟨hFm, hFn⟩ ⟨Q, hQR, hQn⟩ ⟨hw, hBR⟩ hRr
  have hQ₁ : ‖Q‖ ≤ max C₁ 0 := hQn.trans (le_max_left _ _)
  have hQΛ := hrΛ ‖Q‖ hQn
  refine ⟨Q, hQR, hQn, fun ξ η hξ hη hξF hηF ↦ ?_, fun k hk hkr ↦ ?_⟩
  · -- Two solutions in the ball of radius `r` are compared through their kernel components.
    have h := SymplecticForm.one_sub_mul_norm_sub_le_norm_sub_sub_of_ae_floerConformal_add
      hasBoundedGeometry_cylindricalWeight hp hpt hJc.continuousOn hGc.continuousOn
      hJ'c.continuousOn hG'c.continuousOn hw hBR hJC hJ hJ'K hJ'L hG hG'K hG'L (fun z ↦ hKs z _)
      (fun z ↦ hKt z _) Q hξ hη hξF hηF
    nlinarith [norm_nonneg (ξ - η)]
  · -- The defect is small against `r`, so the kernel element `k` is attained.
    have hc : 8 * ‖Q‖ * (eLpNorm (fun z ↦ (√(cylindricalWeight z))⁻¹ •
        ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
          (preglueEnd x u v R) z) p (areaMeasure univ cylindricalWeight)).toReal ≤ r :=
      calc _ ≤ 8 * max C₁ 0 * (CF * exp (-(κ * R))) := by gcongr
        _ = 8 * max C₁ 0 * CF * exp (-(κ * R)) := by ring
        _ ≤ r := hRr.le
    obtain ⟨ξ, hξk, hξF, hξ⟩ :=
      SymplecticForm.exists_norm_sub_le_ae_floerConformal_add_and_sub_apply_eq
      hasBoundedGeometry_cylindricalWeight hp hpt hJc.continuousOn hGc.continuousOn
      hJ'c.continuousOn hG'c.continuousOn hw hBR hJC hJ hJ'K hJ'L hG hG'K hG'L (fun z ↦ hKs z _)
      (fun z ↦ hKt z _) hQR hFm hk hkr (r := r / 2) (by linarith) (by nlinarith [norm_nonneg Q])
    refine ⟨ξ, ?_, hξF, hξ⟩
    calc ‖ξ‖ = ‖(ξ - k) + k‖ := by rw [sub_add_cancel]
      _ ≤ ‖ξ - k‖ + ‖k‖ := norm_add_le _ _
      _ ≤ r := by linarith

end TauCeti.Floer.PSSPlane

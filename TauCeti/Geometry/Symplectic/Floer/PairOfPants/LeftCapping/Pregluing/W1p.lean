/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.LeftCapping.Pregluing.Coefficient
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Section
import TauCeti.Analysis.Sobolev.Conformal.BandChart.W1p.Convergence
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.LeftCapping.Gluing.W1p
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.Linearization
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.LpSeminorm.AbsolutelyContinuous

/-!
# Uniformly bounded right inverses on `W^{1,p}` on the capped surface pre-glued at its input end

The left unit of the pair-of-pants product is compared with continuation maps along the
input-exchange family capped at `0` on the capped surface `ℂ ∖ {1}`
(`TauCeti.Floer.cappedDomain`), with the cylindrical weight `ρ` of the capped surface
(`TauCeti.Floer.cappedCylindricalWeight`). Let `u` solve the Floer equation of data which are the
pair-of-pants datum far out on the input end at `1`, as the members
`TauCeti.Floer.cappedExchangePerturbation H L c` of that family are, converging along the input end
to an orbit `x`, and let `v` be a Floer cylinder breaking off there. Gluing the broken
configuration starts from the pre-glued map `w_R = preglueEnd 1 x u v R`
(`TauCeti.Floer.preglueEnd`). The Newton iteration that corrects `w_R` to a solution works on
`W^{1,p}`, `p > 2`, and needs a right inverse of the linearized operator
`D_{w_R} : W^{1,p}_0(ℂ ∖ {1}) → Lᵖ(ℂ ∖ {1}, ρ ds dt)` of the cylindrical metric
(`TauCeti.SymplecticForm.floerConformalW1pOperator`) whose norm does not depend on `R`.

This file proves that if the realizations `D_u : W^{1,p}_0(ℂ ∖ {1}) → Lᵖ(ℂ ∖ {1}, ρ ds dt)` and
`D_v : W^{1,p}(ℝ × S¹) → Lᵖ` have bounded right inverses, then so does `D_{w_R}` for every large
`R`, with a bound independent of `R`, for `2 ≤ p < ∞`
(`exists_eventually_exists_rightInverse_floerConformalW1pOperator_preglueEnd_of_cappedDomain`, in
the namespace `TauCeti.SymplecticForm`). It is the `W^{1,p}` counterpart of the right inverses on
`W^{1,2}` there
(`exists_eventually_exists_rightInverse_floerConformalSobolevOperator_preglueEnd_of_cappedDomain`),
and the capped-surface counterpart of the right inverses on `W^{1,p}` at an end of the pair of
pants (`exists_eventually_exists_rightInverse_floerConformalW1pOperator_preglueEnd`).

The coefficient field of `D_{w_R}` is glued from those of `D_u` and of the rotated operator of
`D_v`, read through the jet coefficient of the `W^{1,2}` transfer along the band chart of the
capped surface
(`exists_forall_pos_eventually_floerConformalJetCoeff_preglueEnd_glued_of_cappedDomain`). The
`W^{1,p}` jet coefficient of the transfer is that one times `(r √ρ) ^ (2 / p - 1)`, and the
conformal factor `r √ρ` tends to `2π` along the input end
(`TauCeti.Floer.tendsto_cappedBandChart_scale_mul_sqrt_cappedCylindricalWeight`). So read through
the `W^{1,p}` jet coefficient the coefficient fields are glued from that of `D_u` and
`(2π) ^ (2 / p - 1)` times the rotated field of `D_v`
(`TauCeti.ConformalBandChart.exists_pos_exists_forall_norm_comp_areaTransferCoeff_sub_smul_le`,
`TauCeti.ConformalBandChart.tendstoUniformlyOn_comp_areaTransferCoeff`), and the linear gluing
estimate on `W^{1,p}` at the input end of the capped surface applies
(`TauCeti.Floer.exists_forall_ge_exists_rightInverse_jetOperator_cappedEndGluing_w1p`).

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Chapter 10,
  on the uniformly bounded right inverses of glued Cauchy–Riemann operators.
* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  unit of the pair-of-pants product.
-/

public section

open Set Function Filter MeasureTheory Real TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped ENNReal

namespace TauCeti.SymplecticForm

open Floer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Uniformly bounded right inverses on `W^{1,p}` from a glued coefficient field on the capped
surface.** If the coefficient fields on conformal jets along maps `w R` of the capped surface are
glued from that along `u` and the rotated coefficient field along a cylinder `v`, read through the
jet coefficient of the `W^{1,2}` transfer along the band chart of the capped surface, and the
realizations `D_u : W^{1,p}_0(ℂ ∖ {1}) → Lᵖ(ℂ ∖ {1}, ρ ds dt)` and `D_v : W^{1,p}(ℝ × S¹) → Lᵖ`
have bounded right inverses, `2 ≤ p < ∞`, then so do the realizations along `w R` for every
large `R`, with a bound independent of `R`. -/
private theorem exists_eventually_exists_rightInverse_floerConformalW1pOperator_of_cappedDomain
    (ω : SymplecticForm V) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 ≤ p) (hpt : p ≠ ∞)
    {J₁ : ℝ → V → AlmostComplexStructure V}
    (hJ₁ : ContDiff ℝ 1 fun p : ℝ × V ↦ (J₁ p.1 p.2).toLinearMap.toContinuousLinearMap)
    {Hv : ℝ × ℝ → V → ℝ} (hHv : ContDiff ℝ 2 (uncurry Hv)) {v : ℝ × ℝ → V} (hv : ContDiff ℝ 1 v)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (J₁ p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) Hv v ζ‖ ≤ Bv)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt : ℝ × ℝ → V → ℝ} {u : ℝ × ℝ → V}
    (hM : MemLp (ω.floerConformalJetCoeff cappedCylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u) ∞
        (volume.restrict cappedDomain))
    {G : ℝ → V × V × V →L[ℝ] V}
    (hMG : TendstoUniformlyOn (fun s t ↦ (ω.floerConformalJetCoeff cappedCylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u
        (positiveEndChart one (s, t))).comp
          (cappedBandChart.transferCoeff cappedCylindricalWeight (fun _ ↦ 1) (s, t)))
      G atTop (Icc 0 1))
    (hNG : TendstoUniformlyOn (Function.curry fun ζ ↦
        (endModelRotation one (fun t ↦ J₁ t (v (ζ.1, t))) ζ).comp
          (ω.floerJetCoeff (fun p y ↦ (J₁ p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
            Hv v ζ)) G atBot (Icc 0 1))
    {w : ℝ → ℝ × ℝ → V}
    (hglued : ∃ B, ∀ δ > 0, ∀ᶠ R in atTop,
      MemLp (ω.floerConformalJetCoeff cappedCylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt (w R)) ∞
        (volume.restrict cappedDomain) ∧
      (∀ᵐ z ∂volume.restrict cappedDomain,
        ‖ω.floerConformalJetCoeff cappedCylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt (w R) z‖ ≤ B) ∧
      (∀ᵐ z ∂volume.restrict cappedDomain, (positiveEndCoord one z).1 < R →
        ‖ω.floerConformalJetCoeff cappedCylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt (w R) z -
          ω.floerConformalJetCoeff cappedCylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u z‖ ≤ δ) ∧
      (∀ᵐ ζ ∂StripSobolev.stripMeasure, R ≤ ζ.1 →
        ‖(ω.floerConformalJetCoeff cappedCylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt (w R)
            (positiveEndChart one ζ)).comp
              (cappedBandChart.transferCoeff cappedCylindricalWeight (fun _ ↦ 1) ζ) -
          (endModelRotation one (fun t ↦ J₁ t (v (ζ.1 - 2 * R, t))) (ζ.1 - 2 * R, ζ.2)).comp
            (ω.floerJetCoeff (fun p y ↦ (J₁ p.2 y).toLinearMap.toContinuousLinearMap)
              (fun _ _ ↦ 0) Hv v (ζ.1 - 2 * R, ζ.2))‖ ≤ δ))
    {Qu : Lp V p (ConformalSobolev.areaMeasure cappedDomain cappedCylindricalWeight) →L[ℝ]
      ConformalSobolev.W1p V cappedDomain cappedCylindricalWeight p}
    (hQu : (ω.floerConformalW1pOperator cappedDomain cappedCylindricalWeight p
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).comp Qu =
        ContinuousLinearMap.id ℝ _)
    {Qv : Lp V p StripSobolev.stripMeasure →L[ℝ] CylinderSobolev.W1p V p}
    (hQv : (ω.floerSobolevOperator p (fun p y ↦ (J₁ p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) Hv v).comp Qv = ContinuousLinearMap.id ℝ _) :
    ∃ C₁, ∀ᶠ R in atTop, ∃ Q : Lp V p
        (ConformalSobolev.areaMeasure cappedDomain cappedCylindricalWeight) →L[ℝ]
          ConformalSobolev.W1p V cappedDomain cappedCylindricalWeight p,
      (ω.floerConformalW1pOperator cappedDomain cappedCylindricalWeight p
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt (w R)).comp Q =
          ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁ := by
  obtain ⟨B, hglued⟩ := hglued
  obtain ⟨hRot, hRot', hFv⟩ :=
    memLp_endModelRotation_and_floerJetCoeff_of_contDiff ω one hHv hJ₁ hv hvB
  have hNB := norm_endModelRotation_comp_floerJetCoeff_le ω (q := one) hvB
  have hac := ConformalSobolev.areaMeasure_absolutelyContinuous (U := cappedDomain)
    (ρ := cappedCylindricalWeight)
  have hlim := tendsto_cappedBandChart_scale_mul_sqrt_cappedCylindricalWeight
  -- Read through the `W^{1,p}` jet coefficient, the cylinder piece is `l` times the rotated field.
  set l := (2 * π) ^ (2 / p.toReal - 1) with hl_def
  have hl : 0 < l := by positivity
  -- The limit `G` is bounded on `[0, 1]`, as a uniform limit of the bounded rotated field.
  have hGB : ∀ t ∈ Icc (0 : ℝ) 1, ‖G t‖ ≤ (1 + Bv) * Bv + 1 := fun t ht ↦ by
    obtain ⟨s, hs⟩ := (Metric.tendstoUniformlyOn_iff.1 hNG 1 one_pos).exists
    have h := hs t ht
    rw [dist_eq_norm] at h
    exact ((norm_le_norm_sub_add _ _).trans (add_le_add h.le (hNB (s, t)))).trans_eq
      (add_comm _ _)
  have hMG' := cappedBandChart.tendstoUniformlyOn_comp_areaTransferCoeff (p := p) two_pi_pos hlim
    hGB (by simpa only [cappedBandChart_chart] using hMG)
  simp only [cappedBandChart_chart] at hMG'
  have hNG' : TendstoUniformlyOn (Function.curry fun ζ ↦
      (l • endModelRotation one (fun t ↦ J₁ t (v (ζ.1, t))) ζ).comp
        (ω.floerJetCoeff (fun p y ↦ (J₁ p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          Hv v ζ)) (fun t ↦ l • G t) atBot (Icc 0 1) :=
    ((uniformContinuous_const_smul l).comp_tendstoUniformlyOn hNG).congr
      (.of_forall fun s t _ ↦ by simp [ContinuousLinearMap.smul_comp])
  have hGG' : ∀ᵐ ζ ∂StripSobolev.stripMeasure,
      (l • endModelRotation one (fun t ↦ J₁ t (v (ζ.1, t))) ζ).comp
        (l⁻¹ • endModelRotation one (fun t ↦ -J₁ t (v (ζ.1, t))) ζ) =
          ContinuousLinearMap.id ℝ V :=
    .of_forall fun ζ ↦ by
      rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, smul_smul,
        mul_inv_cancel₀ hl.ne', one_smul, endModelRotation_comp_endModelRotation_neg]
  -- The linear gluing estimate on `W^{1,p}`, with the right inverse of `D_v` after the inverse of
  -- the rescaled rotation.
  obtain ⟨δ, hδ, R₀, Cg, hglue⟩ :=
    Floer.exists_forall_ge_exists_rightInverse_jetOperator_cappedEndGluing_w1p hp hpt
      (hM.mono_ac_top hac) ((hRot.const_smul l).clm_comp ∞ hFv) hMG' hNG'
      (Q₁ := Qu) (by rwa [floerConformalW1pOperator_def] at hQu)
      (jetOperator_comp_comp_operatorMultiplication_eq_id (hRot.const_smul l)
        (hRot'.const_smul l⁻¹) hFv hGG' (by rwa [floerSobolevOperator_def] at hQv)) B
  -- Far out, fields within `η` of the rotated field through the `W^{1,2}` jet coefficient are
  -- within `δ` of `l` times it through the `W^{1,p}` jet coefficient.
  obtain ⟨η, hη, S, hS⟩ :=
    cappedBandChart.exists_pos_exists_forall_norm_comp_areaTransferCoeff_sub_smul_le (p := p)
      (V := V) (W := V) two_pi_pos hlim (fun _ ↦ 1) ((1 + Bv) * Bv) hδ
  refine ⟨Cg, ?_⟩
  filter_upwards [hglued (min η δ) (lt_min hη hδ), eventually_ge_atTop R₀, eventually_ge_atTop S]
    with R ⟨hM', hM'B, hcore, hend⟩ hR hRS
  obtain ⟨Q, hQ, hQn⟩ := hglue R hR _ (hM'.mono_ac_top hac) (hac.ae_le hM'B)
    (hac.ae_le (hcore.mono fun z h hz ↦ (h hz).trans (min_le_right _ _)))
    (hend.mono fun ζ h hζ ↦ by
      rw [Pi.smul_apply, ContinuousLinearMap.smul_comp]
      exact hS ζ (hRS.trans hζ) _ _ (hNB _) ((h hζ).trans (min_le_left _ _)))
  exact ⟨Q, by rwa [floerConformalW1pOperator_def], hQn⟩

/-- **Uniformly bounded right inverses on `W^{1,p}` on the capped surface pre-glued at its input
end.** Let `2 ≤ p < ∞`. Under the hypotheses of
`exists_forall_pos_eventually_floerConformalJetCoeff_preglueEnd_glued_of_cappedDomain`, if the
linearized operators `D_u : W^{1,p}_0(ℂ ∖ {1}) → Lᵖ(ℂ ∖ {1}, ρ ds dt)` of the cylindrical metric of
the capped surface and `D_v : W^{1,p}(ℝ × S¹) → Lᵖ` have bounded right inverses, then there is a
constant `C₁` such that for every large gluing parameter `R` the linearized operator
`D_{w_R} : W^{1,p}_0(ℂ ∖ {1}) → Lᵖ(ℂ ∖ {1}, ρ ds dt)` along the pre-glued map
`w_R = TauCeti.Floer.preglueEnd 1 x u v R` has a right inverse of norm at most `C₁`. For `p > 2`
these are the right inverses that the Newton iteration of gluing takes as its hypothesis. -/
theorem exists_eventually_exists_rightInverse_floerConformalW1pOperator_preglueEnd_of_cappedDomain
    (ω : SymplecticForm V) {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ContDiff ℝ 2 (uncurry (H one))) {J₁ : ℝ → V → AlmostComplexStructure V}
    (hJ₁ : ContDiff ℝ 1 fun p : ℝ × V ↦ (J₁ p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJ₁p : Periodic J₁ 1) {J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJ : ∀ z ∈ cappedDomain, ∀ y, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    {T₀ : ℝ} (hT₀ : 2 ≤ T₀) (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart one ζ) = J₁ ζ.2)
    {Ks Kt : ℝ × ℝ → V → ℝ}
    (hKs : ∀ z ∈ cappedDomain, ∀ y, ContDiffAt ℝ 2 (uncurry Ks) (z, y))
    (hKt : ∀ z ∈ cappedDomain, ∀ y, ContDiffAt ℝ 2 (uncurry Kt) (z, y))
    (hK : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 →
      Ks (positiveEndChart one ζ) = (fun y ↦ pairOfPantsPerturbation H
        (Complex.equivRealProdCLM.symm (positiveEndChart one ζ)) y 1) ∧
      Kt (positiveEndChart one ζ) = fun y ↦ pairOfPantsPerturbation H
        (Complex.equivRealProdCLM.symm (positiveEndChart one ζ)) y Complex.I)
    {x : ℝ → V} (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H one t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u cappedDomain)
    (hF : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (positiveEndChart one ζ) (u (positiveEndChart one ζ)))
      (ω.perturbedFDeriv Ks Kt u (positiveEndChart one ζ) : ℝ × ℝ →ₗ[ℝ] V))
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (J₁ p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H one p.2) v z = 0)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (J₁ p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H one p.2) v ζ‖ ≤ Bv)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ positiveEndChart one) (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ positiveEndChart one) (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (H one t) (x t))‖ ≤ C * Real.exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (H one t) (x t))‖ ≤ C * Real.exp (κ * s))
    (hM : MemLp (ω.floerConformalJetCoeff cappedCylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u) ∞
      (volume.restrict cappedDomain))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 ≤ p) (hpt : p ≠ ∞)
    {Qu : Lp V p (ConformalSobolev.areaMeasure cappedDomain cappedCylindricalWeight) →L[ℝ]
      ConformalSobolev.W1p V cappedDomain cappedCylindricalWeight p}
    (hQu : (ω.floerConformalW1pOperator cappedDomain cappedCylindricalWeight p
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).comp Qu =
        ContinuousLinearMap.id ℝ _)
    {Qv : Lp V p StripSobolev.stripMeasure →L[ℝ] CylinderSobolev.W1p V p}
    (hQv : (ω.floerSobolevOperator p (fun p y ↦ (J₁ p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H one p.2) v).comp Qv = ContinuousLinearMap.id ℝ _) :
    ∃ C₁, ∀ᶠ R in atTop, ∃ Q : Lp V p
        (ConformalSobolev.areaMeasure cappedDomain cappedCylindricalWeight) →L[ℝ]
          ConformalSobolev.W1p V cappedDomain cappedCylindricalWeight p,
      (ω.floerConformalW1pOperator cappedDomain cappedCylindricalWeight p
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
          (preglueEnd one x u v R)).comp Q = ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁ := by
  obtain ⟨-, hMG, hNG, hglued⟩ :=
    exists_forall_pos_eventually_floerConformalJetCoeff_preglueEnd_glued_of_cappedDomain ω hH
      hHs hJ₁ hJ₁p hJ hT₀ hJeq hKs hKt hK hx hxp hu hF hv hvp hvF hvB hκ hux hdux hvx hdvx hM
  exact exists_eventually_exists_rightInverse_floerConformalW1pOperator_of_cappedDomain ω hp hpt
    hJ₁ (Hv := fun p ↦ H one p.2) (hHs.comp ((contDiff_fst.snd).prodMk contDiff_snd)) hv hvB hM
    hMG hNG
    (w := preglueEnd one x u v) hglued hQu hQv

end TauCeti.SymplecticForm

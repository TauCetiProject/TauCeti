/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.BandChart.W1p
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.LeftCapping.OutputEnd.W1p
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.LeftCapping.Pregluing.OutputEnd.Coefficient
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Section
import TauCeti.Analysis.Sobolev.Conformal.BandChart.W1p.Convergence
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Output
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.LpSeminorm.AbsolutelyContinuous

/-!
# Uniformly bounded right inverses on `W^{1,p}` on the capped surface at its recentred output end

The left unit of the pair-of-pants product is compared with continuation maps along the
input-exchange family capped at `0`, `K_c = TauCeti.Floer.cappedExchangePerturbation H L c`,
`0 ≤ c ≤ 1`, on the capped surface `ℂ ∖ {1}` (`TauCeti.Floer.cappedDomain`), with the cylindrical
weight `ρ` of the capped surface (`TauCeti.Floer.cappedCylindricalWeight`). Its one-dimensional
moduli spaces break off Floer cylinders at the output end recentred at `c`, read in the chart
`ζ ↦ φ'_∞(ζ) + (c, 0)` (`TauCeti.Floer.cappedOutputBandChart`). Let `u` solve the Floer equation of
data which far out there are the pair-of-pants datum, converging along the recentred output end to
an orbit `x`, and let `v` be a Floer cylinder breaking off there. Gluing the broken configuration
starts from the map `w_R = preglueAffineEnd c 1 ∞ x u v R` pre-glued at the recentred output end
(`TauCeti.Floer.preglueAffineEnd`). The Newton iteration that corrects `w_R` to a solution works on
`W^{1,p}`, `p > 2`, and takes as its hypothesis a right inverse of the linearized operator
`D_{w_R} : W^{1,p}_0(ℂ ∖ {1}) → Lᵖ(ℂ ∖ {1}, ρ ds dt)` of the cylindrical metric
(`TauCeti.SymplecticForm.floerConformalW1pOperator`) whose norm does not depend on `R`.

This file proves that if the realizations `D_u : W^{1,p}_0(ℂ ∖ {1}) → Lᵖ(ℂ ∖ {1}, ρ ds dt)` and
`D_v : W^{1,p}(ℝ × S¹) → Lᵖ` have bounded right inverses, then so does `D_{w_R}` for every large
`R`, with a bound independent of `R`, for `2 ≤ p < ∞` (in the namespace `TauCeti.SymplecticForm`,
`exists_eventually_exists_rightInverse_floerConformalW1pOperator_preglueAffineEnd_of_cappedDomain`).
It is the `W^{1,p}` counterpart of the right inverses on `W^{1,2}` there, in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.LeftCapping.Pregluing.OutputEnd.Coefficient`, the
counterpart at the recentred output end of the right inverses on `W^{1,p}` at the input end of
the capped surface,
`exists_eventually_exists_rightInverse_floerConformalW1pOperator_preglueEnd_of_cappedDomain`, and
the capped-surface counterpart of the right inverses on `W^{1,p}` at the recentred output end of the
pair of pants, `exists_eventually_exists_rightInverse_floerConformalW1pOperator_preglueAffineEnd`,
all in the same namespace.

The coefficient field along `w_R` is glued from those of `D_u` and of the rotated operator of
`D_v`, compared through the jet coefficient of the `W^{1,2}` transfer along the recentred chart (in
the namespace `TauCeti.SymplecticForm`,
`exists_forall_pos_eventually_floerConformalJetCoeff_preglueAffineEnd_glued_of_cappedDomain`). The
`W^{1,p}` jet coefficient is that one times `(r √ρ) ^ (2 / p - 1)`, and the conformal factor `r √ρ`
tends to `2π √2` along the recentred output end
(`TauCeti.Floer.tendsto_cappedOutputBandChart_scale_mul_sqrt_cappedCylindricalWeight`). So read
through the `W^{1,p}` jet coefficient the fields are glued from that of `D_u` and
`(2π √2) ^ (2 / p - 1)` times the rotated field of `D_v`
(`TauCeti.ConformalBandChart.tendstoUniformlyOn_comp_areaTransferCoeff`,
`TauCeti.ConformalBandChart.exists_pos_exists_forall_norm_comp_areaTransferCoeff_sub_smul_le`), and
the linear gluing estimate on `W^{1,p}` at the recentred output end of the capped surface applies
(`TauCeti.Floer.exists_forall_ge_exists_rightInverse_jetOperator_cappedOutputEndGluing_w1p`, in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.LeftCapping.OutputEnd.W1p`).

## Main results

* `exists_eventually_exists_rightInverse_floerConformalW1pOperator_preglueAffineEnd_of_cappedDomain`
  (in the namespace `TauCeti.SymplecticForm`): the linearized operators along the capped surface
  pre-glued at its recentred output end have right inverses on `W^{1,p}` bounded independently of
  the gluing parameter.
* `exists_eventually_exists_rightInverse_floerConformalW1pOperator_preglueAffineEnd_of_`
  `cappedExchange` (in the same namespace): the same for the capped input-exchange datum, whose
  hypotheses on the data reduce to the regularity of the Hamiltonians and of the structures.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Chapter 10,
  on the uniformly bounded right inverses of glued Cauchy–Riemann operators.
* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  unit of the pair-of-pants product.
-/

public section

open Set Function Filter Topology MeasureTheory TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped ENNReal NNReal Real

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

namespace SymplecticForm

open Floer ContinuousLinearMap

variable [FiniteDimensional ℝ V]

/-- **Uniformly bounded right inverses on `W^{1,p}` on the capped surface pre-glued at its
recentred output end.** Let `2 ≤ p < ∞`. Under the hypotheses of
`exists_forall_pos_eventually_floerConformalJetCoeff_preglueAffineEnd_glued_of_cappedDomain`, if
the linearized operators `D_u : W^{1,p}_0(ℂ ∖ {1}) → Lᵖ(ℂ ∖ {1}, ρ ds dt)` of the cylindrical
metric of the capped surface and `D_v : W^{1,p}(ℝ × S¹) → Lᵖ` have bounded right inverses, then
there is a constant `C₁` such that for every large gluing parameter `R` the linearized operator
`D_{w_R} : W^{1,p}_0(ℂ ∖ {1}) → Lᵖ(ℂ ∖ {1}, ρ ds dt)` along the map
`w_R = TauCeti.Floer.preglueAffineEnd c 1 ∞ x u v R` pre-glued at the recentred output end has a
right inverse of norm at most `C₁`. For `p > 2` these are the right inverses that the Newton
iteration of gluing at the recentred output end of the capped surface takes as its hypothesis. -/
theorem
exists_eventually_exists_rightInverse_floerConformalW1pOperator_preglueAffineEnd_of_cappedDomain
    (ω : SymplecticForm V) {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ContDiff ℝ 2 (uncurry (H inf))) {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    {Je : ℝ → V → AlmostComplexStructure V}
    (hJe : ContDiff ℝ 1 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJep : Periodic Je 1) {J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJ : ∀ z ∈ cappedDomain, ∀ y, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    {T₀ : ℝ} (hT₀ : 2 ≤ T₀)
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart inf ζ + (c, 0)) = Je ζ.2)
    {Ks Kt : ℝ × ℝ → V → ℝ}
    (hKs : ∀ z ∈ cappedDomain, ∀ y, ContDiffAt ℝ 2 (uncurry Ks) (z, y))
    (hKt : ∀ z ∈ cappedDomain, ∀ y, ContDiffAt ℝ 2 (uncurry Kt) (z, y))
    (hK : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 →
      Ks (positiveEndChart inf ζ + (c, 0)) = (fun y ↦ pairOfPantsPerturbation H
        (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y 1) ∧
      Kt (positiveEndChart inf ζ + (c, 0)) = fun y ↦ pairOfPantsPerturbation H
        (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y Complex.I)
    {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u cappedDomain)
    (hF : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (positiveEndChart inf ζ + (c, 0)) (u (positiveEndChart inf ζ + (c, 0))))
      (ω.perturbedFDeriv Ks Kt u (positiveEndChart inf ζ + (c, 0)) : ℝ × ℝ →ₗ[ℝ] V))
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H inf p.2) v z = 0)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H inf p.2) v ζ‖ ≤ Bv)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u (positiveEndChart inf (s, t) + (c, 0)) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (fun ζ ↦ u (positiveEndChart inf ζ + (c, 0))) (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t))‖ ≤
          C * Real.exp (-(κ * s)))
    (hvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t))‖ ≤ C * Real.exp (κ * s))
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
    (hQv : (ω.floerSobolevOperator p (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H inf p.2) v).comp Qv =
        ContinuousLinearMap.id ℝ _) :
    ∃ C₁, ∀ᶠ R in atTop, ∃ Q : Lp V p
        (ConformalSobolev.areaMeasure cappedDomain cappedCylindricalWeight) →L[ℝ]
          ConformalSobolev.W1p V cappedDomain cappedCylindricalWeight p,
      (ω.floerConformalW1pOperator cappedDomain cappedCylindricalWeight p
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
          (preglueAffineEnd c 1 inf x u v R)).comp Q = ContinuousLinearMap.id ℝ _ ∧
        ‖Q‖ ≤ C₁ := by
  obtain ⟨-, hMG, hNG, B, hglued⟩ :=
    exists_forall_pos_eventually_floerConformalJetCoeff_preglueAffineEnd_glued_of_cappedDomain ω
      hH hHs hc₀ hc₁ hJe hJep hJ hT₀ hJeq hKs hKt hK hx hxp hu hF hv hvp hvF hvB hκ hux' hdux'
      hvx' hdvx' hM
  obtain ⟨hRot, -, hFv⟩ := memLp_endModelRotation_and_floerJetCoeff ω hHs hJe hv hvB
  have hNB := norm_endModelRotation_comp_floerJetCoeff_le ω (q := inf) hvB
  have hac := ConformalSobolev.areaMeasure_absolutelyContinuous (U := cappedDomain)
    (ρ := cappedCylindricalWeight)
  -- The conformal factor `r √ρ` tends to `2π √2` along the recentred end, so the `W^{1,p}` jet
  -- coefficient of the transfer is eventually close to `l = (2π √2) ^ (2 / p - 1)` times that of
  -- the `W^{1,2}` one.
  have hlim := tendsto_cappedOutputBandChart_scale_mul_sqrt_cappedCylindricalWeight hc₀ hc₁
  have hl : (0 : ℝ) < 2 * π * √2 := by positivity
  set l := (2 * π * √2) ^ (2 / p.toReal - 1)
  -- The limit of the coefficient fields is bounded on `[0, 1]`, as a uniform limit of the bounded
  -- rotated field.
  have hGB (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) := le_of_tendsto
    ((continuous_norm.tendsto _).comp (hNG.tendsto_at ht)) (.of_forall fun s ↦ hNB (s, t))
  have hMG' := (cappedOutputBandChart c).tendstoUniformlyOn_comp_areaTransferCoeff (p := p) hl
    hlim hGB (by simpa only [cappedOutputBandChart_chart] using hMG)
  simp only [cappedOutputBandChart_chart] at hMG'
  -- The linear gluing estimate on `W^{1,p}` at the recentred end, with the cylinder piece `l`
  -- times the rotated field.
  obtain ⟨Q₂, hQ₂⟩ := exists_jetOperator_smul_endModelRotation_comp_floerJetCoeff_comp_eq_id ω inf
    (Hv := fun p ↦ positiveEndHamiltonian H inf p.2)
    ((contDiff_uncurry_positiveEndHamiltonian hHs).comp ((contDiff_fst.snd).prodMk contDiff_snd))
    hJe hv hvB (Real.rpow_pos_of_pos hl _).ne' hQv
  obtain ⟨δ, hδ, R₀, Cg, hglue⟩ :=
    exists_forall_ge_exists_rightInverse_jetOperator_cappedOutputEndGluing_w1p hc₀ hc₁ hp hpt
      (hM.mono_ac_top hac) ((hRot.const_smul l).clm_comp ∞ hFv) hMG'
      (((uniformContinuous_const_smul l).comp_tendstoUniformlyOn hNG).congr
        (.of_forall fun s t _ ↦ by simp [smul_comp]))
      (Q₁ := Qu) (by rwa [floerConformalW1pOperator_def] at hQu) hQ₂ B
  -- Far out, fields within `η` of the rotated field through the `W^{1,2}` jet coefficient are
  -- within `δ` of `l` times it through the `W^{1,p}` jet coefficient.
  obtain ⟨η, hη, S, hS⟩ :=
    (cappedOutputBandChart c).exists_pos_exists_forall_norm_comp_areaTransferCoeff_sub_smul_le
      (p := p) (V := V) (W := V) hl hlim (fun _ ↦ 1) ((1 + Bv) * Bv) hδ
  refine ⟨Cg, ?_⟩
  filter_upwards [hglued (min η δ) (lt_min hη hδ), eventually_ge_atTop R₀, eventually_ge_atTop S]
    with R ⟨hM', hM'B, hcore, hend⟩ hR hRS
  obtain ⟨Q, hQ, hQn⟩ := hglue R hR _ (hM'.mono_ac_top hac) (hac.ae_le hM'B)
    (hac.ae_le (hcore.mono fun z h hz ↦ (h hz).trans (min_le_right _ _)))
    (hend.mono fun ζ h hζ ↦ by
      rw [Pi.smul_apply, smul_comp]
      exact hS ζ (hRS.trans hζ) _ _ (hNB _) ((h hζ).trans (min_le_left _ _)))
  exact ⟨Q, by rwa [floerConformalW1pOperator_def], hQn⟩

/-- **Uniformly bounded right inverses along the capped surface from regular pieces.** Let
`2 ≤ p < ∞`, `0 ≤ c ≤ 1` and `L > 4`, let the Hamiltonians `H_q` be of period one and `C²`, and
let the structures `J` be `C¹` on the capped surface `ℂ ∖ {1}` and equal, at the points
`ψ(ζ) = φ'_∞(ζ) + (c, 0)` of the output end recentred at `c` with `ζ.1 ≥ R₁`, to a family `J_e(t)`
of period one, which is then `C¹` as `J` is. Let `u` solve on the capped surface the Floer
equation of the member `K_c = cappedExchangePerturbation H L c` of the capped input-exchange
family and `v` be a Floer cylinder of the end data `(J_e, H'_∞)`, converging in `C¹` at an
exponential rate to the orbit `x` along `ψ` and as `s → -∞`, as in
`exists_eventually_exists_rightInverse_floerConformalW1pOperator_preglueAffineEnd_of_cappedDomain`.
If the linearized operators `D_u : W^{1,p}_0(ℂ ∖ {1}) → Lᵖ(ℂ ∖ {1}, ρ_c ds dt)` and
`D_v : W^{1,p}(ℝ × S¹) → Lᵖ` have bounded right inverses, then there is a constant `C₁` such that
for every large `R` the linearized operator along `w_R = preglueAffineEnd c 1 ∞ x u v R` has a
right inverse of norm at most `C₁`.

This is that theorem for the capped datum, which is `C²` on the capped surface
(`TauCeti.Floer.contDiffAt_uncurry_cappedExchangePerturbation`) and far out on the recentred output
end the translated pair-of-pants datum
(`TauCeti.Floer.cappedExchangePerturbation_add_eq_of_one_lt_fst_positiveEndCoord`). -/
theorem
exists_eventually_exists_rightInverse_floerConformalW1pOperator_preglueAffineEnd_of_cappedExchange
    (ω : SymplecticForm V) {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContDiff ℝ 2 (uncurry (H q))) {L c : ℝ} (hL : 4 < L) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    {Je : ℝ → V → AlmostComplexStructure V} (hJep : Periodic Je 1)
    {J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJ : ContDiffOn ℝ 1 (uncurry fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (cappedDomain ×ˢ univ))
    {R₁ : ℝ} (hJeq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart inf ζ + (c, 0)) = Je ζ.2)
    {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u cappedDomain)
    (huF : ∀ z ∈ cappedDomain,
      ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x Complex.I)
        u z = 0)
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H inf p.2) v z = 0)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H inf p.2) v ζ‖ ≤ Bv)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u (positiveEndChart inf (s, t) + (c, 0)) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (fun ζ ↦ u (positiveEndChart inf ζ + (c, 0))) (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t))‖ ≤
          C * Real.exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t))‖ ≤ C * Real.exp (κ * s))
    (hM : MemLp (ω.floerConformalJetCoeff cappedCylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x Complex.I)
      u) ∞ (volume.restrict cappedDomain))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 ≤ p) (hpt : p ≠ ∞)
    {Qu : Lp V p (ConformalSobolev.areaMeasure cappedDomain cappedCylindricalWeight) →L[ℝ]
      ConformalSobolev.W1p V cappedDomain cappedCylindricalWeight p}
    (hQu : (ω.floerConformalW1pOperator cappedDomain cappedCylindricalWeight p
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x Complex.I)
      u).comp Qu = ContinuousLinearMap.id ℝ _)
    {Qv : Lp V p StripSobolev.stripMeasure →L[ℝ] CylinderSobolev.W1p V p}
    (hQv : (ω.floerSobolevOperator p (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H inf p.2) v).comp Qv =
        ContinuousLinearMap.id ℝ _) :
    ∃ C₁, ∀ᶠ R in atTop, ∃ Q : Lp V p
        (ConformalSobolev.areaMeasure cappedDomain cappedCylindricalWeight) →L[ℝ]
          ConformalSobolev.W1p V cappedDomain cappedCylindricalWeight p,
      (ω.floerConformalW1pOperator cappedDomain cappedCylindricalWeight p
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x Complex.I)
          (preglueAffineEnd c 1 inf x u v R)).comp Q = ContinuousLinearMap.id ℝ _ ∧
        ‖Q‖ ≤ C₁ := by
  have hS (z) (hz : z ∈ cappedDomain) (y : V) : cappedDomain ×ˢ univ ∈ 𝓝 (z, y) :=
    prod_mem_nhds (isOpen_cappedDomain.mem_nhds hz) univ_mem
  -- The capped datum is `C²` on the capped surface.
  have hK₂ (w : ℂ) (z) (hz : z ∈ cappedDomain) (y : V) :=
    contDiffAt_uncurry_cappedExchangePerturbation hH hHs hL c (mem_cappedDomain.1 hz) y w
  -- Beyond the height `max R₁ 2` of the recentred output end, the recentred chart stays in the
  -- capped surface, where `u` solves the Floer equation, and the data are the translated
  -- pair-of-pants data.
  have hmem {ζ : ℝ × ℝ} (hζ : max R₁ 2 ≤ ζ.1) : positiveEndChart inf ζ + (c, 0) ∈ cappedDomain :=
    thricePuncturedSphereReal_subset_cappedDomain
      (positiveEndChart_inf_add_mem_thricePuncturedSphereReal ((abs_of_nonneg hc₀).trans_le hc₁)
        (by linarith [le_max_right R₁ 2]))
  -- The end structures are `J` there, so they are `C¹` as `J` is on the capped surface.
  have hJe : ContDiff ℝ 1 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap :=
    contDiff_uncurry_of_eq_positiveEndChart_inf_add
      (g := fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap) hJ (fun _ ↦ hmem)
      fun ζ hζ ↦ congrArg (fun A y ↦ (A y).toLinearMap.toContinuousLinearMap)
        (hJeq ζ ((le_max_left R₁ 2).trans hζ))
  have hK (ζ : ℝ × ℝ) (hζ : max R₁ 2 ≤ ζ.1) :
      (fun y ↦ cappedExchangePerturbation H L c
          (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ + (c, 0))) y 1) =
        (fun y ↦ pairOfPantsPerturbation H
          (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y 1) ∧
      (fun y ↦ cappedExchangePerturbation H L c
          (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ + (c, 0))) y Complex.I) =
        fun y ↦ pairOfPantsPerturbation H
          (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y Complex.I := by
    have h := cappedExchangePerturbation_add_eq_of_one_lt_fst_positiveEndCoord (H := H)
      (by linarith : 2 ≤ L) hc₀ hc₁
      (by rw [fst_positiveEndCoord_positiveEndChart]; linarith [le_max_right R₁ 2])
    exact ⟨funext fun y ↦ by rw [h], funext fun y ↦ by rw [h]⟩
  exact
    exists_eventually_exists_rightInverse_floerConformalW1pOperator_preglueAffineEnd_of_cappedDomain
      ω hH (hHs inf) hc₀ hc₁ hJe hJep (fun z hz y ↦ hJ.contDiffAt (hS z hz y)) (le_max_right R₁ 2)
      (fun ζ hζ ↦ hJeq ζ ((le_max_left R₁ 2).trans hζ)) (hK₂ 1) (hK₂ Complex.I) hK hx hxp hu
      (fun ζ hζ ↦ (ω.floerOperator_eq_zero_iff J _ _ u _).1 (huF _ (hmem hζ))) hv hvp hvF hvB hκ
      hux hdux hvx hdvx hM hp hpt hQu hQv

end SymplecticForm

end TauCeti

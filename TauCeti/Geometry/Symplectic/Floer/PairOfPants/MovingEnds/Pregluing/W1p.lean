/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Gluing.W1p
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Pregluing.Linearization
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Section
import TauCeti.Analysis.Sobolev.Conformal.BandChart.W1p.Convergence
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.LpSeminorm.AbsolutelyContinuous

/-!
# Uniformly bounded right inverses on `W^{1,p}` at the output end of a sphere with moving inputs

A sphere with moving input ends is the plane minus the centers `c i` of its input ends, with
nonzero scales `a i`, and an output end at `∞` charted by the positive end chart `φ'_∞` of the
pair of pants; the associativity family of the pair-of-pants product lives on such spheres. Let
`u` solve the Floer equation far out on the output end, where the data are those of the output end
of a pair of pants, and converge there to an orbit `x`, and let `v` be a Floer cylinder breaking
off there. Gluing the broken configuration starts from the map `w_R = preglueEnd ∞ x u v R`
pre-glued at the output end (`TauCeti.Floer.preglueEnd`). The Newton iteration that corrects
`w_R` to a solution works on `W^{1,p}`, `p > 2`, and takes as its hypothesis a right inverse of
the linearized operator `D_{w_R} : W^{1,p}_0 → Lᵖ` of the metric `ρ (ds² + dt²)` of the cylindrical
weight `ρ = TauCeti.Floer.movingEndsWeight c`
(`TauCeti.SymplecticForm.floerConformalW1pOperator`) whose norm does not depend on `R`.

This file proves that if the realizations `D_u : W^{1,p}_0 → Lᵖ` on the sphere minus the centers
and `D_v : W^{1,p}(ℝ × S¹) → Lᵖ` have bounded right inverses, then so does `D_{w_R}` for every
large `R`, with a bound independent of `R`, for `2 ≤ p < ∞` (in the namespace
`TauCeti.SymplecticForm`,
`exists_eventually_exists_rightInverse_floerConformalW1pOperator_preglueEnd_of_movingEnds`). It is
the `W^{1,p}` counterpart of the right inverses on `W^{1,2}` there,
`exists_eventually_exists_rightInverse_floerConformalSobolevOperator_preglueEnd_of_movingEnds` in
the same namespace.

The coefficient field along `w_R` is glued from those of `D_u` and of the rotated operator of
`D_v`, compared through the jet coefficient of the `W^{1,2}` transfer along the output end chart
(in the namespace `TauCeti.SymplecticForm`,
`exists_forall_pos_eventually_floerConformalJetCoeff_preglueEnd_glued_of_movingEnds`). The
`W^{1,p}` jet coefficient is that one times `(r √ρ) ^ (2 / p - 1)`, and the conformal factor `r √ρ`
tends to `2π √(|ι| + 1)` along the output end
(`TauCeti.Floer.tendsto_movingEndBandChart_none_scale_mul_sqrt_movingEndsWeight`). So read through
the `W^{1,p}` jet coefficient the fields are glued from that of `D_u` and
`(2π √(|ι| + 1)) ^ (2 / p - 1)` times the rotated field of `D_v`
(`TauCeti.ConformalBandChart.tendstoUniformlyOn_comp_areaTransferCoeff`,
`TauCeti.ConformalBandChart.exists_pos_exists_forall_norm_comp_areaTransferCoeff_sub_smul_le`), and
the linear gluing estimate on `W^{1,p}` at an end of a sphere with moving input ends applies
(`TauCeti.Floer.exists_forall_ge_exists_rightInverse_jetOperator_movingEndGluing_w1p`).

The target is a symplectic vector space. The input ends are not treated here.

## Main results

* `exists_eventually_exists_rightInverse_floerConformalW1pOperator_preglueEnd_of_movingEnds`
  (in the namespace `TauCeti.SymplecticForm`): the linearized operators along a sphere with moving
  input ends pre-glued at its output end have right inverses on `W^{1,p}` bounded independently of
  the gluing parameter.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on spheres with moving punctures in the associativity of the pair-of-pants
  product, and on gluing Floer cylinders to their ends.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Chapter 10,
  on the uniformly bounded right inverses of glued Cauchy–Riemann operators.
-/

public section

open Set Function Filter Topology MeasureTheory Real TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped ENNReal NNReal

namespace TauCeti

namespace SymplecticForm

open Floer ContinuousLinearMap

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ι : Type*} [Fintype ι]

/-- **Uniformly bounded right inverses on `W^{1,p}` along a sphere with moving input ends
pre-glued at its output end.** Let `2 ≤ p < ∞`. Under the hypotheses of
`exists_eventually_exists_rightInverse_floerConformalSobolevOperator_preglueEnd_of_movingEnds`
on the centers `c i`, the scales `a i`, the data `(J, K_s, K_t)`, the map `u`, the orbit `x` and the
Floer cylinder `v`, if the linearized operators `D_u : W^{1,p}_0 → Lᵖ` on the sphere minus the
centers, for the metric of the weight `movingEndsWeight c`, and `D_v : W^{1,p}(ℝ × S¹) → Lᵖ` have
bounded right inverses, then there is a constant `C₁` such that for every large gluing parameter
`R` the linearized operator `D_{w_R} : W^{1,p}_0 → Lᵖ` along `w_R = preglueEnd ∞ x u v R` has a
right inverse of norm at most `C₁`. For `p > 2` these are the right inverses that the Newton
iteration of gluing at the output end takes as its hypothesis. -/
theorem exists_eventually_exists_rightInverse_floerConformalW1pOperator_preglueEnd_of_movingEnds
    (ω : SymplecticForm V) {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ContDiff ℝ 2 (uncurry (H inf))) {Jq : ℝ → V → AlmostComplexStructure V}
    (hJq : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jq p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJqp : Periodic Jq 1) {c a : ι → ℂ} (ha : ∀ i, a i ≠ 0)
    (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π))
    {J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJ : ∀ z ∈ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}, ∀ y, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    {T₀ : ℝ} (hT₀ : 2 ≤ T₀)
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart inf ζ) = Jq ζ.2)
    {Ks Kt : ℝ × ℝ → V → ℝ}
    (hKs : ∀ z ∈ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}, ∀ y,
      ContDiffAt ℝ 2 (uncurry Ks) (z, y))
    (hKt : ∀ z ∈ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}, ∀ y,
      ContDiffAt ℝ 2 (uncurry Kt) (z, y))
    (hK : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 →
      Ks (positiveEndChart inf ζ) = (fun y ↦ pairOfPantsPerturbation H
        (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y 1) ∧
      Kt (positiveEndChart inf ζ) = fun y ↦ pairOfPantsPerturbation H
        (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y Complex.I)
    {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V}
    (hu : ContDiffOn ℝ 1 u {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i})
    (hF : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (positiveEndChart inf ζ) (u (positiveEndChart inf ζ)))
      (ω.perturbedFDeriv Ks Kt u (positiveEndChart inf ζ) : ℝ × ℝ →ₗ[ℝ] V))
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H inf p.2) v z = 0)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H inf p.2) v ζ‖ ≤ Bv)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ positiveEndChart inf) (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ positiveEndChart inf) (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t))‖ ≤
          C * Real.exp (-(κ * s)))
    (hvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t))‖ ≤
          C * Real.exp (κ * s))
    (hM : MemLp (ω.floerConformalJetCoeff (movingEndsWeight c)
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u) ∞
        (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 ≤ p) (hpt : p ≠ ∞)
    {Qu : Lp V p (ConformalSobolev.areaMeasure
        {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)) →L[ℝ]
      ConformalSobolev.W1p V {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
        (movingEndsWeight c) p}
    (hQu : (ω.floerConformalW1pOperator {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
      (movingEndsWeight c) p (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).comp
        Qu = ContinuousLinearMap.id ℝ _)
    {Qv : Lp V p StripSobolev.stripMeasure →L[ℝ] CylinderSobolev.W1p V p}
    (hQv : (ω.floerSobolevOperator p (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H inf p.2) v).comp Qv =
        ContinuousLinearMap.id ℝ _) :
    ∃ C₁, ∀ᶠ R in atTop, ∃ Q : Lp V p (ConformalSobolev.areaMeasure
        {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)) →L[ℝ]
        ConformalSobolev.W1p V {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
          (movingEndsWeight c) p,
      (ω.floerConformalW1pOperator {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
        (movingEndsWeight c) p (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
          (preglueEnd inf x u v R)).comp Q = ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁ := by
  obtain ⟨-, hMG, hNG, B, hglued⟩ :=
    exists_forall_pos_eventually_floerConformalJetCoeff_preglueEnd_glued_of_movingEnds ω hH hHs
      hJq hJqp (fun i ↦ by linarith [hout i, norm_nonneg (a i)]) hJ hT₀ hJeq hKs hKt hK hx hxp hu
      hF hv hvp hvF hvB hκ hux' hdux' hvx' hdvx' hM
  obtain ⟨hRot, -, hFv⟩ := memLp_endModelRotation_and_floerJetCoeff ω hHs hJq hv hvB
  have hNB := norm_endModelRotation_comp_floerJetCoeff_le ω (q := inf) hvB
  have hac := ConformalSobolev.areaMeasure_absolutelyContinuous
    (U := {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}) (ρ := movingEndsWeight c)
  -- The conformal factor `r √ρ` tends to `2π √(|ι| + 1)` along the output end, so the `W^{1,p}` jet
  -- coefficient of the transfer is eventually close to `l = (2π √(|ι| + 1)) ^ (2 / p - 1)` times
  -- that of the `W^{1,2}` one.
  have hlim := tendsto_movingEndBandChart_none_scale_mul_sqrt_movingEndsWeight (c := c)
    fun i _ ↦ ha i
  have hl : (0 : ℝ) < 2 * π * √(Fintype.card ι + 1) := by positivity
  set l := (2 * π * √(Fintype.card ι + 1)) ^ (2 / p.toReal - 1)
  -- The limit of the coefficient fields is bounded on `[0, 1]`, as a uniform limit of the bounded
  -- rotated field.
  have hGB (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) := le_of_tendsto
    ((continuous_norm.tendsto _).comp (hNG.tendsto_at ht)) (.of_forall fun s ↦ hNB (s, t))
  have hMG' := ConformalBandChart.tendstoUniformlyOn_comp_areaTransferCoeff
    (movingEndBandChart c a none fun i _ ↦ ha i) (p := p) hl hlim hGB
    (by simpa only [movingEndBandChart_chart, movingEndChart_none,
      transferCoeff_movingEndBandChart_none] using hMG)
  rw [movingEndBandChart_chart] at hMG'
  -- The linear gluing estimate on `W^{1,p}` at the output end, with the cylinder piece `l` times
  -- the rotated field.
  obtain ⟨Q₂, hQ₂⟩ := exists_jetOperator_smul_endModelRotation_comp_floerJetCoeff_comp_eq_id ω inf
    (Hv := fun p ↦ positiveEndHamiltonian H inf p.2)
    ((contDiff_uncurry_positiveEndHamiltonian hHs).comp ((contDiff_fst.snd).prodMk contDiff_snd))
    hJq hv hvB (Real.rpow_pos_of_pos hl _).ne' hQv
  obtain ⟨δ, hδ, R₀, Cg, hglue⟩ :=
    exists_forall_ge_exists_rightInverse_jetOperator_movingEndGluing_w1p ha hsep hout none hp hpt
      (hM.mono_ac_top hac) ((hRot.const_smul l).clm_comp ∞ hFv) hMG'
      (((uniformContinuous_const_smul l).comp_tendstoUniformlyOn hNG).congr
        (.of_forall fun s t _ ↦ by simp [smul_comp]))
      (Q₁ := Qu) (by rwa [floerConformalW1pOperator_def] at hQu) hQ₂ B
  -- Far out, fields within `η` of the rotated field through the `W^{1,2}` jet coefficient are
  -- within `δ` of `l` times it through the `W^{1,p}` jet coefficient.
  obtain ⟨η, hη, S, hS⟩ :=
    ConformalBandChart.exists_pos_exists_forall_norm_comp_areaTransferCoeff_sub_smul_le
      (movingEndBandChart c a none fun i _ ↦ ha i) (p := p) (V := V) (W := V) hl hlim
      (fun _ ↦ 1) ((1 + Bv) * Bv) hδ
  simp only [transferCoeff_movingEndBandChart_none] at hS
  refine ⟨Cg, ?_⟩
  filter_upwards [hglued (min η δ) (lt_min hη hδ), eventually_ge_atTop R₀, eventually_ge_atTop S]
    with R ⟨hM', hM'B, hcore, hend⟩ hR hRS
  obtain ⟨Q, hQ, hQn⟩ := hglue R hR _ (hM'.mono_ac_top hac) (hac.ae_le hM'B)
    (hac.ae_le (hcore.mono fun z h hz ↦
      (h (by rwa [movingEndCoord_none] at hz)).trans (min_le_right _ _)))
    (hend.mono fun ζ h hζ ↦ by
      rw [Pi.smul_apply, smul_comp, movingEndChart_none]
      exact hS ζ (hRS.trans hζ) _ _ (hNB _) ((h hζ).trans (min_le_left _ _)))
  exact ⟨Q, by rwa [floerConformalW1pOperator_def], hQn⟩

end SymplecticForm

end TauCeti

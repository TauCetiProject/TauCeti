/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Exchange.Pregluing.Linearization
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Output
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.Kernel
import TauCeti.Geometry.Symplectic.Floer.Translation.Sobolev

/-!
# The kernel along the pair of pants pre-glued at a recentred output end

Graded commutativity of the pair-of-pants product counts the members of the input-exchange family
`K_c = TauCeti.Floer.exchangePerturbation H c`, `0 ≤ c ≤ 1`, on `S = ℂ ∖ {0, 1}`, in the real
coordinates `ℝ × ℝ ≃ ℂ`. Far out on the output end, `K_c` is `H_∞(t) dt` in the end chart
`φ_c(ζ) = φ'_∞(ζ) + (c, 0)` recentred at `c`. Let `u` solve the Floer equation there and converge
along the recentred output end to an orbit `x`, and let `v` be a Floer cylinder breaking off there.
Gluing the broken configuration starts from the map `w_R = preglueAffineEnd c 1 ∞ x u v R`
pre-glued at the recentred output end (`TauCeti.Floer.preglueAffineEnd`), and the expected tangent
space of the glued solutions near `w_R` is the kernel of the realization
`D_{w_R} : W^{1,2}_0(S, V) → L²(S, V)` of the linearized Floer operator along `w_R`, for the
cylindrical weight. When `D_u` and `D_v` have bounded right inverses, so do the operators `D_{w_R}`
for long necks, with norms bounded independently of `R`
(`exists_eventually_exists_rightInverse_floerConformalSobolevOperator_preglueAffineEnd`), and
`dim ker D_{w_R} = dim ker D_u + dim ker D_v`
(`eventually_finiteDimensional_and_finrank_ker_floerConformalSobolevOperator_preglueAffineEnd`),
both in the namespace `TauCeti.SymplecticForm`. This file identifies the kernel itself, in the same
namespace. These are the counterparts for a recentred output end of the results at a fixed end of
the pair of pants, `eventually_forall_projKerOfRightInverse_endPreglue_bijective_preglueEnd` and
`exists_forall_eventually_ker_floerConformalSobolevOperator_preglueEnd_eq_span_singleton`.

* **The kernel is glued from the kernels of the pieces.** Let `Tr` be a transfer
  `W^{1,2}(ℝ × S¹) → W^{1,2}_0(S)` along the recentred output end chart
  (`TauCeti.ConformalBandChart.translate` of the output end band chart by `(c, 0)`) with a cutoff
  `β` whose jet coefficient is bounded and is that of the cutoff `1` far out, such as the one of
  `exists_transferH1_translate_positiveEndBandChart_inf`. Pregluing `ξ₁ ∈ ker D_u` and
  `ξ₂ ∈ ker D_v` gives `ξ₁ + Tr (χ_R ξ₂(· - 2R, ·))` (`TauCeti.ConformalBandChart.endPreglue`, with
  the zero stabilizers), where `χ_R = TauCeti.slowCutoff R` is the neck cutoff, unrelated to the
  transfer cutoff `β`. Its projection `p ↦ p - Q (D_{w_R} p)` to the kernel along the range of a
  right inverse `Q` of `D_{w_R}` is a linear bijection from `ker D_u × ker D_v` onto
  `ker D_{w_R}`, for every bound `C₁`, every large `R` and every right inverse of norm at most
  `C₁` (`eventually_forall_projKerOfRightInverse_endPreglue_bijective_preglueAffineEnd`). This is
  the gluing isomorphism of the kernels along a band chart
  (`TauCeti.ConformalBandChart.exists_forall_ge_forall_projKerOfRightInverse_endPreglue_bijective`)
  applied to the coefficient fields of `D_u`, of `D_v` read in the end chart and of `D_{w_R}`,
  which satisfy its hypotheses along the recentred chart by
  `exists_forall_pos_eventually_floerConformalJetCoeff_preglueAffineEnd_glued`.
* **A rigid member of the family and an index-one cylinder.** If `D_u` is onto with zero kernel
  and `D_v` is onto with a one-dimensional kernel, that kernel is spanned by the infinitesimal
  translation `∂s v`, and the kernel of `D_{w_R}` is the line spanned by the glued translation of
  `v`, its pregluing projected to the kernel, for every large `R`
  (`exists_forall_eventually_ker_floerConformalSobolevOperator_preglueAffineEnd_eq_span_singleton`).

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Chapter 10,
  on the kernel of the linearized operator along a pre-glued curve.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on gluing Floer cylinders to the ends of a pair of pants and the family
  behind the commutativity of the product.
-/

public section

open Set Function Filter Topology MeasureTheory TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped ENNReal NNReal

namespace TauCeti.SymplecticForm

open Floer ContinuousLinearMap

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **The kernel along the pair of pants pre-glued at a recentred output end is glued from the
kernels of the pieces.** Under the hypotheses of
`eventually_finiteDimensional_and_finrank_ker_floerConformalSobolevOperator_preglueAffineEnd`, let
`Tr` be a transfer `W^{1,2}(ℝ × S¹) → W^{1,2}_0(S)` along the output end chart recentred at `c`
with a cutoff `β` whose jet coefficient is bounded and is that of the cutoff `1` beyond some
height. Then for every bound `C₁`, every large gluing parameter `R` and every right inverse `Q` of
the linearized operator `D_{w_R}` along `w_R = preglueAffineEnd c 1 ∞ x u v R` with `‖Q‖ ≤ C₁`, the
map sending `(ξ₁, ξ₂) ∈ ker D_u × ker D_v` to `p - Q (D_{w_R} p)`, where
`p = ξ₁ + Tr (χ_R ξ₂(· - 2R, ·))` is their pregluing (`TauCeti.ConformalBandChart.endPreglue`)
with the neck cutoff `χ_R = TauCeti.slowCutoff R`, is a bijection onto `ker D_{w_R}`. Such
transfers exist (`exists_transferH1_translate_positiveEndBandChart_inf`), and so do right inverses
of norm bounded independently of `R`
(`exists_eventually_exists_rightInverse_floerConformalSobolevOperator_preglueAffineEnd`). -/
theorem eventually_forall_projKerOfRightInverse_endPreglue_bijective_preglueAffineEnd
    (ω : SymplecticForm V) {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ContDiff ℝ 2 (uncurry (H inf))) {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    {Je : ℝ → V → AlmostComplexStructure V}
    (hJe : ContDiff ℝ 1 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJep : Periodic Je 1) {J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    {T₀ : ℝ} (hT₀ : 2 ≤ T₀)
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart inf ζ + (c, 0)) = Je ζ.2)
    {Ks Kt : ℝ × ℝ → V → ℝ}
    (hKs : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ContDiffAt ℝ 2 (uncurry Ks) (z, y))
    (hKt : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ContDiffAt ℝ 2 (uncurry Kt) (z, y))
    (hK : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 →
      Ks (positiveEndChart inf ζ + (c, 0)) = (fun y ↦ pairOfPantsPerturbation H
        (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y 1) ∧
      Kt (positiveEndChart inf ζ + (c, 0)) = fun y ↦ pairOfPantsPerturbation H
        (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y Complex.I)
    {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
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
    (hM : MemLp (ω.floerConformalJetCoeff cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u) ∞
        (volume.restrict thricePuncturedSphereReal))
    {Qu : Lp V 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
      ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight}
    (hQu : (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).comp Qu =
        ContinuousLinearMap.id ℝ _)
    {Qv : Lp V 2 StripSobolev.stripMeasure →L[ℝ] CylinderSobolev.W1p V 2}
    (hQv : (ω.floerSobolevOperator 2 (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H inf p.2) v).comp Qv =
        ContinuousLinearMap.id ℝ _)
    [FiniteDimensional ℝ (ω.floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker]
    [FiniteDimensional ℝ (ω.floerSobolevOperator 2
      (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p ↦ positiveEndHamiltonian H inf p.2) v).ker]
    {β : ℝ × ℝ → ℝ} {τ a : ℝ}
    {Tr : CylinderSobolev.H1 V →L[ℝ]
      ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight}
    (hTr : ∀ ξ, (Tr ξ : Lp (V × V × V) 2 (volume.restrict thricePuncturedSphereReal)) =
      ((positiveEndBandChart inf).translate (c, 0)).transfer cylindricalWeight β
        (ξ : Lp (V × V × V) 2 StripSobolev.stripMeasure))
    (hβN : MemLp (((positiveEndBandChart inf).translate (c, 0)).transferCoeff (V := V)
      cylindricalWeight β) ∞ StripSobolev.stripMeasure)
    (hτ : ∀ ζ, ‖((positiveEndBandChart inf).translate (c, 0)).transferCoeff (V := V)
      cylindricalWeight β ζ‖ ≤ τ)
    (hβ1 : ∀ ζ : ℝ × ℝ, a ≤ ζ.1 →
      ((positiveEndBandChart inf).translate (c, 0)).transferCoeff (V := V) cylindricalWeight β ζ =
        ((positiveEndBandChart inf).translate (c, 0)).transferCoeff cylindricalWeight
          (fun _ ↦ 1) ζ)
    (C₁ : ℝ) :
    ∀ᶠ R in atTop,
      ∀ (Q : Lp V 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
          ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight)
        (hQ : Function.RightInverse Q (ω.floerConformalSobolevOperator thricePuncturedSphereReal
          cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
            (preglueAffineEnd c 1 inf x u v R))),
        ‖Q‖ ≤ C₁ →
        Function.Bijective fun k : (ω.floerConformalSobolevOperator thricePuncturedSphereReal
            cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker ×
            (ω.floerSobolevOperator 2 (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
              (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H inf p.2) v).ker ↦
          (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
              (preglueAffineEnd c 1 inf x u v R)).projKerOfRightInverse Q hQ
            (ConformalBandChart.endPreglue (S₁ := Unit) (S₂ := Unit) Tr R
              (((k.1 : _), ()), ((k.2 : _), ()))).1 := by
  obtain ⟨hN, hMG, hNG, B, hglued⟩ :=
    exists_forall_pos_eventually_floerConformalJetCoeff_preglueAffineEnd_glued ω hH hHs hc₀ hc₁
      hJe hJep hJ hT₀ hJeq hKs hKt hK hx hxp hu hF hv hvp hvF hvB hκ hux' hdux' hvx' hdvx' hM
  obtain ⟨a', hρ⟩ := exists_forall_one_le_translate_scale_mul_sqrt_cylindricalWeight c
  obtain ⟨hRot, hRot', hFv⟩ := memLp_endModelRotation_and_floerJetCoeff ω hHs hJe hv hvB
  have hker := ker_jetOperator_endModelRotation_comp_floerJetCoeff ω inf hHs hJe hv hvB
  have := finiteDimensional_ker_jetOperator_floerConformalJetCoeff ω J Ks Kt u
  have :=
    finiteDimensional_ker_jetOperator_endModelRotation_comp_floerJetCoeff ω inf hHs hJe hv hvB
  rw [floerConformalSobolevOperator_def] at hQu
  rw [floerSobolevOperator_def] at hQv
  -- The gluing isomorphism of the kernels along the recentred chart, whose chart is `C²`, for the
  -- coefficient fields of `D_u`, of the cylinder piece and of `D_{w_R}`.
  set Φc := (positiveEndBandChart inf).translate (c, 0)
  have hφ : ContDiff ℝ 2 Φc.chart := by
    rw [show Φc.chart = fun ζ ↦ (positiveEndBandChart inf).chart ζ + (c, 0) from
      funext (ConformalBandChart.translate_chart _ _)]
    exact (contDiff_positiveEndBandChart_chart inf).add contDiff_const
  obtain ⟨δ, hδ, R₀, hbij⟩ := Φc.exists_forall_ge_forall_projKerOfRightInverse_endPreglue_bijective
    (a := max a a') measurable_cylindricalWeight hφ
    (fun _ _ hK ↦ by
      simpa only [Φc, ConformalBandChart.translate_chart, positiveEndBandChart_chart] using
        exists_forall_le_fst_positiveEndChart_inf_add_notMem (c, 0) hK) hTr hβN
    hτ (fun ζ hζ ↦ hβ1 ζ (le_of_max_le_left hζ)) (fun ζ hζ ↦ hρ ζ (le_of_max_le_right hζ)) hM hN
    hMG hNG hQu (jetOperator_comp_comp_operatorMultiplication_eq_id hRot hRot' hFv
      (.of_forall fun ζ ↦ endModelRotation_comp_endModelRotation_neg inf _ ζ) hQv) B C₁
  filter_upwards [hglued δ hδ, eventually_ge_atTop R₀] with R ⟨hM', hM'B, hcore, hend⟩ hR
  rw [floerConformalSobolevOperator_def, floerConformalSobolevOperator_def, ← hker]
  exact hbij R hR _ hM' hM'B hcore hend

/-- **The kernel along a rigid member of the family glued to an index-one cylinder.** Under the
hypotheses of `eventually_forall_projKerOfRightInverse_endPreglue_bijective_preglueAffineEnd`, with
`v` of class `C³`, suppose that `D_u` has zero kernel, so that `u` is rigid and regular, and that
`D_v` has a one-dimensional kernel, as for a regular Floer cylinder of index one, that `v` is not
stationary, `∂s v ≠ 0` somewhere, and that the jet of `∂s v` is square integrable on the cylinder.
Then the class `ξ` of the jet of `∂s v` is a nonzero element of `W^{1,2}`, and for every bound
`C₁`, every large gluing parameter `R` and every right inverse `Q` of the linearized operator
`D_{w_R}` along `w_R = preglueAffineEnd c 1 ∞ x u v R` with `‖Q‖ ≤ C₁`, the kernel of `D_{w_R}` is
the line spanned by the glued translation `p - Q (D_{w_R} p)`, `p = Tr (χ_R ξ(· - 2R, ·))` the
pregluing of `(0, ξ)`, with the neck cutoff `χ_R = TauCeti.slowCutoff R`. -/
theorem
    exists_forall_eventually_ker_floerConformalSobolevOperator_preglueAffineEnd_eq_span_singleton
    (ω : SymplecticForm V) {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ContDiff ℝ 2 (uncurry (H inf))) {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    {Je : ℝ → V → AlmostComplexStructure V}
    (hJe : ContDiff ℝ 1 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJep : Periodic Je 1) {J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    {T₀ : ℝ} (hT₀ : 2 ≤ T₀)
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart inf ζ + (c, 0)) = Je ζ.2)
    {Ks Kt : ℝ × ℝ → V → ℝ}
    (hKs : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ContDiffAt ℝ 2 (uncurry Ks) (z, y))
    (hKt : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ContDiffAt ℝ 2 (uncurry Kt) (z, y))
    (hK : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 →
      Ks (positiveEndChart inf ζ + (c, 0)) = (fun y ↦ pairOfPantsPerturbation H
        (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y 1) ∧
      Kt (positiveEndChart inf ζ + (c, 0)) = fun y ↦ pairOfPantsPerturbation H
        (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y Complex.I)
    {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (hF : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (positiveEndChart inf ζ + (c, 0)) (u (positiveEndChart inf ζ + (c, 0))))
      (ω.perturbedFDeriv Ks Kt u (positiveEndChart inf ζ + (c, 0)) : ℝ × ℝ →ₗ[ℝ] V))
    (hv : ContDiff ℝ 3 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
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
    (hM : MemLp (ω.floerConformalJetCoeff cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u) ∞
        (volume.restrict thricePuncturedSphereReal))
    {Qu : Lp V 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
      ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight}
    (hQu : (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).comp Qu =
        ContinuousLinearMap.id ℝ _)
    {Qv : Lp V 2 StripSobolev.stripMeasure →L[ℝ] CylinderSobolev.W1p V 2}
    (hQv : (ω.floerSobolevOperator 2 (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H inf p.2) v).comp Qv =
        ContinuousLinearMap.id ℝ _)
    (hDu : (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker = ⊥)
    (hj : MemLp (StripSobolev.jet fun z ↦ fderiv ℝ v z (1, 0)) 2 StripSobolev.stripMeasure)
    (hne : ∃ z, fderiv ℝ v z (1, 0) ≠ 0)
    (hdim : Module.finrank ℝ (ω.floerSobolevOperator 2
      (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p ↦ positiveEndHamiltonian H inf p.2) v).ker = 1)
    {β : ℝ × ℝ → ℝ} {τ a : ℝ}
    {Tr : CylinderSobolev.H1 V →L[ℝ]
      ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight}
    (hTr : ∀ ξ, (Tr ξ : Lp (V × V × V) 2 (volume.restrict thricePuncturedSphereReal)) =
      ((positiveEndBandChart inf).translate (c, 0)).transfer cylindricalWeight β
        (ξ : Lp (V × V × V) 2 StripSobolev.stripMeasure))
    (hβN : MemLp (((positiveEndBandChart inf).translate (c, 0)).transferCoeff (V := V)
      cylindricalWeight β) ∞ StripSobolev.stripMeasure)
    (hτ : ∀ ζ, ‖((positiveEndBandChart inf).translate (c, 0)).transferCoeff (V := V)
      cylindricalWeight β ζ‖ ≤ τ)
    (hβ1 : ∀ ζ : ℝ × ℝ, a ≤ ζ.1 →
      ((positiveEndBandChart inf).translate (c, 0)).transferCoeff (V := V) cylindricalWeight β ζ =
        ((positiveEndBandChart inf).translate (c, 0)).transferCoeff cylindricalWeight
          (fun _ ↦ 1) ζ) :
    ∃ ξ : CylinderSobolev.W1p V 2, ξ ≠ 0 ∧
      (ξ : Lp (V × V × V) 2 StripSobolev.stripMeasure) =
        hj.toLp (StripSobolev.jet fun z ↦ fderiv ℝ v z (1, 0)) ∧
      ∀ C₁ : ℝ, ∀ᶠ R in atTop,
        ∀ (Q : Lp V 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
            ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight)
          (hQ : Function.RightInverse Q (ω.floerConformalSobolevOperator thricePuncturedSphereReal
            cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
              (preglueAffineEnd c 1 inf x u v R))),
          ‖Q‖ ≤ C₁ →
          (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
              (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
                (preglueAffineEnd c 1 inf x u v R)).ker =
            ℝ ∙ ((ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
              (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
                (preglueAffineEnd c 1 inf x u v R)).projKerOfRightInverse Q hQ
              (ConformalBandChart.endPreglue (S₁ := Unit) (S₂ := Unit) Tr R
                ((0, ()), (ξ, ()))).1 :
                ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight) := by
  have hv1 : ContDiff ℝ 1 v := hv.of_le (by norm_num)
  obtain ⟨-, -, hFv⟩ := memLp_endModelRotation_and_floerJetCoeff ω hHs hJe hv1 hvB
  -- The kernel of `D_v` is the line spanned by the class `ξ` of the jet of `∂s v`.
  obtain ⟨ξ, hξ0, hξ, hspan⟩ := exists_ker_floerSobolevOperator_eq_span_singleton_of_finrank_eq_one
    ω (q := 2) (by norm_num) (H := positiveEndHamiltonian H inf)
    (J := fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap)
    (contDiff_uncurry_positiveEndHamiltonian hHs) hJe hv (fun s t ↦ hvp s t) hvF hFv hj hne hdim
  refine ⟨ξ, hξ0, hξ, fun C₁ ↦ ?_⟩
  have : FiniteDimensional ℝ (ω.floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker := by
    rw [hDu]
    infer_instance
  have : FiniteDimensional ℝ (ω.floerSobolevOperator 2
      (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p ↦ positiveEndHamiltonian H inf p.2) v).ker :=
    FiniteDimensional.of_finrank_pos (by rw [hdim]; exact Nat.one_pos)
  filter_upwards [eventually_forall_projKerOfRightInverse_endPreglue_bijective_preglueAffineEnd ω
    hH hHs hc₀ hc₁ hJe hJep hJ hT₀ hJeq hKs hKt hK hx hxp hu hF hv1 hvp hvF hvB hκ hux' hdux' hvx'
    hdvx' hM hQu hQv hTr hβN hτ hβ1 C₁] with R hR Q hQ hQn
  exact ConformalBandChart.ker_eq_span_singleton_of_surjective_projKerOfRightInverse_endPreglue
    (hR Q hQ hQn).2 hDu hspan

end TauCeti.SymplecticForm

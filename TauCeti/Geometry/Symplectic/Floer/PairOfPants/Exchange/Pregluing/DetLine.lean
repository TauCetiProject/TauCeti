/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Exchange.Pregluing.Linearization
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.DetLine
import TauCeti.Analysis.Normed.Operator.Prod
import TauCeti.Analysis.Sobolev.Strip.Glued.Basic
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.Kernel
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Coprod

/-!
# The determinant line along the pair of pants pre-glued at a recentred output end

Graded commutativity of the pair-of-pants product counts the members of the input-exchange family
`K_c = TauCeti.Floer.exchangePerturbation H c`, `0 ≤ c ≤ 1`, on `S = ℂ ∖ {0, 1}`, in the real
coordinates `ℝ × ℝ ≃ ℂ`. Far out on the output end, `K_c` is `H_∞(t) dt` in the end chart
`φ_c(ζ) = φ'_∞(ζ) + (c, 0)` recentred at `c`. At the boundary of a one-dimensional moduli space of
this family, a member `u` breaks off a Floer cylinder `v` at the recentred output end, and the
orientation of the glued solutions near the broken configuration `(u, v)` must be the product of
the orientations of the pieces. Orientations of moduli spaces are orientations of the determinant
lines of their linearized operators, so the product is an isomorphism

`det D_u ⊗ det D_v ≃ det D_w`

for the realizations `D_u : W^{1,2}_0(S, V) → L²(S, V)` (for the cylindrical weight),
`D_v : W^{1,2}(ℝ × S¹, V) → L²` and `D_w` along a map `w` glued from `u` and `v` at the recentred
output end, such as the pre-glued map `w_R = preglueAffineEnd c 1 ∞ x u v R`
(`TauCeti.Floer.preglueAffineEnd`).

For regular pieces, `D_u` and `D_v` onto, this isomorphism is
`TauCeti.SymplecticForm.preglueEndDetLineEquiv` for the puncture `∞`, the band chart
`(positiveEndBandChart ∞).translate (c, 0)` of the output end moved by `(c, 0)` and the far-end
transfer of the recentred output end (`TauCeti.Floer.recenteredFarEndTransfer`). Its hypothesis,
that the pregluing of the kernels followed by the projection `p ↦ p - Q (D_w p)` is a bijection
`ker D_u × ker D_v ≃ ker D_w`, holds along `w_R` for long necks
(`eventually_forall_projKerOfRightInverse_endPreglue_bijective_preglueAffineEnd`). Read through the
kernels, it is the exterior product transported along the gluing of the kernels, with no sign
(`TauCeti.SymplecticForm.detLineEquivOfSurjective_preglueEndDetLineEquiv`), and for a rigid member
the glued orientation is given by the glued kernel vectors of the cylinder
(`coe_detLineEquivOfSurjective_preglueEndDetLineEquiv_of_finrank_eq_zero`, in the namespace
`TauCeti.SymplecticForm`). For an index-one cylinder, `ker D_v` is spanned by the infinitesimal
translation `∂s v`, whose glued vector spans `ker D_{w_R}`
(`exists_forall_eventually_ker_floerConformalSobolevOperator_preglueAffineEnd_eq_span_singleton`).

This file proves that this glued orientation is well defined for long necks
(`eventually_forall_exists_pos_preglueEndDetLineEquiv_preglueAffineEnd_apply_eq_smul`, in the
namespace `TauCeti.SymplecticForm`). Along `w_R`, with the data of a member of the input-exchange
family and a Floer cylinder `v` of `H_∞`, for every bound `C₁` and every large `R`, the
isomorphisms built from two right inverses of `D_{w_R}` of norm at most `C₁` differ by a positive
factor. Right inverses of norm bounded independently of `R` exist
(`exists_eventually_exists_rightInverse_floerConformalSobolevOperator_preglueAffineEnd`). This is
the band-chart statement
`TauCeti.ConformalBandChart.exists_forall_ge_exists_pos_endGluingDetLineEquiv_apply_eq_smul` for
the recentred output end, applied to the coefficient fields of `D_u`, of `D_v` read in the end
chart and of `D_{w_R}`, which satisfy its hypotheses by
`exists_forall_pos_eventually_floerConformalJetCoeff_preglueAffineEnd_glued`.

## Main results

* `eventually_forall_exists_pos_preglueEndDetLineEquiv_preglueAffineEnd_apply_eq_smul`, in
  `TauCeti.SymplecticForm`: for long necks, the glued orientation along the pre-glued member of the
  input-exchange family does not depend on the right inverse.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Sections 3.3
  and A.2 (linear gluing and determinant line bundles).
* A. Floer and H. Hofer, *Coherent orientations for periodic orbit problems in symplectic
  geometry*, Math. Z. 212 (1993), 13–38 (gluing of determinant lines along necks).
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on gluing Floer cylinders to the ends of a pair of pants and the family
  behind the commutativity of the product.
-/

public section

open Set Function Filter Topology MeasureTheory TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped ENNReal NNReal TensorProduct

namespace TauCeti.SymplecticForm

open Floer ContinuousLinearMap

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-! ### Independence of the right inverse along the input-exchange family -/

/-- **For long necks the glued orientation at the recentred output end does not depend on the
right inverse.** Let `u` be a member of the input-exchange family with recentring `c ∈ [0, 1]`: a
`C¹` map on the pair of pants solving, far out on the output end recentred at `c`, the Floer
equation of the pair-of-pants datum with the structures `J_t`, and converging there exponentially
to a one-periodic orbit `x` of `H_∞`. Let `v` be a Floer cylinder of `H_∞` breaking off at `x`, and
let `D_u` and `D_v` have bounded right inverses `Q_u` and `Q_v`, as for regular pieces. Fix a bound
`C₁`. For every large gluing parameter `R` and any two right inverses `Q` and `Q'` of the
linearized operator `D_{w_R}` along `w_R = preglueAffineEnd c 1 ∞ x u v R` with `‖Q‖ ≤ C₁` and
`‖Q'‖ ≤ C₁`, the gluing isomorphisms `det D_u ⊗ det D_v ≃ det D_{w_R}` built from `Q` and from
`Q'` (`TauCeti.SymplecticForm.preglueEndDetLineEquiv` for the band chart of the output end moved by
`(c, 0)` and the transfer `TauCeti.Floer.recenteredFarEndTransfer`) differ by a positive factor, so
they carry an orientation of `det D_u ⊗ det D_v` to the same orientation of `det D_{w_R}`. Here `h`
and `h'` are the bijectivity of the kernel gluing maps along `Q` and `Q'`, which the isomorphisms
take as hypotheses; it holds for every large `R` and every such right inverse
(`eventually_forall_projKerOfRightInverse_endPreglue_bijective_preglueAffineEnd`), and such right
inverses exist for a suitable `C₁` and every large `R`
(`exists_eventually_exists_rightInverse_floerConformalSobolevOperator_preglueAffineEnd`). -/
theorem eventually_forall_exists_pos_preglueEndDetLineEquiv_preglueAffineEnd_apply_eq_smul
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
    (C₁ : ℝ) :
    ∀ᶠ R in atTop,
      ∀ (Q Q' : Lp V 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
          ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight)
        (hQ : Function.RightInverse Q (ω.floerConformalSobolevOperator thricePuncturedSphereReal
          cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
            (preglueAffineEnd c 1 inf x u v R)))
        (hQ' : Function.RightInverse Q' (ω.floerConformalSobolevOperator
          thricePuncturedSphereReal cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
              (preglueAffineEnd c 1 inf x u v R))),
        ‖Q‖ ≤ C₁ → ‖Q'‖ ≤ C₁ →
        ∀ h h',
          ∃ a : ℝ, 0 < a ∧ ∀ t,
            preglueEndDetLineEquiv ω inf ((positiveEndBandChart inf).translate (c, 0))
                (recenteredFarEndTransfer hc₀ hc₁) (contDiff_uncurry_positiveEndHamiltonian_snd hHs)
                hJe hv hvB (rightInverse_of_comp hQu).surjective
                (rightInverse_of_comp hQv).surjective R hQ' h' t =
              a • preglueEndDetLineEquiv ω inf ((positiveEndBandChart inf).translate (c, 0))
                (recenteredFarEndTransfer hc₀ hc₁) (contDiff_uncurry_positiveEndHamiltonian_snd hHs)
                hJe hv hvB (rightInverse_of_comp hQu).surjective
                (rightInverse_of_comp hQv).surjective R hQ h t := by
  obtain ⟨hN, hMG, hNG, B, hglued⟩ :=
    exists_forall_pos_eventually_floerConformalJetCoeff_preglueAffineEnd_glued ω hH hHs hc₀ hc₁
      hJe hJep hJ hT₀ hJeq hKs hKt hK hx hxp hu hF hv hvp hvF hvB hκ hux' hdux' hvx' hdvx' hM
  -- The bound on the transfer along the recentred output end.
  obtain ⟨τ, hτ⟩ := exists_forall_norm_transferCoeff_translate_endCutoff_le (V := V) hc₀ hc₁
  obtain ⟨hRot, hRot', hFv⟩ := memLp_endModelRotation_and_floerJetCoeff ω hHs hJe hv hvB
  have := finiteDimensional_ker_jetOperator_floerConformalJetCoeff thricePuncturedSphereReal
    cylindricalWeight ω (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u
  have := finiteDimensional_ker_jetOperator_endModelRotation_comp_floerJetCoeff ω inf hHs hJe hv hvB
  have hQu' := hQu
  have hQv' := hQv
  rw [floerConformalSobolevOperator_def] at hQu'
  rw [floerSobolevOperator_def] at hQv'
  -- The right inverses of the pieces stabilized by the zero maps on `Unit`.
  have hQ₁ := (coprod_zero_comp_prod_zero (M₂ := Unit) _ Qu).trans hQu'
  have hQ₂ := (coprod_zero_comp_prod_zero (M₂ := Unit) _ _).trans
    (jetOperator_comp_comp_operatorMultiplication_eq_id hRot hRot' hFv
      (.of_forall fun ζ ↦ endModelRotation_comp_endModelRotation_neg inf _ ζ) hQv')
  -- The independence of the right inverse at the end of the band chart of the recentred output
  -- end, for the coefficient fields of `D_u`, of the cylinder piece and of `D_{w_R}`.
  obtain ⟨δ, hδ, R₀, hR₀⟩ := ((positiveEndBandChart inf).translate
    (c, 0)).exists_forall_ge_exists_pos_endGluingDetLineEquiv_apply_eq_smul
    (Tr := recenteredFarEndTransfer hc₀ hc₁) (a := 3) (T := 0) measurable_cylindricalWeight
    ((positiveEndBandChart inf).contDiff_translate_chart
      (contDiff_positiveEndBandChart_chart inf) _)
    (fun _ _ hK ↦ exists_forall_le_fst_positiveEndBandChart_translate_chart_notMem c hK)
    (coe_recenteredFarEndTransfer hc₀ hc₁) (memLp_transferCoeff_translate_endCutoff hc₀ hc₁) hτ
    (fun _ hζ ↦ transferCoeff_translate_endCutoff_of_three_le hζ)
    (fun ζ hζ ↦ (by linarith [Real.two_le_pi] : (1 : ℝ) ≤ Real.pi).trans
      (pi_le_positiveEndBandChart_translate_scale_mul_sqrt_cylindricalWeight
        ((abs_of_nonneg hc₀).trans_le hc₁) (by linarith))) hM hN hMG hNG
    (fun σ ↦ StripSobolev.ae_zero_apply_eq_zero σ)
    (fun σ ↦ StripSobolev.ae_zero_apply_eq_zero σ) hQ₁ hQ₂ B C₁
  filter_upwards [hglued δ hδ, eventually_ge_atTop R₀] with R ⟨hM', hMB, hcore, hend⟩ hR
  intro Q Q' hQ hQ' hQn hQ'n h h'
  obtain ⟨hb, hb', a, ha, hat⟩ := hR₀ R hR _ hM' hMB hcore hend _ _
    (rightInverse_prod_zero_coprod_endGluedStabilizer_zero ω
      ((positiveEndBandChart inf).translate (c, 0)) R hQ)
    (rightInverse_prod_zero_coprod_endGluedStabilizer_zero ω
      ((positiveEndBandChart inf).translate (c, 0)) R hQ')
    (by rwa [opNorm_prod_zero]) (by rwa [opNorm_prod_zero])
  have hA₁ := (rightInverse_of_comp hQ₁).surjective
  have hA₂ := (rightInverse_of_comp hQ₂).surjective
  refine ⟨a, ha, fun t ↦ ?_⟩
  rw [preglueEndDetLineEquiv_apply (hb := hb') (hA₁ := hA₁) (hA₂ := hA₂),
    preglueEndDetLineEquiv_apply (hb := hb) (hA₁ := hA₁) (hA₂ := hA₂),
    floerCylinderEndGluingDetLineEquiv_apply, floerCylinderEndGluingDetLineEquiv_apply]
  exact (congrArg _ (hat hA₁ hA₂ _)).trans (LinearEquiv.map_smul _ _ _)

end TauCeti.SymplecticForm

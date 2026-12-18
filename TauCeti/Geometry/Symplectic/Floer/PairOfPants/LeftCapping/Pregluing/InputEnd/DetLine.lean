/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.BandChart.Gluing.DetLine
public import TauCeti.Analysis.Sobolev.JetOperator.DetLine
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.LeftCapping.Pregluing.Coefficient
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.DetLine
import TauCeti.Analysis.Normed.Operator.Prod
import TauCeti.Analysis.Sobolev.Strip.Glued.Basic
import TauCeti.Analysis.Sobolev.Conformal.BandChart.Gluing.Index
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.Kernel
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Coprod

/-!
# The determinant line along the capped surface pre-glued at its input end

The left unit of the pair-of-pants product is compared with continuation maps along the
input-exchange family capped at `0`, on the capped surface `ℂ ∖ {1}`
(`TauCeti.Floer.cappedDomain`), in the real coordinates `ℝ × ℝ ≃ ℂ`, with the cylindrical weight
of the capped surface (`TauCeti.Floer.cappedCylindricalWeight`). Far out on the input end at `1`,
read in its positive end chart `φ'_1`, the Floer data of this family are a family `J_1(t)` of
almost complex structures and the pair-of-pants datum `H_1(t) dt`. At the boundary of a
one-dimensional moduli space of the family, a solution `u` on the capped surface breaks off a Floer
cylinder `v` at the input end, and counting these moduli spaces with signs needs the orientation of
the glued solutions near the broken configuration `(u, v)` to be the product of the orientations of
the pieces. Orientations of moduli spaces are orientations of the determinant lines of their
linearized operators, so the product is an isomorphism

`det D_u ⊗ det D_v ≃ det D_w`

for the realizations `D_u : W^{1,2}_0(ℂ ∖ {1}, V) → L²(ℂ ∖ {1}, V)` (for the cylindrical weight
of the capped surface), `D_v : W^{1,2}(ℝ × S¹, V) → L²` and `D_w` along a map `w` glued from `u` and
`v` at the input end, such as the pre-glued map `w_R = preglueEnd 1 x u v R`
(`TauCeti.Floer.preglueEnd`).

* **The isomorphism.** For regular pieces, `D_u` and `D_v` onto, it is the gluing isomorphism of
  determinant lines at the end of a band chart, `TauCeti.SymplecticForm.preglueEndDetLineEquiv`,
  for the band chart of the input end (`TauCeti.Floer.cappedBandChart`), the far-end transfer of
  the input end (`TauCeti.Floer.cappedFarEndTransfer`) and the rotation of the end chart at `1`. It
  takes as a hypothesis that the pregluing of the kernels at the gluing parameter `R` followed by
  the projection `p ↦ p - Q (D_w p)` along a right inverse `Q` of `D_w` is a bijection
  `ker D_u × ker D_v ≃ ker D_w`, as it is along `w_R` for long necks
  (`eventually_forall_projKerOfRightInverse_endPreglue_bijective_preglueEnd_of_cappedDomain`).
  Read through the kernels, it is the exterior product transported along the gluing of kernels
  (`TauCeti.SymplecticForm.detLineEquivOfSurjective_preglueEndDetLineEquiv`), and for a rigid `u`
  the glued orientation is the exterior product of the glued kernel vectors of the cylinder
  (`coe_detLineEquivOfSurjective_preglueEndDetLineEquiv_of_finrank_eq_zero`). For an index-one
  cylinder, `ker D_v` is spanned by the infinitesimal translation `∂s v`, whose glued vector spans
  `ker D_{w_R}` (`exists_forall_eventually_ker_preglueEnd_eq_span_singleton_of_cappedDomain`).
* **Independence of the right inverse**
  (`eventually_forall_exists_pos_preglueEndDetLineEquiv_apply_eq_smul_of_cappedDomain`, in the
  namespace `TauCeti.SymplecticForm`). Along `w_R`, with Floer data on the capped surface equal to
  the pair-of-pants datum far out on the input end and a Floer cylinder `v` of `H_1`, for every
  bound `C₁` and every large `R`, the isomorphisms built from two right inverses of `D_{w_R}` of
  norm at most `C₁` differ by a positive factor. Since right inverses of norm bounded independently
  of `R` exist, the glued orientation is well defined for long necks. This is the band-chart
  statement
  `TauCeti.ConformalBandChart.exists_forall_ge_exists_pos_endGluingDetLineEquiv_apply_eq_smul` for
  `TauCeti.Floer.cappedBandChart`, applied to the coefficient fields of `D_u`, of `D_v` read in
  the end chart and of `D_{w_R}`, which satisfy its hypotheses by
  `exists_forall_pos_eventually_floerConformalJetCoeff_preglueEnd_glued_of_cappedDomain`.

## Main results

* `eventually_forall_exists_pos_preglueEndDetLineEquiv_apply_eq_smul_of_cappedDomain`, in
  `TauCeti.SymplecticForm`: for long necks, the glued orientation along the capped surface
  pre-glued at its input end does not depend on the right inverse.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  unit of the pair-of-pants product.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Sections 3.3
  and A.2 (linear gluing and determinant line bundles).
* A. Floer and H. Hofer, *Coherent orientations for periodic orbit problems in symplectic
  geometry*, Math. Z. 212 (1993), 13–38 (gluing of determinant lines along necks).
-/

public section

open Set Function Filter Topology MeasureTheory TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped ENNReal NNReal TensorProduct

namespace TauCeti.SymplecticForm

open Floer ContinuousLinearMap

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **For long necks the glued orientation at the input end of the capped surface does not depend
on the right inverse.** Let `u` be a `C¹` map on the capped surface `ℂ ∖ {1}` solving, far out on
the input end at `1`, the Floer equation of Floer data equal there to the pair-of-pants datum with
the structures `J_1(t)`, and converging there exponentially to a one-periodic orbit `x` of `H_1`.
Let `v` be a Floer cylinder of `H_1` breaking off at `x`, and let `D_u` and `D_v` have bounded
right inverses `Q_u` and `Q_v`, as for regular pieces. Fix a bound `C₁`. For every large gluing
parameter `R` and any two right inverses `Q` and `Q'` of the linearized operator `D_{w_R}` along
`w_R = preglueEnd 1 x u v R` with `‖Q‖ ≤ C₁` and `‖Q'‖ ≤ C₁`, the gluing isomorphisms
`det D_u ⊗ det D_v ≃ det D_{w_R}` built from `Q` and from `Q'`
(`TauCeti.SymplecticForm.preglueEndDetLineEquiv` for `TauCeti.Floer.cappedBandChart`,
`TauCeti.Floer.cappedFarEndTransfer` and the end `1`) differ by a positive factor, so they carry
an orientation of `det D_u ⊗ det D_v` to the same orientation of `det D_{w_R}`. Here `h` and `h'`
are the bijectivity of the kernel gluing maps along `Q` and `Q'`, which the isomorphisms take as
hypotheses; it holds for every large `R` and every such right inverse
(`eventually_forall_projKerOfRightInverse_endPreglue_bijective_preglueEnd_of_cappedDomain`), and
such right inverses exist for a suitable `C₁` and every large `R`
(`exists_eventually_exists_rightInverse_floerConformalSobolevOperator_preglueEnd_of_cappedDomain`).
-/
theorem eventually_forall_exists_pos_preglueEndDetLineEquiv_apply_eq_smul_of_cappedDomain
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
    {Qu : Lp V 2 (volume.restrict cappedDomain) →L[ℝ]
      ConformalSobolev.H1 V cappedDomain cappedCylindricalWeight}
    (hQu : (ω.floerConformalSobolevOperator cappedDomain cappedCylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).comp Qu =
        ContinuousLinearMap.id ℝ _)
    {Qv : Lp V 2 StripSobolev.stripMeasure →L[ℝ] CylinderSobolev.W1p V 2}
    (hQv : (ω.floerSobolevOperator 2 (fun p y ↦ (J₁ p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H one p.2) v).comp Qv = ContinuousLinearMap.id ℝ _)
    [FiniteDimensional ℝ (ω.floerConformalSobolevOperator cappedDomain cappedCylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker]
    [FiniteDimensional ℝ (ω.floerSobolevOperator 2
      (fun p y ↦ (J₁ p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p ↦ H one p.2) v).ker]
    (C₁ : ℝ) :
    ∀ᶠ R in atTop,
      ∀ (Q Q' : Lp V 2 (volume.restrict cappedDomain) →L[ℝ]
          ConformalSobolev.H1 V cappedDomain cappedCylindricalWeight)
        (hQ : Function.RightInverse Q (ω.floerConformalSobolevOperator cappedDomain
          cappedCylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
            (preglueEnd one x u v R)))
        (hQ' : Function.RightInverse Q' (ω.floerConformalSobolevOperator cappedDomain
          cappedCylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
            (preglueEnd one x u v R))),
        ‖Q‖ ≤ C₁ → ‖Q'‖ ≤ C₁ →
        ∀ h h',
          ∃ a : ℝ, 0 < a ∧ ∀ t,
            preglueEndDetLineEquiv ω cappedBandChart cappedFarEndTransfer one
                (Hv := fun p ↦ H one p.2)
                (hHs.comp (contDiff_fst.snd.prodMk contDiff_snd)) hJ₁ hv hvB
                (rightInverse_of_comp hQu).surjective (rightInverse_of_comp hQv).surjective R hQ'
                h' t =
              a • preglueEndDetLineEquiv ω cappedBandChart cappedFarEndTransfer one
                (Hv := fun p ↦ H one p.2)
                (hHs.comp (contDiff_fst.snd.prodMk contDiff_snd)) hJ₁ hv hvB
                (rightInverse_of_comp hQu).surjective (rightInverse_of_comp hQv).surjective R hQ
                h t := by
  obtain ⟨hN, hMG, hNG, B, hglued⟩ :=
    exists_forall_pos_eventually_floerConformalJetCoeff_preglueEnd_glued_of_cappedDomain ω hH
      hHs hJ₁ hJ₁p hJ hT₀ hJeq hKs hKt hK hx hxp hu hF hv hvp hvF hvB hκ hux hdux hvx hdvx hM
  have hHv : ContDiff ℝ 2 (uncurry fun (p : ℝ × ℝ) (y : V) ↦ H one p.2 y) :=
    hHs.comp (contDiff_fst.snd.prodMk contDiff_snd)
  obtain ⟨hRot, hRot', hFv⟩ :=
    memLp_endModelRotation_and_floerJetCoeff_of_contDiff ω one hHv hJ₁ hv hvB
  obtain ⟨τ, -, hτ⟩ := exists_forall_norm_transferCoeff_cappedBandChart_endCutoff_le (V := V)
  have := finiteDimensional_ker_jetOperator_floerConformalJetCoeff cappedDomain
    cappedCylindricalWeight ω (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u
  have := finiteDimensional_ker_jetOperator_endModelRotation_comp_floerJetCoeff_of_contDiff ω one
    hHv hJ₁ hv hvB
  have hQu' := hQu
  have hQv' := hQv
  rw [floerConformalSobolevOperator_def] at hQu'
  rw [floerSobolevOperator_def] at hQv'
  -- The right inverses of the pieces stabilized by the zero maps on `Unit`.
  have hQ₁ := (coprod_zero_comp_prod_zero (M₂ := Unit) _ Qu).trans hQu'
  have hQ₂ := (coprod_zero_comp_prod_zero (M₂ := Unit) _ _).trans
    (jetOperator_comp_comp_operatorMultiplication_eq_id hRot hRot' hFv
      (.of_forall fun ζ ↦ endModelRotation_comp_endModelRotation_neg one _ ζ) hQv')
  -- The independence of the right inverse at the end of the band chart of the input end, for the
  -- coefficient fields of `D_u`, of the cylinder piece and of `D_{w_R}`.
  obtain ⟨δ, hδ, R₀, hR₀⟩ :=
    cappedBandChart.exists_forall_ge_exists_pos_endGluingDetLineEquiv_apply_eq_smul
    (Tr := cappedFarEndTransfer) (a := 2) (T := 0) measurable_cappedCylindricalWeight
    (cappedBandChart_chart ▸ contDiff_positiveEndChart one 2)
    (fun _ ↦ exists_forall_le_fst_cappedBandChart_chart_notMem) coe_cappedFarEndTransfer
    (memLp_transferCoeff_cappedBandChart_endCutoff le_rfl) (hτ 1 le_rfl)
    (fun _ hζ ↦ transferCoeff_cappedBandChart_endCutoff_of_add_one_le (by linarith))
    (fun ζ _ ↦ one_le_cappedBandChart_scale_mul_sqrt ζ) hM hN
    (by simpa only [cappedBandChart_chart] using hMG) hNG
    (fun σ ↦ StripSobolev.ae_zero_apply_eq_zero σ)
    (fun σ ↦ StripSobolev.ae_zero_apply_eq_zero σ) hQ₁ hQ₂ B C₁
  simp only [cappedBandChart_chart, cappedBandChart_bandCoord, endBandCoord_apply] at hR₀
  filter_upwards [hglued δ hδ, eventually_ge_atTop R₀] with R ⟨hM', hMB, hcore, hend⟩ hR
  intro Q Q' hQ hQ' hQn hQ'n h h'
  obtain ⟨hb, hb', a, ha, hat⟩ := hR₀ R hR _ hM' hMB hcore hend _ _
    (rightInverse_prod_zero_coprod_endGluedStabilizer_zero ω cappedBandChart R hQ)
    (rightInverse_prod_zero_coprod_endGluedStabilizer_zero ω cappedBandChart R hQ')
    (by rwa [opNorm_prod_zero]) (by rwa [opNorm_prod_zero])
  have hA₁ := (rightInverse_of_comp hQ₁).surjective
  have hA₂ := (rightInverse_of_comp hQ₂).surjective
  refine ⟨a, ha, fun t ↦ ?_⟩
  -- Both isomorphisms are the band-chart gluing isomorphisms between the same identifications.
  calc _ = _ := preglueEndDetLineEquiv_apply ω cappedBandChart cappedFarEndTransfer one hHv hJ₁ hv
        hvB _ _ R hQ' h' _ hA₁ hA₂ hb' t
    _ = _ := congrArg _ ((floerCylinderEndGluingDetLineEquiv_apply ω one hHv hJ₁ hv hvB _ hA₁ hA₂
        hb' _).trans (hat hA₁ hA₂ _))
    _ = _ := (LinearEquiv.map_smul _ _ _).trans (congrArg (a • ·) ((congrArg _
      (floerCylinderEndGluingDetLineEquiv_apply ω one hHv hJ₁ hv hvB _ hA₁ hA₂ hb _).symm).trans
        (preglueEndDetLineEquiv_apply ω cappedBandChart cappedFarEndTransfer one hHv hJ₁ hv hvB _ _
          R hQ h _ hA₁ hA₂ hb t).symm))

end TauCeti.SymplecticForm

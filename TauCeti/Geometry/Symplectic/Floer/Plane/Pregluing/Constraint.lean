/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Plane.Pregluing.Coefficient
public import TauCeti.Geometry.Symplectic.Floer.Plane.Sobolev.Gluing.Constraint
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Section
import TauCeti.Analysis.Sobolev.Conformal.BandChart.W1p.Convergence
import TauCeti.Geometry.Symplectic.Floer.Plane.Pregluing.Kernel
import TauCeti.Geometry.Symplectic.Floer.Plane.Pregluing.Linearization
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.LpSeminorm.AbsolutelyContinuous

/-!
# The linearized operator along the pre-glued PSS plane, with one constraint

Let `u` be a Floer plane on the positive PSS plane `ℂ` and `v` a Floer cylinder breaking off its end
at a one-periodic orbit `x`, and let `w_R = preglueEnd x u v R`
(`TauCeti.Floer.PSSPlane.preglueEnd`) be the pre-glued plane. Suppose that `u` is regular and rigid,
so that `D_u : W^{1,p}(ℂ) → Lᵖ(ℂ, ρ ds dt)` is invertible, and that `v` is regular of index one, so
that `D_v : W^{1,p}(ℝ × S¹) → Lᵖ` is onto and its kernel is a line, spanned by the infinitesimal
translation `∂s v` when `v` is not stationary. Along `w_R` the linearized operator is then onto with
a nontrivial kernel. This file completes it to an isomorphism by one scalar condition.

For a point `z₀` of the cylinder and a functional `l` on `V`, the end constraint of a section `ξ`
is the number `l (ξ (φ(z₀ + (2R, 0))))` (`TauCeti.Floer.PSSPlane.endConstraint`), where
`φ(s, t) = exp (2π (s + i t))` is the end lift. It vanishes exactly when `w_R + ξ` meets the
hyperplane `l = l (v z₀)` where `w_R` does (`TauCeti.Floer.PSSPlane.endConstraint_eq_zero_iff`). If
`l (ζ z₀) ≠ 0` for some `ζ` in the kernel of `D_v`, then for `2 < p < ∞` and every large `R` the
operator `(D_{w_R}, end constraint)` onto `Lᵖ(ℂ, ρ ds dt) × ℝ` has an inverse bounded independently
of `R` (`exists_eventually_exists_inverse_floerConformalW1pOperator_preglueEnd_prod_endConstraint`,
in the namespace `TauCeti.Floer.PSSPlane`). This is
`TauCeti.Floer.PSSPlane.exists_forall_ge_exists_inverse_jetOperator_prod_endConstraint` for the
coefficient fields of these operators, and the counterpart for PSS planes of
`TauCeti.SymplecticForm.`
`exists_eventually_exists_inverse_floerConformalW1pOperator_preglueEnd_prod_endConstraint` for pairs
of pants.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  gluing of Floer cylinders to the ends of the PSS planes.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Chapter 10, on uniform right inverses along long necks.
-/

public section

open Set Function Filter Topology MeasureTheory Real
open TauCeti.Complex (realChart)
open TauCeti.StripSobolev (stripMeasure)
open TauCeti.ConformalSobolev (areaMeasure)
open scoped ENNReal NNReal

namespace TauCeti.Floer.PSSPlane

open SymplecticForm ContinuousLinearMap

/-- **The geometric meaning of the end constraint.** Along the pre-glued plane
`w_R = TauCeti.Floer.PSSPlane.preglueEnd x u v R`, with `R` so large that `z₀ + (2R, 0)` lies beyond
its interpolation region, the section `ξ` satisfies the end constraint exactly when `w_R + ξ` passes
through the hyperplane `l = l (v z₀)` at `φ(z₀ + (2R, 0))`, as the pre-glued plane itself does. -/
theorem endConstraint_eq_zero_iff {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] {p : ℝ≥0∞} [Fact (1 ≤ p)] {x : ℝ → V} (hx : Periodic x 1)
    {u v : ℝ × ℝ → V} (hv : ∀ s, Periodic (fun t ↦ v (s, t)) 1) {z₀ : ℝ × ℝ} {l : V →L[ℝ] ℝ}
    {R : ℝ} (hR : 0 ≤ R) (hz₀ : 1 ≤ z₀.1 + R)
    (ξ : ConformalSobolev.W1p V univ cylindricalWeight p) :
    endConstraint p z₀ l R ξ = 0 ↔
      l (preglueEnd x u v R (realChart positive.cylindricalEndLift (z₀ + (2 * R, 0))) +
        ConformalSobolev.continuousValue p hasBoundedGeometry_cylindricalWeight ξ
          (realChart positive.cylindricalEndLift (z₀ + (2 * R, 0)))) = l (v z₀) := by
  rw [endConstraint_apply, preglueEnd_realChart_add_of_one_le hx hv hR hz₀, map_add, add_eq_left]

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **The linearized operator along the pre-glued plane, with the end constraint, is uniformly
invertible.** Let `2 < p < ∞`. Under the hypotheses of
`exists_eventually_exists_rightInverse_floerConformalW1pOperator_preglueEnd`, in the namespace
`TauCeti.Floer.PSSPlane`, suppose that `D_u` has zero kernel, so that `u` is a rigid regular plane,
and that `D_v` has a one-dimensional kernel, as for a regular Floer cylinder of index one,
containing an element `ζ` with `l (ζ z₀) ≠ 0`. Then for every large gluing parameter `R` the
operator `(D_{w_R}, ℓ_R) : W^{1,p}(ℂ) → Lᵖ(ℂ, ρ ds dt) × ℝ`, where `ℓ_R` is the end constraint
`TauCeti.Floer.PSSPlane.endConstraint` of `l` at `z₀`, is invertible, with an inverse of norm at
most a constant independent of `R`. -/
theorem exists_eventually_exists_inverse_floerConformalW1pOperator_preglueEnd_prod_endConstraint
    (ω : SymplecticForm V) {H : ℝ → V → ℝ} (hH : Periodic H 1) (hHs : ContDiff ℝ 2 (uncurry H))
    {Je : ℝ → V → AlmostComplexStructure V}
    (hJe : ContDiff ℝ 1 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    {J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJ : ContDiff ℝ 1 fun q : (ℝ × ℝ) × V ↦ (J q.1 q.2).toLinearMap.toContinuousLinearMap)
    {T₀ : ℝ} (hT₀ : 2 ≤ T₀)
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    {x : ℝ → V} (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiff ℝ 1 u)
    (hF : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (realChart positive.cylindricalEndLift ζ) (u (realChart positive.cylindricalEndLift ζ)))
      (ω.perturbedFDeriv
        (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u
        (realChart positive.cylindricalEndLift ζ) : ℝ × ℝ →ₗ[ℝ] V))
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H p.2) v z = 0)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H p.2) v ζ‖ ≤ Bv)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ realChart positive.cylindricalEndLift) (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ realChart positive.cylindricalEndLift) (s, t) -
        (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
          C * Real.exp (-(κ * s)))
    (hvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
        C * Real.exp (κ * s))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hpt : p ≠ ∞)
    {Qu : Lp V p (areaMeasure univ cylindricalWeight) →L[ℝ]
      ConformalSobolev.W1p V univ cylindricalWeight p}
    (hQu : (ω.floerConformalW1pOperator univ cylindricalWeight p
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u).comp
        Qu = ContinuousLinearMap.id ℝ _)
    (hDu : (ω.floerConformalW1pOperator univ cylindricalWeight p
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u).ker = ⊥)
    {Qv : Lp V p stripMeasure →L[ℝ] CylinderSobolev.W1p V p}
    (hQv : (ω.floerSobolevOperator p (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H p.2) v).comp Qv = ContinuousLinearMap.id ℝ _)
    (hdim : Module.finrank ℝ (ω.floerSobolevOperator p
      (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p ↦ H p.2) v).ker = 1)
    {ζ : CylinderSobolev.W1p V p}
    (hζ : ω.floerSobolevOperator p (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H p.2) v ζ = 0)
    {z₀ : ℝ × ℝ} {l : V →L[ℝ] ℝ} (hl : l (CylinderSobolev.continuousValue p ζ z₀) ≠ 0) :
    ∃ A, ∀ᶠ R in atTop, ∃ S : Lp V p (areaMeasure univ cylindricalWeight) × ℝ →L[ℝ]
        ConformalSobolev.W1p V univ cylindricalWeight p,
      ((ω.floerConformalW1pOperator univ cylindricalWeight p
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
        (preglueEnd x u v R)).prod (endConstraint p z₀ l R)).comp S =
          ContinuousLinearMap.id ℝ _ ∧
      S.comp ((ω.floerConformalW1pOperator univ cylindricalWeight p
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
        (preglueEnd x u v R)).prod (endConstraint p z₀ l R)) =
          ContinuousLinearMap.id ℝ _ ∧ ‖S‖ ≤ A := by
  -- The coefficient field along `u` is essentially bounded, since `D_u` has a right inverse.
  have : Nontrivial V := ⟨_, 0, fun h ↦ hl ((congrArg l h).trans (map_zero l))⟩
  have := endLiftBandChart.nontrivial_Lp_areaMeasure (W := V) isWeight_cylindricalWeight hpt
  rw [floerConformalW1pOperator_def] at hQu hDu
  have hM := (memLp_of_jetOperator_comp_comp_eq_id hQu).mono_ac_top
    isWeight_cylindricalWeight.volume_restrict_absolutelyContinuous
  have hHv : ContDiff ℝ 2 (uncurry fun p : ℝ × ℝ ↦ H p.2) :=
    hHs.comp (contDiff_fst.snd.prodMk contDiff_snd)
  obtain ⟨-, hMG, hNG, B, hglued⟩ :=
    exists_forall_pos_eventually_floerConformalJetCoeff_preglueEnd_glued ω hH hHs hJe hJ hT₀ hJeq
      hx hxp hu hF hv hvp hvF hvB hκ hux' hdux' hvx' hdvx' hM
  obtain ⟨hRot, -, hFv⟩ := memLp_endRotation_and_floerJetCoeff ω hHv hJe hv hvB
  -- On `W^{1,p}` the cylinder piece is a positive multiple `k` of the rotated operator of `D_v`.
  obtain ⟨k, hk, G', hMG', hNG', hglued'⟩ :=
    endLiftBandChart.exists_pos_smul_glued_areaTransferCoeff p two_pi_pos
      tendsto_endLiftBandChart_scale_mul_sqrt_cylindricalWeight
      (fun ζ ↦ norm_endRotation_comp_floerJetCoeff_le ω (hvB ζ))
      (by simpa only [endLiftBandChart_chart] using hMG) hNG
      (by simpa only [endLiftBandChart_chart, endLiftBandChart_bandCoord, endBandCoord_apply]
        using hglued)
  simp only [endLiftBandChart_chart, endLiftBandChart_bandCoord, endBandCoord_apply]
    at hMG' hglued'
  obtain ⟨Q₂, hQ₂⟩ := exists_jetOperator_smul_endRotation_comp_floerJetCoeff_comp_eq_id ω hHv hJe
    hv hvB hk.ne' hQv
  -- The cylinder piece has the kernel of `D_v`: the factor `k` and the rotation are injective.
  have hker := (ker_jetOperator_comp_comp (p := p)
    (memLp_top_const (k • ContinuousLinearMap.id ℝ V)) (hRot.clm_comp ∞ hFv)
    (.of_forall fun _ ↦ smul_right_injective V hk.ne') (CylinderSobolev.W1p V p).subtypeL).trans
      (ker_jetOperator_endRotation_comp_floerJetCoeff ω p hHv hJe hv hvB)
  simp only [smul_comp] at hQ₂ hker
  have hζ' := hker.ge (LinearMap.mem_ker.2 hζ)
  obtain ⟨δ, hδ, R₀, A, h⟩ := exists_forall_ge_exists_inverse_jetOperator_prod_endConstraint hp hpt
    hMG' hNG' hQu hDu hQ₂ (hker ▸ hdim) (LinearMap.mem_ker.1 hζ') hl B
  refine ⟨A, ?_⟩
  filter_upwards [hglued' δ hδ, eventually_ge_atTop R₀] with R ⟨hM', hM'B, hcore, hend⟩ hR
  rw [floerConformalW1pOperator_def]
  exact h R hR _ hM' hM'B hcore hend

end TauCeti.Floer.PSSPlane

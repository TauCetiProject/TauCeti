/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Linearization.Pullback
public import TauCeti.Geometry.Symplectic.Floer.Plane.Pregluing
public import TauCeti.Geometry.Symplectic.Floer.Pregluing.Adjoint
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Density

import TauCeti.Geometry.Symplectic.Floer.Plane.Linearization
import TauCeti.Geometry.Symplectic.Floer.Pregluing.EndChart.Adjoint
import TauCeti.Geometry.Symplectic.JHolomorphic.RealChart

/-!
# The formal adjoint along a PSS plane pre-glued to a Floer cylinder

Let `u` be a map on the positive PSS plane `ℂ`, in the real coordinates `ℝ × ℝ ≃ ℂ`, solving the
Floer equation of the perturbation of a period-one Hamiltonian `H` on the part `‖w‖ > exp (2π r)`
of its end, and let `v` be a Floer cylinder for the end data. Read in the end lift
`φ(s, t) = exp (2π (s + i t))`, suppose that `u ∘ φ` converges to an orbit `x` of `H` as `s → ∞`
and `v` as `s → -∞`. The boundary of the one-dimensional moduli spaces of PSS planes, such as those
whose count is the unit of the pair-of-pants product, consists of such broken planes `(u, v)`.
Gluing them starts from the pre-glued plane `w_R = TauCeti.Floer.PSSPlane.preglueEnd x u v R`,
which is `u` up to the height `R - 1` of the end and the translate `v(s - 2R, t)` beyond `R + 1`.
The Newton iteration that corrects `w_R` to a solution needs a right inverse of the linearized
operator along `w_R` whose norm does not depend on `R`; for regular `u` and `v` it comes from an
injectivity estimate for the formal adjoint `D^*_{w_R}`
(`TauCeti.SymplecticForm.floerLinearizationAdjoint`) with a constant independent of `R`.

This file proves that estimate on the far part of the end, where `w_R` is close to the translate
of `v`. If `u ∘ φ` and `v` converge to `x` exponentially in `C¹` and `D^*_v` satisfies the
injectivity estimate `‖η‖²_{W^{1,2}} ≤ Cv ‖D^*_v η‖²_{L²}` on the cylinder, then for every large
`R` every `C²` covector field `η` with compact support in the part `‖w‖ > exp (π R)` of the plane,
which is the part `s > R / 2` of the end, satisfies

`∫_{(0, ∞) × [0, 1]} (‖∂s η'‖² + ‖∂t η'‖² + ‖η'‖²) ≤ 64 π² Cv ∫ ‖w‖² ‖D^*_{w_R} η (w)‖²`

(in the namespace `TauCeti.Floer.PSSPlane`,
`eventually_setIntegral_covectorPullback_le_mul_integral_floerLinearizationAdjoint_preglueEnd`),
where `η' = η (φ ·) ∘ (a + b J)` is `η` read in the end lift (`TauCeti.Floer.covectorPullback`).
The constant does not depend on `R`. In the namespace `TauCeti.SymplecticForm`, this is the
counterpart along `w_R` of the end estimate of the adjoint along a PSS plane,
`exists_forall_setIntegral_covectorPullback_le_mul_integral_floerLinearizationAdjoint_positive`,
and the plane counterpart of the estimate along a pair of pants pre-glued at an end,
`eventually_setIntegral_covectorPullback_le_mul_integral_floerLinearizationAdjoint_preglueEnd`.

Both are cases of the estimate along a map pre-glued at a holomorphic end, of
`TauCeti.Geometry.Symplectic.Floer.Pregluing.EndChart.Adjoint`, here for the end lift `φ`, whose
Jacobian `(2π ‖w‖)²` is the weight
(`TauCeti.Floer.PSSPlane.det_fderiv_realChart_cylindricalEndLift`): beyond the height `2` the
perturbation of the plane pulls back to the cylindrical datum `H(t) dt`
(`TauCeti.Floer.PSSPlane.perturbationPullback_realChart_cylindricalEndLift_stdComplexLineImag`),
and beyond the height `r` the structures are the end structures `J_e(t)`.

Every PSS plane is the positive plane for the Hamiltonian `ε H(ε t)`
(`TauCeti.Floer.PSSPlane.perturbation_eq_positive`), so the estimate covers the negative plane as
well. The target is a symplectic vector space. The estimate on the rest of the plane, where
`w_R = u`, and the patching of the two into an injectivity estimate on the whole plane, are not
treated here.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  gluing of Floer cylinders to the ends of the PSS planes.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Chapter 10,
  on the uniformly bounded right inverses of glued Cauchy–Riemann operators.
-/

public section

open Set Function Filter MeasureTheory ContinuousLinearMap
open TauCeti.Complex (realChart contDiff_realChart)
open scoped Topology NNReal Real

namespace TauCeti.Floer.PSSPlane

open SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
/-- The pre-glued plane is the pre-glued map of the end lift of the positive plane. -/
private theorem preglueEnd_eq_preglueEndChart (x : ℝ → V) (u v : ℝ × ℝ → V) (R : ℝ) :
    preglueEnd x u v R = preglueEndChart (realChart positive.cylindricalEndLift)
      (fun z ↦ ((positive.endCoord (Complex.equivRealProdCLM.symm z)).re,
        (positive.endCoord (Complex.equivRealProdCLM.symm z)).im)) x u v R :=
  funext fun z ↦ by rw [preglueEnd_def, preglueEndChart_def]

/-- On covector fields supported in the part `‖w‖ > exp (2π (R / 2))` of the plane, for `R ≥ 1`
and `R / 2 > r`, the formal adjoint along the pre-glued plane is continuous: there `J` is the `C²`
end structure, the perturbation is smooth and the pre-glued plane is `C²`. -/
private theorem continuous_floerLinearizationAdjoint_preglueEnd (ω : SymplecticForm V)
    {H : ℝ → V → ℝ} (hH : Periodic H 1) (hHs : ContDiff ℝ 2 (uncurry H))
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Je : ℝ → V → AlmostComplexStructure V}
    (hJe : ContDiff ℝ 2 fun q : ℝ × V ↦ (Je q.1 q.2).toLinearMap.toContinuousLinearMap) {r : ℝ}
    (hJeq : ∀ ζ : ℝ × ℝ, r < positive.endSign * ζ.1 →
      J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    {x : ℝ → V} (hx : ContDiff ℝ 2 x) (hxp : Periodic x 1) {u v : ℝ × ℝ → V}
    (hu : ∀ z, Real.exp (2 * π * r) < ‖Complex.equivRealProdCLM.symm z‖ → ContDiffAt ℝ 2 u z)
    (hv : ContDiff ℝ 2 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1) {R : ℝ} (hR : 1 ≤ R)
    (hRr : 2 * r < R) {η : ℝ × ℝ → V →L[ℝ] ℝ} (hη : ContDiff ℝ 2 η)
    (hηR : tsupport η ⊆ {z | Real.exp (2 * π * (R / 2)) < ‖Complex.equivRealProdCLM.symm z‖}) :
    Continuous (ω.floerLinearizationAdjoint (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
      (preglueEnd x u v R) η) := by
  have hU (z : ℝ × ℝ) (hz : Real.exp (2 * π * (R / 2)) < ‖Complex.equivRealProdCLM.symm z‖) :
      Real.exp (2 * π * r) < ‖Complex.equivRealProdCLM.symm z‖ :=
    (Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])).trans_lt hz
  have hφ := contDiff_realChart positive.contDiff_cylindricalEndLift (n := (⊤ : ℕ∞))
  refine continuous_floerLinearizationAdjoint_of_tsupport_subset
    (fun z hz ↦ by
      simpa only [uncurry_def] using contDiffAt_of_comp_realChart_cylindricalEndLift_eq positive
        (hJe.of_le one_le_two) hJeq (hU z hz) _)
    (fun _ _ ↦ (contDiff_uncurry_perturbation (p := positive) hH hHs 1).contDiffAt)
    (fun _ _ ↦ (contDiff_uncurry_perturbation (p := positive) hH hHs Complex.I).contDiffAt)
    (fun z hz ↦ ?_) (hη.of_le one_le_two) hηR
  -- Away from the pole the point is the image under the end lift of a point beyond `R / 2`.
  obtain ⟨ζ, -, -, rfl⟩ := positive.exists_realChart_cylindricalEndLift_eq hz
  rw [preglueEnd_eq_preglueEndChart]
  exact (contDiffAt_preglueEndChart isEndChart_realChart_positive hφ.contDiffAt
    (det_fderiv_realChart_cylindricalEndLift_pos positive ζ).ne' hx hxp
    ((hu _ (hU _ hz)).comp ζ (hφ.of_le (by simp)).contDiffAt) hv.contDiffAt hvp hR).of_le
    one_le_two

/-- **The end estimate of the formal adjoint along the pre-glued PSS plane.** Let `H` be a jointly
`C²` period-one Hamiltonian, and let `J` be almost complex structures on the positive PSS plane
which, beyond the height `r` of the end lift `φ(s, t) = exp (2π (s + i t))`, are a `C²` family
`J_e(t)`. Let `x` be a one-periodic orbit of `H`. Let `u` be a map on the plane which is `C²` and
solves the Floer equation of the perturbation of the plane on the part `‖w‖ > exp (2π r)` of the
end, and let `v` be a `C²` Floer cylinder for `J_e(t)` and `H(t) dt`, of period one in `t`. Suppose
that `u ∘ φ` converges to `x` in `C¹` at the exponential rate `κ > 0` as `s → ∞`, and `v` as
`s → -∞`, and that the formal adjoint `D^*_v` satisfies the injectivity estimate
`‖η‖²_{W^{1,2}} ≤ Cv ‖D^*_v η‖²_{L²}` on `C²` covector fields of period one in `t` vanishing outside
a strip. Then for every large gluing parameter `R`, every `C²` covector field `η` with compact
support in the part `‖w‖ > exp (2π (R / 2))` of the plane satisfies

`∫_{(0, ∞) × [0, 1]} (‖∂s η'‖² + ‖∂t η'‖² + ‖η'‖²) ≤ 64 π² Cv ∫ ‖w‖² ‖D^*_{w_R} η (w)‖²`

for the formal adjoint `D^*_{w_R}` of the linearized Floer operator of the perturbation of the
plane along the pre-glued plane `w_R = preglueEnd x u v R`, where `η' = η (φ ·) ∘ (a + b J)` is `η`
read in the end lift as a `(0, 1)`-form (`TauCeti.Floer.covectorPullback`), the integral on the
right being over the plane. The constant does not depend on `R`. -/
theorem
eventually_setIntegral_covectorPullback_le_mul_integral_floerLinearizationAdjoint_preglueEnd
    (ω : SymplecticForm V) {H : ℝ → V → ℝ} (hH : Periodic H 1) (hHs : ContDiff ℝ 2 (uncurry H))
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Je : ℝ → V → AlmostComplexStructure V}
    (hJe : ContDiff ℝ 2 fun q : ℝ × V ↦ (Je q.1 q.2).toLinearMap.toContinuousLinearMap) {r : ℝ}
    (hJeq : ∀ ζ : ℝ × ℝ, r < ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    {x : ℝ → V} (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V}
    (hu : ∀ z, Real.exp (2 * π * r) < ‖Complex.equivRealProdCLM.symm z‖ → ContDiffAt ℝ 2 u z)
    (hF : ∀ z, Real.exp (2 * π * r) < ‖Complex.equivRealProdCLM.symm z‖ →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        (ω.perturbedFDeriv
          (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u
          z : ℝ × ℝ →ₗ[ℝ] V))
    (hv : ContDiff ℝ 2 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H p.2) v z = 0)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ realChart positive.cylindricalEndLift) (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ realChart positive.cylindricalEndLift) (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (H t) (x t))‖ ≤ C * Real.exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (H t) (x t))‖ ≤ C * Real.exp (κ * s))
    {Cv : ℝ} (hCv : 0 ≤ Cv)
    (hestv : ∀ ⦃η : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiff ℝ 2 η → (∀ s t, η (s, t + 1) = η (s, t)) →
      ∀ ⦃a b : ℝ⦄, a ≤ b → (∀ s t, s ∉ Ioo a b → η (s, t) = 0) →
        ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, (‖fderiv ℝ η z stdComplexLineReal‖ ^ 2 +
            ‖fderiv ℝ η z stdComplexLineImag‖ ^ 2 + ‖η z‖ ^ 2) ≤
          Cv * ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, ‖ω.floerLinearizationAdjoint
            (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
            (fun p ↦ H p.2) v η z‖ ^ 2) :
    ∀ᶠ R in atTop, ∀ ⦃η : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiff ℝ 2 η → HasCompactSupport η →
      tsupport η ⊆ {z | Real.exp (2 * π * (R / 2)) < ‖Complex.equivRealProdCLM.symm z‖} →
      ∫ ζ in Ioi 0 ×ˢ Icc (0 : ℝ) 1, sobolevDensity (covectorPullback
          (realChart positive.cylindricalEndLift)
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (preglueEnd x u v R) η) ζ ≤
        64 * π ^ 2 * Cv * ∫ z, ‖Complex.equivRealProdCLM.symm z‖ ^ 2 *
          ‖ω.floerLinearizationAdjoint (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap)
            (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
            (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
            (preglueEnd x u v R) η z‖ ^ 2 := by
  set φ := realChart positive.cylindricalEndLift
  have hmem {R : ℝ} {ζ : ℝ × ℝ} :
      Real.exp (2 * π * R) < ‖Complex.equivRealProdCLM.symm (φ ζ)‖ ↔ R < ζ.1 := by
    rw [positive.exp_lt_norm_symm_realChart_cylindricalEndLift_iff, endSign_positive, one_mul]
  have hJeq' (ζ : ℝ × ℝ) (hζ : r < positive.endSign * ζ.1) : J (φ ζ) = Je ζ.2 :=
    hJeq ζ (by rwa [endSign_positive, one_mul] at hζ)
  -- Beyond the height `R₂ = max r 2` in end coordinates, `J` is `J_e(t)` and the datum is
  -- `H(t) dt`.
  set R₂ := max r 2
  have hR₂ {ζ : ℝ × ℝ} (hζ : R₂ < ζ.1) : r < ζ.1 ∧ 2 ≤ ζ.1 :=
    ⟨(le_max_left _ _).trans_lt hζ, (le_max_right _ _).trans hζ.le⟩
  -- The estimate in the end lift, whose Jacobian is `4π² ‖w‖²`.
  have hest :=
   eventually_setIntegral_covectorPullback_le_mul_integral_floerLinearizationAdjoint_preglueEndChart
      ω hHs hJe isEndChart_realChart_positive
      (contDiff_realChart positive.contDiff_cylindricalEndLift) (R₁ := R₂)
      (fun ζ _ ↦ isComplexLinearMap_fderiv_realChart (positive.hasDerivAt_cylindricalEndLift _))
      (fun ζ _ ↦ det_fderiv_realChart_cylindricalEndLift_pos positive ζ)
      ((injOn_realChart_cylindricalEndLift positive 0).mono
        (prod_mono (subset_univ _) (by rw [zero_add]; exact Ioo_subset_Ico_self)))
      (fun ζ hζ y ↦ contDiffAt_of_comp_realChart_cylindricalEndLift_eq positive
        (hJe.of_le one_le_two) hJeq' (hmem.2 (hR₂ hζ).1) y)
      (fun ζ hζ ↦ hJeq ζ (hR₂ hζ).1)
      (fun ζ _ ↦ congrFun (perturbationPullback_realChart_cylindricalEndLift_stdComplexLineReal
        positive H) ζ)
      (fun ζ hζ ↦ funext fun x ↦ by
        simp [perturbationPullback_realChart_cylindricalEndLift_stdComplexLineImag positive hH,
          Real.smoothTransition.one_of_one_le (show 1 ≤ ζ.1 - 1 by linarith [(hR₂ hζ).2])])
      hx hxp (fun ζ hζ ↦ hu _ (hmem.2 (hR₂ hζ).1)) (fun ζ hζ ↦ hF _ (hmem.2 (hR₂ hζ).1)) hv hvp
      hvF hκ hux hdux hvx hdvx hCv hestv
      (w := fun z ↦ 4 * π ^ 2 * ‖Complex.equivRealProdCLM.symm z‖ ^ 2) (by fun_prop)
      (fun z ↦ by positivity)
      (fun ζ _ ↦ (det_fderiv_realChart_cylindricalEndLift positive ζ).trans_le
        (le_of_eq (by ring)))
  have hx₂ : ContDiff ℝ 2 x :=
    (ω.contDiff_of_hasDerivAt_hamiltonianVectorField (n := 1) (hHs.of_le (by norm_num)) hx).of_le
      (by norm_num)
  filter_upwards [hest, eventually_ge_atTop 1, eventually_gt_atTop (2 * r)] with R hR hR₁ hRr η
    hη hηc hηR
  -- On the support of `η` the adjoint along the pre-glued plane is continuous.
  have hD := continuous_floerLinearizationAdjoint_preglueEnd ω hH hHs hJe hJeq' hx₂ hxp hu hv hvp
    hR₁ hRr hη hηR
  -- In end coordinates `η` vanishes outside a band `(R / 2, b) × ℝ`.
  obtain ⟨b, hvan⟩ := exists_forall_notMem_Ioo_realChart_cylindricalEndLift_eq_zero hηc hηR
  rw [preglueEnd_eq_preglueEndChart] at hD ⊢
  refine (hR hη hηc hvan hD).trans_eq ?_
  simp only [mul_assoc, integral_const_mul]
  ring

end TauCeti.Floer.PSSPlane

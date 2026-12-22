/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.LeftCapping.Pregluing.InputEnd.Gluing
import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Newton.Family
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.LeftCapping.Pregluing.Error

/-!
# The glued solutions at the input end of the capped surface are transversal and locally unique

The left unit of the pair-of-pants product is compared with continuation maps along the
input-exchange family capped at `0`, on the capped surface `ℂ ∖ {1}` (`TauCeti.Floer.cappedDomain`),
in the real coordinates `ℝ × ℝ ≃ ℂ`, with its cylindrical weight `ρ_c`
(`TauCeti.Floer.cappedCylindricalWeight`), and its one-dimensional moduli spaces break off Floer
cylinders at the input end `1`. Let `(J, K_s, K_t)` be Floer data on the capped surface which beyond
some height of the input end are a family `J_1(t)` of almost complex structures and the
pair-of-pants datum, let `u` solve the Floer equation of these data on the capped surface,
converging along the input end to an orbit `x` of `H_1`, and let `v` be a Floer cylinder breaking
off there, as in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.LeftCapping.Pregluing.InputEnd.Gluing`.
Suppose that for every large gluing parameter `R` the linearized operator
`D_{w_R} : W^{1,p}_0(ℂ ∖ {1}) → Lᵖ(ℂ ∖ {1}, ρ_c ds dt)` along the pre-glued map
`w_R = preglueEnd 1 x u v R`, `2 < p < ∞`, has a right inverse of norm at most `C₁`. The Newton
iteration then corrects `w_R` to a solution `w_R + ξ` of the Floer equation in jet form, with
`‖ξ‖ ≤ C' e^{-κ R}`
(`exists_eventually_exists_norm_le_ae_floerConformal_preglueEnd_add_of_cappedDomain` in the
namespace `TauCeti.SymplecticForm`).
This file proves that these glued solutions are transversal and that they are the only solutions
near `w_R`, up to the kernel of `D_{w_R}`, each uniformly in `R`, in the namespace
`TauCeti.SymplecticForm`:

* **Transversality.** There is `r > 0`, independent of `R`, such that the derivative of the
  conformal Floer section around `w_R` (`TauCeti.SymplecticForm.floerConformalSection`) has a right
  inverse of norm at most `2 C₁` at every `y` with `‖y‖ ≤ r`, and the glued correction `ξ` lies in
  that ball
  (`exists_eventually_forall_norm_le_exists_rightInverse_fderiv_preglueEnd_of_cappedDomain`). So
  the glued solution is a transversal zero, and so is every zero within `r` of `w_R`.
* **Local surjectivity.** There is `r > 0`, independent of `R`, such that for every large `R` some
  right inverse `Q` of `D_{w_R}` of norm at most `C₁` parametrizes the solutions `w_R + ξ` of the
  Floer equation with `‖ξ‖ ≤ r` by their kernel components `ξ - Q (D_{w_R} ξ) ∈ ker D_{w_R}`: two
  of them satisfy `‖ξ - η‖ ≤ 2 ‖(ξ - Q (D_{w_R} ξ)) - (η - Q (D_{w_R} η))‖`, and every
  `k ∈ ker D_{w_R}` with `‖k‖ ≤ r / 2` is the kernel component of one of them
  (`exists_pos_eventually_exists_rightInverse_ae_preglueEnd_add_sub_apply_eq_of_cappedDomain`).

Both are the statements for families of approximate solutions on an open set of the plane with
finite complement, in the namespace `TauCeti.SymplecticForm`,
`exists_eventually_forall_norm_le_exists_rightInverse_fderiv_floerConformalSection` and
`exists_pos_eventually_exists_rightInverse_ae_floerConformal_add_sub_apply_eq`, applied on the
capped surface, whose cylindrical weight has bounded geometry
(`TauCeti.Floer.hasBoundedGeometry_cappedCylindricalWeight`), to the maps `w_R`. Their
`t`-derivatives in the metric `ρ_c (ds² + dt²)` are bounded uniformly in `R` (in the namespace
`TauCeti.Floer`,
`exists_eventually_forall_norm_inv_sqrt_smul_fderiv_preglueEnd_apply_le_of_cappedDomain`) and their
defects are `O(e^{-κ R})` in `Lᵖ(ℂ ∖ {1}, ρ_c ds dt)` (in the namespace `TauCeti.SymplecticForm`,
`exists_eventually_memLp_and_eLpNorm_inv_sqrt_smul_floerOperator_preglueEnd_le_of_cappedDomain`).
They are the counterparts at the input end of the capped surface of the statements at a fixed end
of the pair of pants in `TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.GluedSolution`.

The target is a symplectic vector space, and the uniformly bounded right inverses on
`W^{1,p}_0(ℂ ∖ {1})`, `p > 2`, are a hypothesis, as in the Newton step.

## Main results

* `TauCeti.SymplecticForm.`
  `exists_eventually_forall_norm_le_exists_rightInverse_fderiv_preglueEnd_of_cappedDomain`:
  the glued solutions at the input end of the capped surface are transversal, uniformly in `R`.
* `TauCeti.SymplecticForm.`
  `exists_pos_eventually_exists_rightInverse_ae_preglueEnd_add_sub_apply_eq_of_cappedDomain`:
  near `w_R` the solutions form a graph over a ball in `ker D_{w_R}`, uniformly in `R`.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  unit of the pair-of-pants product.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Chapter 10,
  on gluing by the Newton iteration near a pre-glued curve.
-/

public section

open Filter Set Topology Function MeasureTheory ContinuousLinearMap TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture TauCeti.ConformalSobolev
open scoped ENNReal NNReal

namespace TauCeti.SymplecticForm

open Floer Real

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {H : Puncture → ℝ → V → ℝ} {J : ℝ × ℝ → V → AlmostComplexStructure V}
  {Je : ℝ → V → AlmostComplexStructure V} {T₀ : ℝ} {Ks Kt : ℝ × ℝ → V → ℝ}

/-- The uniform inputs of the Newton iteration along the capped surface pre-glued at its input end,
`w_R = preglueEnd 1 x u v R`: for every large `R` the map `w_R` is continuous on the capped surface,
its `t`-derivative in the cylindrical metric `ρ_c (ds² + dt²)` is bounded by a constant `B'`
independent of `R`, and its defect is `O(e^{-κ R})` in `Lᵖ(ℂ ∖ {1}, ρ_c ds dt)`. -/
private theorem eventually_continuousOn_and_exists_le_preglueEnd_of_cappedDomain
    (ω : SymplecticForm V) (hH : Periodic (H one) 1) (hHs : ContDiff ℝ 2 (uncurry (H one)))
    (hJe : Continuous (uncurry fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap))
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart one ζ) = Je ζ.2)
    (hK : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 →
      Ks (positiveEndChart one ζ) = (fun y ↦ pairOfPantsPerturbation H
        (Complex.equivRealProdCLM.symm (positiveEndChart one ζ)) y 1) ∧
      Kt (positiveEndChart one ζ) = fun y ↦ pairOfPantsPerturbation H
        (Complex.equivRealProdCLM.symm (positiveEndChart one ζ)) y Complex.I)
    {x : ℝ → V} (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H one t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u cappedDomain)
    (huF : ∀ z ∈ cappedDomain,
      ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u z = 0)
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H one p.2) v z = 0)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ positiveEndChart one) (s, t) - x t‖ ≤ C * exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ positiveEndChart one) (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (H one t) (x t))‖ ≤ C * exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (H one t) (x t))‖ ≤ C * exp (κ * s))
    {B : ℝ} (huB : ∀ z ∈ cappedDomain,
      ‖(√(cappedCylindricalWeight z))⁻¹ • fderiv ℝ u z‖ ≤ B)
    (hvB : ∀ z, ‖fderiv ℝ v z‖ ≤ B)
    (p : ℝ≥0∞) :
    (∀ᶠ R in atTop, ContinuousOn (preglueEnd one x u v R) cappedDomain) ∧
      (∃ B', ∀ᶠ R in atTop, ∀ z ∈ cappedDomain,
        ‖(√(cappedCylindricalWeight z))⁻¹ • fderiv ℝ (preglueEnd one x u v R) z (0, 1)‖ ≤ B') ∧
      ∃ CF, ∀ᶠ R in atTop,
        MemLp (fun z ↦ (√(cappedCylindricalWeight z))⁻¹ •
            ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
              (preglueEnd one x u v R) z) p
            (areaMeasure cappedDomain cappedCylindricalWeight) ∧
          (eLpNorm (fun z ↦ (√(cappedCylindricalWeight z))⁻¹ •
            ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
              (preglueEnd one x u v R) z) p
            (areaMeasure cappedDomain cappedCylindricalWeight)).toReal ≤
            CF * exp (-(κ * R)) := by
  have hxc : Continuous x := continuous_iff_continuousAt.2 fun t ↦ (hx t).continuousAt
  refine ⟨?_,
    exists_eventually_forall_norm_inv_sqrt_smul_fderiv_preglueEnd_apply_le_of_cappedDomain hx hxp
      (hu.differentiableOn one_ne_zero) (hv.differentiable one_ne_zero) hvp hκ.le huB hvB hux hdux
      hvx,
    exists_eventually_memLp_and_eLpNorm_inv_sqrt_smul_floerOperator_preglueEnd_le_of_cappedDomain
      ω hH hHs hJe hJeq hK hx hxp hu huF hv hvp hvF hκ hux hdux hvx hdvx p⟩
  filter_upwards [eventually_ge_atTop 1] with R hR1
  exact (contDiffOn_preglueEnd_one_cappedDomain (n := 0) (contDiff_zero.2 hxc) hxp
    (hv.of_le (by norm_num)) hvp hR1 (hu.of_le (by norm_num))).continuousOn

/-- **The glued solutions at the input end of the capped surface are transversal.** Under the
hypotheses of
`exists_eventually_exists_norm_le_ae_floerConformal_preglueEnd_add_of_cappedDomain`, there are
`C'` and `r > 0` such that for every large gluing parameter `R` the following hold, for the
conformal Floer section `S_R` around the map `w_R = preglueEnd 1 x u v R` pre-glued at the input
end of the capped surface (`TauCeti.SymplecticForm.floerConformalSection`):

* at every `y ∈ W^{1,p}_0(ℂ ∖ {1})` with `‖y‖ ≤ r`, the derivative of `S_R` has a bounded linear
  right inverse of norm at most `2 C₁`, so it is onto;
* some `ξ ∈ W^{1,p}_0(ℂ ∖ {1})` with `‖ξ‖ ≤ C' e^{-κ R}` and `‖ξ‖ ≤ r` makes `w_R + ξ` a solution
  of the Floer equation in jet form.

So the glued solution is a transversal zero, and so is every zero within `r` of `0`; the radius
`r` and the bound on the right inverses do not depend on `R`. -/
theorem exists_eventually_forall_norm_le_exists_rightInverse_fderiv_preglueEnd_of_cappedDomain
    (ω : SymplecticForm V) (hH : Periodic (H one) 1) (hHs : ContDiff ℝ 2 (uncurry (H one)))
    (hJe : Continuous (uncurry fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap))
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart one ζ) = Je ζ.2)
    (hK : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 →
      Ks (positiveEndChart one ζ) = (fun y ↦ pairOfPantsPerturbation H
        (Complex.equivRealProdCLM.symm (positiveEndChart one ζ)) y 1) ∧
      Kt (positiveEndChart one ζ) = fun y ↦ pairOfPantsPerturbation H
        (Complex.equivRealProdCLM.symm (positiveEndChart one ζ)) y Complex.I)
    {x : ℝ → V} (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H one t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u cappedDomain)
    (huF : ∀ z ∈ cappedDomain,
      ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u z = 0)
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H one p.2) v z = 0)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ positiveEndChart one) (s, t) - x t‖ ≤ C * exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ positiveEndChart one) (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (H one t) (x t))‖ ≤ C * exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (H one t) (x t))‖ ≤ C * exp (κ * s))
    {B : ℝ} (huB : ∀ z ∈ cappedDomain,
      ‖(√(cappedCylindricalWeight z))⁻¹ • fderiv ℝ u z‖ ≤ B)
    (hvB : ∀ z, ‖fderiv ℝ v z‖ ≤ B)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hpt : p ≠ ∞)
    {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}
    (hJc : ContinuousOn (uncurry fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (cappedDomain ×ˢ univ))
    (hGc : ContinuousOn (uncurry (ω.floerConformalZerothOrder cappedCylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt)) (cappedDomain ×ˢ univ))
    (hJ'c : ContinuousOn (uncurry J') (cappedDomain ×ˢ univ))
    (hG'c : ContinuousOn (uncurry G') (cappedDomain ×ˢ univ))
    {CJ : ℝ} {K L M N : ℝ≥0}
    (hJC : ∀ z y, ‖(J z y).toLinearMap.toContinuousLinearMap‖ ≤ CJ)
    (hJ : ∀ z y, HasFDerivAt (fun y ↦ (J z y).toLinearMap.toContinuousLinearMap) (J' z y) y)
    (hJ'K : ∀ z y, ‖J' z y‖ ≤ K) (hJ'L : ∀ z, LipschitzWith M (J' z))
    (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder cappedCylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'L : ∀ z, LipschitzWith N (G' z))
    (hKs : ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks z)) y)
    (hKt : ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt z)) y) {C₁ : ℝ}
    (hQ : ∀ᶠ R in atTop, ∃ Q : Lp V p (areaMeasure cappedDomain cappedCylindricalWeight) →L[ℝ]
        W1p V cappedDomain cappedCylindricalWeight p,
      (ω.floerConformalW1pOperator cappedDomain cappedCylindricalWeight p
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
        (preglueEnd one x u v R)).comp Q = ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁) :
    ∃ C' r : ℝ, 0 < r ∧ ∀ᶠ R in atTop,
      (∀ y : W1p V cappedDomain cappedCylindricalWeight p, ‖y‖ ≤ r →
        ∃ Q : Lp V p (areaMeasure cappedDomain cappedCylindricalWeight) →L[ℝ]
            W1p V cappedDomain cappedCylindricalWeight p,
          (fderiv ℝ (ω.floerConformalSection cappedCylindricalWeight
              (continuousValue p hasBoundedGeometry_cappedCylindricalWeight)
              (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
              (preglueEnd one x u v R)) y).comp Q = ContinuousLinearMap.id ℝ _ ∧
            ‖Q‖ ≤ 2 * C₁) ∧
      ∃ ξ : W1p V cappedDomain cappedCylindricalWeight p,
        ‖ξ‖ ≤ C' * exp (-(κ * R)) ∧ ‖ξ‖ ≤ r ∧
        ∀ᵐ z ∂(areaMeasure cappedDomain cappedCylindricalWeight),
          (√(cappedCylindricalWeight z))⁻¹ • fderiv ℝ (preglueEnd one x u v R) z (1, 0) +
              ((ξ : Lp (V × V × V) p (areaMeasure cappedDomain cappedCylindricalWeight)) z).2.1 +
            (J z (preglueEnd one x u v R z +
                continuousValue p hasBoundedGeometry_cappedCylindricalWeight ξ z)).toLinearMap
              ((√(cappedCylindricalWeight z))⁻¹ • fderiv ℝ (preglueEnd one x u v R) z (0, 1) +
                ((ξ : Lp (V × V × V) p (areaMeasure cappedDomain cappedCylindricalWeight)) z).2.2) +
            ω.floerConformalZerothOrder cappedCylindricalWeight
              (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt z
              (preglueEnd one x u v R z +
                continuousValue p hasBoundedGeometry_cappedCylindricalWeight ξ z) = 0 := by
  -- The uniform inputs of the Newton iteration along `w_R`.
  obtain ⟨hw, ⟨B', hB'⟩, ⟨CF, hCF⟩⟩ :=
    eventually_continuousOn_and_exists_le_preglueEnd_of_cappedDomain ω hH hHs hJe hJeq hK hx hxp hu
      huF hv hvp hvF hκ hux hdux hvx hdvx huB hvB p
  exact ω.exists_eventually_forall_norm_le_exists_rightInverse_fderiv_floerConformalSection
    (Ks := fun _ ↦ Ks) (Kt := fun _ ↦ Kt) (G' := fun _ ↦ G')
    hasBoundedGeometry_cappedCylindricalWeight finite_compl_cappedDomain hκ hw hB' hp hpt hCF hJc
    (fun _ ↦ hGc) hJ'c (fun _ ↦ hG'c) hJC hJ hJ'K hJ'L (fun _ ↦ hG) (fun _ ↦ hG'K)
    (fun _ ↦ hG'L) (fun _ ↦ hKs) (fun _ ↦ hKt) hQ

/-- **Near the capped surface pre-glued at its input end, the solutions form a graph over the
kernel.** Under the hypotheses of
`exists_eventually_exists_norm_le_ae_floerConformal_preglueEnd_add_of_cappedDomain`, there is
`r > 0` such that for every large gluing parameter `R` the linearized operator `D_{w_R}` along the
map `w_R = preglueEnd 1 x u v R` pre-glued at the input end of the capped surface has a right
inverse `Q` of norm at most `C₁` for which the solutions `w_R + ξ` of the Floer equation in jet form
with `‖ξ‖ ≤ r` are parametrized by their kernel components `ξ - Q (D_{w_R} ξ) ∈ ker D_{w_R}`:

* two such solutions `w_R + ξ` and `w_R + η` satisfy
  `‖ξ - η‖ ≤ 2 ‖(ξ - Q (D_{w_R} ξ)) - (η - Q (D_{w_R} η))‖`, so a solution is determined by its
  kernel component;
* every `k ∈ ker D_{w_R}` with `‖k‖ ≤ r / 2` is the kernel component of such a solution.

The radius `r` does not depend on `R`. This is the local form of the surjectivity of the gluing map
at the input end of the capped surface. -/
theorem exists_pos_eventually_exists_rightInverse_ae_preglueEnd_add_sub_apply_eq_of_cappedDomain
    (ω : SymplecticForm V) (hH : Periodic (H one) 1) (hHs : ContDiff ℝ 2 (uncurry (H one)))
    (hJe : Continuous (uncurry fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap))
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart one ζ) = Je ζ.2)
    (hK : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 →
      Ks (positiveEndChart one ζ) = (fun y ↦ pairOfPantsPerturbation H
        (Complex.equivRealProdCLM.symm (positiveEndChart one ζ)) y 1) ∧
      Kt (positiveEndChart one ζ) = fun y ↦ pairOfPantsPerturbation H
        (Complex.equivRealProdCLM.symm (positiveEndChart one ζ)) y Complex.I)
    {x : ℝ → V} (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H one t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u cappedDomain)
    (huF : ∀ z ∈ cappedDomain,
      ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u z = 0)
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H one p.2) v z = 0)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ positiveEndChart one) (s, t) - x t‖ ≤ C * exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ positiveEndChart one) (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (H one t) (x t))‖ ≤ C * exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (H one t) (x t))‖ ≤ C * exp (κ * s))
    {B : ℝ} (huB : ∀ z ∈ cappedDomain,
      ‖(√(cappedCylindricalWeight z))⁻¹ • fderiv ℝ u z‖ ≤ B)
    (hvB : ∀ z, ‖fderiv ℝ v z‖ ≤ B)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hpt : p ≠ ∞)
    {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}
    (hJc : ContinuousOn (uncurry fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (cappedDomain ×ˢ univ))
    (hGc : ContinuousOn (uncurry (ω.floerConformalZerothOrder cappedCylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt)) (cappedDomain ×ˢ univ))
    (hJ'c : ContinuousOn (uncurry J') (cappedDomain ×ˢ univ))
    (hG'c : ContinuousOn (uncurry G') (cappedDomain ×ˢ univ))
    {CJ : ℝ} {K L M N : ℝ≥0}
    (hJC : ∀ z y, ‖(J z y).toLinearMap.toContinuousLinearMap‖ ≤ CJ)
    (hJ : ∀ z y, HasFDerivAt (fun y ↦ (J z y).toLinearMap.toContinuousLinearMap) (J' z y) y)
    (hJ'K : ∀ z y, ‖J' z y‖ ≤ K) (hJ'L : ∀ z, LipschitzWith M (J' z))
    (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder cappedCylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'L : ∀ z, LipschitzWith N (G' z))
    (hKs : ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks z)) y)
    (hKt : ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt z)) y) {C₁ : ℝ}
    (hQ : ∀ᶠ R in atTop, ∃ Q : Lp V p (areaMeasure cappedDomain cappedCylindricalWeight) →L[ℝ]
        W1p V cappedDomain cappedCylindricalWeight p,
      (ω.floerConformalW1pOperator cappedDomain cappedCylindricalWeight p
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
        (preglueEnd one x u v R)).comp Q = ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ R in atTop,
      ∃ Q : Lp V p (areaMeasure cappedDomain cappedCylindricalWeight) →L[ℝ]
          W1p V cappedDomain cappedCylindricalWeight p,
        (ω.floerConformalW1pOperator cappedDomain cappedCylindricalWeight p
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
            (preglueEnd one x u v R)).comp Q = ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁ ∧
        (∀ ξ η : W1p V cappedDomain cappedCylindricalWeight p, ‖ξ‖ ≤ r → ‖η‖ ≤ r →
          (∀ᵐ z ∂(areaMeasure cappedDomain cappedCylindricalWeight),
            (√(cappedCylindricalWeight z))⁻¹ • fderiv ℝ (preglueEnd one x u v R) z (1, 0) +
                ((ξ : Lp (V × V × V) p (areaMeasure cappedDomain cappedCylindricalWeight)) z).2.1 +
              (J z (preglueEnd one x u v R z +
                  continuousValue p hasBoundedGeometry_cappedCylindricalWeight ξ z)).toLinearMap
                ((√(cappedCylindricalWeight z))⁻¹ • fderiv ℝ (preglueEnd one x u v R) z (0, 1) +
                  ((ξ : Lp (V × V × V) p
                    (areaMeasure cappedDomain cappedCylindricalWeight)) z).2.2) +
              ω.floerConformalZerothOrder cappedCylindricalWeight
                (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt z
                (preglueEnd one x u v R z +
                  continuousValue p hasBoundedGeometry_cappedCylindricalWeight ξ z) = 0) →
          (∀ᵐ z ∂(areaMeasure cappedDomain cappedCylindricalWeight),
            (√(cappedCylindricalWeight z))⁻¹ • fderiv ℝ (preglueEnd one x u v R) z (1, 0) +
                ((η : Lp (V × V × V) p (areaMeasure cappedDomain cappedCylindricalWeight)) z).2.1 +
              (J z (preglueEnd one x u v R z +
                  continuousValue p hasBoundedGeometry_cappedCylindricalWeight η z)).toLinearMap
                ((√(cappedCylindricalWeight z))⁻¹ • fderiv ℝ (preglueEnd one x u v R) z (0, 1) +
                  ((η : Lp (V × V × V) p
                    (areaMeasure cappedDomain cappedCylindricalWeight)) z).2.2) +
              ω.floerConformalZerothOrder cappedCylindricalWeight
                (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt z
                (preglueEnd one x u v R z +
                  continuousValue p hasBoundedGeometry_cappedCylindricalWeight η z) = 0) →
          ‖ξ - η‖ ≤ 2 * ‖(ξ - Q (ω.floerConformalW1pOperator cappedDomain cappedCylindricalWeight p
              (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
              (preglueEnd one x u v R) ξ)) -
            (η - Q (ω.floerConformalW1pOperator cappedDomain cappedCylindricalWeight p
              (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
              (preglueEnd one x u v R) η))‖) ∧
        ∀ k : W1p V cappedDomain cappedCylindricalWeight p,
          ω.floerConformalW1pOperator cappedDomain cappedCylindricalWeight p
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
            (preglueEnd one x u v R) k = 0 →
          ‖k‖ ≤ r / 2 →
          ∃ ξ : W1p V cappedDomain cappedCylindricalWeight p, ‖ξ‖ ≤ r ∧
            (∀ᵐ z ∂(areaMeasure cappedDomain cappedCylindricalWeight),
              (√(cappedCylindricalWeight z))⁻¹ • fderiv ℝ (preglueEnd one x u v R) z (1, 0) +
                  ((ξ : Lp (V × V × V) p
                    (areaMeasure cappedDomain cappedCylindricalWeight)) z).2.1 +
                (J z (preglueEnd one x u v R z +
                    continuousValue p hasBoundedGeometry_cappedCylindricalWeight ξ z)).toLinearMap
                  ((√(cappedCylindricalWeight z))⁻¹ • fderiv ℝ (preglueEnd one x u v R) z (0, 1) +
                    ((ξ : Lp (V × V × V) p
                      (areaMeasure cappedDomain cappedCylindricalWeight)) z).2.2) +
                ω.floerConformalZerothOrder cappedCylindricalWeight
                  (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt z
                  (preglueEnd one x u v R z +
                    continuousValue p hasBoundedGeometry_cappedCylindricalWeight ξ z) = 0) ∧
            ξ - Q (ω.floerConformalW1pOperator cappedDomain cappedCylindricalWeight p
              (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
              (preglueEnd one x u v R) ξ) = k := by
  -- The uniform inputs of the Newton iteration along `w_R`.
  obtain ⟨hw, ⟨B', hB'⟩, ⟨CF, hCF⟩⟩ :=
    eventually_continuousOn_and_exists_le_preglueEnd_of_cappedDomain ω hH hHs hJe hJeq hK hx hxp hu
      huF hv hvp hvF hκ hux hdux hvx hdvx huB hvB p
  exact ω.exists_pos_eventually_exists_rightInverse_ae_floerConformal_add_sub_apply_eq
    (Ks := fun _ ↦ Ks) (Kt := fun _ ↦ Kt) (G' := fun _ ↦ G')
    hasBoundedGeometry_cappedCylindricalWeight finite_compl_cappedDomain hκ hw hB' hp hpt hCF hJc
    (fun _ ↦ hGc) hJ'c (fun _ ↦ hG'c) hJC hJ hJ'K hJ'L (fun _ ↦ hG) (fun _ ↦ hG'K)
    (fun _ ↦ hG'L) (fun _ ↦ hKs) (fun _ ↦ hKt) hQ

end TauCeti.SymplecticForm

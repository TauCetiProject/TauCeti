/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Exchange.Pregluing.Gluing
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Newton.Family

/-!
# The glued members of the input-exchange family are transversal and locally unique

Graded commutativity of the pair-of-pants product counts the members of the input-exchange family
`K_c = TauCeti.Floer.exchangePerturbation H c`, `0 ≤ c ≤ 1`, on `S = ℂ ∖ {0, 1}`, in the real
coordinates `ℝ × ℝ ≃ ℂ`, and its one-dimensional moduli spaces break off Floer cylinders at the
output end, recentred at `c`. Let `u` solve the Floer equation of `K_c` on `S`, converging along the
recentred output end to an orbit `x`, and let `v` be a Floer cylinder breaking off there, as in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Exchange.Pregluing.Gluing`. Suppose that for every
large gluing parameter `R` the linearized operator `D_{w_R} : W^{1,p}_0(S) → Lᵖ(S, ρ ds dt)` along
the map `w_R = preglueAffineEnd c 1 ∞ x u v R` pre-glued at the recentred output end, `2 < p < ∞`,
has a right inverse of norm at most `C₁`. The Newton iteration then corrects `w_R` to a solution
`w_R + ξ` of the Floer equation of `K_c` in jet form, with `‖ξ‖ ≤ C' e^{-κ R}`
(`exists_eventually_exists_norm_le_ae_floerConformal_preglueAffineEnd_add_of_exchange` in the
namespace `TauCeti.SymplecticForm`).
This file proves that these glued solutions are transversal and that they are the only solutions
near `w_R`, up to the kernel of `D_{w_R}`, each uniformly in `R`, in the namespace
`TauCeti.SymplecticForm`:

* **Transversality.** There is `r > 0`, independent of `R`, such that the derivative of the
  conformal Floer section of `K_c` around `w_R` (`TauCeti.SymplecticForm.floerConformalSection`)
  has a right inverse of norm at most `2 C₁` at every `y` with `‖y‖ ≤ r`, and the glued correction
  `ξ` lies in that ball
  (`exists_eventually_forall_norm_le_exists_rightInverse_fderiv_preglueAffineEnd_of_exchange`). So
  the glued solution is a transversal zero, and so is every zero within `r` of `w_R`.
* **Local surjectivity.** There is `r > 0`, independent of `R`, such that for every large `R` some
  right inverse `Q` of `D_{w_R}` of norm at most `C₁` parametrizes the solutions `w_R + ξ` of the
  Floer equation of `K_c` with `‖ξ‖ ≤ r` by their kernel components
  `ξ - Q (D_{w_R} ξ) ∈ ker D_{w_R}`: two of them satisfy
  `‖ξ - η‖ ≤ 2 ‖(ξ - Q (D_{w_R} ξ)) - (η - Q (D_{w_R} η))‖`, and every `k ∈ ker D_{w_R}` with
  `‖k‖ ≤ r / 2` is the kernel component of one of them
  (`exists_pos_eventually_exists_rightInverse_ae_preglueAffineEnd_add_sub_apply_eq_of_exchange`).

Both are the statements for families of approximate solutions, in the namespace
`TauCeti.SymplecticForm`,
`exists_eventually_forall_norm_le_exists_rightInverse_fderiv_floerConformalSection` and
`exists_pos_eventually_exists_rightInverse_ae_floerConformal_add_sub_apply_eq`, applied on the
pair of pants to the maps `w_R`, whose `t`-derivatives in the cylindrical metric are bounded
uniformly in `R`
(`TauCeti.Floer.exists_eventually_forall_norm_inv_sqrt_smul_fderiv_preglueAffineEnd_apply_le`)
and whose defects for `K_c` are `O(e^{-κ R})` in `Lᵖ(S, ρ ds dt)`
(`exists_eventually_memLp_and_eLpNorm_inv_sqrt_smul_floerOperator_preglueAffineEnd_le_of_exchange`
in the namespace `TauCeti.SymplecticForm`). They are the counterparts at the recentred output end of
the input-exchange family of the statements at a fixed end of the pair of pants in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.GluedSolution`.

The target is a symplectic vector space, and the uniformly bounded right inverses on
`W^{1,p}_0(S)`, `p > 2`, are a hypothesis, as in the Newton step.

## Main results

* `TauCeti.SymplecticForm.`
  `exists_eventually_forall_norm_le_exists_rightInverse_fderiv_preglueAffineEnd_of_exchange`:
  the glued members of the input-exchange family are transversal, uniformly in `R`.
* `TauCeti.SymplecticForm.`
  `exists_pos_eventually_exists_rightInverse_ae_preglueAffineEnd_add_sub_apply_eq_of_exchange`:
  near `w_R` the solutions of `K_c` form a graph over a ball in `ker D_{w_R}`, uniformly in `R`.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the gluing of Floer cylinders to the ends of a pair of pants and the
  family behind the commutativity of the product.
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
  {H : Puncture → ℝ → V → ℝ} {c : ℝ} {J : ℝ × ℝ → V → AlmostComplexStructure V}
  {Je : ℝ → V → AlmostComplexStructure V} {R₁ : ℝ}

/-- The uniform inputs of the Newton iteration along the maps `w_R = preglueAffineEnd c 1 ∞ x u v R`
pre-glued at the recentred output end of the input-exchange family: for every large `R` the map
`w_R` is continuous on `S`, its `t`-derivative in the cylindrical metric is bounded by a constant
`B'` independent of `R`, and its defect for the member `c` is `O(e^{-κ R})` in
`Lᵖ(S, ρ ds dt)`. -/
private theorem eventually_continuousOn_and_exists_le_preglueAffineEnd_of_exchange
    (ω : SymplecticForm V) (hH : Periodic (H inf) 1) (hHs : ContDiff ℝ 2 (uncurry (H inf)))
    (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    (hJe : Continuous (uncurry fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap))
    (hJeq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart inf ζ + (c, 0)) = Je ζ.2)
    {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (huF : ∀ z ∈ thricePuncturedSphereReal,
      ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I) u z =
          0)
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H inf p.2) v z = 0)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u (positiveEndChart inf (s, t) + (c, 0)) - x t‖ ≤ C * exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (fun ζ ↦ u (positiveEndChart inf ζ + (c, 0))) (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t))‖ ≤ C * exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t))‖ ≤ C * exp (κ * s))
    {B : ℝ} (huB : ∀ z ∈ thricePuncturedSphereReal,
      ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ u z‖ ≤ B)
    (hvB : ∀ z, ‖fderiv ℝ v z‖ ≤ B) (p : ℝ≥0∞) :
    (∀ᶠ R in atTop, ContinuousOn (preglueAffineEnd c 1 inf x u v R) thricePuncturedSphereReal) ∧
      (∃ B', ∀ᶠ R in atTop, ∀ z ∈ thricePuncturedSphereReal,
        ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ (preglueAffineEnd c 1 inf x u v R) z (0, 1)‖ ≤
          B') ∧
      ∃ CF, ∀ᶠ R in atTop,
        MemLp (fun z ↦ (√(cylindricalWeight z))⁻¹ •
            ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
              (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
              (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)
              (preglueAffineEnd c 1 inf x u v R) z) p
            (areaMeasure thricePuncturedSphereReal cylindricalWeight) ∧
          (eLpNorm (fun z ↦ (√(cylindricalWeight z))⁻¹ •
            ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
              (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
              (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)
              (preglueAffineEnd c 1 inf x u v R) z) p
            (areaMeasure thricePuncturedSphereReal cylindricalWeight)).toReal ≤
            CF * exp (-(κ * R)) := by
  have hxc : Continuous x := continuous_iff_continuousAt.2 fun t ↦ (hx t).continuousAt
  refine ⟨?_, exists_eventually_forall_norm_inv_sqrt_smul_fderiv_preglueAffineEnd_apply_le hc₀ hc₁
    hx hxp (hu.differentiableOn one_ne_zero) (hv.differentiable one_ne_zero) hvp hκ.le huB hvB hux
    hdux hvx,
    exists_eventually_memLp_and_eLpNorm_inv_sqrt_smul_floerOperator_preglueAffineEnd_le_of_exchange
      ω hH hHs hc₀ hc₁ hJe hJeq hx hxp hu huF hv hvp hvF hκ hux hdux hvx hdvx p⟩
  filter_upwards [eventually_ge_atTop 1] with R hR1
  exact (contDiffOn_preglueAffineEnd_inf (n := 0) one_ne_zero (contDiff_zero.2 hxc) hxp
    (hv.of_le (by norm_num)) hvp hR1 isOpen_thricePuncturedSphereReal
    (hu.of_le (by norm_num))).continuousOn

/-- **The glued members of the input-exchange family are transversal.** Under the hypotheses of
`TauCeti.SymplecticForm.`
`exists_eventually_exists_norm_le_ae_floerConformal_preglueAffineEnd_add_of_exchange`,
there are `C'` and `r > 0` such that for every large gluing parameter `R` the following hold, for
the conformal Floer section `S_R` of the member `c` of the input-exchange family around the map
`w_R = preglueAffineEnd c 1 ∞ x u v R` pre-glued at the recentred output end
(`TauCeti.SymplecticForm.floerConformalSection`):

* at every `y ∈ W^{1,p}_0(S)` with `‖y‖ ≤ r`, the derivative of `S_R` has a bounded linear right
  inverse of norm at most `2 C₁`, so it is onto;
* some `ξ ∈ W^{1,p}_0(S)` with `‖ξ‖ ≤ C' e^{-κ R}` and `‖ξ‖ ≤ r` makes `w_R + ξ` a solution of the
  Floer equation of the member `c` in jet form.

So the glued solution is a transversal zero, and so is every zero within `r` of `0`; the radius
`r` and the bound on the right inverses do not depend on `R`. -/
theorem exists_eventually_forall_norm_le_exists_rightInverse_fderiv_preglueAffineEnd_of_exchange
    (ω : SymplecticForm V) (hH : Periodic (H inf) 1) (hHs : ContDiff ℝ 2 (uncurry (H inf)))
    (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    (hJe : Continuous (uncurry fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap))
    (hJeq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart inf ζ + (c, 0)) = Je ζ.2)
    {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (huF : ∀ z ∈ thricePuncturedSphereReal,
      ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I) u z =
          0)
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H inf p.2) v z = 0)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u (positiveEndChart inf (s, t) + (c, 0)) - x t‖ ≤ C * exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (fun ζ ↦ u (positiveEndChart inf ζ + (c, 0))) (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t))‖ ≤ C * exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t))‖ ≤ C * exp (κ * s))
    {B : ℝ} (huB : ∀ z ∈ thricePuncturedSphereReal,
      ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ u z‖ ≤ B)
    (hvB : ∀ z, ‖fderiv ℝ v z‖ ≤ B)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hpt : p ≠ ∞)
    {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}
    (hJc : ContinuousOn (uncurry fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (thricePuncturedSphereReal ×ˢ univ))
    (hGc : ContinuousOn (uncurry (ω.floerConformalZerothOrder cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)))
      (thricePuncturedSphereReal ×ˢ univ))
    (hJ'c : ContinuousOn (uncurry J') (thricePuncturedSphereReal ×ˢ univ))
    (hG'c : ContinuousOn (uncurry G') (thricePuncturedSphereReal ×ˢ univ))
    {CJ : ℝ} {K L M N : ℝ≥0}
    (hJC : ∀ z y, ‖(J z y).toLinearMap.toContinuousLinearMap‖ ≤ CJ)
    (hJ : ∀ z y, HasFDerivAt (fun y ↦ (J z y).toLinearMap.toContinuousLinearMap) (J' z y) y)
    (hJ'K : ∀ z y, ‖J' z y‖ ≤ K) (hJ'L : ∀ z, LipschitzWith M (J' z))
    (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I) z)
      (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'L : ∀ z, LipschitzWith N (G' z))
    (hKs : ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField
      (fun x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)) y)
    (hKt : ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField
      (fun x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)) y)
    {C₁ : ℝ}
    (hQ : ∀ᶠ R in atTop, ∃ Q : Lp V p (areaMeasure thricePuncturedSphereReal cylindricalWeight)
        →L[ℝ] W1p V thricePuncturedSphereReal cylindricalWeight p,
      (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)
        (preglueAffineEnd c 1 inf x u v R)).comp Q = ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁) :
    ∃ C' r : ℝ, 0 < r ∧ ∀ᶠ R in atTop,
      (∀ y : W1p V thricePuncturedSphereReal cylindricalWeight p, ‖y‖ ≤ r →
        ∃ Q : Lp V p (areaMeasure thricePuncturedSphereReal cylindricalWeight) →L[ℝ]
            W1p V thricePuncturedSphereReal cylindricalWeight p,
          (fderiv ℝ (ω.floerConformalSection cylindricalWeight
              (continuousValue p hasBoundedGeometry_cylindricalWeight)
              (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
              (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
              (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)
              (preglueAffineEnd c 1 inf x u v R)) y).comp Q = ContinuousLinearMap.id ℝ _ ∧
            ‖Q‖ ≤ 2 * C₁) ∧
      ∃ ξ : W1p V thricePuncturedSphereReal cylindricalWeight p,
        ‖ξ‖ ≤ C' * exp (-(κ * R)) ∧ ‖ξ‖ ≤ r ∧
        ∀ᵐ z ∂(areaMeasure thricePuncturedSphereReal cylindricalWeight),
          (√(cylindricalWeight z))⁻¹ • fderiv ℝ (preglueAffineEnd c 1 inf x u v R) z (1, 0) +
              ((ξ : Lp (V × V × V) p
                (areaMeasure thricePuncturedSphereReal cylindricalWeight)) z).2.1 +
            (J z (preglueAffineEnd c 1 inf x u v R z +
                continuousValue p hasBoundedGeometry_cylindricalWeight ξ z)).toLinearMap
              ((√(cylindricalWeight z))⁻¹ • fderiv ℝ (preglueAffineEnd c 1 inf x u v R) z (0, 1) +
                ((ξ : Lp (V × V × V) p
                  (areaMeasure thricePuncturedSphereReal cylindricalWeight)) z).2.2) +
            ω.floerConformalZerothOrder cylindricalWeight
              (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
              (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
              (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I) z
              (preglueAffineEnd c 1 inf x u v R z +
                continuousValue p hasBoundedGeometry_cylindricalWeight ξ z) = 0 := by
  -- The uniform inputs of the Newton iteration along `w_R`.
  obtain ⟨hw, ⟨B', hB'⟩, ⟨CF, hCF⟩⟩ :=
    eventually_continuousOn_and_exists_le_preglueAffineEnd_of_exchange ω hH hHs hc₀ hc₁ hJe hJeq
      hx hxp hu huF hv hvp hvF hκ hux hdux hvx hdvx huB hvB p
  exact ω.exists_eventually_forall_norm_le_exists_rightInverse_fderiv_floerConformalSection
    (G' := fun _ ↦ G') hasBoundedGeometry_cylindricalWeight
    finite_compl_thricePuncturedSphereReal hκ hw hB' hp hpt hCF hJc (fun _ ↦ hGc) hJ'c
    (fun _ ↦ hG'c) hJC hJ hJ'K hJ'L (fun _ ↦ hG) (fun _ ↦ hG'K) (fun _ ↦ hG'L) (fun _ ↦ hKs)
    (fun _ ↦ hKt) hQ

/-- **Near the map pre-glued at the output end of the input-exchange family, the solutions form a
graph over the kernel.** Under the hypotheses of
`TauCeti.SymplecticForm.`
`exists_eventually_exists_norm_le_ae_floerConformal_preglueAffineEnd_add_of_exchange`,
there is `r > 0` such that for every large gluing parameter `R` the linearized operator `D_{w_R}` of
the member `c` of the input-exchange family along the map `w_R = preglueAffineEnd c 1 ∞ x u v R`
pre-glued at the recentred output end has a right inverse `Q` of norm at most `C₁` for which the
solutions `w_R + ξ` of the Floer equation of the member `c` in jet form with `‖ξ‖ ≤ r` are
parametrized by their kernel components `ξ - Q (D_{w_R} ξ) ∈ ker D_{w_R}`:

* two such solutions `w_R + ξ` and `w_R + η` satisfy
  `‖ξ - η‖ ≤ 2 ‖(ξ - Q (D_{w_R} ξ)) - (η - Q (D_{w_R} η))‖`, so a solution is determined by its
  kernel component;
* every `k ∈ ker D_{w_R}` with `‖k‖ ≤ r / 2` is the kernel component of such a solution.

The radius `r` does not depend on `R`. This is the local form of the surjectivity of the gluing map
at the recentred output end. -/
theorem exists_pos_eventually_exists_rightInverse_ae_preglueAffineEnd_add_sub_apply_eq_of_exchange
    (ω : SymplecticForm V) (hH : Periodic (H inf) 1) (hHs : ContDiff ℝ 2 (uncurry (H inf)))
    (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    (hJe : Continuous (uncurry fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap))
    (hJeq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart inf ζ + (c, 0)) = Je ζ.2)
    {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (huF : ∀ z ∈ thricePuncturedSphereReal,
      ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I) u z =
          0)
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H inf p.2) v z = 0)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u (positiveEndChart inf (s, t) + (c, 0)) - x t‖ ≤ C * exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (fun ζ ↦ u (positiveEndChart inf ζ + (c, 0))) (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t))‖ ≤ C * exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t))‖ ≤ C * exp (κ * s))
    {B : ℝ} (huB : ∀ z ∈ thricePuncturedSphereReal,
      ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ u z‖ ≤ B)
    (hvB : ∀ z, ‖fderiv ℝ v z‖ ≤ B)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hpt : p ≠ ∞)
    {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}
    (hJc : ContinuousOn (uncurry fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (thricePuncturedSphereReal ×ˢ univ))
    (hGc : ContinuousOn (uncurry (ω.floerConformalZerothOrder cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)))
      (thricePuncturedSphereReal ×ˢ univ))
    (hJ'c : ContinuousOn (uncurry J') (thricePuncturedSphereReal ×ˢ univ))
    (hG'c : ContinuousOn (uncurry G') (thricePuncturedSphereReal ×ˢ univ))
    {CJ : ℝ} {K L M N : ℝ≥0}
    (hJC : ∀ z y, ‖(J z y).toLinearMap.toContinuousLinearMap‖ ≤ CJ)
    (hJ : ∀ z y, HasFDerivAt (fun y ↦ (J z y).toLinearMap.toContinuousLinearMap) (J' z y) y)
    (hJ'K : ∀ z y, ‖J' z y‖ ≤ K) (hJ'L : ∀ z, LipschitzWith M (J' z))
    (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I) z)
      (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'L : ∀ z, LipschitzWith N (G' z))
    (hKs : ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField
      (fun x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)) y)
    (hKt : ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField
      (fun x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)) y)
    {C₁ : ℝ}
    (hQ : ∀ᶠ R in atTop, ∃ Q : Lp V p (areaMeasure thricePuncturedSphereReal cylindricalWeight)
        →L[ℝ] W1p V thricePuncturedSphereReal cylindricalWeight p,
      (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)
        (preglueAffineEnd c 1 inf x u v R)).comp Q = ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ R in atTop,
      ∃ Q : Lp V p (areaMeasure thricePuncturedSphereReal cylindricalWeight) →L[ℝ]
          W1p V thricePuncturedSphereReal cylindricalWeight p,
        (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
            (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)
            (preglueAffineEnd c 1 inf x u v R)).comp Q =
          ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁ ∧
        (∀ ξ η : W1p V thricePuncturedSphereReal cylindricalWeight p, ‖ξ‖ ≤ r → ‖η‖ ≤ r →
          (∀ᵐ z ∂(areaMeasure thricePuncturedSphereReal cylindricalWeight),
            (√(cylindricalWeight z))⁻¹ • fderiv ℝ (preglueAffineEnd c 1 inf x u v R) z (1, 0) +
                ((ξ : Lp (V × V × V) p
                  (areaMeasure thricePuncturedSphereReal cylindricalWeight)) z).2.1 +
              (J z (preglueAffineEnd c 1 inf x u v R z +
                  continuousValue p hasBoundedGeometry_cylindricalWeight ξ z)).toLinearMap
                ((√(cylindricalWeight z))⁻¹ • fderiv ℝ (preglueAffineEnd c 1 inf x u v R) z (0, 1) +
                  ((ξ : Lp (V × V × V) p
                    (areaMeasure thricePuncturedSphereReal cylindricalWeight)) z).2.2) +
              ω.floerConformalZerothOrder cylindricalWeight
                (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
                (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
                (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I) z
                (preglueAffineEnd c 1 inf x u v R z +
                  continuousValue p hasBoundedGeometry_cylindricalWeight ξ z) = 0) →
          (∀ᵐ z ∂(areaMeasure thricePuncturedSphereReal cylindricalWeight),
            (√(cylindricalWeight z))⁻¹ • fderiv ℝ (preglueAffineEnd c 1 inf x u v R) z (1, 0) +
                ((η : Lp (V × V × V) p
                  (areaMeasure thricePuncturedSphereReal cylindricalWeight)) z).2.1 +
              (J z (preglueAffineEnd c 1 inf x u v R z +
                  continuousValue p hasBoundedGeometry_cylindricalWeight η z)).toLinearMap
                ((√(cylindricalWeight z))⁻¹ • fderiv ℝ (preglueAffineEnd c 1 inf x u v R) z (0, 1) +
                  ((η : Lp (V × V × V) p
                    (areaMeasure thricePuncturedSphereReal cylindricalWeight)) z).2.2) +
              ω.floerConformalZerothOrder cylindricalWeight
                (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
                (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
                (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I) z
                (preglueAffineEnd c 1 inf x u v R z +
                  continuousValue p hasBoundedGeometry_cylindricalWeight η z) = 0) →
          ‖ξ - η‖ ≤ 2 * ‖(ξ - Q (ω.floerConformalW1pOperator thricePuncturedSphereReal
              cylindricalWeight p
              (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
              (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
              (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)
              (preglueAffineEnd c 1 inf x u v R) ξ)) -
            (η - Q (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
              (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
              (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
              (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)
              (preglueAffineEnd c 1 inf x u v R) η))‖) ∧
        ∀ k : W1p V thricePuncturedSphereReal cylindricalWeight p,
          ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
              (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
              (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
              (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)
              (preglueAffineEnd c 1 inf x u v R) k = 0 →
          ‖k‖ ≤ r / 2 →
          ∃ ξ : W1p V thricePuncturedSphereReal cylindricalWeight p, ‖ξ‖ ≤ r ∧
            (∀ᵐ z ∂(areaMeasure thricePuncturedSphereReal cylindricalWeight),
              (√(cylindricalWeight z))⁻¹ • fderiv ℝ (preglueAffineEnd c 1 inf x u v R) z (1, 0) +
                  ((ξ : Lp (V × V × V) p
                    (areaMeasure thricePuncturedSphereReal cylindricalWeight)) z).2.1 +
                (J z (preglueAffineEnd c 1 inf x u v R z +
                    continuousValue p hasBoundedGeometry_cylindricalWeight ξ z)).toLinearMap
                  ((√(cylindricalWeight z))⁻¹ •
                    fderiv ℝ (preglueAffineEnd c 1 inf x u v R) z (0, 1) +
                    ((ξ : Lp (V × V × V) p
                      (areaMeasure thricePuncturedSphereReal cylindricalWeight)) z).2.2) +
                ω.floerConformalZerothOrder cylindricalWeight
                  (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
                  (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
                  (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)
                    z
                  (preglueAffineEnd c 1 inf x u v R z +
                    continuousValue p hasBoundedGeometry_cylindricalWeight ξ z) = 0) ∧
            ξ - Q (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
                (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
                (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x 1)
                (fun z x ↦ exchangePerturbation H c (Complex.equivRealProdCLM.symm z) x Complex.I)
                (preglueAffineEnd c 1 inf x u v R) ξ) = k := by
  -- The uniform inputs of the Newton iteration along `w_R`.
  obtain ⟨hw, ⟨B', hB'⟩, ⟨CF, hCF⟩⟩ :=
    eventually_continuousOn_and_exists_le_preglueAffineEnd_of_exchange ω hH hHs hc₀ hc₁ hJe hJeq
      hx hxp hu huF hv hvp hvF hκ hux hdux hvx hdvx huB hvB p
  exact ω.exists_pos_eventually_exists_rightInverse_ae_floerConformal_add_sub_apply_eq
    (G' := fun _ ↦ G') hasBoundedGeometry_cylindricalWeight
    finite_compl_thricePuncturedSphereReal hκ hw hB' hp hpt hCF hJc (fun _ ↦ hGc) hJ'c
    (fun _ ↦ hG'c) hJC hJ hJ'K hJ'L (fun _ ↦ hG) (fun _ ↦ hG'K) (fun _ ↦ hG'L) (fun _ ↦ hKs)
    (fun _ ↦ hKt) hQ

end TauCeti.SymplecticForm

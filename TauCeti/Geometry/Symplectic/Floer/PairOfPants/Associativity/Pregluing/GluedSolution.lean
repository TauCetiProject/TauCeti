/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Associativity.Pregluing.Gluing
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Associativity.Pregluing.InputEnd
import TauCeti.Analysis.Complex.EquivRealProd

/-!
# The glued members of the associativity family are transversal and locally unique

Associativity of the pair-of-pants product counts the members of the associativity family
`K_τ = TauCeti.Floer.associativityPerturbation H Hout G G' L τ`, which live on spheres with three
input ends at the moving punctures `c_i = associativityCenter f τ i`, of complex scales
`a_i = associativityScale f τ i` for the plumbing factor `f = e^{-2πL} / 4`, and an output end at
`∞`, on the plane `U` minus the centers with the cylindrical metric `ρ (ds² + dt²)` of
`ρ = TauCeti.Floer.movingEndsWeight c`. Its one-dimensional moduli spaces break off Floer cylinders
at all four ends. Let `u` solve the Floer equation of `K_τ` on `U`, converging along an end to an
orbit `x`, and let `v` be a Floer cylinder breaking off there. The broken configuration is
pre-glued by `w_R = preglueEnd ∞ x u v R` at the output end and by
`w_R = preglueAffineEnd c_i a_i 0 x u v R` at the input end `i`. Suppose that for every large
gluing parameter `R` the linearized operator `D_{w_R} : W^{1,p}_0(U) → Lᵖ(U, ρ ds dt)` along `w_R`,
`2 < p < ∞`, has a right inverse of norm at most `C₁`. The Newton iteration then corrects `w_R` to
a solution `w_R + ξ` of the Floer equation of `K_τ` in jet form, with `‖ξ‖ ≤ C' e^{-κ R}`
(`exists_eventually_exists_norm_le_ae_floerConformal_preglueEnd_add_of_associativity` and
`exists_eventually_exists_norm_le_ae_floerConformal_preglueAffineEnd_add_of_associativity` in the
namespace `TauCeti.SymplecticForm`). This file proves that these glued solutions are transversal
and that they are the only solutions near `w_R`, up to the kernel of `D_{w_R}`, each uniformly in
`R`, at the output end and at every input end.

* **Transversality.** There is `r > 0`, independent of `R`, such that the derivative of the
  conformal Floer section of `K_τ` around `w_R` (`TauCeti.SymplecticForm.floerConformalSection`)
  has a right inverse of norm at most `2 C₁` at every `y` with `‖y‖ ≤ r`, and the glued correction
  `ξ` lies in that ball. So the glued solution is a transversal zero, and so is every zero within
  `r` of `w_R`.
* **Local surjectivity.** There is `r > 0`, independent of `R`, such that for every large `R` some
  right inverse `Q` of `D_{w_R}` of norm at most `C₁` parametrizes the solutions `w_R + ξ` of the
  Floer equation of `K_τ` with `‖ξ‖ ≤ r` by their kernel components
  `ξ - Q (D_{w_R} ξ) ∈ ker D_{w_R}`: two of them satisfy
  `‖ξ - η‖ ≤ 2 ‖(ξ - Q (D_{w_R} ξ)) - (η - Q (D_{w_R} η))‖`, and every `k ∈ ker D_{w_R}` with
  `‖k‖ ≤ r / 2` is the kernel component of one of them.

Both are the statements for families of approximate solutions, in the namespace
`TauCeti.SymplecticForm`,
`exists_eventually_forall_norm_le_exists_rightInverse_fderiv_floerConformalSection` and
`exists_pos_eventually_exists_rightInverse_ae_floerConformal_add_sub_apply_eq`, applied on `U`,
whose weight has bounded geometry (`TauCeti.Floer.hasBoundedGeometry_movingEndsWeight`) and whose
complement is finite (`TauCeti.finite_compl_setOf_forall_equivRealProdCLM_symm_ne`), to the maps
`w_R`. Their `t`-derivatives in the cylindrical metric are bounded uniformly in `R` (in the
namespace `TauCeti.Floer`,
`exists_eventually_forall_norm_inv_sqrt_smul_fderiv_preglueEnd_apply_le_of_movingEnds` and
`exists_eventually_forall_norm_inv_sqrt_smul_fderiv_preglueAffineEnd_apply_le_of_movingEnds`) and
their defects for `K_τ` are `O(e^{-κ R})` in `Lᵖ(U, ρ ds dt)` (in the namespace
`TauCeti.SymplecticForm`,
`exists_eventually_memLp_and_eLpNorm_inv_sqrt_smul_floerOperator_preglueEnd_le_of_associativity`
and its counterpart at the input ends). They are the counterparts for the associativity family of
the statements at a fixed end of the pair of pants in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.GluedSolution`.

The target is a symplectic vector space, and the uniformly bounded right inverses on
`W^{1,p}_0(U)`, `p > 2`, are a hypothesis, as in the Newton step.

## Main results

In the namespace `TauCeti.SymplecticForm`:

* `exists_eventually_forall_norm_le_exists_rightInverse_fderiv_preglueEnd_of_associativity` and
  `exists_eventually_forall_norm_le_exists_rightInverse_fderiv_preglueAffineEnd_of_associativity`:
  the glued members of the associativity family are transversal, uniformly in `R`, at the output
  end and at the input ends.
* `exists_pos_eventually_exists_rightInverse_ae_preglueEnd_add_sub_apply_eq_of_associativity` and
  `exists_pos_eventually_exists_rightInverse_ae_preglueAffineEnd_add_sub_apply_eq_of_associativity`:
  near `w_R` the solutions of `K_τ` form a graph over a ball in `ker D_{w_R}`, uniformly in `R`, at
  the output end and at the input ends.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the associativity of the pair-of-pants product through spheres with moving
  input ends, and on gluing Floer cylinders to their ends.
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
  {H : Fin 3 → ℝ → V → ℝ} {Hout G G' : ℝ → V → ℝ} {L : ℝ}
  {J : ℝ × ℝ → V → AlmostComplexStructure V} {Jout Ji : ℝ → V → AlmostComplexStructure V}
  {R₁ : ℝ}

/-! ### The output end -/

section OutputEnd

variable
  (ω : SymplecticForm V) (hL : 2 < L) (τ : ℝ) (hHout : Periodic Hout 1)
  (hHouts : ContDiff ℝ 2 (uncurry Hout))
  (hJout : Continuous (uncurry fun t y ↦ (Jout t y).toLinearMap.toContinuousLinearMap))
  (hJoutq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart inf ζ) = Jout ζ.2)
  {x : ℝ → V} (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y) (x t)) t)
  (hxp : Periodic x 1) {u v : ℝ × ℝ → V}
  (hu : ContDiffOn ℝ 1 u {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
    associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i})
  (huF : ∀ z ∈ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i},
    ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦
        associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y Complex.I)
      u z = 0)
  (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
  (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Jout p.2 y).toLinearMap.toContinuousLinearMap)
    (fun _ _ ↦ 0) (fun p y ↦ -Hout (-p.2) y) v z = 0)
  {C κ : ℝ} (hκ : 0 < κ)
  (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
    ‖(u ∘ positiveEndChart inf) (s, t) - x t‖ ≤ C * exp (-(κ * s)))
  (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
    ‖fderiv ℝ (u ∘ positiveEndChart inf) (s, t) - (snd ℝ ℝ ℝ).smulRight
      (ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y) (x t))‖ ≤ C * exp (-(κ * s)))
  (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * exp (κ * s))
  (hdvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
    ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
      (ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y) (x t))‖ ≤ C * exp (κ * s))
  {B : ℝ} (huB : ∀ z ∈ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i},
    ‖(√(movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ) z))⁻¹ •
      fderiv ℝ u z‖ ≤ B)
  (hvB : ∀ z, ‖fderiv ℝ v z‖ ≤ B)

include hL hHout hHouts hJout hJoutq hx hxp hu huF hv hvp hvF hκ hux hdux hvx hdvx huB hvB

/-- The uniform inputs of the Newton iteration along the maps `w_R = preglueEnd ∞ x u v R` pre-glued
at the output end of the associativity family: for every large `R` the map `w_R` is continuous on
the plane `U` minus the centers, its `t`-derivative in the cylindrical metric is bounded by a
constant `B'` independent of `R`, and its defect for the member `τ` is `O(e^{-κ R})` in
`Lᵖ(U, ρ ds dt)`. -/
private theorem eventually_continuousOn_and_exists_le_preglueEnd_of_associativity (p : ℝ≥0∞) :
    (∀ᶠ R in atTop, ContinuousOn (preglueEnd inf x u v R)
        {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}) ∧
      (∃ B', ∀ᶠ R in atTop, ∀ z ∈ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i},
        ‖(√(movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ) z))⁻¹ •
          fderiv ℝ (preglueEnd inf x u v R) z (0, 1)‖ ≤ B') ∧
      ∃ CF, ∀ᶠ R in atTop,
        MemLp (fun z ↦ (√(movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)
              z))⁻¹ •
            ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
              (fun z y ↦
                associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
              (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z)
                y Complex.I)
              (preglueEnd inf x u v R) z) p
            (areaMeasure {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
                associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
              (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))) ∧
          (eLpNorm (fun z ↦ (√(movingEndsWeight
                (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ) z))⁻¹ •
            ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
              (fun z y ↦
                associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
              (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z)
                y Complex.I)
              (preglueEnd inf x u v R) z) p
            (areaMeasure {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
                associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
              (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)))).toReal ≤
            CF * exp (-(κ * R)) := by
  have hc (i : Fin 3) : ‖associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i‖ ≤ 3 / 2 :=
    norm_associativityCenter_le_of_nonneg (by linarith) τ i
  -- The `t`-derivative of `w_R` in the cylindrical metric is bounded uniformly in `R`, and its
  -- defect is `O(e^{-κ R})`.
  obtain ⟨B', hB'⟩ :=
    exists_eventually_forall_norm_inv_sqrt_smul_fderiv_preglueEnd_apply_le_of_movingEnds hc hx hxp
      (hu.differentiableOn one_ne_zero) (hv.differentiable one_ne_zero) hvp hκ.le huB hvB hux hdux
      hvx
  obtain ⟨CF, hCF⟩ :=
    exists_eventually_memLp_and_eLpNorm_inv_sqrt_smul_floerOperator_preglueEnd_le_of_associativity
      ω hL τ hHout hHouts hJout hJoutq hx hxp hu huF hv hvp hvF hκ hux hdux hvx hdvx p
  have hxc : Continuous x := continuous_iff_continuousAt.2 fun t ↦ (hx t).continuousAt
  refine ⟨?_, ⟨B', hB'⟩, ⟨CF, hCF⟩⟩
  filter_upwards [eventually_ge_atTop 1] with R hR1
  exact (contDiffOn_preglueEnd_inf (n := 0) (contDiff_zero.2 hxc) hxp (hv.of_le (by norm_num))
    hvp hR1 (isWeight_movingEndsWeight _).isOpen (hu.of_le (by norm_num))).continuousOn

variable
  {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hpt : p ≠ ∞)
  {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G'' : ℝ × ℝ → V → V →L[ℝ] V}
  (hJc : ContinuousOn (uncurry fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
    ({z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i} ×ˢ univ))
  (hGc : ContinuousOn (uncurry (ω.floerConformalZerothOrder
    (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
    (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
    (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
    (fun z y ↦
      associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y Complex.I)))
    ({z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i} ×ˢ univ))
  (hJ'c : ContinuousOn (uncurry J') ({z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i} ×ˢ univ))
  (hG'c : ContinuousOn (uncurry G'') ({z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i} ×ˢ univ))
  {CJ : ℝ} {K M N P : ℝ≥0}
  (hJC : ∀ z y, ‖(J z y).toLinearMap.toContinuousLinearMap‖ ≤ CJ)
  (hJ : ∀ z y, HasFDerivAt (fun y ↦ (J z y).toLinearMap.toContinuousLinearMap) (J' z y) y)
  (hJ'K : ∀ z y, ‖J' z y‖ ≤ K) (hJ'L : ∀ z, LipschitzWith N (J' z))
  (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder
    (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
    (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
    (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
    (fun z y ↦
      associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y Complex.I) z)
    (G'' z y) y)
  (hG'K : ∀ z y, ‖G'' z y‖ ≤ M) (hG'L : ∀ z, LipschitzWith P (G'' z))
  (hKs : ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField
    (fun y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)) y)
  (hKt : ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField
    (fun y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y
      Complex.I)) y)
  {C₁ : ℝ}
  (hQ : ∀ᶠ R in atTop, ∃ Q : Lp V p (areaMeasure {z : ℝ × ℝ | ∀ i,
        Complex.equivRealProdCLM.symm z ≠ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
        (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))) →L[ℝ]
      W1p V {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
        (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)) p,
    (ω.floerConformalW1pOperator {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
      (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)) p
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦
        associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦
        associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y Complex.I)
      (preglueEnd inf x u v R)).comp Q = ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁)

include hp hpt hJc hGc hJ'c hG'c hJC hJ hJ'K hJ'L hG hG'K hG'L hKs hKt hQ

/-- **The glued members of the associativity family are transversal at the output end.** Under
the hypotheses of
`exists_eventually_exists_norm_le_ae_floerConformal_preglueEnd_add_of_associativity`, there are
`C'` and `r > 0` such that for every large gluing parameter `R` the following hold, for the
conformal Floer section `S_R` of the member `τ` of the associativity family around the map
`w_R = preglueEnd ∞ x u v R` pre-glued at the output end
(`TauCeti.SymplecticForm.floerConformalSection`):

* at every `y ∈ W^{1,p}_0(U)` with `‖y‖ ≤ r`, the derivative of `S_R` has a bounded linear right
  inverse of norm at most `2 C₁`, so it is onto;
* some `ξ ∈ W^{1,p}_0(U)` with `‖ξ‖ ≤ C' e^{-κ R}` and `‖ξ‖ ≤ r` makes `w_R + ξ` a solution of the
  Floer equation of the member `τ` in jet form.

So the glued solution is a transversal zero, and so is every zero within `r` of `0`; the radius
`r` and the bound on the right inverses do not depend on `R`. -/
theorem exists_eventually_forall_norm_le_exists_rightInverse_fderiv_preglueEnd_of_associativity :
    ∃ C' r : ℝ, 0 < r ∧ ∀ᶠ R in atTop,
      (∀ y : W1p V {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
          (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)) p, ‖y‖ ≤ r →
        ∃ Q : Lp V p (areaMeasure {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
            associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
            (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))) →L[ℝ]
          W1p V {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
              associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
              (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)) p,
          (fderiv ℝ (ω.floerConformalSection
              (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
              (continuousValue p (hasBoundedGeometry_movingEndsWeight _))
              (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
              (fun z y ↦
                associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
              (fun z y ↦
                associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y
                    Complex.I)
              (preglueEnd inf x u v R)) y).comp Q =
            ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ 2 * C₁) ∧
      ∃ ξ : W1p V {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
          (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)) p,
        ‖ξ‖ ≤ C' * exp (-(κ * R)) ∧ ‖ξ‖ ≤ r ∧
        ∀ᵐ z ∂(areaMeasure {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
            associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
            (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))),
          (√(movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ) z))⁻¹ •
                fderiv ℝ (preglueEnd inf x u v R) z (1, 0) +
              ((ξ : Lp (V × V × V) p (areaMeasure {z : ℝ × ℝ | ∀ i,
                Complex.equivRealProdCLM.symm z ≠
                  associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
                (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)))) z).2.1 +
            (J z (preglueEnd inf x u v R z +
                continuousValue p (hasBoundedGeometry_movingEndsWeight _) ξ z)).toLinearMap
              ((√(movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ) z))⁻¹ •
                  fderiv ℝ (preglueEnd inf x u v R) z (0, 1) +
                ((ξ : Lp (V × V × V) p (areaMeasure {z : ℝ × ℝ | ∀ i,
                  Complex.equivRealProdCLM.symm z ≠
                    associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
                  (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))))
                      z).2.2) +
            ω.floerConformalZerothOrder
              (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
              (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
              (fun z y ↦
                associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
              (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z)
                y Complex.I) z
              (preglueEnd inf x u v R z +
                continuousValue p (hasBoundedGeometry_movingEndsWeight _) ξ z) = 0 := by
  obtain ⟨hw, ⟨B', hB'⟩, ⟨CF, hCF⟩⟩ :=
    eventually_continuousOn_and_exists_le_preglueEnd_of_associativity ω hL τ hHout hHouts hJout
      hJoutq hx hxp hu huF hv hvp hvF hκ hux hdux hvx hdvx huB hvB p
  exact ω.exists_eventually_forall_norm_le_exists_rightInverse_fderiv_floerConformalSection
    (G' := fun _ ↦ G'')
    (hasBoundedGeometry_movingEndsWeight _) (finite_compl_setOf_forall_equivRealProdCLM_symm_ne _)
    hκ hw hB' hp hpt hCF hJc (fun _ ↦ hGc) hJ'c (fun _ ↦ hG'c) hJC hJ hJ'K hJ'L (fun _ ↦ hG)
    (fun _ ↦ hG'K) (fun _ ↦ hG'L) (fun _ ↦ hKs) (fun _ ↦ hKt) hQ

/-- **Near the map pre-glued at the output end of the associativity family, the solutions form a
graph over the kernel.** Under the hypotheses of
`exists_eventually_exists_norm_le_ae_floerConformal_preglueEnd_add_of_associativity`, there is
`r > 0` such that for every large gluing parameter `R` the linearized operator `D_{w_R}` of the
member `τ` of the associativity family along the map `w_R = preglueEnd ∞ x u v R` pre-glued at the
output end has a right inverse `Q` of norm at most `C₁` for which the solutions `w_R + ξ` of the
Floer equation of the member `τ` in jet form with `‖ξ‖ ≤ r` are parametrized by their kernel
components `ξ - Q (D_{w_R} ξ) ∈ ker D_{w_R}`:

* two such solutions `w_R + ξ` and `w_R + η` satisfy
  `‖ξ - η‖ ≤ 2 ‖(ξ - Q (D_{w_R} ξ)) - (η - Q (D_{w_R} η))‖`, so a solution is determined by its
  kernel component;
* every `k ∈ ker D_{w_R}` with `‖k‖ ≤ r / 2` is the kernel component of such a solution.

The radius `r` does not depend on `R`. This is the local form of the surjectivity of the gluing map
at the output end. -/
theorem exists_pos_eventually_exists_rightInverse_ae_preglueEnd_add_sub_apply_eq_of_associativity :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ R in atTop,
      ∃ Q : Lp V p (areaMeasure {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
          (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))) →L[ℝ]
        W1p V {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
            associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
            (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)) p,
        (ω.floerConformalW1pOperator {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
              associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
            (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)) p
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z y ↦
              associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
            (fun z y ↦
              associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y
                  Complex.I)
            (preglueEnd inf x u v R)).comp Q =
          ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁ ∧
        (∀ ξ η : W1p V {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
            associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
            (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)) p, ‖ξ‖ ≤ r →
                ‖η‖ ≤ r →
          (∀ᵐ z ∂(areaMeasure {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
              associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
              (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))),
            (√(movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ) z))⁻¹ •
                  fderiv ℝ (preglueEnd inf x u v R) z (1, 0) +
                ((ξ : Lp (V × V × V) p (areaMeasure {z : ℝ × ℝ | ∀ i,
                  Complex.equivRealProdCLM.symm z ≠
                    associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
                  (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)))) z).2.1
                      +
              (J z (preglueEnd inf x u v R z +
                  continuousValue p (hasBoundedGeometry_movingEndsWeight _) ξ z)).toLinearMap
                ((√(movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ) z))⁻¹ •
                    fderiv ℝ (preglueEnd inf x u v R) z (0, 1) +
                  ((ξ : Lp (V × V × V) p (areaMeasure {z : ℝ × ℝ | ∀ i,
                    Complex.equivRealProdCLM.symm z ≠
                      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
                    (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))))
                        z).2.2) +
              ω.floerConformalZerothOrder
                (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
                (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
                (fun z y ↦
                  associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
                (fun z y ↦ associativityPerturbation H Hout G G' L τ
                    (Complex.equivRealProdCLM.symm z)
                  y Complex.I) z
                (preglueEnd inf x u v R z +
                  continuousValue p (hasBoundedGeometry_movingEndsWeight _) ξ z) = 0) →
          (∀ᵐ z ∂(areaMeasure {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
              associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
              (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))),
            (√(movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ) z))⁻¹ •
                  fderiv ℝ (preglueEnd inf x u v R) z (1, 0) +
                ((η : Lp (V × V × V) p (areaMeasure {z : ℝ × ℝ | ∀ i,
                  Complex.equivRealProdCLM.symm z ≠
                    associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
                  (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)))) z).2.1
                      +
              (J z (preglueEnd inf x u v R z +
                  continuousValue p (hasBoundedGeometry_movingEndsWeight _) η z)).toLinearMap
                ((√(movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ) z))⁻¹ •
                    fderiv ℝ (preglueEnd inf x u v R) z (0, 1) +
                  ((η : Lp (V × V × V) p (areaMeasure {z : ℝ × ℝ | ∀ i,
                    Complex.equivRealProdCLM.symm z ≠
                      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
                    (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))))
                        z).2.2) +
              ω.floerConformalZerothOrder
                (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
                (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
                (fun z y ↦
                  associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
                (fun z y ↦ associativityPerturbation H Hout G G' L τ
                    (Complex.equivRealProdCLM.symm z)
                  y Complex.I) z
                (preglueEnd inf x u v R z +
                  continuousValue p (hasBoundedGeometry_movingEndsWeight _) η z) = 0) →
          ‖ξ - η‖ ≤ 2 * ‖(ξ - Q
              (ω.floerConformalW1pOperator {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
                associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
              (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)) p
              (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
              (fun z y ↦
                associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
              (fun z y ↦
                associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y
                    Complex.I)
              (preglueEnd inf x u v R) ξ)) -
            (η - Q (ω.floerConformalW1pOperator {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
                  associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
                (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)) p
                (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
                (fun z y ↦
                  associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
                (fun z y ↦
                  associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y
                      Complex.I)
                (preglueEnd inf x u v R) η))‖) ∧
        ∀ k : W1p V {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
            associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
            (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)) p,
          ω.floerConformalW1pOperator {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
              associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
            (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)) p
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z y ↦
              associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
            (fun z y ↦
              associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y
                  Complex.I)
            (preglueEnd inf x u v R) k = 0 →
          ‖k‖ ≤ r / 2 →
          ∃ ξ : W1p V {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
              associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
              (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)) p, ‖ξ‖ ≤ r ∧
            (∀ᵐ z ∂(areaMeasure {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
                associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
                (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))),
              (√(movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ) z))⁻¹ •
                    fderiv ℝ (preglueEnd inf x u v R) z (1, 0) +
                  ((ξ : Lp (V × V × V) p (areaMeasure {z : ℝ × ℝ | ∀ i,
                    Complex.equivRealProdCLM.symm z ≠
                      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
                    (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))))
                        z).2.1 +
                (J z (preglueEnd inf x u v R z +
                    continuousValue p (hasBoundedGeometry_movingEndsWeight _) ξ z)).toLinearMap
                  ((√(movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ) z))⁻¹ •
                      fderiv ℝ (preglueEnd inf x u v R) z (0, 1) +
                    ((ξ : Lp (V × V × V) p (areaMeasure {z : ℝ × ℝ | ∀ i,
                      Complex.equivRealProdCLM.symm z ≠
                        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
                      (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))))
                          z).2.2) +
                ω.floerConformalZerothOrder
                  (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
                  (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
                  (fun z y ↦
                    associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
                  (fun z y ↦ associativityPerturbation H Hout G G' L τ
                      (Complex.equivRealProdCLM.symm z)
                    y Complex.I) z
                  (preglueEnd inf x u v R z +
                    continuousValue p (hasBoundedGeometry_movingEndsWeight _) ξ z) = 0) ∧
            ξ - Q (ω.floerConformalW1pOperator {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
                  associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
                (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)) p
                (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
                (fun z y ↦
                  associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
                (fun z y ↦
                  associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y
                      Complex.I)
                (preglueEnd inf x u v R) ξ) = k := by
  obtain ⟨hw, ⟨B', hB'⟩, ⟨CF, hCF⟩⟩ :=
    eventually_continuousOn_and_exists_le_preglueEnd_of_associativity ω hL τ hHout hHouts hJout
      hJoutq hx hxp hu huF hv hvp hvF hκ hux hdux hvx hdvx huB hvB p
  exact ω.exists_pos_eventually_exists_rightInverse_ae_floerConformal_add_sub_apply_eq
    (G' := fun _ ↦ G'')
    (hasBoundedGeometry_movingEndsWeight _) (finite_compl_setOf_forall_equivRealProdCLM_symm_ne _)
    hκ hw hB' hp hpt hCF hJc (fun _ ↦ hGc) hJ'c (fun _ ↦ hG'c) hJC hJ hJ'K hJ'L (fun _ ↦ hG)
    (fun _ ↦ hG'K) (fun _ ↦ hG'L) (fun _ ↦ hKs) (fun _ ↦ hKt) hQ

end OutputEnd

/-! ### The input ends -/

section InputEnd

variable
  (ω : SymplecticForm V) (hL : 2 < L) (τ : ℝ) (i : Fin 3) (hH : Periodic (H i) 1)
  (hHs : ContDiff ℝ 2 (uncurry (H i)))
  (hJi : Continuous (uncurry fun t y ↦ (Ji t y).toLinearMap.toContinuousLinearMap))
  (hJiq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 →
    J (movingEndChart (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)
      (associativityScale (Real.exp (-(2 * π * L)) / 4) τ) (some i) ζ) = Ji ζ.2)
  {x : ℝ → V} (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H i t) (x t)) t)
  (hxp : Periodic x 1) {u v : ℝ × ℝ → V}
  (hu : ContDiffOn ℝ 1 u {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
    associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j})
  (huF : ∀ z ∈ {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j},
    ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦
        associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y Complex.I)
      u z = 0)
  (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
  (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Ji p.2 y).toLinearMap.toContinuousLinearMap)
    (fun _ _ ↦ 0) (fun p ↦ H i p.2) v z = 0)
  {C κ : ℝ} (hκ : 0 < κ)
  (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
    ‖u (movingEndChart (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)
      (associativityScale (Real.exp (-(2 * π * L)) / 4) τ) (some i) (s, t)) - x t‖ ≤
        C * exp (-(κ * s)))
  (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
    ‖fderiv ℝ (u ∘ movingEndChart (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)
        (associativityScale (Real.exp (-(2 * π * L)) / 4) τ) (some i)) (s, t) -
      (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H i t) (x t))‖ ≤ C * exp (-(κ * s)))
  (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * exp (κ * s))
  (hdvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
    ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H i t) (x t))‖ ≤
      C * exp (κ * s))
  {B : ℝ} (huB : ∀ z ∈ {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j},
    ‖(√(movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ) z))⁻¹ •
      fderiv ℝ u z‖ ≤ B)
  (hvB : ∀ z, ‖fderiv ℝ v z‖ ≤ B)

include hL hH hHs hJi hJiq hx hxp hu huF hv hvp hvF hκ hux hdux hvx hdvx huB hvB

/-- The uniform inputs of the Newton iteration along the maps
`w_R = preglueAffineEnd c_i a_i 0 x u v R` pre-glued at the input end `i` of the associativity
family: for every large `R` the map `w_R` is continuous on the plane `U` minus the centers, its
`t`-derivative in the cylindrical metric is bounded by a constant `B'` independent of `R`, and its
defect for the member `τ` is `O(e^{-κ R})` in `Lᵖ(U, ρ ds dt)`. -/
private theorem eventually_continuousOn_and_exists_le_preglueAffineEnd_of_associativity (p : ℝ≥0∞) :
    (∀ᶠ R in atTop, ContinuousOn
        (preglueAffineEnd (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i)
          (associativityScale (Real.exp (-(2 * π * L)) / 4) τ i) zero x u v R)
        {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}) ∧
      (∃ B', ∀ᶠ R in atTop, ∀ z ∈ {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j},
        ‖(√(movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ) z))⁻¹ •
          fderiv ℝ (preglueAffineEnd (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i)
          (associativityScale (Real.exp (-(2 * π * L)) / 4) τ i) zero x u v R) z (0, 1)‖ ≤ B') ∧
      ∃ CF, ∀ᶠ R in atTop,
        MemLp (fun z ↦ (√(movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)
              z))⁻¹ •
            ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
              (fun z y ↦
                associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
              (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z)
                y Complex.I)
              (preglueAffineEnd (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i)
                (associativityScale (Real.exp (-(2 * π * L)) / 4) τ i) zero x u v R) z) p
            (areaMeasure {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
                associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}
              (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))) ∧
          (eLpNorm (fun z ↦ (√(movingEndsWeight
                (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ) z))⁻¹ •
            ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
              (fun z y ↦
                associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
              (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z)
                y Complex.I)
              (preglueAffineEnd (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i)
                (associativityScale (Real.exp (-(2 * π * L)) / 4) τ i) zero x u v R) z) p
            (areaMeasure {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
                associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}
              (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)))).toReal ≤
            CF * exp (-(κ * R)) := by
  obtain ⟨ha, hsep, -⟩ :=
    associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le (L := L)
      (by linarith) τ
  -- The `t`-derivative of `w_R` in the cylindrical metric is bounded uniformly in `R`, and its
  -- defect is `O(e^{-κ R})`.
  obtain ⟨B', hB'⟩ :=
    exists_eventually_forall_norm_inv_sqrt_smul_fderiv_preglueAffineEnd_apply_le_of_movingEnds ha
      hsep i hx hxp (hu.differentiableOn one_ne_zero) (hv.differentiable one_ne_zero) hvp hκ.le
      huB hvB hux hdux hvx
  obtain ⟨CF, hCF⟩ := (
exists_eventually_memLp_and_eLpNorm_inv_sqrt_smul_floerOperator_preglueAffineEnd_le_of_associativity
      ω hL τ i hH hHs hJi hJiq hx hxp hu huF hv hvp hvF hκ hux hdux hvx hdvx p)
  have hxc : Continuous x := continuous_iff_continuousAt.2 fun t ↦ (hx t).continuousAt
  refine ⟨?_, ⟨B', hB'⟩, ⟨CF, hCF⟩⟩
  filter_upwards [eventually_ge_atTop 1] with R hR1
  -- The plane minus the centers avoids the center `c_i` of the input end `i`.
  exact (contDiffOn_preglueAffineEnd (n := 0) (ha i) (contDiff_zero.2 hxc) hxp
    (hv.of_le (by norm_num)) hvp hR1 (isWeight_movingEndsWeight _).isOpen
    (fun _ hz ↦ by rw [endCenter_zero, mul_zero, add_zero]; exact hz i)
    (hu.of_le (by norm_num))).continuousOn

variable
  {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hpt : p ≠ ∞)
  {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G'' : ℝ × ℝ → V → V →L[ℝ] V}
  (hJc : ContinuousOn (uncurry fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
    ({z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j} ×ˢ univ))
  (hGc : ContinuousOn (uncurry (ω.floerConformalZerothOrder
    (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
    (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
    (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
    (fun z y ↦
      associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y Complex.I)))
    ({z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j} ×ˢ univ))
  (hJ'c : ContinuousOn (uncurry J') ({z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j} ×ˢ univ))
  (hG'c : ContinuousOn (uncurry G'') ({z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j} ×ˢ univ))
  {CJ : ℝ} {K M N P : ℝ≥0}
  (hJC : ∀ z y, ‖(J z y).toLinearMap.toContinuousLinearMap‖ ≤ CJ)
  (hJ : ∀ z y, HasFDerivAt (fun y ↦ (J z y).toLinearMap.toContinuousLinearMap) (J' z y) y)
  (hJ'K : ∀ z y, ‖J' z y‖ ≤ K) (hJ'L : ∀ z, LipschitzWith N (J' z))
  (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder
    (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
    (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
    (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
    (fun z y ↦
      associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y Complex.I) z)
    (G'' z y) y)
  (hG'K : ∀ z y, ‖G'' z y‖ ≤ M) (hG'L : ∀ z, LipschitzWith P (G'' z))
  (hKs : ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField
    (fun y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)) y)
  (hKt : ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField
    (fun y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y
      Complex.I)) y)
  {C₁ : ℝ}
  (hQ : ∀ᶠ R in atTop, ∃ Q : Lp V p (areaMeasure {z : ℝ × ℝ | ∀ j,
        Complex.equivRealProdCLM.symm z ≠ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}
        (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))) →L[ℝ]
      W1p V {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}
        (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)) p,
    (ω.floerConformalW1pOperator {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}
      (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)) p
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦
        associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦
        associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y Complex.I)
      (preglueAffineEnd (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i)
        (associativityScale (Real.exp (-(2 * π * L)) / 4) τ i) zero x u v R)).comp Q =
          ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁)

include hp hpt hJc hGc hJ'c hG'c hJC hJ hJ'K hJ'L hG hG'K hG'L hKs hKt hQ

/-- **The glued members of the associativity family are transversal at an input end.** Under the
hypotheses of
`exists_eventually_exists_norm_le_ae_floerConformal_preglueAffineEnd_add_of_associativity`, there
are `C'` and `r > 0` such that for every large gluing parameter `R` the following hold, for the
conformal Floer section `S_R` of the member `τ` of the associativity family around the map
`w_R = preglueAffineEnd c_i a_i 0 x u v R` pre-glued at the input end `i`
(`TauCeti.SymplecticForm.floerConformalSection`):

* at every `y ∈ W^{1,p}_0(U)` with `‖y‖ ≤ r`, the derivative of `S_R` has a bounded linear right
  inverse of norm at most `2 C₁`, so it is onto;
* some `ξ ∈ W^{1,p}_0(U)` with `‖ξ‖ ≤ C' e^{-κ R}` and `‖ξ‖ ≤ r` makes `w_R + ξ` a solution of the
  Floer equation of the member `τ` in jet form.

So the glued solution is a transversal zero, and so is every zero within `r` of `0`; the radius
`r` and the bound on the right inverses do not depend on `R`. -/
theorem
exists_eventually_forall_norm_le_exists_rightInverse_fderiv_preglueAffineEnd_of_associativity :
    ∃ C' r : ℝ, 0 < r ∧ ∀ᶠ R in atTop,
      (∀ y : W1p V {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}
          (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)) p, ‖y‖ ≤ r →
        ∃ Q : Lp V p (areaMeasure {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
            associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}
            (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))) →L[ℝ]
          W1p V {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
              associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}
              (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)) p,
          (fderiv ℝ (ω.floerConformalSection
              (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
              (continuousValue p (hasBoundedGeometry_movingEndsWeight _))
              (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
              (fun z y ↦
                associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
              (fun z y ↦
                associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y
                    Complex.I)
              (preglueAffineEnd (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i)
                  (associativityScale (Real.exp (-(2 * π * L)) / 4) τ i) zero x u v R)) y).comp Q =
            ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ 2 * C₁) ∧
      ∃ ξ : W1p V {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}
          (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)) p,
        ‖ξ‖ ≤ C' * exp (-(κ * R)) ∧ ‖ξ‖ ≤ r ∧
        ∀ᵐ z ∂(areaMeasure {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
            associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}
            (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))),
          (√(movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ) z))⁻¹ •
                fderiv ℝ (preglueAffineEnd (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i)
                  (associativityScale (Real.exp (-(2 * π * L)) / 4) τ i) zero x u v R) z (1, 0) +
              ((ξ : Lp (V × V × V) p (areaMeasure {z : ℝ × ℝ | ∀ j,
                Complex.equivRealProdCLM.symm z ≠
                  associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}
                (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)))) z).2.1 +
            (J z (preglueAffineEnd (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i)
                  (associativityScale (Real.exp (-(2 * π * L)) / 4) τ i) zero x u v R z +
                continuousValue p (hasBoundedGeometry_movingEndsWeight _) ξ z)).toLinearMap
              ((√(movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ) z))⁻¹ •
                  fderiv ℝ (preglueAffineEnd (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i)
                    (associativityScale (Real.exp (-(2 * π * L)) / 4) τ i) zero x u v R) z (0, 1) +
                ((ξ : Lp (V × V × V) p (areaMeasure {z : ℝ × ℝ | ∀ j,
                  Complex.equivRealProdCLM.symm z ≠
                    associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}
                  (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))))
                      z).2.2) +
            ω.floerConformalZerothOrder
              (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
              (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
              (fun z y ↦
                associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
              (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z)
                y Complex.I) z
              (preglueAffineEnd (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i)
                  (associativityScale (Real.exp (-(2 * π * L)) / 4) τ i) zero x u v R z +
                continuousValue p (hasBoundedGeometry_movingEndsWeight _) ξ z) = 0 := by
  obtain ⟨hw, ⟨B', hB'⟩, ⟨CF, hCF⟩⟩ :=
    eventually_continuousOn_and_exists_le_preglueAffineEnd_of_associativity ω hL τ i hH hHs hJi
      hJiq hx hxp hu huF hv hvp hvF hκ hux hdux hvx hdvx huB hvB p
  exact ω.exists_eventually_forall_norm_le_exists_rightInverse_fderiv_floerConformalSection
    (G' := fun _ ↦ G'')
    (hasBoundedGeometry_movingEndsWeight _) (finite_compl_setOf_forall_equivRealProdCLM_symm_ne _)
    hκ hw hB' hp hpt hCF hJc (fun _ ↦ hGc) hJ'c (fun _ ↦ hG'c) hJC hJ hJ'K hJ'L (fun _ ↦ hG)
    (fun _ ↦ hG'K) (fun _ ↦ hG'L) (fun _ ↦ hKs) (fun _ ↦ hKt) hQ

/-- **Near the map pre-glued at an input end of the associativity family, the solutions form a
graph over the kernel.** Under the hypotheses of
`exists_eventually_exists_norm_le_ae_floerConformal_preglueAffineEnd_add_of_associativity`, there
is `r > 0` such that for every large gluing parameter `R` the linearized operator `D_{w_R}` of the
member `τ` of the associativity family along the map `w_R = preglueAffineEnd c_i a_i 0 x u v R`
pre-glued at the input end `i` has a right inverse `Q` of norm at most `C₁` for which the
solutions `w_R + ξ` of the Floer equation of the member `τ` in jet form with `‖ξ‖ ≤ r` are
parametrized by their kernel components `ξ - Q (D_{w_R} ξ) ∈ ker D_{w_R}`:

* two such solutions `w_R + ξ` and `w_R + η` satisfy
  `‖ξ - η‖ ≤ 2 ‖(ξ - Q (D_{w_R} ξ)) - (η - Q (D_{w_R} η))‖`, so a solution is determined by its
  kernel component;
* every `k ∈ ker D_{w_R}` with `‖k‖ ≤ r / 2` is the kernel component of such a solution.

The radius `r` does not depend on `R`. This is the local form of the surjectivity of the gluing map
at the input end `i`. -/
theorem
exists_pos_eventually_exists_rightInverse_ae_preglueAffineEnd_add_sub_apply_eq_of_associativity :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ R in atTop,
      ∃ Q : Lp V p (areaMeasure {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}
          (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))) →L[ℝ]
        W1p V {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
            associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}
            (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)) p,
        (ω.floerConformalW1pOperator {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
              associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}
            (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)) p
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z y ↦
              associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
            (fun z y ↦
              associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y
                  Complex.I)
            (preglueAffineEnd (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i)
                (associativityScale (Real.exp (-(2 * π * L)) / 4) τ i) zero x u v R)).comp Q =
          ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁ ∧
        (∀ ξ η : W1p V {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
            associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}
            (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)) p, ‖ξ‖ ≤ r →
                ‖η‖ ≤ r →
          (∀ᵐ z ∂(areaMeasure {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
              associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}
              (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))),
            (√(movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ) z))⁻¹ •
                  fderiv ℝ (preglueAffineEnd (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i)
                    (associativityScale (Real.exp (-(2 * π * L)) / 4) τ i) zero x u v R) z (1, 0) +
                ((ξ : Lp (V × V × V) p (areaMeasure {z : ℝ × ℝ | ∀ j,
                  Complex.equivRealProdCLM.symm z ≠
                    associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}
                  (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)))) z).2.1
                      +
              (J z (preglueAffineEnd (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i)
                    (associativityScale (Real.exp (-(2 * π * L)) / 4) τ i) zero x u v R z +
                  continuousValue p (hasBoundedGeometry_movingEndsWeight _) ξ z)).toLinearMap
                ((√(movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ) z))⁻¹ •
                    fderiv ℝ (preglueAffineEnd
                        (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i)
                      (associativityScale (Real.exp (-(2 * π * L)) / 4) τ i) zero x u v R) z (0, 1)
                          +
                  ((ξ : Lp (V × V × V) p (areaMeasure {z : ℝ × ℝ | ∀ j,
                    Complex.equivRealProdCLM.symm z ≠
                      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}
                    (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))))
                        z).2.2) +
              ω.floerConformalZerothOrder
                (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
                (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
                (fun z y ↦
                  associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
                (fun z y ↦ associativityPerturbation H Hout G G' L τ
                    (Complex.equivRealProdCLM.symm z)
                  y Complex.I) z
                (preglueAffineEnd (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i)
                    (associativityScale (Real.exp (-(2 * π * L)) / 4) τ i) zero x u v R z +
                  continuousValue p (hasBoundedGeometry_movingEndsWeight _) ξ z) = 0) →
          (∀ᵐ z ∂(areaMeasure {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
              associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}
              (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))),
            (√(movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ) z))⁻¹ •
                  fderiv ℝ (preglueAffineEnd (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i)
                    (associativityScale (Real.exp (-(2 * π * L)) / 4) τ i) zero x u v R) z (1, 0) +
                ((η : Lp (V × V × V) p (areaMeasure {z : ℝ × ℝ | ∀ j,
                  Complex.equivRealProdCLM.symm z ≠
                    associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}
                  (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)))) z).2.1
                      +
              (J z (preglueAffineEnd (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i)
                    (associativityScale (Real.exp (-(2 * π * L)) / 4) τ i) zero x u v R z +
                  continuousValue p (hasBoundedGeometry_movingEndsWeight _) η z)).toLinearMap
                ((√(movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ) z))⁻¹ •
                    fderiv ℝ (preglueAffineEnd
                        (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i)
                      (associativityScale (Real.exp (-(2 * π * L)) / 4) τ i) zero x u v R) z (0, 1)
                          +
                  ((η : Lp (V × V × V) p (areaMeasure {z : ℝ × ℝ | ∀ j,
                    Complex.equivRealProdCLM.symm z ≠
                      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}
                    (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))))
                        z).2.2) +
              ω.floerConformalZerothOrder
                (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
                (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
                (fun z y ↦
                  associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
                (fun z y ↦ associativityPerturbation H Hout G G' L τ
                    (Complex.equivRealProdCLM.symm z)
                  y Complex.I) z
                (preglueAffineEnd (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i)
                    (associativityScale (Real.exp (-(2 * π * L)) / 4) τ i) zero x u v R z +
                  continuousValue p (hasBoundedGeometry_movingEndsWeight _) η z) = 0) →
          ‖ξ - η‖ ≤ 2 * ‖(ξ - Q
              (ω.floerConformalW1pOperator {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
                associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}
              (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)) p
              (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
              (fun z y ↦
                associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
              (fun z y ↦
                associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y
                    Complex.I)
              (preglueAffineEnd (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i)
                  (associativityScale (Real.exp (-(2 * π * L)) / 4) τ i) zero x u v R) ξ)) -
            (η - Q (ω.floerConformalW1pOperator {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
                  associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}
                (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)) p
                (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
                (fun z y ↦
                  associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
                (fun z y ↦
                  associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y
                      Complex.I)
                (preglueAffineEnd (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i)
                    (associativityScale (Real.exp (-(2 * π * L)) / 4) τ i) zero x u v R) η))‖) ∧
        ∀ k : W1p V {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
            associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}
            (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)) p,
          ω.floerConformalW1pOperator {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
              associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}
            (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)) p
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z y ↦
              associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
            (fun z y ↦
              associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y
                  Complex.I)
            (preglueAffineEnd (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i)
                (associativityScale (Real.exp (-(2 * π * L)) / 4) τ i) zero x u v R) k = 0 →
          ‖k‖ ≤ r / 2 →
          ∃ ξ : W1p V {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
              associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}
              (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)) p, ‖ξ‖ ≤ r ∧
            (∀ᵐ z ∂(areaMeasure {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
                associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}
                (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))),
              (√(movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ) z))⁻¹ •
                    fderiv ℝ (preglueAffineEnd
                        (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i)
                      (associativityScale (Real.exp (-(2 * π * L)) / 4) τ i) zero x u v R) z (1, 0)
                          +
                  ((ξ : Lp (V × V × V) p (areaMeasure {z : ℝ × ℝ | ∀ j,
                    Complex.equivRealProdCLM.symm z ≠
                      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}
                    (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))))
                        z).2.1 +
                (J z (preglueAffineEnd (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i)
                      (associativityScale (Real.exp (-(2 * π * L)) / 4) τ i) zero x u v R z +
                    continuousValue p (hasBoundedGeometry_movingEndsWeight _) ξ z)).toLinearMap
                  ((√(movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ) z))⁻¹ •
                      fderiv ℝ (preglueAffineEnd
                          (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i)
                        (associativityScale (Real.exp (-(2 * π * L)) / 4) τ i) zero x u v R) z
                            (0, 1) +
                    ((ξ : Lp (V × V × V) p (areaMeasure {z : ℝ × ℝ | ∀ j,
                      Complex.equivRealProdCLM.symm z ≠
                        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}
                      (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))))
                          z).2.2) +
                ω.floerConformalZerothOrder
                  (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
                  (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
                  (fun z y ↦
                    associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
                  (fun z y ↦ associativityPerturbation H Hout G G' L τ
                      (Complex.equivRealProdCLM.symm z)
                    y Complex.I) z
                  (preglueAffineEnd (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i)
                      (associativityScale (Real.exp (-(2 * π * L)) / 4) τ i) zero x u v R z +
                    continuousValue p (hasBoundedGeometry_movingEndsWeight _) ξ z) = 0) ∧
            ξ - Q (ω.floerConformalW1pOperator {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
                  associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}
                (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)) p
                (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
                (fun z y ↦
                  associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
                (fun z y ↦
                  associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y
                      Complex.I)
                (preglueAffineEnd (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i)
                    (associativityScale (Real.exp (-(2 * π * L)) / 4) τ i) zero x u v R) ξ) = k :=
                        by
  obtain ⟨hw, ⟨B', hB'⟩, ⟨CF, hCF⟩⟩ :=
    eventually_continuousOn_and_exists_le_preglueAffineEnd_of_associativity ω hL τ i hH hHs hJi
      hJiq hx hxp hu huF hv hvp hvF hκ hux hdux hvx hdvx huB hvB p
  exact ω.exists_pos_eventually_exists_rightInverse_ae_floerConformal_add_sub_apply_eq
    (G' := fun _ ↦ G'')
    (hasBoundedGeometry_movingEndsWeight _) (finite_compl_setOf_forall_equivRealProdCLM_symm_ne _)
    hκ hw hB' hp hpt hCF hJc (fun _ ↦ hGc) hJ'c (fun _ ↦ hG'c) hJC hJ hJ'K hJ'L (fun _ ↦ hG)
    (fun _ ↦ hG'K) (fun _ ↦ hG'L) (fun _ ↦ hKs) (fun _ ↦ hKt) hQ

end InputEnd

end TauCeti.SymplecticForm

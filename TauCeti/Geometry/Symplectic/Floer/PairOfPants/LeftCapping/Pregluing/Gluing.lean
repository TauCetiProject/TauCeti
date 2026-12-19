/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.LeftCapping.Pregluing.Error
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.LeftCapping.W1p
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Newton.Family
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.LeftCapping.Pregluing.OutputEnd.W1p

/-!
# Gluing a Floer cylinder into the recentred output end of the capped surface

The left unit of the pair-of-pants product is compared with continuation maps along the
input-exchange family capped at `0`, `K_c = TauCeti.Floer.cappedExchangePerturbation H L c`,
`0 ≤ c ≤ 1`, on the capped surface `ℂ ∖ {1}` (`TauCeti.Floer.cappedDomain`), in the real
coordinates `ℝ × ℝ ≃ ℂ`, with the cylindrical weight `ρ_c(w) = max(|w|², 1/4)⁻¹ + |w - 1|⁻²` of
the capped surface (`TauCeti.Floer.cappedCylindricalWeight`). Its output end is the output end of
the pair of pants recentred at `c`, read in the chart `ζ ↦ φ'_∞(ζ) + (c, 0)`, and far out on it,
for a neck length `L ≥ 2`, the member `c` is `H_∞(t) dt` there
(`TauCeti.Floer.cappedExchangePerturbation_add_one_mul_comp_eq_smul_endAngularForm`). Let `u` solve
the Floer equation of `K_c` on the capped surface, converging along the recentred output end to an
orbit `x`, and let `v` be a Floer cylinder breaking off there. Gluing the broken configuration
corrects the map `w_R = preglueAffineEnd c 1 ∞ x u v R` pre-glued at the recentred output end
(`TauCeti.Floer.preglueAffineEnd`), which is `u` up to the height `R - 1` of the recentred end and
the translate `v(s - 2R, t)` beyond `R + 1`, to an actual solution of the Floer equation of `K_c`,
by the Newton iteration along a family of approximate solutions
(`TauCeti.SymplecticForm.exists_eventually_exists_norm_le_ae_floerConformal_add`) for the metric
`ρ_c (ds² + dt²)`, which has bounded geometry on the capped surface
(`TauCeti.Floer.hasBoundedGeometry_cappedCylindricalWeight`), and `2 < p < ∞`. This file supplies
the resulting gluing theorems at the recentred output end.

Two of the inputs of the iteration, uniformly in `R`, are proved in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.LeftCapping.Pregluing.Error`:

* **A bounded `t`-derivative in the metric**: `ρ_c^(-1/2) ∂t w_R` is bounded on the capped surface
  independently of `R` (in the namespace `TauCeti.Floer`,
  `exists_eventually_forall_norm_inv_sqrt_smul_fderiv_preglueAffineEnd_apply_le_of_cappedDomain`).
* **A small defect**: `ρ_c^(-1/2) F(w_R)` is `O(e^{-κ R})` in `Lᵖ(ℂ ∖ {1}, ρ_c ds dt)` for every
  `p` (in the namespace `TauCeti.SymplecticForm`, the pre-gluing error bound
  `exists_eventually_memLp_and_eLpNorm_inv_sqrt_smul_floerOperator_preglueAffineEnd_le_of_`
  `cappedDomain`).

This file combines them with the third input, uniformly bounded right inverses along `w_R`:

* **Gluing.** Given right inverses of the linearized operator
  `D_{w_R} : W^{1,p}_0(ℂ ∖ {1}) → Lᵖ(ℂ ∖ {1}, ρ_c ds dt)`
  (`TauCeti.SymplecticForm.floerConformalW1pOperator`) of norm at most `C₁` for every large `R`,
  some `ξ ∈ W^{1,p}_0(ℂ ∖ {1})` of norm at most `C' e^{-κ R}` makes `w_R + ξ` a solution of the
  Floer equation of `K_c` in jet form almost everywhere on the capped surface (in the namespace
  `TauCeti.SymplecticForm`,
  `exists_eventually_exists_norm_le_ae_floerConformal_preglueAffineEnd_add_of_cappedDomain`), and
  for `C^ℓ` data, `1 ≤ ℓ ≤ ∞`, and a neck length `L > 4`, a classical `C^ℓ` solution on the capped
  surface lies within `C'' e^{-κ R}` of `w_R` at every point
  (`exists_eventually_exists_floerOperator_eq_zero_preglueAffineEnd_of_cappedDomain`, in the same
  namespace).
* **Gluing from regular pieces.** If instead `u` and `v` are regular, their linearized operators
  `D_u : W^{1,p}_0(ℂ ∖ {1}) → Lᵖ(ℂ ∖ {1}, ρ_c ds dt)` and `D_v : W^{1,p}(ℝ × S¹) → Lᵖ` having
  bounded right inverses, then the uniformly bounded right inverses along `w_R` of
  `exists_eventually_exists_rightInverse_floerConformalW1pOperator_preglueAffineEnd_of_cappedDomain`
  supply the hypothesis, and the same classical solutions exist
  (`exists_eventually_exists_floerOperator_eq_zero_preglueAffineEnd_of_cappedDomain_of_regular`, in
  the same namespace).

These are the counterparts at the recentred output end of the gluing theorems at the input end of
the capped surface, in the namespace `TauCeti.SymplecticForm`,
`exists_eventually_exists_norm_le_ae_floerConformal_preglueEnd_add_of_cappedDomain`,
`exists_eventually_exists_floerOperator_eq_zero_preglueEnd_of_cappedDomain` and
`exists_eventually_exists_floerOperator_eq_zero_preglueEnd_of_cappedDomain_of_regular`, and on the
capped surface of the gluing theorems at the recentred output end of the input-exchange family, in
the same namespace, `exists_eventually_exists_norm_le_ae_floerConformal_preglueAffineEnd_add_of_`
`exchange`, `exists_eventually_exists_floerOperator_eq_zero_preglueAffineEnd_of_exchange` and
`exists_eventually_exists_floerOperator_eq_zero_preglueAffineEnd_of_exchange_of_regular`.

The target is a symplectic vector space. The gluing theorems take uniformly bounded right inverses
on `W^{1,p}_0(ℂ ∖ {1})`, `p > 2`, as a hypothesis, which regularity of `u` and `v` supplies.

## Main results

In the namespace `TauCeti.SymplecticForm`:

* `exists_eventually_exists_norm_le_ae_floerConformal_preglueAffineEnd_add_of_cappedDomain`:
  given uniformly bounded right inverses, the map pre-glued at the recentred output end of the
  capped surface is within `C' e^{-κ R}` of a weak solution.
* `exists_eventually_exists_floerOperator_eq_zero_preglueAffineEnd_of_cappedDomain`: for `C^ℓ`
  data, it is within `C' e^{-κ R}` of a classical `C^ℓ` solution.
* `exists_eventually_exists_floerOperator_eq_zero_preglueAffineEnd_of_cappedDomain_of_regular`:
  the same conclusion when `u` and `v` are regular, their linearized operators on `W^{1,p}` having
  bounded right inverses.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  unit of the pair-of-pants product.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the gluing of Floer cylinders to the ends of a pair of pants.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Chapter 10,
  on gluing by the Newton iteration near a pre-glued curve.
-/

public section

open Filter Set Topology Function MeasureTheory ContinuousLinearMap TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture TauCeti.ConformalSobolev
open scoped ENNReal NNReal

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

namespace SymplecticForm

open Floer Real

variable [FiniteDimensional ℝ V] {H : Puncture → ℝ → V → ℝ} {L c : ℝ}
  {J : ℝ × ℝ → V → AlmostComplexStructure V} {Je : ℝ → V → AlmostComplexStructure V} {R₁ : ℝ}

/-! ### Gluing -/

/-- **Gluing a Floer cylinder into the recentred output end of the capped surface, given uniformly
bounded right inverses.** Under the hypotheses of the pre-gluing error bound
`exists_eventually_memLp_and_eLpNorm_inv_sqrt_smul_floerOperator_preglueAffineEnd_le_of_`
`cappedDomain`, let the derivatives of `u` in the cylindrical metric `ρ_c (ds² + dt²)` of the
capped surface `ℂ ∖ {1}` and of `v` be bounded. Let `2 < p < ∞`, and let the data satisfy the
bounds of the Newton iteration
`TauCeti.SymplecticForm.exists_mem_range_norm_le_ae_floerConformal_add` for the weight `ρ_c`: `J`
is bounded, and the derivatives `J'` of `J` and `G'` of the zeroth-order term `ρ_c^(-1/2) G` in the
target point are bounded and Lipschitz in the target point, uniformly on the plane.
Suppose that for every large `R` the linearized operator
`D_{w_R} : W^{1,p}_0(ℂ ∖ {1}) → Lᵖ(ℂ ∖ {1}, ρ_c ds dt)` along the map
`w_R = preglueAffineEnd c 1 ∞ x u v R` pre-glued at the recentred output end has a right inverse of
norm at most `C₁`. Then for every large `R` there is `ξ ∈ W^{1,p}_0(ℂ ∖ {1})` of norm at most
`C' e^{-κ R}` such that `w_R + ξ` solves the Floer equation of the member `c` of the capped
input-exchange family in jet form, read in the orthonormal frame of the metric, almost everywhere
on the capped surface. -/
theorem exists_eventually_exists_norm_le_ae_floerConformal_preglueAffineEnd_add_of_cappedDomain
    (ω : SymplecticForm V) (hH : Periodic (H inf) 1) (hHs : ContDiff ℝ 2 (uncurry (H inf)))
    (hL : 2 ≤ L) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    (hJe : Continuous (uncurry fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap))
    (hJeq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart inf ζ + (c, 0)) = Je ζ.2)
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
    {B : ℝ} (huB : ∀ z ∈ cappedDomain,
      ‖(√(cappedCylindricalWeight z))⁻¹ • fderiv ℝ u z‖ ≤ B)
    (hvB : ∀ z, ‖fderiv ℝ v z‖ ≤ B)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hpt : p ≠ ∞)
    {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}
    (hJc : ContinuousOn (uncurry fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (cappedDomain ×ˢ univ))
    (hGc : ContinuousOn (uncurry (ω.floerConformalZerothOrder cappedCylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x Complex.I)))
      (cappedDomain ×ˢ univ))
    (hJ'c : ContinuousOn (uncurry J') (cappedDomain ×ˢ univ))
    (hG'c : ContinuousOn (uncurry G') (cappedDomain ×ˢ univ))
    {CJ : ℝ} {K₀ L₀ M N : ℝ≥0}
    (hJC : ∀ z y, ‖(J z y).toLinearMap.toContinuousLinearMap‖ ≤ CJ)
    (hJ : ∀ z y, HasFDerivAt (fun y ↦ (J z y).toLinearMap.toContinuousLinearMap) (J' z y) y)
    (hJ'K : ∀ z y, ‖J' z y‖ ≤ K₀) (hJ'L : ∀ z, LipschitzWith M (J' z))
    (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder cappedCylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x Complex.I) z)
      (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L₀) (hG'L : ∀ z, LipschitzWith N (G' z))
    (hKs : ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField
      (fun x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)) y)
    (hKt : ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField
      (fun x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x Complex.I)) y)
    {C₁ : ℝ}
    (hQ : ∀ᶠ R in atTop, ∃ Q : Lp V p (areaMeasure cappedDomain cappedCylindricalWeight) →L[ℝ]
        W1p V cappedDomain cappedCylindricalWeight p,
      (ω.floerConformalW1pOperator cappedDomain cappedCylindricalWeight p
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x Complex.I)
        (preglueAffineEnd c 1 inf x u v R)).comp Q = ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁) :
    ∃ C', ∀ᶠ R in atTop, ∃ ξ : W1p V cappedDomain cappedCylindricalWeight p,
      ‖ξ‖ ≤ C' * exp (-(κ * R)) ∧
      ∀ᵐ z ∂(areaMeasure cappedDomain cappedCylindricalWeight),
        (√(cappedCylindricalWeight z))⁻¹ • fderiv ℝ (preglueAffineEnd c 1 inf x u v R) z (1, 0) +
            ((ξ : Lp (V × V × V) p (areaMeasure cappedDomain cappedCylindricalWeight)) z).2.1 +
          (J z (preglueAffineEnd c 1 inf x u v R z +
              continuousValue p hasBoundedGeometry_cappedCylindricalWeight ξ z)).toLinearMap
            ((√(cappedCylindricalWeight z))⁻¹ •
                fderiv ℝ (preglueAffineEnd c 1 inf x u v R) z (0, 1) +
              ((ξ : Lp (V × V × V) p (areaMeasure cappedDomain cappedCylindricalWeight)) z).2.2) +
          ω.floerConformalZerothOrder cappedCylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
            (fun z x ↦
              cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x Complex.I) z
            (preglueAffineEnd c 1 inf x u v R z +
              continuousValue p hasBoundedGeometry_cappedCylindricalWeight ξ z) = 0 := by
  -- The `t`-derivative of `w_R` in the metric is bounded uniformly in `R`, and its defect is
  -- `O(e^{-κ R})`.
  obtain ⟨B', hB'⟩ :=
    exists_eventually_forall_norm_inv_sqrt_smul_fderiv_preglueAffineEnd_apply_le_of_cappedDomain
      hc₀ hc₁ hx hxp (hu.differentiableOn one_ne_zero) (hv.differentiable one_ne_zero) hvp hκ.le
      huB hvB hux hdux hvx
  obtain ⟨CF, hCF⟩ :=
exists_eventually_memLp_and_eLpNorm_inv_sqrt_smul_floerOperator_preglueAffineEnd_le_of_cappedDomain
      ω hH hHs hL hc₀ hc₁ hJeq hJe hx hxp hu huF hv hvp hvF hκ hux hdux hvx hdvx p
  have hxc : Continuous x := continuous_iff_continuousAt.2 fun t ↦ (hx t).continuousAt
  refine ω.exists_eventually_exists_norm_le_ae_floerConformal_add (G' := fun _ ↦ G')
    hasBoundedGeometry_cappedCylindricalWeight finite_compl_cappedDomain hκ ?_ hB' hp hpt hCF hJc
    (fun _ ↦ hGc) hJ'c (fun _ ↦ hG'c) hJC hJ hJ'K hJ'L (fun _ ↦ hG) (fun _ ↦ hG'K)
    (fun _ ↦ hG'L) (fun _ ↦ hKs) (fun _ ↦ hKt) hQ
  filter_upwards [eventually_ge_atTop 1] with R hR1
  exact (contDiffOn_preglueAffineEnd_inf (n := 0) one_ne_zero (contDiff_zero.2 hxc) hxp
    (hv.of_le (by norm_num)) hvp hR1 isOpen_cappedDomain (hu.of_le (by norm_num))).continuousOn

/-- **Gluing a Floer cylinder into the recentred output end of the capped surface gives classical
solutions.** Under the hypotheses of
`exists_eventually_exists_norm_le_ae_floerConformal_preglueAffineEnd_add_of_cappedDomain`, with
`1 ≤ ℓ ≤ ∞` and a neck length `L > 4`, let moreover `u` and `v` be of class `C^ℓ`, the Hamiltonians
`H_q` of class `C^(ℓ+1)` and of period one, and the structures `J` of class `C^ℓ` on
`(ℂ ∖ {1}) × V`. Suppose that for every large `R` the linearized operator
`D_{w_R} : W^{1,p}_0(ℂ ∖ {1}) → Lᵖ(ℂ ∖ {1}, ρ_c ds dt)` along the map
`w_R = preglueAffineEnd c 1 ∞ x u v R` pre-glued at the recentred output end has a right inverse of
norm at most `C₁`. Then for every large `R` there is a map `w`, of class `C^ℓ` on the capped
surface, which solves the Floer equation of the member `c` of the capped input-exchange family at
every point of the capped surface and lies within `C' e^{-κ R}` of `w_R` at every point of the
plane. -/
theorem exists_eventually_exists_floerOperator_eq_zero_preglueAffineEnd_of_cappedDomain
    (ω : SymplecticForm V) {ℓ : ℕ∞} (hℓ : 1 ≤ ℓ) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContDiff ℝ (ℓ + 1) (uncurry (H q))) (hL : 4 < L) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    (hJe : Continuous (uncurry fun t y ↦ (Je t y).toLinearMap.toContinuousLinearMap))
    (hJeq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart inf ζ + (c, 0)) = Je ζ.2)
    {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ ℓ u cappedDomain)
    (huF : ∀ z ∈ cappedDomain,
      ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x Complex.I)
        u z = 0)
    (hv : ContDiff ℝ ℓ v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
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
    {B : ℝ} (huB : ∀ z ∈ cappedDomain,
      ‖(√(cappedCylindricalWeight z))⁻¹ • fderiv ℝ u z‖ ≤ B)
    (hvB : ∀ z, ‖fderiv ℝ v z‖ ≤ B)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hpt : p ≠ ∞)
    {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}
    (hJℓ : ContDiffOn ℝ ℓ (uncurry fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (cappedDomain ×ˢ univ))
    (hJ'c : ContinuousOn (uncurry J') (cappedDomain ×ˢ univ))
    (hG'c : ContinuousOn (uncurry G') (cappedDomain ×ˢ univ))
    {CJ : ℝ} {K₀ L₀ M N : ℝ≥0}
    (hJC : ∀ z y, ‖(J z y).toLinearMap.toContinuousLinearMap‖ ≤ CJ)
    (hJ : ∀ z y, HasFDerivAt (fun y ↦ (J z y).toLinearMap.toContinuousLinearMap) (J' z y) y)
    (hJ'K : ∀ z y, ‖J' z y‖ ≤ K₀) (hJ'L : ∀ z, LipschitzWith M (J' z))
    (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder cappedCylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x Complex.I) z)
      (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L₀) (hG'L : ∀ z, LipschitzWith N (G' z))
    (hKs : ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField
      (fun x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)) y)
    (hKt : ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField
      (fun x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x Complex.I)) y)
    {C₁ : ℝ}
    (hQ : ∀ᶠ R in atTop, ∃ Q : Lp V p (areaMeasure cappedDomain cappedCylindricalWeight) →L[ℝ]
        W1p V cappedDomain cappedCylindricalWeight p,
      (ω.floerConformalW1pOperator cappedDomain cappedCylindricalWeight p
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x Complex.I)
        (preglueAffineEnd c 1 inf x u v R)).comp Q = ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁) :
    ∃ C', ∀ᶠ R in atTop, ∃ w : ℝ × ℝ → V, ContDiffOn ℝ ℓ w cappedDomain ∧
      (∀ z ∈ cappedDomain,
        ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦
            cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x Complex.I) w z =
            0) ∧
      ∀ z, ‖w z - preglueAffineEnd c 1 inf x u v R z‖ ≤ C' * exp (-(κ * R)) := by
  have hℓ' : ((1 : ℕ∞) : WithTop ℕ∞) ≤ ℓ := by exact_mod_cast hℓ
  have h2 : (2 : ℕ∞) ≤ ℓ + 1 := by
    calc (2 : ℕ∞) = 1 + 1 := by norm_num
      _ ≤ ℓ + 1 := by gcongr
  have hHs2 : ContDiff ℝ 2 (uncurry (H inf)) := (hHs inf).of_le (WithTop.coe_le_coe.2 h2)
  -- The capped input-exchange datum is of class `C^(ℓ+1)` on the capped surface.
  have hKℓ (w : ℂ) : ContDiffOn ℝ (ℓ + 1)
      (uncurry fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x w)
      (cappedDomain ×ˢ univ) := fun z hz ↦
    (contDiffAt_uncurry_cappedExchangePerturbation hH hHs hL c (mem_cappedDomain.1 hz.1) z.2
      w).contDiffWithinAt
  -- The `t`-derivative of `w_R` in the metric is bounded uniformly in `R`, and its defect is
  -- `O(e^{-κ R})`.
  obtain ⟨B', hB'⟩ :=
    exists_eventually_forall_norm_inv_sqrt_smul_fderiv_preglueAffineEnd_apply_le_of_cappedDomain
      hc₀ hc₁ hx hxp ((hu.of_le hℓ').differentiableOn one_ne_zero)
      ((hv.of_le hℓ').differentiable one_ne_zero) hvp hκ.le huB hvB hux hdux hvx
  obtain ⟨CF, hCF⟩ :=
exists_eventually_memLp_and_eLpNorm_inv_sqrt_smul_floerOperator_preglueAffineEnd_le_of_cappedDomain
      ω (hH inf) hHs2 (by linarith) hc₀ hc₁ hJeq hJe hx hxp (hu.of_le hℓ') huF (hv.of_le hℓ') hvp
      hvF hκ hux hdux hvx hdvx p
  -- The orbit `x` is as regular as the end Hamiltonian, so `w_R` is `C^ℓ` on the capped surface.
  have hxℓ : ContDiff ℝ ℓ x := (ω.contDiff_of_hasDerivAt_hamiltonianVectorField
    (contDiff_uncurry_positiveEndHamiltonian (hHs inf)) hx).of_le le_self_add
  refine ω.exists_eventually_exists_floerOperator_eq_zero (G' := fun _ ↦ G')
    hasBoundedGeometry_cappedCylindricalWeight finite_compl_cappedDomain hℓ hκ ?_ hB' hp hpt hCF
    hJℓ (fun _ ↦ hKℓ 1) (fun _ ↦ hKℓ Complex.I) hJ'c (fun _ ↦ hG'c) hJC hJ hJ'K hJ'L
    (fun _ ↦ hG) (fun _ ↦ hG'K) (fun _ ↦ hG'L) (fun _ ↦ hKs) (fun _ ↦ hKt) hQ
  filter_upwards [eventually_ge_atTop 1] with R hR1
  exact contDiffOn_preglueAffineEnd_inf one_ne_zero hxℓ hxp hv hvp hR1 isOpen_cappedDomain hu

/-- **Gluing a Floer cylinder into the recentred output end of a regular solution on the capped
surface.** Under the hypotheses of
`exists_eventually_exists_floerOperator_eq_zero_preglueAffineEnd_of_cappedDomain`, with the end
structures `J_e(t)` of class `C¹` and of period one, and essentially bounded coefficients of the
linearized operators along `u` and `v`, suppose instead of uniformly bounded right inverses along
the pre-glued maps that `u` and `v` are regular: the linearized operators
`D_u : W^{1,p}_0(ℂ ∖ {1}) → Lᵖ(ℂ ∖ {1}, ρ_c ds dt)` of the cylindrical metric of the capped surface
and `D_v : W^{1,p}(ℝ × S¹) → Lᵖ` have bounded right inverses. Then for every large `R` there is a
map `w`, of class `C^ℓ` on the capped surface, which solves the Floer equation of the member `c` of
the capped input-exchange family at every point of the capped surface and lies within
`C' e^{-κ R}` of the map `w_R = preglueAffineEnd c 1 ∞ x u v R` pre-glued at the recentred output
end at every point of the plane. The right inverses along `w_R` are those of
`exists_eventually_exists_rightInverse_floerConformalW1pOperator_preglueAffineEnd_of_cappedDomain`.
This is the counterpart at the recentred output end of
`exists_eventually_exists_floerOperator_eq_zero_preglueEnd_of_cappedDomain_of_regular`. -/
theorem exists_eventually_exists_floerOperator_eq_zero_preglueAffineEnd_of_cappedDomain_of_regular
    (ω : SymplecticForm V) {ℓ : ℕ∞} (hℓ : 1 ≤ ℓ) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContDiff ℝ (ℓ + 1) (uncurry (H q))) (hL : 4 < L) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    (hJe : ContDiff ℝ 1 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJep : Periodic Je 1)
    (hJeq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart inf ζ + (c, 0)) = Je ζ.2)
    {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ ℓ u cappedDomain)
    (huF : ∀ z ∈ cappedDomain,
      ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x Complex.I)
        u z = 0)
    (hv : ContDiff ℝ ℓ v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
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
    {B : ℝ} (huB : ∀ z ∈ cappedDomain,
      ‖(√(cappedCylindricalWeight z))⁻¹ • fderiv ℝ u z‖ ≤ B)
    (hvB : ∀ z, ‖fderiv ℝ v z‖ ≤ B) {Bv : ℝ}
    (hvBv : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H inf p.2) v ζ‖ ≤ Bv)
    (hM : MemLp (ω.floerConformalJetCoeff cappedCylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x Complex.I)
      u) ∞ (volume.restrict cappedDomain))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hpt : p ≠ ∞)
    {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}
    (hJℓ : ContDiffOn ℝ ℓ (uncurry fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (cappedDomain ×ˢ univ))
    (hJ'c : ContinuousOn (uncurry J') (cappedDomain ×ˢ univ))
    (hG'c : ContinuousOn (uncurry G') (cappedDomain ×ˢ univ))
    {CJ : ℝ} {K₀ L₀ M N : ℝ≥0}
    (hJC : ∀ z y, ‖(J z y).toLinearMap.toContinuousLinearMap‖ ≤ CJ)
    (hJ : ∀ z y, HasFDerivAt (fun y ↦ (J z y).toLinearMap.toContinuousLinearMap) (J' z y) y)
    (hJ'K : ∀ z y, ‖J' z y‖ ≤ K₀) (hJ'L : ∀ z, LipschitzWith M (J' z))
    (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder cappedCylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x Complex.I) z)
      (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L₀) (hG'L : ∀ z, LipschitzWith N (G' z))
    (hKs : ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField
      (fun x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)) y)
    (hKt : ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField
      (fun x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x Complex.I)) y)
    {Qu : Lp V p (areaMeasure cappedDomain cappedCylindricalWeight) →L[ℝ]
      W1p V cappedDomain cappedCylindricalWeight p}
    (hQu : (ω.floerConformalW1pOperator cappedDomain cappedCylindricalWeight p
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x Complex.I)
      u).comp Qu = ContinuousLinearMap.id ℝ _)
    {Qv : Lp V p StripSobolev.stripMeasure →L[ℝ] CylinderSobolev.W1p V p}
    (hQv : (ω.floerSobolevOperator p (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H inf p.2) v).comp Qv =
        ContinuousLinearMap.id ℝ _) :
    ∃ C', ∀ᶠ R in atTop, ∃ w : ℝ × ℝ → V, ContDiffOn ℝ ℓ w cappedDomain ∧
      (∀ z ∈ cappedDomain,
        ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦
            cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x Complex.I) w z =
            0) ∧
      ∀ z, ‖w z - preglueAffineEnd c 1 inf x u v R z‖ ≤ C' * exp (-(κ * R)) := by
  have hℓ' : ((1 : ℕ∞) : WithTop ℕ∞) ≤ ℓ := by exact_mod_cast hℓ
  have h2 : ((2 : ℕ∞) : WithTop ℕ∞) ≤ ℓ + 1 := by
    have : (2 : ℕ∞) ≤ ℓ + 1 := by
      calc (2 : ℕ∞) = 1 + 1 := by norm_num
        _ ≤ ℓ + 1 := by gcongr
    exact_mod_cast this
  have hS (z) (hz : z ∈ cappedDomain) (y : V) : cappedDomain ×ˢ univ ∈ 𝓝 (z, y) :=
    prod_mem_nhds (isOpen_cappedDomain.mem_nhds hz) univ_mem
  -- The capped input-exchange datum is of class `C^(ℓ+1)` on the capped surface.
  have hKℓ (w : ℂ) : ContDiffOn ℝ (ℓ + 1)
      (uncurry fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x w)
      (cappedDomain ×ˢ univ) := fun z hz ↦
    (contDiffAt_uncurry_cappedExchangePerturbation hH hHs hL c (mem_cappedDomain.1 hz.1) z.2
      w).contDiffWithinAt
  -- Beyond the height `max R₁ 2` of the recentred output end, the recentred chart stays in the
  -- capped surface, where `u` solves the Floer equation, and the data are the translated
  -- pair-of-pants data.
  have hmem {ζ : ℝ × ℝ} (hζ : max R₁ 2 ≤ ζ.1) : positiveEndChart inf ζ + (c, 0) ∈ cappedDomain :=
    thricePuncturedSphereReal_subset_cappedDomain
      (positiveEndChart_inf_add_mem_thricePuncturedSphereReal ((abs_of_nonneg hc₀).trans_le hc₁)
        (by linarith [le_max_right R₁ 2]))
  have hK (ζ : ℝ × ℝ) (hζ : max R₁ 2 ≤ ζ.1) :
      (fun x ↦ cappedExchangePerturbation H L c
          (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ + (c, 0))) x 1) =
          (fun x ↦ pairOfPantsPerturbation H
            (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) x 1) ∧
        (fun x ↦ cappedExchangePerturbation H L c
          (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ + (c, 0))) x Complex.I) =
          fun x ↦ pairOfPantsPerturbation H
            (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) x Complex.I := by
    have h1 : 1 < (positiveEndCoord inf (positiveEndChart inf ζ)).1 := by
      rw [fst_positiveEndCoord_positiveEndChart]
      linarith [le_max_right R₁ 2]
    simp only [cappedExchangePerturbation_add_eq_of_one_lt_fst_positiveEndCoord (H := H) (L := L)
      (by linarith) hc₀ hc₁ h1, and_self]
  -- The regular pieces give uniformly bounded right inverses along the pre-glued maps.
  obtain ⟨C₁, hQ⟩ :=
    exists_eventually_exists_rightInverse_floerConformalW1pOperator_preglueAffineEnd_of_cappedDomain
      ω hH ((hHs inf).of_le h2) hc₀ hc₁ hJe hJep
      (fun z hz y ↦ (hJℓ.contDiffAt (hS z hz y)).of_le hℓ') (le_max_right R₁ 2)
      (fun ζ hζ ↦ hJeq ζ ((le_max_left R₁ 2).trans hζ))
      (fun z hz y ↦ ((hKℓ 1).contDiffAt (hS z hz y)).of_le h2)
      (fun z hz y ↦ ((hKℓ Complex.I).contDiffAt (hS z hz y)).of_le h2) hK hx hxp (hu.of_le hℓ')
      (fun ζ hζ ↦ (ω.floerOperator_eq_zero_iff J _ _ u _).1 (huF _ (hmem hζ))) (hv.of_le hℓ')
      hvp hvF hvBv hκ hux hdux hvx hdvx hM hp.le hpt hQu hQv
  exact exists_eventually_exists_floerOperator_eq_zero_preglueAffineEnd_of_cappedDomain ω hℓ hH
    hHs hL hc₀ hc₁ hJe.continuous hJeq hx hxp hu huF hv hvp hvF hκ hux hdux hvx hdvx huB hvB hp hpt
    hJℓ hJ'c hG'c hJC hJ hJ'K hJ'L hG hG'K hG'L hKs hKt hQ

end SymplecticForm

end TauCeti

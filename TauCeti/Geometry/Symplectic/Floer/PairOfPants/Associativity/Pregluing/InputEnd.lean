/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Associativity
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Pregluing.Error
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Transfer
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.W1p
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Newton.Family
import TauCeti.Analysis.Complex.EquivRealProd
import TauCeti.Geometry.Symplectic.Hamiltonian.Variation

/-!
# Gluing a Floer cylinder at an input end of the associativity family

The associativity family `K_τ = TauCeti.Floer.associativityPerturbation H Hout G G' L τ` lives on
spheres with three input ends at the moving punctures `c_i = associativityCenter f τ i`, of scales
`a_i = associativityScale f τ i` for the plumbing factor `f = e^{-2πL} / 4`, and an output end at
`∞`. Its domain is the plane minus the centers, `U = {z | ∀ j, z ≠ c_j}`, with the cylindrical
weight `ρ = TauCeti.Floer.movingEndsWeight c`. The input end `i` is the end `0` of the pair of
pants moved by `A_i(w) = c_i + a_i w`, read in the chart `ψ_i = realChart (z ↦ c_i + a_i φ₀(z))`.
Let `u` solve the Floer equation of `K_τ` on `U`, converging along the input end `i` to an orbit
`x` of `H_i`, and let `v` be a Floer cylinder breaking off there. Gluing the broken configuration
corrects the map `w_R = preglueAffineEnd c_i a_i 0 x u v R` pre-glued at the input end
(`TauCeti.Floer.preglueAffineEnd`), which is `u` up to the height `R - 1` of the input end and the
translate `v(s - 2R, t)` beyond `R + 1`, read in `ψ_i`, to an actual solution of the Floer equation
of `K_τ`, by the Newton iteration along a family of approximate solutions
(`TauCeti.SymplecticForm.exists_eventually_exists_norm_le_ae_floerConformal_add`) for the metric
`ρ (ds² + dt²)` and `2 < p < ∞`. The weight has bounded geometry and `U` has finite complement
(`TauCeti.Floer.hasBoundedGeometry_movingEndsWeight`,
`TauCeti.finite_compl_setOf_forall_equivRealProdCLM_symm_ne`), so the iteration applies. This file
supplies its inputs at an input end, uniformly in `R`, and the resulting gluing theorems.

* **The input end as a band chart.** The band chart of the input end `i`
  (`TauCeti.Floer.movingEndsInputBandChart`) has the chart `A_i ∘ φ'_0` and the conformal scale
  `|a_i|` times that of `φ'_0`. When the input discs `|w - c_j| < |a_j| / 2` are disjoint, as on
  the associativity path
  (`TauCeti.Floer.associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le`), it
  lands in `U` beyond the height `0`, and the conformal factor `r √ρ` of the metric read in it lies
  between `2π` and a constant there
  (`TauCeti.Floer.two_mul_pi_le_movingEndsInputBandChart_scale_mul_sqrt_movingEndsWeight`,
  `TauCeti.Floer.movingEndsInputBandChart_scale_mul_sqrt_movingEndsWeight_le`). Far out on the
  input end the datum `w ↦ K_τ(A_i w) ∘ (a_i ·)` is `H_i(t) dt`
  (`TauCeti.Floer.associativityPerturbation_add_mul_comp_mul_eq_smul_endAngularForm`). So the
  estimates at a moved end of a domain with a band chart
  (`TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Pregluing.Error`) apply, with the scale
  `a_i ≠ 1`.
* **A bounded `t`-derivative in the metric**: `ρ^(-1/2) ∂t w_R` is bounded on `U` independently of
  `R`, at an input end of any sphere with moving input ends whose input discs are disjoint (in the
  namespace `TauCeti.Floer`,
  `exists_eventually_forall_norm_inv_sqrt_smul_fderiv_preglueAffineEnd_apply_le_of_movingEnds`).
* **A small defect**: `ρ^(-1/2) F(w_R)` is `O(e^{-κ R})` in `Lᵖ(U, ρ ds dt)` for every `p`, for
  every perturbation which is `H_i(t) dt` far out on the input end, as the associativity datum is,
  by the theorem in the namespace `TauCeti.SymplecticForm`
`exists_eventually_memLp_and_eLpNorm_inv_sqrt_smul_floerOperator_preglueAffineEnd_le_of_movingEnds`.
* **Gluing.** Given right inverses of the linearized operator
  `D_{w_R} : W^{1,p}_0(U) → Lᵖ(U, ρ ds dt)` (`TauCeti.SymplecticForm.floerConformalW1pOperator`)
  of norm at most `C₁` for every large `R`, some `ξ ∈ W^{1,p}_0(U)` of norm at most `C' e^{-κ R}`
  makes `w_R + ξ` a solution of the Floer equation of `K_τ` in jet form almost everywhere on `U`
  (in the namespace `TauCeti.SymplecticForm`,
  `exists_eventually_exists_norm_le_ae_floerConformal_preglueAffineEnd_add_of_associativity`), and
  for `C^ℓ` data, `1 ≤ ℓ ≤ ∞`, a classical `C^ℓ` solution of it on `U` lies within `C'' e^{-κ R}`
  of `w_R` at every point
  (`exists_eventually_exists_floerOperator_eq_zero_preglueAffineEnd_of_associativity`, in the same
  namespace). These are the counterparts at an input end of the associativity family of the gluing
  theorems at a fixed end of the pair of pants,
  `TauCeti.SymplecticForm.exists_eventually_exists_norm_le_ae_floerConformal_preglueEnd_add` and
  `TauCeti.SymplecticForm.exists_eventually_exists_floerOperator_eq_zero_preglueEnd`.

The target is a symplectic vector space. The uniformly bounded right inverses on `W^{1,p}_0(U)`,
`p > 2`, are a hypothesis; for long necks the linearized operator on `W^{1,2}_0(U)` along `w_R` is
onto when `u` and `v` are regular (in the namespace `TauCeti.SymplecticForm`,
`eventually_surjective_floerConformalSobolevOperator_preglueAffineEnd_of_associativity`).

## Main results

In the namespace `TauCeti.Floer`:

* `exists_eventually_forall_norm_inv_sqrt_smul_fderiv_preglueAffineEnd_apply_le_of_movingEnds`:
  the `t`-derivative of the map pre-glued at an input end of a sphere with moving input ends, in
  its cylindrical metric, is bounded uniformly in the gluing parameter.

In the namespace `TauCeti.SymplecticForm`:

* The pre-gluing error at an input end of a sphere with moving input ends is `O(e^{-κ R})` in
  `Lᵖ(U, ρ ds dt)`:
`exists_eventually_memLp_and_eLpNorm_inv_sqrt_smul_floerOperator_preglueAffineEnd_le_of_movingEnds`
* `exists_eventually_exists_norm_le_ae_floerConformal_preglueAffineEnd_add_of_associativity`: given
  uniformly bounded right inverses, the pre-glued map is within `C' e^{-κ R}` of a weak solution.
* `exists_eventually_exists_floerOperator_eq_zero_preglueAffineEnd_of_associativity`: for `C^ℓ`
  data, it is within `C' e^{-κ R}` of a classical `C^ℓ` solution.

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
open TauCeti.Complex (realChart)

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

namespace Floer

open Real

/-- **The `t`-derivative of the map pre-glued at an input end of a sphere with moving input ends
is bounded uniformly in the gluing parameter.** Let the scales `a j` be nonzero and the input discs
`|w - c j| < |a j| / 2` pairwise disjoint. Let `u` be differentiable on the plane minus the centers
with derivative at most `B` in the cylindrical metric `ρ (ds² + dt²)` of
`ρ = TauCeti.Floer.movingEndsWeight c`, let `v` be differentiable with derivative at most `B`, of
period one in `t`, and let `x` be a loop of period one with derivative `X`. Suppose that `u` read
in the chart `ψ_i = realChart (z ↦ c i + a i φ₀(z))` of the input end `i` converges to `x` in `C¹`
as `s → ∞`, and `v` to `x` in `C⁰` as `s → -∞`, at an exponential rate, uniformly for
`t ∈ [0, 1]`. Then the `t`-derivative of the map `w_R = preglueAffineEnd (c i) (a i) 0 x u v R`
pre-glued at the input end `i`, measured in the cylindrical metric, is bounded on the plane minus
the centers by a constant independent of every large gluing parameter `R`. -/
theorem exists_eventually_forall_norm_inv_sqrt_smul_fderiv_preglueAffineEnd_apply_le_of_movingEnds
    {ι : Type*} [Fintype ι] {c a : ι → ℂ} (ha : ∀ j, a j ≠ 0)
    (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖) (i : ι) {x X : ℝ → V}
    (hx : ∀ t, HasDerivAt x (X t) t) (hxp : Periodic x 1) {u v : ℝ × ℝ → V}
    (hu : DifferentiableOn ℝ u {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠ c j})
    (hv : Differentiable ℝ v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1) {B C κ : ℝ}
    (hκ : 0 ≤ κ)
    (huB : ∀ z ∈ {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠ c j},
      ‖(√(movingEndsWeight c z))⁻¹ • fderiv ℝ u z‖ ≤ B)
    (hvB : ∀ z, ‖fderiv ℝ v z‖ ≤ B)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) (s, t)) - x t‖ ≤
        C * exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ realChart fun z ↦ c i + a i * zero.cylindricalEndLift z) (s, t) -
        (snd ℝ ℝ ℝ).smulRight (X t)‖ ≤ C * exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * exp (κ * s)) :
    ∃ B', ∀ᶠ R in atTop, ∀ z ∈ {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠ c j},
      ‖(√(movingEndsWeight c z))⁻¹ •
        fderiv ℝ (preglueAffineEnd (c i) (a i) zero x u v R) z (0, 1)‖ ≤ B' :=
  exists_eventually_forall_norm_inv_sqrt_smul_fderiv_preglueAffineEnd_apply_le_of_bandChart
    (isWeight_movingEndsWeight c).isOpen (ha i) (movingEndsInputBandChart c a i (ha i))
    (movingEndsInputBandChart_chart_eq_comp (ha i))
    (fun _ hζ ↦ movingEndsInputBandChart_chart_mem hsep (ha i) hζ)
    (Or.inr fun z hz ↦ by simpa only [endCenter_zero, mul_zero, add_zero] using hz i)
    two_pi_pos
    (fun ζ _ ↦ two_mul_pi_le_movingEndsInputBandChart_scale_mul_sqrt_movingEndsWeight (ha i) ζ)
    (fun _ hζ ↦ movingEndsInputBandChart_scale_mul_sqrt_movingEndsWeight_le ha hsep hζ)
    hx hxp hu hv hvp hκ huB hvB
    (by simpa only [realChart_add_mul_positiveEndChart_zero] using hux)
    (by rwa [realChart_add_mul_comp_positiveEndChart_zero]) hvx

end Floer

namespace SymplecticForm

open Floer Real

variable [FiniteDimensional ℝ V] {H : Fin 3 → ℝ → V → ℝ} {Hout G G' : ℝ → V → ℝ} {L : ℝ}
  {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ji : ℝ → V → AlmostComplexStructure V} {R₁ : ℝ}

/-! ### The pre-gluing error -/

/-- **The pre-gluing error at an input end of a sphere with moving input ends in `Lᵖ` of the
cylindrical metric.** Let the scales `a j` be nonzero and the input discs `|w - c j| < |a j| / 2`
pairwise disjoint, and let `K` be a perturbation whose datum read through the input end `i`,
`w ↦ K(c i + a i w) ∘ (a i ·)`, is `H_i(t) dt` beyond the height `T₀`, for a one-periodic `C²`
Hamiltonian `H_i`; let the structures `J` be a continuous family `J_i(t)` there, read in the chart
`ψ_i = realChart (z ↦ c i + a i φ₀(z))` of the input end. Let `u` be `C¹` on the plane `U` minus the
centers and solve there the Floer equation of `K`, with `u ∘ ψ_i` converging to a one-periodic
orbit `x` of `H_i` in `C¹` at the exponential rate `κ > 0`, and let `v` be a `C¹` Floer cylinder of
period one in `t` for `(J_i, H_i)` converging to `x` at the same rate as `s → -∞`. Then for every
exponent `p` and every large `R` the Floer operator of the map
`w_R = preglueAffineEnd (c i) (a i) 0 x u v R` pre-glued at the input end, measured in the
cylindrical metric `ρ (ds² + dt²)` of `ρ = TauCeti.Floer.movingEndsWeight c`, is exponentially
small: `ρ^(-1/2) F(w_R)` lies in `Lᵖ(U, ρ ds dt)` with norm at most `C' e^{-κ R}`. This is the
counterpart at an input end of a sphere with moving input ends of the estimate at a fixed end of
the pair of pants, in the namespace `TauCeti.SymplecticForm`,
`exists_eventually_memLp_and_eLpNorm_inv_sqrt_smul_floerOperator_preglueEnd_le`; the associativity
family satisfies its hypotheses on the data
(`TauCeti.Floer.associativityPerturbation_add_mul_comp_mul_eq_smul_endAngularForm`). -/
theorem
exists_eventually_memLp_and_eLpNorm_inv_sqrt_smul_floerOperator_preglueAffineEnd_le_of_movingEnds
    (ω : SymplecticForm V) {ι : Type*} [Fintype ι] {c a : ι → ℂ} (ha : ∀ j, a j ≠ 0)
    (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖) (i : ι)
    {K : ℂ → V → ℂ →L[ℝ] ℝ} {Hi : ℝ → V → ℝ} {T₀ : ℝ}
    (hKH : ∀ w y, T₀ ≤ zero.endSign * (zero.endCoord w).re →
      (K (c i + a i * w) y).comp (ContinuousLinearMap.mul ℝ ℂ (a i)) =
        Hi (zero.endCoord w).im y • zero.endAngularForm w)
    (hH : Periodic Hi 1) (hHs : ContDiff ℝ 2 (uncurry Hi))
    (hJi : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 →
      J (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) ζ) = Ji ζ.2)
    (hJc : Continuous (uncurry fun t y ↦ (Ji t y).toLinearMap.toContinuousLinearMap))
    {x : ℝ → V} (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (Hi t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V}
    (hu : ContDiffOn ℝ 1 u {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠ c j})
    (huF : ∀ z ∈ {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠ c j},
      ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I) u z = 0)
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Ji p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ Hi p.2) v z = 0)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u (realChart (fun z ↦ c i + a i * zero.cylindricalEndLift z) (s, t)) - x t‖ ≤
        C * exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ realChart fun z ↦ c i + a i * zero.cylindricalEndLift z) (s, t) -
        (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Hi t) (x t))‖ ≤ C * exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Hi t) (x t))‖ ≤
        C * exp (κ * s))
    (p : ℝ≥0∞) :
    ∃ C', ∀ᶠ R in atTop,
      MemLp (fun z ↦ (√(movingEndsWeight c z))⁻¹ •
          ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
            (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I)
            (preglueAffineEnd (c i) (a i) zero x u v R) z) p
          (areaMeasure {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠ c j}
            (movingEndsWeight c)) ∧
        (eLpNorm (fun z ↦ (√(movingEndsWeight c z))⁻¹ •
          ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
            (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I)
            (preglueAffineEnd (c i) (a i) zero x u v R) z) p
          (areaMeasure {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠ c j}
            (movingEndsWeight c))).toReal ≤ C' * exp (-(κ * R)) := by
  -- On the input end `0` the end Hamiltonian is `H_i` itself.
  have hHe : positiveEndHamiltonian (fun _ : Puncture ↦ Hi) zero = Hi :=
    positiveEndHamiltonian_of_endSign_eq_one _ endSign_zero
  exact
    exists_eventually_memLp_and_eLpNorm_inv_sqrt_smul_floerOperator_preglueAffineEnd_le_of_bandChart
    ω (isWeight_movingEndsWeight c).isOpen
    ((isWeight_movingEndsWeight c).continuousOn.aemeasurable
      (isWeight_movingEndsWeight c).isOpen.measurableSet)
    (ha i) (movingEndsInputBandChart c a i (ha i)) (movingEndsInputBandChart_chart_eq_comp (ha i))
    (funext (movingEndsInputBandChart_scale (ha i)))
    (fun _ hζ ↦ movingEndsInputBandChart_chart_mem hsep (ha i) hζ) two_pi_pos
    (fun ζ _ ↦ two_mul_pi_le_movingEndsInputBandChart_scale_mul_sqrt_movingEndsWeight (ha i) ζ)
    (fun _ hζ ↦ movingEndsInputBandChart_scale_mul_sqrt_movingEndsWeight_le ha hsep hζ)
    (H := fun _ ↦ Hi) hKH hH hHs
    (fun ζ hζ ↦ by rw [realChart_add_mul_positiveEndChart_zero]; exact hJi ζ hζ)
    hJc (by rwa [hHe]) hxp hu huF hv hvp (by simpa only [hHe] using hvF) hκ
    (by simpa only [realChart_add_mul_positiveEndChart_zero] using hux)
    (by rwa [realChart_add_mul_comp_positiveEndChart_zero, hHe]) hvx (by rwa [hHe]) p

/-! ### Gluing -/

/-- **Gluing a Floer cylinder at an input end of the associativity family, given uniformly
bounded right inverses.** For `L > 2` and an input end `i`, let `u` be a `C¹` solution of the
Floer equation of the associativity family `K_τ` on the plane `U` minus the centers `c_j` of the
configuration at `τ`, for structures `J` equal to `J_i(t)` beyond the height `R₁` of the input end
`i`, with `u` read in its chart `ψ_i` converging in `C¹` at the exponential rate `κ > 0` to a
one-periodic orbit `x` of `H_i`, and let `v` be a `C¹` Floer cylinder of the end data, of period
one in `t`, converging to `x` at the same rate as `s → -∞`; let the derivatives of `u` in the
cylindrical metric `ρ (ds² + dt²)` and of `v` be bounded. Let `2 < p < ∞`, and let the data
satisfy the bounds of the Newton iteration
`TauCeti.SymplecticForm.exists_mem_range_norm_le_ae_floerConformal_add`. Suppose that for every
large `R` the linearized operator `D_{w_R} : W^{1,p}_0(U) → Lᵖ(U, ρ ds dt)` along the map
`w_R = preglueAffineEnd c_i a_i 0 x u v R` pre-glued at the input end has a right inverse of norm
at most `C₁`. Then for every large `R` there is `ξ ∈ W^{1,p}_0(U)` of norm at most `C' e^{-κ R}`
such that `w_R + ξ` solves the Floer equation of `K_τ` in jet form, read in the orthonormal frame of
the cylindrical metric, almost everywhere on `U`. -/
theorem exists_eventually_exists_norm_le_ae_floerConformal_preglueAffineEnd_add_of_associativity
    (ω : SymplecticForm V) (hL : 2 < L) (τ : ℝ) {i : Fin 3} (hH : Periodic (H i) 1)
    (hHs : ContDiff ℝ 2 (uncurry (H i)))
    (hJi : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 →
      J (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z) ζ) =
          Ji ζ.2)
    (hJic : Continuous (uncurry fun t y ↦ (Ji t y).toLinearMap.toContinuousLinearMap))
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
      ‖u (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
          associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z)
          (s, t)) - x t‖ ≤ C * exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ realChart fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
          associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z)
          (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H i t) (x t))‖ ≤
        C * exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H i t) (x t))‖ ≤
        C * exp (κ * s))
    {B : ℝ} (huB : ∀ z ∈ {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j},
      ‖(√(movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ) z))⁻¹ •
        fderiv ℝ u z‖ ≤ B)
    (hvB : ∀ z, ‖fderiv ℝ v z‖ ≤ B)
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
            ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁) :
    ∃ C', ∀ᶠ R in atTop, ∃ ξ : W1p V {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}
        (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)) p,
      ‖ξ‖ ≤ C' * exp (-(κ * R)) ∧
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
                (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)))) z).2.2) +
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
  obtain ⟨ha, hsep, -⟩ :=
    associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le (L := L)
      (by linarith) τ
  -- The `t`-derivative of `w_R` in the cylindrical metric is bounded uniformly in `R`, and its
  -- defect is `O(e^{-κ R})`.
  obtain ⟨B', hB'⟩ :=
    exists_eventually_forall_norm_inv_sqrt_smul_fderiv_preglueAffineEnd_apply_le_of_movingEnds ha
      hsep i hx hxp (hu.differentiableOn one_ne_zero) (hv.differentiable one_ne_zero) hvp hκ.le huB
      hvB hux hdux hvx
  obtain ⟨CF, hCF⟩ :=
  exists_eventually_memLp_and_eLpNorm_inv_sqrt_smul_floerOperator_preglueAffineEnd_le_of_movingEnds
      ω ha hsep i (K := associativityPerturbation H Hout G G' L τ) (T₀ := max R₁ 2)
      (fun w y hw ↦ associativityPerturbation_add_mul_comp_mul_eq_smul_endAngularForm hL τ hH
        ((le_max_right R₁ 2).trans hw) y)
      hH hHs (fun ζ hζ ↦ hJi ζ ((le_max_left R₁ 2).trans hζ)) hJic hx hxp hu huF hv hvp hvF hκ hux
      hdux hvx hdvx p
  have hxc : Continuous x := continuous_iff_continuousAt.2 fun t ↦ (hx t).continuousAt
  refine ω.exists_eventually_exists_norm_le_ae_floerConformal_add (G' := fun _ ↦ G'')
    (hasBoundedGeometry_movingEndsWeight _) (finite_compl_setOf_forall_equivRealProdCLM_symm_ne _)
    hκ ?_ hB' hp hpt hCF hJc (fun _ ↦ hGc) hJ'c (fun _ ↦ hG'c) hJC hJ hJ'K hJ'L (fun _ ↦ hG)
    (fun _ ↦ hG'K) (fun _ ↦ hG'L) (fun _ ↦ hKs) (fun _ ↦ hKt) hQ
  -- The pre-glued map is continuous off the centers, which include the center of the input end.
  filter_upwards [eventually_ge_atTop 1] with R hR1
  exact (contDiffOn_preglueAffineEnd (n := 0) (ha i) (contDiff_zero.2 hxc) hxp
    (hv.of_le (by norm_num)) hvp hR1 (isWeight_movingEndsWeight _).isOpen
    (fun z hz ↦ by simpa only [endCenter_zero, mul_zero, add_zero] using hz i)
    (hu.of_le (by norm_num))).continuousOn

/-- **Gluing a Floer cylinder at an input end of the associativity family gives classical
solutions.** Under the hypotheses of
`exists_eventually_exists_norm_le_ae_floerConformal_preglueAffineEnd_add_of_associativity`, with
`1 ≤ ℓ ≤ ∞` and `L > 4`, let moreover `u` and `v` be of class `C^ℓ`, the Hamiltonians `H j`,
`Hout`, `G` and `G'` of class `C^(ℓ+1)` and of period one, and the structures `J` of class `C^ℓ` on
`U × V`, for the plane `U` minus the centers. Suppose that for every large `R` the linearized
operator `D_{w_R} : W^{1,p}_0(U) → Lᵖ(U, ρ ds dt)` along the map
`w_R = preglueAffineEnd c_i a_i 0 x u v R` pre-glued at the input end `i` has a right inverse of
norm at most `C₁`. Then for every large `R` there is a map `w`, of class `C^ℓ` on `U`, which solves
the Floer equation of the associativity family `K_τ` at every point of `U` and lies within
`C' e^{-κ R}` of `w_R` at every point of the plane. -/
theorem exists_eventually_exists_floerOperator_eq_zero_preglueAffineEnd_of_associativity
    (ω : SymplecticForm V) {ℓ : ℕ∞} (hℓ : 1 ≤ ℓ) (hL : 4 < L) (τ : ℝ)
    (hH : ∀ j, Periodic (H j) 1) (hHs : ∀ j, ContDiff ℝ (ℓ + 1) (uncurry (H j)))
    (hHout : Periodic Hout 1) (hHouts : ContDiff ℝ (ℓ + 1) (uncurry Hout)) (hG : Periodic G 1)
    (hGs : ContDiff ℝ (ℓ + 1) (uncurry G)) (hG' : Periodic G' 1)
    (hG's : ContDiff ℝ (ℓ + 1) (uncurry G')) {i : Fin 3}
    (hJi : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 →
      J (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z) ζ) =
          Ji ζ.2)
    (hJic : Continuous (uncurry fun t y ↦ (Ji t y).toLinearMap.toContinuousLinearMap))
    {x : ℝ → V} (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H i t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V}
    (hu : ContDiffOn ℝ ℓ u {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j})
    (huF : ∀ z ∈ {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j},
      ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦
          associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y Complex.I)
        u z = 0)
    (hv : ContDiff ℝ ℓ v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Ji p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H i p.2) v z = 0)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
          associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z)
          (s, t)) - x t‖ ≤ C * exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ realChart fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
          associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z)
          (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H i t) (x t))‖ ≤
        C * exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H i t) (x t))‖ ≤
        C * exp (κ * s))
    {B : ℝ} (huB : ∀ z ∈ {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j},
      ‖(√(movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ) z))⁻¹ •
        fderiv ℝ u z‖ ≤ B)
    (hvB : ∀ z, ‖fderiv ℝ v z‖ ≤ B)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hpt : p ≠ ∞)
    {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G'' : ℝ × ℝ → V → V →L[ℝ] V}
    (hJℓ : ContDiffOn ℝ ℓ (uncurry fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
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
    (hGd : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder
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
            ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁) :
    ∃ C', ∀ᶠ R in atTop, ∃ w : ℝ × ℝ → V, ContDiffOn ℝ ℓ w {z : ℝ × ℝ | ∀ j,
        Complex.equivRealProdCLM.symm z ≠ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j} ∧
      (∀ z ∈ {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j},
        ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦
            associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y
            Complex.I) w z = 0) ∧
      ∀ z, ‖w z - preglueAffineEnd (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i)
        (associativityScale (Real.exp (-(2 * π * L)) / 4) τ i) zero x u v R z‖ ≤
          C' * exp (-(κ * R)) := by
  have hℓ' : ((1 : ℕ∞) : WithTop ℕ∞) ≤ ℓ := by exact_mod_cast hℓ
  have h2 : (2 : ℕ∞) ≤ ℓ + 1 := by
    calc (2 : ℕ∞) = 1 + 1 := by norm_num
      _ ≤ ℓ + 1 := by gcongr
  obtain ⟨ha, hsep, -⟩ :=
    associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le (L := L)
      (by linarith) τ
  -- The associativity datum is of class `C^(ℓ+1)` off the centers.
  have hKℓ (w : ℂ) : ContDiffOn ℝ (ℓ + 1)
      (uncurry fun z x ↦
        associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x w)
      ({z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j} ×ˢ univ) := fun q hq ↦
    (contDiffAt_uncurry_associativityPerturbation hH hHs hHout hHouts hG hGs hG' hG's hL hq.1 q.2
      w).contDiffWithinAt
  obtain ⟨B', hB'⟩ :=
    exists_eventually_forall_norm_inv_sqrt_smul_fderiv_preglueAffineEnd_apply_le_of_movingEnds ha
      hsep i hx hxp ((hu.of_le hℓ').differentiableOn one_ne_zero)
      ((hv.of_le hℓ').differentiable one_ne_zero) hvp hκ.le huB hvB hux hdux hvx
  obtain ⟨CF, hCF⟩ :=
  exists_eventually_memLp_and_eLpNorm_inv_sqrt_smul_floerOperator_preglueAffineEnd_le_of_movingEnds
      ω ha hsep i (K := associativityPerturbation H Hout G G' L τ) (T₀ := max R₁ 2)
      (fun w y hw ↦ associativityPerturbation_add_mul_comp_mul_eq_smul_endAngularForm
        (by linarith) τ (hH i) ((le_max_right R₁ 2).trans hw) y)
      (hH i) ((hHs i).of_le (WithTop.coe_le_coe.2 h2))
      (fun ζ hζ ↦ hJi ζ ((le_max_left R₁ 2).trans hζ)) hJic hx hxp (hu.of_le hℓ') huF
      (hv.of_le hℓ') hvp hvF hκ hux hdux hvx hdvx p
  -- The orbit `x` is as regular as `H_i`, so `w_R` is `C^ℓ` off the centers.
  have hxℓ : ContDiff ℝ ℓ x :=
    (ω.contDiff_of_hasDerivAt_hamiltonianVectorField (hHs i) hx).of_le le_self_add
  refine ω.exists_eventually_exists_floerOperator_eq_zero (G' := fun _ ↦ G'')
    (hasBoundedGeometry_movingEndsWeight _) (finite_compl_setOf_forall_equivRealProdCLM_symm_ne _)
    hℓ hκ ?_ hB' hp hpt hCF hJℓ (fun _ ↦ hKℓ 1) (fun _ ↦ hKℓ Complex.I) hJ'c (fun _ ↦ hG'c) hJC
    hJ hJ'K hJ'L (fun _ ↦ hGd) (fun _ ↦ hG'K) (fun _ ↦ hG'L) (fun _ ↦ hKs) (fun _ ↦ hKt) hQ
  filter_upwards [eventually_ge_atTop 1] with R hR1
  exact contDiffOn_preglueAffineEnd (ha i) hxℓ hxp hv hvp hR1 (isWeight_movingEndsWeight _).isOpen
    (fun z hz ↦ by simpa only [endCenter_zero, mul_zero, add_zero] using hz i) hu

end SymplecticForm

end TauCeti

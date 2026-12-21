/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Associativity
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Pregluing.Affine
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.W1p
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Newton.Family
import TauCeti.Analysis.Complex.EquivRealProd
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Associativity.Pregluing.Linearization
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Affine
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Pregluing.Error
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Transfer
import TauCeti.Geometry.Symplectic.Hamiltonian.Variation

/-!
# Gluing a Floer cylinder into an input end of the associativity family

Associativity of the pair-of-pants product counts the members of the associativity family
`K_τ = TauCeti.Floer.associativityPerturbation H Hout G G' L τ`, which live on spheres with three
input ends at the moving punctures `c_i = associativityCenter f τ i`, of complex scales
`a_i = associativityScale f τ i` for the plumbing factor `f = e^{-2πL} / 4`, and an output end at
`∞`. The input end `i` is the end `0` of the pair of pants moved by the affine map
`A_i(w) = c_i + a_i w`, read in the chart `ψ_i = A_i ∘ φ'_0`
(`TauCeti.Floer.movingEndChart c a (some i)`). Let `u` solve the Floer equation of `K_τ` on the
plane `U` minus the centers, converging along the input end `i` to an orbit `x` of `H_i`, and let
`v` be a Floer cylinder breaking off there. Gluing the broken configuration corrects the map
`w_R = preglueAffineEnd c_i a_i 0 x u v R` pre-glued at the input end
(`TauCeti.Floer.preglueAffineEnd`), which is `u` up to the height `R - 1` of the end and the
translate `v(s - 2R, t)` beyond `R + 1`, to an actual solution of the Floer equation of `K_τ`, by
the Newton iteration along a family of approximate solutions
(`TauCeti.SymplecticForm.exists_eventually_exists_norm_le_ae_floerConformal_add`) for the
cylindrical metric `ρ (ds² + dt²)` of `ρ = TauCeti.Floer.movingEndsWeight c` and `2 < p < ∞`.
This file supplies its inputs at the input ends, uniformly in `R`, and the resulting gluing
theorems.

* **The input end as a band chart.** The band chart of the input end `i`
  (`TauCeti.Floer.movingEndsInputBandChart`) has chart `A_i ∘ φ'_0` and conformal scale `|a_i|`
  times that of `φ'_0`. When the discs `|w - c_j| < |a_j| / 2` are pairwise disjoint, as along the
  associativity path, on the part `s > 0` of the end the chart lands in `U`
  (`TauCeti.ThricePuncturedSphere.equivRealProdCLM_symm_realChart_add_mul_cylindricalEndLift_ne`),
  and the conformal factor `r √ρ` is at least `2π`, and on the part `s ≥ 0` at most
  `2π √(∑ j (|a_i| / |a_j|)² + |a_i|² / 4)`
  (`TauCeti.Floer.two_mul_pi_le_movingEndsInputBandChart_scale_mul_sqrt_movingEndsWeight`,
  `TauCeti.Floer.movingEndsInputBandChart_scale_mul_sqrt_movingEndsWeight_le`). So the estimates
  at a moved end of a domain with a band chart
  (`TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Pregluing.Error`) apply, and far out on the
  input end `i` the associativity datum is `H_i(t) dt`
  (`TauCeti.Floer.associativityPerturbation_add_mul_comp_mul_eq_smul_endAngularForm`).
* **A bounded `t`-derivative**: `ρ^(-1/2) ∂t w_R` is bounded on `U` independently of `R`, for any
  sphere with moving input ends with disjoint input discs (in the namespace `TauCeti.Floer`,
  `exists_eventually_forall_norm_inv_sqrt_smul_fderiv_preglueAffineEnd_apply_le_of_movingEnds`).
* **A small defect**: `ρ^(-1/2) F(w_R)` is `O(e^{-κ R})` in `Lᵖ(U, ρ ds dt)` for every `p`, for
  any sphere with moving input ends with disjoint input discs and any perturbation that is
  `H_i(t) dt` far out on the input end `i` (in the namespace `TauCeti.SymplecticForm`, `
exists_eventually_memLp_and_eLpNorm_inv_sqrt_smul_floerOperator_preglueAffineEnd_le_of_movingEnds
  `), so in particular for the associativity family (`
exists_eventually_memLp_and_eLpNorm_inv_sqrt_smul_floerOperator_preglueAffineEnd_le_of_associativity
  `, in the same namespace).
* **Gluing.** Given right inverses of the linearized operator
  `D_{w_R} : W^{1,p}_0(U) → Lᵖ(U, ρ ds dt)` (`TauCeti.SymplecticForm.floerConformalW1pOperator`)
  of norm at most `C₁` for every large `R`, some `ξ ∈ W^{1,p}_0(U)` of norm at most `C' e^{-κ R}`
  makes `w_R + ξ` a solution of the Floer equation of `K_τ` in jet form almost everywhere on `U`
  (in the namespace `TauCeti.SymplecticForm`,
  `exists_eventually_exists_norm_le_ae_floerConformal_preglueAffineEnd_add_of_associativity`), and
  for `C^ℓ` data, `1 ≤ ℓ ≤ ∞`, a classical `C^ℓ` solution of it lies within `C'' e^{-κ R}` of
  `w_R` at every point
  (`exists_eventually_exists_floerOperator_eq_zero_preglueAffineEnd_of_associativity`, in the same
  namespace). These are the counterparts at an input end of the associativity family of the gluing
  theorems at a fixed end of the pair of pants,
  `TauCeti.SymplecticForm.exists_eventually_exists_norm_le_ae_floerConformal_preglueEnd_add` and
  `TauCeti.SymplecticForm.exists_eventually_exists_floerOperator_eq_zero_preglueEnd`.
* **Gluing from regular pieces.** If `D_u : W^{1,p}_0(U) → Lᵖ(U, ρ ds dt)` and
  `D_v : W^{1,p}(ℝ × S¹) → Lᵖ` have bounded right inverses, then so does `D_{w_R}` for every large
  `R`, with a bound independent of `R` (in the namespace `TauCeti.SymplecticForm`,
  `exists_eventually_exists_rightInverse_floerConformalW1pOperator_preglueAffineEnd_associativity`),
  so the classical glued solutions exist
  (`exists_eventually_exists_floerOperator_eq_zero_preglueAffineEnd_of_associativity_of_regular`,
  in the same namespace).

The target is a symplectic vector space.

## Main results

* `TauCeti.Floer.`
  `exists_eventually_forall_norm_inv_sqrt_smul_fderiv_preglueAffineEnd_apply_le_of_movingEnds`:
  the `t`-derivative of the map pre-glued at an input end of a sphere with moving input ends is
  bounded in the cylindrical metric, uniformly in `R`.
* `TauCeti.SymplecticForm.` (`
exists_eventually_memLp_and_eLpNorm_inv_sqrt_smul_floerOperator_preglueAffineEnd_le_of_movingEnds
  `) and `TauCeti.SymplecticForm.` (`
exists_eventually_memLp_and_eLpNorm_inv_sqrt_smul_floerOperator_preglueAffineEnd_le_of_associativity
  `): the pre-gluing error at an input end of a sphere with moving input ends, and in particular of
  the associativity family, is `O(e^{-κ R})` in `Lᵖ`.
* `TauCeti.SymplecticForm.eventually_continuousOn_and_exists_le_preglueAffineEnd_of_associativity`:
  the inputs of the Newton iteration along the maps pre-glued at an input end, uniformly in `R`.
* `TauCeti.SymplecticForm.`
  `exists_eventually_exists_norm_le_ae_floerConformal_preglueAffineEnd_add_of_associativity` and
  `TauCeti.SymplecticForm.`
  `exists_eventually_exists_floerOperator_eq_zero_preglueAffineEnd_of_associativity`:
  gluing a Floer cylinder into an input end of the associativity family, given uniformly bounded
  right inverses.
* `TauCeti.SymplecticForm.`
  `exists_eventually_exists_floerOperator_eq_zero_preglueAffineEnd_of_associativity_of_regular`:
  the same from regular pieces.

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

/-- A point of the plane minus the centers is not the moved centre `c i + a i e_0` of the input
end `i`. -/
private theorem ne_add_mul_endCenter_zero_of_mem {ι : Type*} {c a : ι → ℂ} (i : ι) :
    ∀ z ∈ {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠ c j},
      Complex.equivRealProdCLM.symm z ≠ c i + a i * zero.endCenter := fun _ hz ↦ by
  rw [endCenter_zero, mul_zero, add_zero]
  exact hz i

/-- **The `t`-derivative of the map pre-glued at an input end of a sphere with moving input ends is
bounded uniformly in the gluing parameter.** Let the discs `|w - c j| < |a j| / 2` of the input
ends be pairwise disjoint, with `a j ≠ 0`, let `u` be differentiable on the plane minus the centers
with derivative at most `B` in the cylindrical metric `ρ (ds² + dt²)` of
`ρ = TauCeti.Floer.movingEndsWeight c`, let `v` be differentiable with derivative at most `B`, of
period one in `t`, and let `x` be a loop of period one with derivative `X`. Suppose that `u` read in
the chart `ψ_i` of the input end `i` converges to `x` in `C¹` as `s → ∞`, and `v` to `x` in `C⁰` as
`s → -∞`, at an exponential rate, uniformly for `t ∈ [0, 1]`. Then the `t`-derivative of the map
`w_R = preglueAffineEnd (c i) (a i) 0 x u v R` pre-glued at the input end `i`, measured in the
cylindrical metric, is bounded on the plane minus the centers by a constant independent of every
large gluing parameter `R`. -/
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
      ‖u (movingEndChart c a (some i) (s, t)) - x t‖ ≤ C * exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ movingEndChart c a (some i)) (s, t) - (snd ℝ ℝ ℝ).smulRight (X t)‖ ≤
        C * exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * exp (κ * s)) :
    ∃ B', ∀ᶠ R in atTop, ∀ z ∈ {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠ c j},
      ‖(√(movingEndsWeight c z))⁻¹ •
        fderiv ℝ (preglueAffineEnd (c i) (a i) zero x u v R) z (0, 1)‖ ≤ B' :=
  exists_eventually_forall_norm_inv_sqrt_smul_fderiv_preglueAffineEnd_apply_le_of_bandChart
    (isWeight_movingEndsWeight c).isOpen (ha i) (movingEndsInputBandChart c a i (ha i))
    (movingEndsInputBandChart_chart_eq_comp (ha i))
    (fun _ ↦ equivRealProdCLM_symm_movingEndsInputBandChart_chart_ne (ha i) hsep)
    (Or.inr (ne_add_mul_endCenter_zero_of_mem i)) two_pi_pos
    (fun ζ _ ↦ two_mul_pi_le_movingEndsInputBandChart_scale_mul_sqrt_movingEndsWeight (ha i) ζ)
    (fun _ hζ ↦ movingEndsInputBandChart_scale_mul_sqrt_movingEndsWeight_le ha hsep hζ)
    hx hxp hu hv hvp hκ huB hvB
    (by simpa only [realChart_add_mul_positiveEndChart_zero, movingEndChart_some] using hux)
    (by simpa only [realChart_add_mul_comp_positiveEndChart_zero, movingEndChart_some] using hdux)
    hvx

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
`ψ_i` of the input end. Let `u` be `C¹` on the plane `U` minus the centers and solve there the
Floer equation of `K`, with `u ∘ ψ_i` converging to a one-periodic orbit `x` of `H_i` in `C¹` at
the exponential rate `κ > 0`, and let `v` be a `C¹` Floer cylinder of period one in `t` for
`(J_i, H_i)` converging to `x` at the same rate as `s → -∞`. Then for every exponent `p` and every
large `R` the Floer operator of the map `w_R = preglueAffineEnd (c i) (a i) 0 x u v R` pre-glued at
the input end, measured in the cylindrical metric `ρ (ds² + dt²)` of
`ρ = TauCeti.Floer.movingEndsWeight c`, is exponentially small: `ρ^(-1/2) F(w_R)` lies in
`Lᵖ(U, ρ ds dt)` with norm at most `C' e^{-κ R}`. -/
theorem
exists_eventually_memLp_and_eLpNorm_inv_sqrt_smul_floerOperator_preglueAffineEnd_le_of_movingEnds
    (ω : SymplecticForm V) {ι : Type*} [Fintype ι] {c a : ι → ℂ} (ha : ∀ j, a j ≠ 0)
    (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖) (i : ι)
    {K : ℂ → V → ℂ →L[ℝ] ℝ} {Hi : ℝ → V → ℝ} {T₀ : ℝ}
    (hKH : ∀ w y, T₀ ≤ zero.endSign * (zero.endCoord w).re →
      (K (c i + a i * w) y).comp (ContinuousLinearMap.mul ℝ ℂ (a i)) =
        Hi (zero.endCoord w).im y • zero.endAngularForm w)
    (hH : Periodic Hi 1) (hHs : ContDiff ℝ 2 (uncurry Hi))
    (hJi : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (movingEndChart c a (some i) ζ) = Ji ζ.2)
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
      ‖u (movingEndChart c a (some i) (s, t)) - x t‖ ≤ C * exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ movingEndChart c a (some i)) (s, t) -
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
    (fun _ ↦ equivRealProdCLM_symm_movingEndsInputBandChart_chart_ne (ha i) hsep) two_pi_pos
    (fun ζ _ ↦ two_mul_pi_le_movingEndsInputBandChart_scale_mul_sqrt_movingEndsWeight (ha i) ζ)
    (fun _ hζ ↦ movingEndsInputBandChart_scale_mul_sqrt_movingEndsWeight_le ha hsep hζ)
    (H := fun _ ↦ Hi) hKH hH hHs
    (fun ζ hζ ↦ by
      simpa only [realChart_add_mul_positiveEndChart_zero, movingEndChart_some] using hJi ζ hζ)
    hJc (by simpa only [hHe] using hx) hxp hu huF hv hvp (by simpa only [hHe] using hvF) hκ
    (by simpa only [realChart_add_mul_positiveEndChart_zero, movingEndChart_some] using hux)
    (by simpa only [hHe, realChart_add_mul_comp_positiveEndChart_zero, movingEndChart_some] using
      hdux) hvx (by simpa only [hHe] using hdvx) p

/-- **The pre-gluing error at an input end of the associativity family in `Lᵖ` of the cylindrical
metric.** For `L > 2`, let `H_i` be a `C²` Hamiltonian of period one, and let `J` be almost
complex structures equal to a continuous family `J_i(t)` beyond the height `R₁` of the input end
`i`, read in its chart `ψ_i`. Let `u` be `C¹` on the plane minus the centers `c_j` of the
configuration at `τ` and solve there the Floer equation of the associativity family `K_τ`, with
`u ∘ ψ_i` converging to a one-periodic orbit `x` of `H_i` in `C¹` at the exponential rate `κ > 0`,
and let `v` be a `C¹` Floer cylinder of period one in `t` for `(J_i, H_i)` converging to `x` at the
same rate as `s → -∞`. Then for every exponent `p` and every large `R` the Floer operator of the
map `w_R = preglueAffineEnd c_i a_i 0 x u v R` pre-glued at the input end `i`, measured in the
cylindrical metric `ρ (ds² + dt²)` of `ρ = TauCeti.Floer.movingEndsWeight c`, is exponentially
small: `ρ^(-1/2) F(w_R)` lies in `Lᵖ(U, ρ ds dt)` with norm at most `C' e^{-κ R}`. -/
theorem
exists_eventually_memLp_and_eLpNorm_inv_sqrt_smul_floerOperator_preglueAffineEnd_le_of_associativity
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
    (p : ℝ≥0∞) :
    ∃ C', ∀ᶠ R in atTop,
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
          C' * exp (-(κ * R)) :=
  -- Along the associativity path the input discs are disjoint, and far out on the input end `i`
  -- the associativity datum is `H_i(t) dt`.
  have h := associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le (L := L)
    (by linarith) τ
  exists_eventually_memLp_and_eLpNorm_inv_sqrt_smul_floerOperator_preglueAffineEnd_le_of_movingEnds
    ω h.1 h.2.1 i (K := associativityPerturbation H Hout G G' L τ) (T₀ := max R₁ 2)
    (fun _ y hw ↦ associativityPerturbation_add_mul_comp_mul_eq_smul_endAngularForm hL τ hH
      ((le_max_right R₁ 2).trans hw) y)
    hH hHs (fun ζ hζ ↦ hJiq ζ ((le_max_left R₁ 2).trans hζ)) hJi hx hxp hu huF hv hvp hvF hκ
    hux hdux hvx hdvx p

/-! ### Gluing -/

/-- The uniform inputs of the Newton iteration along the maps
`w_R = preglueAffineEnd c_i a_i 0 x u v R` pre-glued at the input end `i` of the associativity
family: for every large `R` the map `w_R` is continuous on the plane `U` minus the centers, its
`t`-derivative in the cylindrical metric is bounded by a constant `B'` independent of `R`, and its
defect for the member `τ` is `O(e^{-κ R})` in `Lᵖ(U, ρ ds dt)`. -/
theorem eventually_continuousOn_and_exists_le_preglueAffineEnd_of_associativity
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
    (p : ℝ≥0∞) :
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
              (fun z y ↦ associativityPerturbation H Hout G G' L τ
                (Complex.equivRealProdCLM.symm z) y Complex.I)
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
              (fun z y ↦ associativityPerturbation H Hout G G' L τ
                (Complex.equivRealProdCLM.symm z) y Complex.I)
              (preglueAffineEnd (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i)
                  (associativityScale (Real.exp (-(2 * π * L)) / 4) τ i) zero x u v R) z) p
            (areaMeasure {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
                associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}
              (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)))).toReal ≤
            CF * exp (-(κ * R)) := by
  obtain ⟨ha, hsep, -⟩ :=
    associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le (L := L)
      (by linarith) τ
  obtain ⟨CF, hCF⟩ := (
exists_eventually_memLp_and_eLpNorm_inv_sqrt_smul_floerOperator_preglueAffineEnd_le_of_associativity
      ω hL τ i hH hHs hJi hJiq hx hxp hu huF hv hvp hvF hκ hux hdux hvx hdvx p)
  have hxc : Continuous x := continuous_iff_continuousAt.2 fun t ↦ (hx t).continuousAt
  refine ⟨?_,
    exists_eventually_forall_norm_inv_sqrt_smul_fderiv_preglueAffineEnd_apply_le_of_movingEnds ha
      hsep i hx hxp (hu.differentiableOn one_ne_zero) (hv.differentiable one_ne_zero) hvp hκ.le
      huB hvB hux hdux hvx, CF, hCF⟩
  filter_upwards [eventually_ge_atTop 1] with R hR1
  exact (contDiffOn_preglueAffineEnd (n := 0) (ha i) (contDiff_zero.2 hxc) hxp
    (hv.of_le (by norm_num)) hvp hR1 (isWeight_movingEndsWeight _).isOpen
    (ne_add_mul_endCenter_zero_of_mem i) (hu.of_le (by norm_num))).continuousOn

/-- **Gluing a Floer cylinder into an input end of the associativity family, given uniformly
bounded right inverses.** For `L > 2`, let `u` be a `C¹` solution of the Floer equation of the
associativity family `K_τ` on the plane `U` minus the centers `c_j` of the configuration at `τ`,
for structures `J` equal to `J_i(t)` beyond the height `R₁` of the input end `i`, with `u ∘ ψ_i`
converging in `C¹` at the exponential rate `κ > 0` to a one-periodic orbit `x` of `H_i`, and let
`v` be a `C¹` Floer cylinder of the end data, of period one in `t`, converging to `x` at the same
rate as `s → -∞`; let the derivatives of `u` in the cylindrical metric `ρ (ds² + dt²)` and of `v`
be bounded. Let `2 < p < ∞`, and let the data satisfy the bounds of the Newton iteration
`TauCeti.SymplecticForm.exists_mem_range_norm_le_ae_floerConformal_add`. Suppose that for every
large `R` the linearized operator `D_{w_R} : W^{1,p}_0(U) → Lᵖ(U, ρ ds dt)` along the map
`w_R = preglueAffineEnd c_i a_i 0 x u v R` pre-glued at the input end `i` has a right inverse of
norm at most `C₁`. Then for every large `R` there is `ξ ∈ W^{1,p}_0(U)` of norm at most
`C' e^{-κ R}` such that `w_R + ξ` solves the Floer equation of `K_τ` in jet form, read in the
orthonormal frame of the cylindrical metric, almost everywhere on `U`. -/
theorem exists_eventually_exists_norm_le_ae_floerConformal_preglueAffineEnd_add_of_associativity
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
  -- The map `w_R` is continuous, its `t`-derivative in the cylindrical metric is bounded
  -- uniformly in `R`, and its defect is `O(e^{-κ R})`.
  obtain ⟨hw, ⟨B', hB'⟩, ⟨CF, hCF⟩⟩ :=
    eventually_continuousOn_and_exists_le_preglueAffineEnd_of_associativity ω hL τ i hH hHs hJi
      hJiq hx hxp hu huF hv hvp hvF hκ hux hdux hvx hdvx huB hvB p
  exact ω.exists_eventually_exists_norm_le_ae_floerConformal_add (G' := fun _ ↦ G'')
    (hasBoundedGeometry_movingEndsWeight _) (finite_compl_setOf_forall_equivRealProdCLM_symm_ne _)
    hκ hw hB' hp hpt hCF hJc (fun _ ↦ hGc) hJ'c (fun _ ↦ hG'c) hJC hJ hJ'K hJ'L (fun _ ↦ hG)
    (fun _ ↦ hG'K) (fun _ ↦ hG'L) (fun _ ↦ hKs) (fun _ ↦ hKt) hQ

/-- **Gluing a Floer cylinder into an input end of the associativity family gives classical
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
    (ω : SymplecticForm V) {ℓ : ℕ∞} (hℓ : 1 ≤ ℓ) (hL : 4 < L) (τ : ℝ) (i : Fin 3)
    (hH : ∀ j, Periodic (H j) 1) (hHs : ∀ j, ContDiff ℝ (ℓ + 1) (uncurry (H j)))
    (hHout : Periodic Hout 1) (hHouts : ContDiff ℝ (ℓ + 1) (uncurry Hout)) (hG : Periodic G 1)
    (hGs : ContDiff ℝ (ℓ + 1) (uncurry G)) (hG' : Periodic G' 1)
    (hG's : ContDiff ℝ (ℓ + 1) (uncurry G'))
    (hJi : Continuous (uncurry fun t y ↦ (Ji t y).toLinearMap.toContinuousLinearMap))
    (hJiq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 →
      J (movingEndChart (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)
        (associativityScale (Real.exp (-(2 * π * L)) / 4) τ) (some i) ζ) = Ji ζ.2)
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
    ∃ C', ∀ᶠ R in atTop, ∃ w : ℝ × ℝ → V,
      ContDiffOn ℝ ℓ w {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j} ∧
      (∀ z ∈ {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j},
        ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦
            associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z)
            y Complex.I) w z = 0) ∧
      ∀ z, ‖w z - preglueAffineEnd (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i)
        (associativityScale (Real.exp (-(2 * π * L)) / 4) τ i) zero x u v R z‖ ≤
          C' * exp (-(κ * R)) := by
  have hℓ' : ((1 : ℕ∞) : WithTop ℕ∞) ≤ ℓ := by exact_mod_cast hℓ
  have h2 : (2 : ℕ∞) ≤ ℓ + 1 := by
    calc (2 : ℕ∞) = 1 + 1 := by norm_num
      _ ≤ ℓ + 1 := by gcongr
  obtain ⟨ha, -, -⟩ :=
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
  obtain ⟨-, ⟨B', hB'⟩, ⟨CF, hCF⟩⟩ :=
    eventually_continuousOn_and_exists_le_preglueAffineEnd_of_associativity ω (by linarith) τ i
      (hH i) ((hHs i).of_le (WithTop.coe_le_coe.2 h2)) hJi hJiq hx hxp (hu.of_le hℓ') huF
      (hv.of_le hℓ') hvp hvF hκ hux hdux hvx hdvx huB hvB p
  -- The orbit `x` is as regular as the end Hamiltonian, so `w_R` is `C^ℓ` off the centers.
  have hxℓ : ContDiff ℝ ℓ x :=
    (ω.contDiff_of_hasDerivAt_hamiltonianVectorField (hHs i) hx).of_le le_self_add
  refine ω.exists_eventually_exists_floerOperator_eq_zero (G' := fun _ ↦ G'')
    (hasBoundedGeometry_movingEndsWeight _) (finite_compl_setOf_forall_equivRealProdCLM_symm_ne _)
    hℓ hκ ?_ hB' hp hpt hCF hJℓ (fun _ ↦ hKℓ 1) (fun _ ↦ hKℓ Complex.I) hJ'c (fun _ ↦ hG'c) hJC
    hJ hJ'K hJ'L (fun _ ↦ hGd) (fun _ ↦ hG'K) (fun _ ↦ hG'L) (fun _ ↦ hKs) (fun _ ↦ hKt) hQ
  filter_upwards [eventually_ge_atTop 1] with R hR1
  exact contDiffOn_preglueAffineEnd (ha i) hxℓ hxp hv hvp hR1 (isWeight_movingEndsWeight _).isOpen
    (ne_add_mul_endCenter_zero_of_mem i) hu

/-- **Gluing a Floer cylinder into an input end of the associativity family from regular pieces.**
Under the hypotheses of
`exists_eventually_exists_floerOperator_eq_zero_preglueAffineEnd_of_associativity`, with the end
structures `J_i(t)` of class `C¹` and essentially bounded coefficients of the linearized operators
along `u` and `v`, suppose instead of uniformly bounded right inverses along the pre-glued maps
that `u` and `v` are regular: the linearized operators `D_u : W^{1,p}_0(U) → Lᵖ(U, ρ ds dt)` of
the cylindrical metric on the plane `U` minus the centers and `D_v : W^{1,p}(ℝ × S¹) → Lᵖ` have
bounded right inverses. Then for every large `R` there is a map `w`, of class `C^ℓ` on `U`, which
solves the Floer equation of the associativity family `K_τ` at every point of `U` and lies within
`C' e^{-κ R}` of the map `w_R = preglueAffineEnd c_i a_i 0 x u v R` pre-glued at the input end `i`
at every point of the plane. The right inverses along `w_R` are those of
`exists_eventually_exists_rightInverse_floerConformalW1pOperator_preglueAffineEnd_associativity`.
This is the counterpart at an input end of
`exists_eventually_exists_floerOperator_eq_zero_preglueEnd_of_associativity_of_regular`. -/
theorem
exists_eventually_exists_floerOperator_eq_zero_preglueAffineEnd_of_associativity_of_regular
    (ω : SymplecticForm V) {ℓ : ℕ∞} (hℓ : 1 ≤ ℓ) (hL : 4 < L) (τ : ℝ) (i : Fin 3)
    (hH : ∀ j, Periodic (H j) 1) (hHs : ∀ j, ContDiff ℝ (ℓ + 1) (uncurry (H j)))
    (hHout : Periodic Hout 1) (hHouts : ContDiff ℝ (ℓ + 1) (uncurry Hout)) (hG : Periodic G 1)
    (hGs : ContDiff ℝ (ℓ + 1) (uncurry G)) (hG' : Periodic G' 1)
    (hG's : ContDiff ℝ (ℓ + 1) (uncurry G'))
    (hJi : ContDiff ℝ 1 fun p : ℝ × V ↦ (Ji p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJiq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 →
      J (movingEndChart (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)
        (associativityScale (Real.exp (-(2 * π * L)) / 4) τ) (some i) ζ) = Ji ζ.2)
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
    (hvB : ∀ z, ‖fderiv ℝ v z‖ ≤ B) {Bv : ℝ}
    (hvBv : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Ji p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H i p.2) v ζ‖ ≤ Bv)
    (hM : MemLp (ω.floerConformalJetCoeff
        (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦
          associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y Complex.I)
        u) ∞ (volume.restrict {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}))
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
    {Qu : Lp V p (areaMeasure {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}
        (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))) →L[ℝ]
      W1p V {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}
        (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)) p}
    (hQu : (ω.floerConformalW1pOperator {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}
      (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)) p
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦
        associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y Complex.I)
      u).comp Qu = ContinuousLinearMap.id ℝ _)
    {Qv : Lp V p StripSobolev.stripMeasure →L[ℝ] CylinderSobolev.W1p V p}
    (hQv : (ω.floerSobolevOperator p (fun p y ↦ (Ji p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H i p.2) v).comp Qv = ContinuousLinearMap.id ℝ _) :
    ∃ C', ∀ᶠ R in atTop, ∃ w : ℝ × ℝ → V,
      ContDiffOn ℝ ℓ w {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j} ∧
      (∀ z ∈ {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j},
        ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦
            associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z)
            y Complex.I) w z = 0) ∧
      ∀ z, ‖w z - preglueAffineEnd (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i)
        (associativityScale (Real.exp (-(2 * π * L)) / 4) τ i) zero x u v R z‖ ≤
          C' * exp (-(κ * R)) := by
  have hℓ' : ((1 : ℕ∞) : WithTop ℕ∞) ≤ ℓ := by exact_mod_cast hℓ
  have h2 : ((2 : ℕ∞) : WithTop ℕ∞) ≤ ℓ + 1 := by
    have : (2 : ℕ∞) ≤ ℓ + 1 := by
      calc (2 : ℕ∞) = 1 + 1 := by norm_num
        _ ≤ ℓ + 1 := by gcongr
    exact_mod_cast this
  have hU :=
    (isWeight_movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)).isOpen
  obtain ⟨ha, hsep, -⟩ :=
    associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le (L := L)
      (by linarith) τ
  -- Beyond the height `0` of the input end `i` the chart misses the centers, where `u` solves the
  -- Floer equation.
  have hmem {ζ : ℝ × ℝ} (hζ : 0 < ζ.1) :
      movingEndChart (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)
        (associativityScale (Real.exp (-(2 * π * L)) / 4) τ) (some i) ζ ∈
      {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j} := fun j ↦ by
    have h := equivRealProdCLM_symm_movingEndsInputBandChart_chart_ne (ha i) hsep hζ j
    rwa [movingEndsInputBandChart_chart] at h
  -- The regular pieces give uniformly bounded right inverses along the pre-glued maps.
  obtain ⟨C₁, hQ⟩ :=
    exists_eventually_exists_rightInverse_floerConformalW1pOperator_preglueAffineEnd_associativity
      ω hL τ i hH (fun j ↦ (hHs j).of_le h2) hHout (hHouts.of_le h2) hG (hGs.of_le h2) hG'
      (hG's.of_le h2) hJi
      (fun z hz y ↦ (hJℓ.contDiffAt (prod_mem_nhds (hU.mem_nhds hz) univ_mem)).of_le hℓ')
      (R₁ := max R₁ 1) (fun ζ hζ ↦ hJiq ζ ((le_max_left _ _).trans hζ)) hx hxp (hu.of_le hℓ')
      (fun ζ hζ ↦ (ω.floerOperator_eq_zero_iff J _ _ u _).1
        (huF _ (hmem (zero_lt_one.trans_le ((le_max_right _ _).trans hζ)))))
      (hv.of_le hℓ') hvp hvF hvBv hκ hux hdux hvx hdvx hM hp.le hpt hQu hQv
  exact exists_eventually_exists_floerOperator_eq_zero_preglueAffineEnd_of_associativity ω hℓ hL τ
    i hH hHs hHout hHouts hG hGs hG' hG's hJi.continuous hJiq hx hxp hu huF hv hvp hvF hκ hux hdux
    hvx hdvx huB hvB hp hpt hJℓ hJ'c hG'c hJC hJ hJ'K hJ'L hGd hG'K hG'L hKs hKt hQ

end SymplecticForm

end TauCeti

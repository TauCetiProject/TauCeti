/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Associativity
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Pregluing.InputEnd
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Pregluing.Linearization
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Pregluing.W1p
import TauCeti.Algebra.Ring.Periodic

/-!
# Uniformly bounded right inverses along the associativity family pre-glued at an end

The associativity family `K_τ = TauCeti.Floer.associativityPerturbation H Hout G G' L τ` lives on
spheres with three input ends at the moving punctures `c_i = associativityCenter f τ i`, of scales
`a_i = associativityScale f τ i` for the plumbing factor `f = e^{-2πL} / 4`, and an output end at
`∞`, charted by the positive end chart `φ'_∞`. Let `u` solve the Floer equation of `K_τ` on the
output end and converge there to an orbit `x`, and let `v` be a Floer cylinder breaking off there.
Gluing the broken configuration starts from the map `w_R = preglueEnd ∞ x u v R` pre-glued at the
output end (`TauCeti.Floer.preglueEnd`), which is `u` up to the height `R - 1` of the end and the
translate `v(s - 2R, t)` beyond `R + 1`. For long necks the realization `D_{w_R} : W^{1,2}_0 → L²`
of the linearized Floer operator of `K_τ` along `w_R`, on the sphere minus the centers for the
weight `TauCeti.Floer.movingEndsWeight`, is onto when `u` and `v` are regular
(`eventually_surjective_floerConformalSobolevOperator_preglueEnd_of_associativity` in the namespace
`TauCeti.SymplecticForm`).
The Newton iteration that corrects `w_R` to a solution needs more: a right inverse of `D_{w_R}`
whose norm does not depend on `R`.

This file proves that if `D_u` and the linearized operator `D_v` of the end datum along `v` have
bounded right inverses, then so does `D_{w_R}` for every large `R`, with a bound independent of `R`,
on `W^{1,2}`
(`exists_eventually_exists_rightInverse_floerConformalSobolevOperator_preglueEnd_of_associativity`,
in the namespace `TauCeti.SymplecticForm`) and on `W^{1,p}` for `2 ≤ p < ∞`, the Sobolev setting
of the Newton iteration
(`exists_eventually_exists_rightInverse_floerConformalW1pOperator_preglueEnd_of_associativity`).
These are the linear gluing at the output end of a sphere with moving input ends,
`exists_eventually_exists_rightInverse_floerConformalSobolevOperator_preglueEnd_of_movingEnds` and
`exists_eventually_exists_rightInverse_floerConformalW1pOperator_preglueEnd_of_movingEnds` in the
same namespace, applied to the configuration at `τ`:

* the configuration has nonzero scales, disjoint input discs and centers in the disc
  `|w| ≤ 2 exp (2π)`
  (`TauCeti.Floer.associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le`);
* the family is `C²` off the centers (`TauCeti.Floer.contDiffAt_uncurry_associativityPerturbation`);
* beyond the height `2` of the output end it is the pair-of-pants datum whose only nonzero
  Hamiltonian is `Hout`
  (`TauCeti.Floer.associativityPerturbation_eq_pairOfPantsPerturbation_single_inf`), whose end
  Hamiltonian in the positive end chart is `H'(t, y) = -Hout(-t, y)`.

The same holds at each input end `i`, read in the chart `ψ_i = realChart (z ↦ c_i + a_i φ₀(z))`,
along the map `w_R = preglueAffineEnd c_i a_i 0 x u v R` pre-glued there:
`exists_eventually_exists_rightInverse_floerConformalSobolevOperator_preglueAffineEnd_associativity`
in the namespace `TauCeti.SymplecticForm`. It is the linear gluing at an input end of a sphere with
moving input ends,
`exists_eventually_exists_rightInverse_floerConformalSobolevOperator_preglueAffineEnd_of_movingEnds`
in the same namespace, applied to the configuration at `τ`, since beyond the height `2` of the input
end `i` the family reads as `H_i(t) dt`
(`TauCeti.Floer.associativityPerturbation_add_mul_comp_mul_eq_smul_endAngularForm`). The same
holds on `W^{1,p}` for `2 ≤ p < ∞`
(`exists_eventually_exists_rightInverse_floerConformalW1pOperator_preglueAffineEnd_associativity`),
from its counterpart on a sphere with moving input ends,
`exists_eventually_exists_rightInverse_floerConformalW1pOperator_preglueAffineEnd_of_movingEnds`.

The target is a symplectic vector space.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the associativity of the pair-of-pants product through spheres with moving
  input ends, and on gluing Floer cylinders to their ends.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Chapter 10,
  on the uniformly bounded right inverses of glued Cauchy–Riemann operators.
-/

public section

open Set Function Filter MeasureTheory Real TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped ENNReal NNReal

namespace TauCeti.SymplecticForm

open Floer ContinuousLinearMap

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {H : Fin 3 → ℝ → V → ℝ} {Hout G G' : ℝ → V → ℝ} {L : ℝ}

/-- **Uniformly bounded right inverses along the associativity family pre-glued at its output
end.** Let the Hamiltonians `H i`, `Hout`, `G` and `G'` be jointly `C²` of period one, let
`L > 4`, and let `K_τ` be the associativity family at the parameter `τ`, on the sphere minus the
centers `c_i`, with output-end chart `φ'_∞`. Let `J` be `C¹` on the sphere minus the centers
jointly with the target point and equal beyond the height `2` of `φ'_∞` to the `C¹` family
`J_∞(t)`. Let `u` be `C¹` on the sphere minus the centers and solve the Floer equation of `K_τ`
beyond the height `2` of the output end, and let `v` be a `C¹` Floer cylinder for `J_∞(t)` and the
end Hamiltonian `H'(t, y) = -Hout(-t, y)`, of period one in `t`, with bounded coefficients.
Suppose that `u ∘ φ'_∞` converges in `C¹` at the exponential rate `κ > 0` to an orbit `x` of `H'`
as `s → ∞`, and `v` as `s → -∞`, and that the coefficient field of `D_u` is essentially bounded.
If the realizations `D_u : W^{1,2}_0 → L²`, on the sphere minus the centers for the weight
`TauCeti.Floer.movingEndsWeight`, and `D_v : W^{1,2}(ℝ × S¹) → L²` have bounded right inverses,
then there is a constant `C₁` such that for every large gluing parameter `R` the linearized
operator of `K_τ` along `w_R = preglueEnd ∞ x u v R` has a right inverse of norm at most `C₁`. -/
theorem
    exists_eventually_exists_rightInverse_floerConformalSobolevOperator_preglueEnd_of_associativity
    (ω : SymplecticForm V) (hL : 4 < L) (τ : ℝ) (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContDiff ℝ 2 (uncurry (H i))) (hHout : Periodic Hout 1)
    (hHouts : ContDiff ℝ 2 (uncurry Hout)) (hG : Periodic G 1) (hGs : ContDiff ℝ 2 (uncurry G))
    (hG' : Periodic G' 1) (hG's : ContDiff ℝ 2 (uncurry G'))
    {Jout : ℝ → V → AlmostComplexStructure V}
    (hJout : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jout p.1 p.2).toLinearMap.toContinuousLinearMap)
    {J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJ : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i) → ∀ y, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    (hJoutq : ∀ ζ : ℝ × ℝ, 2 < ζ.1 → J (positiveEndChart inf ζ) = Jout ζ.2)
    {x : ℝ → V} (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V}
    (hu : ContDiffOn ℝ 1 u {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i})
    (hFout : ∀ ζ : ℝ × ℝ, 2 < ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (positiveEndChart inf ζ) (u (positiveEndChart inf ζ)))
      (ω.perturbedFDeriv
        (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦
          associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y Complex.I)
        u (positiveEndChart inf ζ) : ℝ × ℝ →ₗ[ℝ] V))
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Jout p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p y ↦ -Hout (-p.2) y) v z = 0)
    {Bv : ℝ}
    (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Jout p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p y ↦ -Hout (-p.2) y) v ζ‖ ≤ Bv)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ positiveEndChart inf) (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ positiveEndChart inf) (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y) (x t))‖ ≤ C * Real.exp (-(κ * s)))
    (hvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y) (x t))‖ ≤ C * Real.exp (κ * s))
    (hM : MemLp (ω.floerConformalJetCoeff
        (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦
          associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y Complex.I)
        u) ∞ (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}))
    {Qu : Lp V 2 (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}) →L[ℝ]
      ConformalSobolev.H1 V {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
        (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))}
    (hQu : (ω.floerConformalSobolevOperator {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
      (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦
        associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y Complex.I)
      u).comp Qu = ContinuousLinearMap.id ℝ _)
    {Qv : Lp V 2 StripSobolev.stripMeasure →L[ℝ] CylinderSobolev.W1p V 2}
    (hQv : (ω.floerSobolevOperator 2 (fun p y ↦ (Jout p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p y ↦ -Hout (-p.2) y) v).comp Qv = ContinuousLinearMap.id ℝ _) :
    ∃ C₁, ∀ᶠ R in atTop, ∃ Q : Lp V 2 (volume.restrict {z : ℝ × ℝ |
        ∀ i, Complex.equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}) →L[ℝ]
        ConformalSobolev.H1 V {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
          (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)),
      (ω.floerConformalSobolevOperator {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
        (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦
          associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦
          associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y Complex.I)
        (preglueEnd inf x u v R)).comp Q = ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁ := by
  obtain ⟨ha, hsep, hout⟩ :=
    associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le (L := L)
      (by linarith) τ
  -- In the positive end chart the end Hamiltonian of the datum with output Hamiltonian `Hout` is
  -- `H'(t, y) = -Hout(-t, y)`, and beyond the height `2` the family is that datum.
  have hE := positiveEndHamiltonian_single_inf Hout
  exact
    exists_eventually_exists_rightInverse_floerConformalSobolevOperator_preglueEnd_of_movingEnds ω
    (H := Pi.single inf Hout) (hHout.piSingle_apply inf) (by simpa using hHouts) hJout ha
    hsep hout (fun z hz ↦ hJ z hz) (T₀ := 3) (by norm_num) (fun ζ hζ ↦ hJoutq ζ (by linarith))
    (fun z hz y ↦ contDiffAt_uncurry_associativityPerturbation hH hHs hHout hHouts hG hGs hG' hG's
      hL hz y 1)
    (fun z hz y ↦ contDiffAt_uncurry_associativityPerturbation hH hHs hHout hHouts hG hGs hG' hG's
      hL hz y Complex.I)
    (fun _ hζ ↦ associativityPerturbation_components_positiveEndChart_inf (by linarith) τ hHout
      (by linarith)) (by simpa only [hE] using hx) hxp hu
    (fun ζ hζ ↦ hFout ζ (by linarith)) hv hvp (by simpa only [hE] using hvF)
    (by simpa only [hE] using hvB) hκ hux' (by simpa only [hE] using hdux') hvx'
    (by simpa only [hE] using hdvx') hM hQu (by simpa only [hE] using hQv)

/-- **Uniformly bounded right inverses on `W^{1,p}` along the associativity family pre-glued at its
output end.** Let `2 ≤ p < ∞`, let the Hamiltonians `H i`, `Hout`, `G` and `G'` be jointly `C²` of
period one, let `L > 4`, and let `K_τ` be the associativity family at the parameter `τ`, on the
sphere minus the centers `c_i`, with output-end chart `φ'_∞`. Let `J` be `C¹` on the sphere minus
the centers jointly with the target point and equal beyond the height `R₁` of `φ'_∞` to the `C¹`
family `J_∞(t)`. Let `u` be `C¹` on the sphere minus the centers and solve the Floer equation of
`K_τ` beyond the height `R₁` of the output end, and let `v` be a `C¹` Floer cylinder for `J_∞(t)`
and the end Hamiltonian `H'(t, y) = -Hout(-t, y)`, of period one in `t`, with bounded
coefficients. Suppose that `u ∘ φ'_∞` converges in `C¹` at the exponential rate `κ > 0` to an orbit
`x` of `H'` as `s → ∞`, and `v` as `s → -∞`, and that the coefficient field of `D_u` is
essentially bounded. If the realizations `D_u : W^{1,p}_0 → Lᵖ(ρ ds dt)`, on the sphere minus the
centers for the weight `ρ = TauCeti.Floer.movingEndsWeight`, and `D_v : W^{1,p}(ℝ × S¹) → Lᵖ` have
bounded right inverses, then there is a constant `C₁` such that for every large gluing parameter
`R` the linearized operator of `K_τ` along `w_R = preglueEnd ∞ x u v R` on `W^{1,p}_0` has a right
inverse of norm at most `C₁`. For `p > 2` these are the right inverses that the gluing theorem
`exists_eventually_exists_floerOperator_eq_zero_preglueEnd_of_associativity` takes as its
hypothesis. -/
theorem
    exists_eventually_exists_rightInverse_floerConformalW1pOperator_preglueEnd_of_associativity
    (ω : SymplecticForm V) (hL : 4 < L) (τ : ℝ) (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContDiff ℝ 2 (uncurry (H i))) (hHout : Periodic Hout 1)
    (hHouts : ContDiff ℝ 2 (uncurry Hout)) (hG : Periodic G 1) (hGs : ContDiff ℝ 2 (uncurry G))
    (hG' : Periodic G' 1) (hG's : ContDiff ℝ 2 (uncurry G'))
    {Jout : ℝ → V → AlmostComplexStructure V}
    (hJout : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jout p.1 p.2).toLinearMap.toContinuousLinearMap)
    {J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJ : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i) → ∀ y, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    {R₁ : ℝ} (hJoutq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart inf ζ) = Jout ζ.2)
    {x : ℝ → V} (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V}
    (hu : ContDiffOn ℝ 1 u {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i})
    (hFout : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (positiveEndChart inf ζ) (u (positiveEndChart inf ζ)))
      (ω.perturbedFDeriv
        (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦
          associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y Complex.I)
        u (positiveEndChart inf ζ) : ℝ × ℝ →ₗ[ℝ] V))
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Jout p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p y ↦ -Hout (-p.2) y) v z = 0)
    {Bv : ℝ}
    (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Jout p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p y ↦ -Hout (-p.2) y) v ζ‖ ≤ Bv)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ positiveEndChart inf) (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ positiveEndChart inf) (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y) (x t))‖ ≤ C * Real.exp (-(κ * s)))
    (hvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y) (x t))‖ ≤ C * Real.exp (κ * s))
    (hM : MemLp (ω.floerConformalJetCoeff
        (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦
          associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y Complex.I)
        u) ∞ (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 ≤ p) (hpt : p ≠ ∞)
    {Qu : Lp V p (ConformalSobolev.areaMeasure {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
        (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))) →L[ℝ]
      ConformalSobolev.W1p V {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
        (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)) p}
    (hQu : (ω.floerConformalW1pOperator {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
      (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)) p
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦
        associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y Complex.I)
      u).comp Qu = ContinuousLinearMap.id ℝ _)
    {Qv : Lp V p StripSobolev.stripMeasure →L[ℝ] CylinderSobolev.W1p V p}
    (hQv : (ω.floerSobolevOperator p (fun p y ↦ (Jout p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p y ↦ -Hout (-p.2) y) v).comp Qv = ContinuousLinearMap.id ℝ _) :
    ∃ C₁, ∀ᶠ R in atTop, ∃ Q : Lp V p (ConformalSobolev.areaMeasure {z : ℝ × ℝ |
        ∀ i, Complex.equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
          (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))) →L[ℝ]
        ConformalSobolev.W1p V {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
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
        (preglueEnd inf x u v R)).comp Q = ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁ := by
  obtain ⟨-, -, hout⟩ :=
    associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le (L := L)
      (by linarith) τ
  have hE := positiveEndHamiltonian_single_inf Hout
  exact exists_eventually_exists_rightInverse_floerConformalW1pOperator_preglueEnd_of_movingEnds
    ω (H := Pi.single inf Hout) (hHout.piSingle_apply inf) (by simpa using hHouts) hJout
    (fun i ↦ by linarith [hout i,
      norm_nonneg (associativityScale (Real.exp (-(2 * π * L)) / 4) τ i)])
    (fun z hz ↦ hJ z hz) (T₀ := max R₁ 3) ((by norm_num : (2 : ℝ) ≤ 3).trans (le_max_right _ _))
    (fun ζ hζ ↦ hJoutq ζ ((le_max_left _ _).trans hζ))
    (fun z hz y ↦ contDiffAt_uncurry_associativityPerturbation hH hHs hHout hHouts hG hGs hG' hG's
      hL hz y 1)
    (fun z hz y ↦ contDiffAt_uncurry_associativityPerturbation hH hHs hHout hHouts hG hGs hG' hG's
      hL hz y Complex.I)
    (fun _ hζ ↦ associativityPerturbation_components_positiveEndChart_inf (by linarith) τ hHout
      ((by norm_num : (2 : ℝ) ≤ 3).trans ((le_max_right _ _).trans hζ)))
    (by simpa only [hE] using hx) hxp hu (fun ζ hζ ↦ hFout ζ ((le_max_left _ _).trans hζ)) hv hvp
    (by simpa only [hE] using hvF) (by simpa only [hE] using hvB) hκ hux'
    (by simpa only [hE] using hdux') hvx' (by simpa only [hE] using hdvx') hM hp hpt hQu
    (by simpa only [hE] using hQv)

/-- **Uniformly bounded right inverses along the associativity family pre-glued at an input end.**
Let the Hamiltonians `H i`, `Hout`, `G` and `G'` be jointly `C²` of period one, let `L > 4`, and
let `K_τ` be the associativity family at the parameter `τ`, on the sphere minus the centers `c_j`,
with the chart `ψ_i` of the input end `i`. Let `J` be `C¹` on the sphere minus the centers jointly
with the target point and equal beyond the height `R₁` of `ψ_i` to the `C¹` family `J_i(t)`. Let `u`
be `C¹` on the sphere minus the centers and solve the Floer equation of `K_τ` beyond the height `R₁`
of the input end, and let `v` be a `C¹` Floer cylinder for `J_i(t)` and `H_i(t)`, of period one in
`t`, with bounded coefficients. Suppose that `u ∘ ψ_i` converges in `C¹` at the exponential rate
`κ > 0` to an orbit `x` of `H_i` as `s → ∞`, and `v` as `s → -∞`, and that the coefficient field of
`D_u` is essentially bounded. If the realizations `D_u : W^{1,2}_0 → L²`, on the sphere minus the
centers for the weight `TauCeti.Floer.movingEndsWeight`, and `D_v : W^{1,2}(ℝ × S¹) → L²` have
bounded right inverses, then there is a constant `C₁` such that for every large gluing parameter
`R` the linearized operator of `K_τ` along `w_R = preglueAffineEnd c_i a_i 0 x u v R` has a right
inverse of norm at most `C₁`. -/
theorem
exists_eventually_exists_rightInverse_floerConformalSobolevOperator_preglueAffineEnd_associativity
    (ω : SymplecticForm V) (hL : 4 < L) (τ : ℝ) (i : Fin 3) (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContDiff ℝ 2 (uncurry (H i))) (hHout : Periodic Hout 1)
    (hHouts : ContDiff ℝ 2 (uncurry Hout)) (hG : Periodic G 1) (hGs : ContDiff ℝ 2 (uncurry G))
    (hG' : Periodic G' 1) (hG's : ContDiff ℝ 2 (uncurry G'))
    {Ji : ℝ → V → AlmostComplexStructure V}
    (hJi : ContDiff ℝ 1 fun p : ℝ × V ↦ (Ji p.1 p.2).toLinearMap.toContinuousLinearMap)
    {J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJ : ∀ z : ℝ × ℝ, (∀ j, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j) → ∀ y, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    {R₁ : ℝ}
    (hJiq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 →
      J (movingEndChart (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)
        (associativityScale (Real.exp (-(2 * π * L)) / 4) τ) (some i) ζ) = Ji ζ.2)
    {x : ℝ → V} (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H i t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V}
    (hu : ContDiffOn ℝ 1 u {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j})
    (hFin : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (movingEndChart (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)
          (associativityScale (Real.exp (-(2 * π * L)) / 4) τ) (some i) ζ)
        (u (movingEndChart (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)
          (associativityScale (Real.exp (-(2 * π * L)) / 4) τ) (some i) ζ)))
      (ω.perturbedFDeriv
        (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦
          associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y Complex.I)
        u (movingEndChart (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)
          (associativityScale (Real.exp (-(2 * π * L)) / 4) τ) (some i) ζ) :
          ℝ × ℝ →ₗ[ℝ] V))
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Ji p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H i p.2) v z = 0)
    {Bv : ℝ}
    (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Ji p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H i p.2) v ζ‖ ≤ Bv)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u (movingEndChart (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)
        (associativityScale (Real.exp (-(2 * π * L)) / 4) τ) (some i) (s, t)) - x t‖ ≤
          C * Real.exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ movingEndChart (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)
          (associativityScale (Real.exp (-(2 * π * L)) / 4) τ) (some i)) (s, t) -
        (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H i t) (x t))‖ ≤
          C * Real.exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H i t) (x t))‖ ≤
        C * Real.exp (κ * s))
    (hM : MemLp (ω.floerConformalJetCoeff
        (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦
          associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y Complex.I)
        u) ∞ (volume.restrict {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}))
    {Qu : Lp V 2 (volume.restrict {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}) →L[ℝ]
      ConformalSobolev.H1 V {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}
        (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))}
    (hQu : (ω.floerConformalSobolevOperator {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}
      (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦
        associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y Complex.I)
      u).comp Qu = ContinuousLinearMap.id ℝ _)
    {Qv : Lp V 2 StripSobolev.stripMeasure →L[ℝ] CylinderSobolev.W1p V 2}
    (hQv : (ω.floerSobolevOperator 2 (fun p y ↦ (Ji p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H i p.2) v).comp Qv = ContinuousLinearMap.id ℝ _) :
    ∃ C₁, ∀ᶠ R in atTop, ∃ Q : Lp V 2 (volume.restrict {z : ℝ × ℝ |
        ∀ j, Complex.equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}) →L[ℝ]
        ConformalSobolev.H1 V {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}
          (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)),
      (ω.floerConformalSobolevOperator {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}
        (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦
          associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦
          associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y Complex.I)
        (preglueAffineEnd (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i)
          (associativityScale (Real.exp (-(2 * π * L)) / 4) τ i) zero x u v R)).comp Q =
        ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁ := by
  obtain ⟨ha, hsep, hout⟩ :=
    associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le (L := L)
      (by linarith) τ
  -- Beyond the height `max R₁ 2` of the input end `i` the family reads as `H_i(t) dt`, with the
  -- structures `J_i(t)`, which have period one, as the chart does.
  have hJip : Periodic Ji 1 := fun t ↦ by
    rw [← hJiq (max R₁ 2, t + 1) (le_max_left _ _), ← hJiq (max R₁ 2, t) (le_max_left _ _),
      movingEndChart_add_one]
  exact
  exists_eventually_exists_rightInverse_floerConformalSobolevOperator_preglueAffineEnd_of_movingEnds
    ω ha hsep hout i (T₀ := max R₁ 2) (by positivity)
    (fun _ y hw ↦ associativityPerturbation_add_mul_comp_mul_eq_smul_endAngularForm (by linarith) τ
      (hH i) ((le_max_right R₁ 2).trans hw) y)
    (hH i) (hHs i) hJi hJip (fun z hz ↦ hJ z hz) (fun ζ hζ ↦ hJiq ζ ((le_max_left _ _).trans hζ))
    (fun z hz y ↦ contDiffAt_uncurry_associativityPerturbation hH hHs hHout hHouts hG hGs hG' hG's
      hL hz y 1)
    (fun z hz y ↦ contDiffAt_uncurry_associativityPerturbation hH hHs hHout hHouts hG hGs hG' hG's
      hL hz y Complex.I)
    hx hxp hu (fun ζ hζ ↦ hFin ζ ((le_max_left _ _).trans hζ)) hv hvp hvF hvB hκ hux hdux hvx hdvx
    hM hQu hQv

/-- **Uniformly bounded right inverses on `W^{1,p}` along the associativity family pre-glued at an
input end.** Let `2 ≤ p < ∞`, and let the Hamiltonians, the structures and the maps `u`, `x` and
`v` be as in the statement on `W^{1,2}` above: `J` equal to the `C¹` family `J_i(t)` beyond the
height `R₁` of the chart `ψ_i` of the input end `i`, `u` solving the Floer equation of `K_τ` there
and converging in `C¹` at an exponential rate to an orbit `x` of `H_i`, and `v` a Floer cylinder
for `J_i(t)` and `H_i(t)` converging to `x` as `s → -∞`. If the realizations
`D_u : W^{1,p}_0 → Lᵖ(ρ ds dt)`, on the sphere minus the centers for the weight
`ρ = TauCeti.Floer.movingEndsWeight`, and `D_v : W^{1,p}(ℝ × S¹) → Lᵖ` have bounded right
inverses, then there is a constant `C₁` such that for every large gluing parameter `R` the
linearized operator of `K_τ` along `w_R = preglueAffineEnd c_i a_i 0 x u v R` on `W^{1,p}_0` has a
right inverse of norm at most `C₁`. For `p > 2` these are the right inverses that the gluing
theorem `exists_eventually_exists_floerOperator_eq_zero_preglueAffineEnd_of_associativity` takes as
its hypothesis. -/
theorem
exists_eventually_exists_rightInverse_floerConformalW1pOperator_preglueAffineEnd_associativity
    (ω : SymplecticForm V) (hL : 4 < L) (τ : ℝ) (i : Fin 3) (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContDiff ℝ 2 (uncurry (H i))) (hHout : Periodic Hout 1)
    (hHouts : ContDiff ℝ 2 (uncurry Hout)) (hG : Periodic G 1) (hGs : ContDiff ℝ 2 (uncurry G))
    (hG' : Periodic G' 1) (hG's : ContDiff ℝ 2 (uncurry G'))
    {Ji : ℝ → V → AlmostComplexStructure V}
    (hJi : ContDiff ℝ 1 fun p : ℝ × V ↦ (Ji p.1 p.2).toLinearMap.toContinuousLinearMap)
    {J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJ : ∀ z : ℝ × ℝ, (∀ j, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j) → ∀ y, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    {R₁ : ℝ}
    (hJiq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 →
      J (movingEndChart (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)
        (associativityScale (Real.exp (-(2 * π * L)) / 4) τ) (some i) ζ) = Ji ζ.2)
    {x : ℝ → V} (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H i t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V}
    (hu : ContDiffOn ℝ 1 u {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j})
    (hFin : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (movingEndChart (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)
          (associativityScale (Real.exp (-(2 * π * L)) / 4) τ) (some i) ζ)
        (u (movingEndChart (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)
          (associativityScale (Real.exp (-(2 * π * L)) / 4) τ) (some i) ζ)))
      (ω.perturbedFDeriv
        (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦
          associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y Complex.I)
        u (movingEndChart (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)
          (associativityScale (Real.exp (-(2 * π * L)) / 4) τ) (some i) ζ) :
          ℝ × ℝ →ₗ[ℝ] V))
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Ji p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H i p.2) v z = 0)
    {Bv : ℝ}
    (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Ji p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H i p.2) v ζ‖ ≤ Bv)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u (movingEndChart (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)
        (associativityScale (Real.exp (-(2 * π * L)) / 4) τ) (some i) (s, t)) - x t‖ ≤
          C * Real.exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ movingEndChart (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)
          (associativityScale (Real.exp (-(2 * π * L)) / 4) τ) (some i)) (s, t) -
        (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H i t) (x t))‖ ≤
          C * Real.exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H i t) (x t))‖ ≤
        C * Real.exp (κ * s))
    (hM : MemLp (ω.floerConformalJetCoeff
        (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦
          associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y Complex.I)
        u) ∞ (volume.restrict {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 ≤ p) (hpt : p ≠ ∞)
    {Qu : Lp V p (ConformalSobolev.areaMeasure {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}
        (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))) →L[ℝ]
      ConformalSobolev.W1p V {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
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
    ∃ C₁, ∀ᶠ R in atTop, ∃ Q : Lp V p (ConformalSobolev.areaMeasure {z : ℝ × ℝ |
        ∀ j, Complex.equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}
          (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))) →L[ℝ]
        ConformalSobolev.W1p V {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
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
        ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁ := by
  obtain ⟨ha, hsep, hout⟩ :=
    associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le (L := L)
      (by linarith) τ
  -- Beyond the height `max R₁ 2` of the input end `i` the family reads as `H_i(t) dt`, with the
  -- structures `J_i(t)`, which have period one, as the chart does.
  have hJip : Periodic Ji 1 := fun t ↦ by
    rw [← hJiq (max R₁ 2, t + 1) (le_max_left _ _), ← hJiq (max R₁ 2, t) (le_max_left _ _),
      movingEndChart_add_one]
  exact
  exists_eventually_exists_rightInverse_floerConformalW1pOperator_preglueAffineEnd_of_movingEnds
    ω ha hsep hout i (T₀ := max R₁ 2) (by positivity)
    (fun _ y hw ↦ associativityPerturbation_add_mul_comp_mul_eq_smul_endAngularForm (by linarith) τ
      (hH i) ((le_max_right R₁ 2).trans hw) y)
    (hH i) (hHs i) hJi hJip (fun z hz ↦ hJ z hz) (fun ζ hζ ↦ hJiq ζ ((le_max_left _ _).trans hζ))
    (fun z hz y ↦ contDiffAt_uncurry_associativityPerturbation hH hHs hHout hHouts hG hGs hG' hG's
      hL hz y 1)
    (fun z hz y ↦ contDiffAt_uncurry_associativityPerturbation hH hHs hHout hHouts hG hGs hG' hG's
      hL hz y Complex.I)
    hx hxp hu (fun ζ hζ ↦ hFin ζ ((le_max_left _ _).trans hζ)) hv hvp hvF hvB hκ hux hdux hvx hdvx
    hM hp hpt hQu hQv

end TauCeti.SymplecticForm

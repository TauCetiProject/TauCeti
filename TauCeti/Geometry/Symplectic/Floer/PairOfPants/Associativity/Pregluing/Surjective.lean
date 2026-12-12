/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Associativity.Pregluing.ClosedRange
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Associativity.Pregluing.Cokernel

/-!
# The linearized operator along the associativity family pre-glued at an end is onto

The associativity family `K_τ = TauCeti.Floer.associativityPerturbation H Hout G G' L τ` lives on
spheres with three input ends at the moving punctures `c_i = associativityCenter f τ i`, of scales
`a_i = associativityScale f τ i` for the plumbing factor `f = e^{-2πL} / 4`, and an output end at
`∞`. Its input ends are charted by `ψ_i = realChart (z ↦ c_i + a_i φ₀(z))` and its output end by the
positive end chart `φ'_∞`. Let `u` solve the Floer equation of `K_τ` on the ends and converge
there to orbits, and let `v` be a Floer cylinder breaking off one end at the orbit `x`. Gluing the
broken configuration starts from the map `w_R` pre-glued at that end:
`TauCeti.Floer.preglueEnd ∞ x u v R` at the output end and
`TauCeti.Floer.preglueAffineEnd c_i a_i 0 x u v R` at the input end `i`. The Newton iteration that
corrects `w_R` to a solution needs the realization `D_{w_R} : W^{1,2}_0 → L²` of the linearized
Floer operator of `K_τ` along `w_R` on the sphere minus the centers, for the weight
`TauCeti.Floer.movingEndsWeight`, to be onto. This file proves that it is, for long necks, when
`u` and `v` are regular and the end orbits of `w_R` are nondegenerate.

The cokernel of `D_{w_R}` vanishes for long necks wherever its coefficient field is essentially
bounded, when the formal adjoints along `u` and `v` satisfy injectivity estimates
(`eventually_orthogonal_range_floerConformalSobolevOperator_preglueEnd_eq_bot_of_associativity`
and its `preglueAffineEnd` form). The coefficient field is bounded and the range closed by
`memLp_floerConformalJetCoeff_preglueEnd_of_associativity` and
`isClosed_range_floerConformalSobolevOperator_preglueEnd_of_associativity` (and their
`preglueAffineEnd` forms), so `D_{w_R}` is onto for every large `R`.

## Main results

In the namespace `TauCeti.SymplecticForm`, the linearized operator along the associativity family
pre-glued at its output end, respectively at the input end `i`, is onto for long necks:

`eventually_surjective_floerConformalSobolevOperator_preglueEnd_of_associativity`,
`eventually_surjective_floerConformalSobolevOperator_preglueAffineEnd_of_associativity`

The target is a symplectic vector space. A bound on the norm of a right inverse of `D_{w_R}` that
is uniform in `R`, which the Newton iteration needs, is not treated here.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the associativity of the pair-of-pants product through spheres with moving
  input ends, and on gluing Floer cylinders to their ends.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Chapter 10,
  on the linearized operator along a pre-glued curve and its surjectivity.
-/

public section

open Filter Set Function MeasureTheory Real TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped ENNReal NNReal Manifold Topology
open TauCeti.Complex (realChart)

namespace TauCeti.SymplecticForm

open Floer

section Surjective

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {H : Fin 3 → ℝ → V → ℝ} {Hout G G' : ℝ → V → ℝ} {L : ℝ}

/-- **The linearized operator along the associativity family pre-glued at its output end is onto
for long necks.** Let the Hamiltonians `H i`, `Hout`, `G` and `G'` be jointly `C⁴` of period one,
let `L > 4`, and let `K_τ` be the associativity family at the parameter `τ`, on the sphere minus
the centers `c_i`, with input-end charts `ψ_i = realChart (z ↦ c_i + a_i φ₀(z))` and output-end
chart `φ'_∞`. Let `J` be `C³` and compatible with `ω` on the sphere minus the centers, jointly with
the target point, equal beyond the height `2` of `ψ_i` to the `C¹` family `J_e,i(t)` and beyond the
height `2` of `φ'_∞` to the `C²` family `J_∞(t)`. Let the Hamiltonians `H_i` and the end Hamiltonian
`H'(t, y) = -Hout(-t, y)` of the output end have globally Lipschitz suspended vector fields. Let
`u` be `C³` on the sphere minus the centers and solve the Floer equation of `K_τ` beyond the height
`2` of every end, with loops converging on the input ends to orbits `x_i` of `H_i` starting at
nondegenerate fixed points and slice defects tending to zero there, and converging in `C¹` at the
exponential rate `κ > 0` to an orbit `x` of `H'` along the output end. Let `v` be a `C³` Floer
cylinder for `J_∞(t)` and `H'(t) dt`, of period one in `t`, converging in `C¹` at the rate `κ` to
`x` as `s → -∞`, and with loops converging to a nondegenerate orbit `y` of `H'` as `s → ∞` with
slice defects tending to zero. Suppose that the formal adjoints `D^*_u` and `D^*_v` satisfy the
injectivity estimates of
`eventually_orthogonal_range_floerConformalSobolevOperator_preglueEnd_eq_bot_of_associativity`.
Then for every large gluing parameter `R` the realization `D_{w_R} : W^{1,2}_0 → L²` of the
linearized Floer operator of `K_τ` along `w_R = preglueEnd ∞ x u v R`, on the sphere minus the
centers for the weight `TauCeti.Floer.movingEndsWeight`, is onto. -/
theorem eventually_surjective_floerConformalSobolevOperator_preglueEnd_of_associativity
    (ω : SymplecticForm V) (hL : 4 < L) (τ : ℝ) (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContDiff ℝ 4 (uncurry (H i))) (hHout : Periodic Hout 1)
    (hHouts : ContDiff ℝ 4 (uncurry Hout)) (hG : Periodic G 1) (hGs : ContDiff ℝ 4 (uncurry G))
    (hG' : Periodic G' 1) (hG's : ContDiff ℝ 4 (uncurry G')) {Λ : Fin 3 → ℝ≥0}
    (hX : ∀ i, LipschitzWith (Λ i) (ω.timeDependentHamiltonianSuspension (H i)))
    {xin : Fin 3 → ℝ → V}
    (hxin : ∀ i t, HasDerivAt (xin i) (ω.hamiltonianVectorField (H i t) (xin i t)) t)
    (hnd : ∀ i, IsNondegenerateFixedPt 𝓘(ℝ, V)
      (ω.timeDependentHamiltonianFlow (H i) (hX i) 0 1) (xin i 0))
    {Je : Fin 3 → ℝ → V → AlmostComplexStructure V}
    (hJe : ∀ i, ContDiff ℝ 1 fun p : ℝ × V ↦ (Je i p.1 p.2).toLinearMap.toContinuousLinearMap)
    {Λout : ℝ≥0}
    (hXout : LipschitzWith Λout (ω.timeDependentHamiltonianSuspension fun t y ↦ -Hout (-t) y))
    {Jout : ℝ → V → AlmostComplexStructure V}
    (hJout : ContDiff ℝ 2 fun p : ℝ × V ↦ (Jout p.1 p.2).toLinearMap.toContinuousLinearMap)
    {J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJ : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i) → ∀ y, ContDiffAt ℝ 3
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    (hJc : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i) → ∀ y, ω.Compatible (J z y))
    (hJeq : ∀ i (ζ : ℝ × ℝ), 2 < ζ.1 →
      J (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z) ζ) =
        Je i ζ.2)
    (hJoutq : ∀ ζ : ℝ × ℝ, 2 < ζ.1 → J (positiveEndChart inf ζ) = Jout ζ.2)
    {x : ℝ → V} (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V}
    (hu : ContDiffOn ℝ 3 u {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i})
    (hF : ∀ i (ζ : ℝ × ℝ), 2 < ζ.1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
            associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z) ζ)
          (u (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
            associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z) ζ)))
        (ω.perturbedFDeriv
          (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y
            1)
          (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y
            Complex.I) u
          (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
            associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z) ζ) :
          ℝ × ℝ →ₗ[ℝ] V))
    (hFout : ∀ ζ : ℝ × ℝ, 2 < ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (positiveEndChart inf ζ) (u (positiveEndChart inf ζ)))
      (ω.perturbedFDeriv
        (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦
          associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y Complex.I)
        u (positiveEndChart inf ζ) : ℝ × ℝ →ₗ[ℝ] V))
    (hux : ∀ i, TendstoUniformlyOn
      (fun s t ↦ u (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z) (s, t)))
      (xin i) atTop (Icc 0 1))
    (hδ : ∀ i, TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (H i t))
      (u ∘ realChart fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z) (s, t))
      0 atTop (Icc 0 1))
    (hv : ContDiff ℝ 3 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Jout p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p y ↦ -Hout (-p.2) y) v z = 0)
    {y : ℝ → V} (hy : ∀ t, HasDerivAt y (ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y) (y t)) t)
    (hndy : IsNondegenerateFixedPt 𝓘(ℝ, V)
      (ω.timeDependentHamiltonianFlow (fun t y ↦ -Hout (-t) y) hXout 0 1) (y 0))
    (hvy : TendstoUniformlyOn (fun s t ↦ v (s, t)) y atTop (Icc 0 1))
    (hδv : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField fun y ↦ -Hout (-t) y) v (s, t)) 0 atTop (Icc 0 1))
    {C κ : ℝ} (hκ : 0 < κ)
    (hux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u (positiveEndChart inf (s, t)) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ positiveEndChart inf) (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
          (ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y) (x t))‖ ≤
        C * Real.exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
          (ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y) (x t))‖ ≤
        C * Real.exp (κ * s))
    {T C₀ Cv : ℝ} (hT : 1 ≤ T) (hC₀ : 0 ≤ C₀) (hCv : 0 ≤ Cv)
    (hest : ∀ ⦃η : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiff ℝ 2 η → HasCompactSupport η →
      tsupport η ⊆ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i} →
      adjointEnergy (movingEndChart (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)
          (associativityScale (Real.exp (-(2 * π * L)) / 4) τ))
        (Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation
          (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)
          (associativityScale (Real.exp (-(2 * π * L)) / 4) τ) T)
        (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) u T η ≤
      C₀ * ∫ z, (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ) z)⁻¹ *
        ‖ω.floerLinearizationAdjoint (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦
            associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y
            Complex.I) u η z‖ ^ 2)
    (hestv : ∀ ⦃η : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiff ℝ 2 η → (∀ s t, η (s, t + 1) = η (s, t)) →
      ∀ ⦃a b : ℝ⦄, a ≤ b → (∀ s t, s ∉ Ioo a b → η (s, t) = 0) →
        ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, (‖fderiv ℝ η z stdComplexLineReal‖ ^ 2 +
            ‖fderiv ℝ η z stdComplexLineImag‖ ^ 2 + ‖η z‖ ^ 2) ≤
          Cv * ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, ‖ω.floerLinearizationAdjoint
            (fun p y ↦ (Jout p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
            (fun p y ↦ -Hout (-p.2) y) v η z‖ ^ 2) :
    ∀ᶠ R in atTop, Surjective (ω.floerConformalSobolevOperator {z : ℝ × ℝ | ∀ i,
        Complex.equivRealProdCLM.symm z ≠ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
      (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦
        associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y Complex.I)
      (preglueEnd inf x u v R)) := by
  have hHe : ContDiff ℝ 1 (uncurry fun t y ↦ -Hout (-t) y) :=
    (hHouts.comp ((contDiff_neg.comp contDiff_fst).prodMk contDiff_snd)).neg.of_le (by norm_num)
  have hx₁ : ContDiff ℝ 1 x := ω.contDiff_one_of_hasDerivAt_hamiltonianVectorField hHe hx
  have hxin₀ (i : Fin 3) : ContinuousOn (xin i) (Icc 0 1) :=
    (continuous_iff_continuousAt.2 fun t ↦ (hxin i t).continuousAt).continuousOn
  have hy₀ : ContinuousOn y (Icc 0 1) :=
    (continuous_iff_continuousAt.2 fun t ↦ (hy t).continuousAt).continuousOn
  -- The cokernel of `D_{w_R}` vanishes for long necks wherever its coefficient field is bounded.
  have hcok :=
    eventually_orthogonal_range_floerConformalSobolevOperator_preglueEnd_eq_bot_of_associativity
    ω hL τ hH hHs hHout hHouts hG hGs hG' hG's hJ hJout hJoutq hx hxp hu hFout hv hvp hvF hκ hux'
    hdux' hvx hdvx hT hC₀ hCv hest hestv
  filter_upwards [hcok, eventually_gt_atTop 2] with R hR hR2
  -- The coefficient field of `D_{w_R}` is essentially bounded and its range is closed.
  have hM := ω.memLp_floerConformalJetCoeff_preglueEnd_of_associativity hL τ hH
    (fun i ↦ (hHs i).of_le (by norm_num)) hHout (hHouts.of_le (by norm_num)) hG
    (hGs.of_le (by norm_num)) hG' (hG's.of_le (by norm_num)) hxin₀ hJe
    (hJout.of_le one_le_two) (fun z hz y ↦ (hJ z hz y).of_le (by norm_num)) hJeq hJoutq hx₁ hxp
    (hu.of_le (by norm_num)) hF hux hδ (hv.of_le (by norm_num)) hvp hvF hy₀ hvy hδv hR2
  have hcl := ω.isClosed_range_floerConformalSobolevOperator_preglueEnd_of_associativity hL τ hH
    (fun i ↦ (hHs i).of_le (by norm_num)) hHout (hHouts.of_le (by norm_num)) hG
    (hGs.of_le (by norm_num)) hG' (hG's.of_le (by norm_num)) hX hxin hnd hJe hXout
    (hJout.of_le one_le_two) (fun z hz y ↦ (hJ z hz y).of_le (by norm_num)) hJc hJeq hJoutq hx₁
    hxp (hu.of_le (by norm_num)) hF hux hδ (hv.of_le (by norm_num)) hvp hvF hy hndy hvy hδv hR2
  have := hcl.completeSpace_coe
  exact LinearMap.range_eq_top.1 (Submodule.orthogonal_eq_bot_iff.1 (hR hM))

/-- **The linearized operator along the associativity family pre-glued at an input end is onto for
long necks.** Let the Hamiltonians `H j`, `Hout`, `G` and `G'` be jointly `C⁴` of period one, let
`L > 4`, and let `K_τ` be the associativity family at the parameter `τ`, on the sphere minus the
centers `c_j`, with input-end charts `ψ_j = realChart (z ↦ c_j + a_j φ₀(z))` and output-end chart
`φ'_∞`. Let `J` be `C³` and compatible with `ω` on the sphere minus the centers, jointly with the
target point, equal beyond the height `2` of `ψ_j` to the `C¹` family `J_e,j(t)`, which is `C²` for
`j = i`, and beyond the height `2` of `φ'_∞` to the `C¹` family `J_∞(t)`. Let the Hamiltonians `H_j`
and the end Hamiltonian `H'(t, y) = -Hout(-t, y)` of the output end have globally Lipschitz
suspended vector fields. Let `u` be `C³` on the sphere minus the centers and solve the Floer
equation of `K_τ` beyond the height `2` of every end, with loops converging on the other input ends
to orbits `x_j` of `H_j` and on the output end to an orbit of `H'`, all starting at nondegenerate
fixed points, with slice defects tending to zero there, and converging in `C¹` at the exponential
rate `κ > 0` to an orbit `x_i` of `H_i` along the end `i`. Let `v` be a `C³` Floer cylinder for
`J_e,i(t)` and `H_i(t) dt`, of period one in `t`, converging in `C¹` at the rate `κ` to `x_i` as
`s → -∞`, and with loops converging to a nondegenerate orbit `y` of `H_i` as `s → ∞` with slice
defects tending to zero. Suppose that the formal adjoints `D^*_u` and `D^*_v` satisfy the
injectivity estimates of
`eventually_orthogonal_range_floerConformalSobolevOperator_preglueAffineEnd_eq_bot_of_associativity`
(the vanishing of the cokernel at an input end). Then for every large gluing parameter `R` the
realization `D_{w_R} : W^{1,2}_0 → L²` of the linearized Floer operator of `K_τ` along
`w_R = preglueAffineEnd c_i a_i 0 x_i u v R`, on the sphere minus the centers for the weight
`TauCeti.Floer.movingEndsWeight`, is onto. -/
theorem eventually_surjective_floerConformalSobolevOperator_preglueAffineEnd_of_associativity
    (ω : SymplecticForm V) (hL : 4 < L) (τ : ℝ) (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContDiff ℝ 4 (uncurry (H i))) (hHout : Periodic Hout 1)
    (hHouts : ContDiff ℝ 4 (uncurry Hout)) (hG : Periodic G 1) (hGs : ContDiff ℝ 4 (uncurry G))
    (hG' : Periodic G' 1) (hG's : ContDiff ℝ 4 (uncurry G')) (i : Fin 3) {Λ : Fin 3 → ℝ≥0}
    (hX : ∀ i, LipschitzWith (Λ i) (ω.timeDependentHamiltonianSuspension (H i)))
    {xin : Fin 3 → ℝ → V}
    (hxin : ∀ j t, HasDerivAt (xin j) (ω.hamiltonianVectorField (H j t) (xin j t)) t)
    (hxp : Periodic (xin i) 1)
    (hnd : ∀ j, j ≠ i → IsNondegenerateFixedPt 𝓘(ℝ, V)
      (ω.timeDependentHamiltonianFlow (H j) (hX j) 0 1) (xin j 0))
    {Λout : ℝ≥0}
    (hXout : LipschitzWith Λout (ω.timeDependentHamiltonianSuspension fun t y ↦ -Hout (-t) y))
    {xout : ℝ → V}
    (hxout : ∀ t, HasDerivAt xout (ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y) (xout t)) t)
    (hndout : IsNondegenerateFixedPt 𝓘(ℝ, V)
      (ω.timeDependentHamiltonianFlow (fun t y ↦ -Hout (-t) y) hXout 0 1) (xout 0))
    {Je : Fin 3 → ℝ → V → AlmostComplexStructure V}
    (hJe : ∀ j, ContDiff ℝ 1 fun p : ℝ × V ↦ (Je j p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJei : ContDiff ℝ 2 fun p : ℝ × V ↦ (Je i p.1 p.2).toLinearMap.toContinuousLinearMap)
    {Jout : ℝ → V → AlmostComplexStructure V}
    (hJout : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jout p.1 p.2).toLinearMap.toContinuousLinearMap)
    {J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJ : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i) → ∀ y, ContDiffAt ℝ 3
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    (hJc : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i) → ∀ y, ω.Compatible (J z y))
    (hJeq : ∀ j (ζ : ℝ × ℝ), 2 < ζ.1 →
      J (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ j * zero.cylindricalEndLift z) ζ) =
        Je j ζ.2)
    (hJoutq : ∀ ζ : ℝ × ℝ, 2 < ζ.1 → J (positiveEndChart inf ζ) = Jout ζ.2) {u v : ℝ × ℝ → V}
    (hu : ContDiffOn ℝ 3 u {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i})
    (hF : ∀ j (ζ : ℝ × ℝ), 2 < ζ.1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j +
            associativityScale (Real.exp (-(2 * π * L)) / 4) τ j * zero.cylindricalEndLift z) ζ)
          (u (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j +
            associativityScale (Real.exp (-(2 * π * L)) / 4) τ j * zero.cylindricalEndLift z) ζ)))
        (ω.perturbedFDeriv
          (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y
            1)
          (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y
            Complex.I) u
          (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j +
            associativityScale (Real.exp (-(2 * π * L)) / 4) τ j * zero.cylindricalEndLift z) ζ) :
          ℝ × ℝ →ₗ[ℝ] V))
    (hFout : ∀ ζ : ℝ × ℝ, 2 < ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (positiveEndChart inf ζ) (u (positiveEndChart inf ζ)))
      (ω.perturbedFDeriv
        (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦
          associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y Complex.I)
        u (positiveEndChart inf ζ) : ℝ × ℝ →ₗ[ℝ] V))
    (hux : ∀ j, j ≠ i → TendstoUniformlyOn
      (fun s t ↦ u (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ j * zero.cylindricalEndLift z) (s, t)))
      (xin j) atTop (Icc 0 1))
    (hδ : ∀ j, j ≠ i → TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (H j t))
      (u ∘ realChart fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ j * zero.cylindricalEndLift z) (s, t))
      0 atTop (Icc 0 1))
    (huxout : TendstoUniformlyOn (fun s t ↦ u (positiveEndChart inf (s, t))) xout atTop
      (Icc 0 1))
    (hδout : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField fun y ↦ -Hout (-t) y) (u ∘ positiveEndChart inf) (s, t))
      0 atTop (Icc 0 1))
    (hv : ContDiff ℝ 3 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je i p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H i p.2) v z = 0)
    {y : ℝ → V} (hy : ∀ t, HasDerivAt y (ω.hamiltonianVectorField (H i t) (y t)) t)
    (hndy : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow (H i) (hX i) 0 1) (y 0))
    (hvy : TendstoUniformlyOn (fun s t ↦ v (s, t)) y atTop (Icc 0 1))
    (hδv : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (H i t)) v (s, t)) 0 atTop (Icc 0 1))
    {C κ : ℝ} (hκ : 0 < κ)
    (hux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
          associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z)
          (s, t)) - xin i t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ realChart fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
          associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z)
          (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H i t) (xin i t))‖ ≤
        C * Real.exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - xin i t‖ ≤ C * Real.exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H i t) (xin i t))‖ ≤
        C * Real.exp (κ * s))
    {T C₀ Cv : ℝ} (hT : 1 ≤ T) (hC₀ : 0 ≤ C₀) (hCv : 0 ≤ Cv)
    (hest : ∀ ⦃η : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiff ℝ 2 η → HasCompactSupport η →
      tsupport η ⊆ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i} →
      adjointEnergy (movingEndChart (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)
          (associativityScale (Real.exp (-(2 * π * L)) / 4) τ))
        (Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation
          (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)
          (associativityScale (Real.exp (-(2 * π * L)) / 4) τ) T)
        (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) u T η ≤
      C₀ * ∫ z, (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ) z)⁻¹ *
        ‖ω.floerLinearizationAdjoint (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦
            associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y
            Complex.I) u η z‖ ^ 2)
    (hestv : ∀ ⦃η : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiff ℝ 2 η → (∀ s t, η (s, t + 1) = η (s, t)) →
      ∀ ⦃a b : ℝ⦄, a ≤ b → (∀ s t, s ∉ Ioo a b → η (s, t) = 0) →
        ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, (‖fderiv ℝ η z stdComplexLineReal‖ ^ 2 +
            ‖fderiv ℝ η z stdComplexLineImag‖ ^ 2 + ‖η z‖ ^ 2) ≤
          Cv * ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, ‖ω.floerLinearizationAdjoint
            (fun p y ↦ (Je i p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
            (fun p ↦ H i p.2) v η z‖ ^ 2) :
    ∀ᶠ R in atTop, Surjective (ω.floerConformalSobolevOperator {z : ℝ × ℝ | ∀ i,
        Complex.equivRealProdCLM.symm z ≠ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
      (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦
        associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y Complex.I)
      (preglueAffineEnd (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i)
        (associativityScale (Real.exp (-(2 * π * L)) / 4) τ i) zero (xin i) u v R)) := by
  have hx₁ : ContDiff ℝ 1 (xin i) := ω.contDiff_one_of_hasDerivAt_hamiltonianVectorField
    ((hHs i).of_le (by norm_num)) (hxin i)
  have hxin₀ (j : Fin 3) (_ : j ≠ i) : ContinuousOn (xin j) (Icc 0 1) :=
    (continuous_iff_continuousAt.2 fun t ↦ (hxin j t).continuousAt).continuousOn
  have hxout₀ : ContinuousOn xout (Icc 0 1) :=
    (continuous_iff_continuousAt.2 fun t ↦ (hxout t).continuousAt).continuousOn
  have hy₀ : ContinuousOn y (Icc 0 1) :=
    (continuous_iff_continuousAt.2 fun t ↦ (hy t).continuousAt).continuousOn
  -- The cokernel of `D_{w_R}` vanishes for long necks wherever its coefficient field is bounded.
  have hcok :=
  eventually_orthogonal_range_floerConformalSobolevOperator_preglueAffineEnd_eq_bot_of_associativity
    ω hL τ hH hHs hHout hHouts hG hGs hG' hG's i hJ hJei (hJeq i) (hxin i) hxp hu (hF i) hv hvp
    hvF hκ hux' hdux' hvx hdvx hT hC₀ hCv hest hestv
  filter_upwards [hcok, eventually_gt_atTop 2] with R hR hR2
  -- The coefficient field of `D_{w_R}` is essentially bounded and its range is closed.
  have hM := ω.memLp_floerConformalJetCoeff_preglueAffineEnd_of_associativity hL τ hH
    (fun i ↦ (hHs i).of_le (by norm_num)) hHout (hHouts.of_le (by norm_num)) hG
    (hGs.of_le (by norm_num)) hG' (hG's.of_le (by norm_num)) i hxin₀ hx₁ hxp hxout₀
    hJe hJout (fun z hz y ↦ (hJ z hz y).of_le (by norm_num)) hJeq
    hJoutq (hu.of_le (by norm_num)) (fun j _ ↦ hF j) hFout hux hδ huxout hδout
    (hv.of_le (by norm_num)) hvp hvF hy₀ hvy hδv hR2
  have hcl := ω.isClosed_range_floerConformalSobolevOperator_preglueAffineEnd_of_associativity hL τ
    hH (fun i ↦ (hHs i).of_le (by norm_num)) hHout (hHouts.of_le (by norm_num)) hG
    (hGs.of_le (by norm_num)) hG' (hG's.of_le (by norm_num)) i hX (fun j _ ↦ hxin j) hx₁ hxp hnd
    hXout hxout hndout hJe hJout (fun z hz y ↦ (hJ z hz y).of_le (by norm_num)) hJc
    hJeq hJoutq (hu.of_le (by norm_num)) (fun j _ ↦ hF j) hFout hux hδ huxout hδout
    (hv.of_le (by norm_num)) hvp hvF hy hndy hvy hδv hR2
  have := hcl.completeSpace_coe
  exact LinearMap.range_eq_top.1 (Submodule.orthogonal_eq_bot_iff.1 (hR hM))

end Surjective

end TauCeti.SymplecticForm

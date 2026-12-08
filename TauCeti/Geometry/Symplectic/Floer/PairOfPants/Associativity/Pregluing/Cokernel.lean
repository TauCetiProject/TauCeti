/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Associativity.Pregluing.Adjoint
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Fredholm
import TauCeti.Analysis.Complex.RealChart
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Output
import TauCeti.Geometry.Symplectic.Hamiltonian.Variation

/-!
# The cokernel along the associativity family pre-glued at an end

The associativity family `K_τ = TauCeti.Floer.associativityPerturbation H Hout G G' L τ` lives on
spheres with three input ends at the moving punctures `c_i = associativityCenter f τ i`, of scales
`a_i = associativityScale f τ i` for the plumbing factor `f = e^{-2πL} / 4`, and an output end at
`∞`. Let `u` solve the Floer equation of `K_τ`, converging along an end to an orbit `x`, and let
`v` be a Floer cylinder breaking off there. Gluing the broken configuration starts from the map
`w_R` pre-glued at that end: `TauCeti.Floer.preglueEnd ∞ x u v R` at the output end,
`TauCeti.Floer.preglueAffineEnd c_i a_i 0 x u v R` at the input end `i`. It is `u` up to the height
`R - 1` of the end and the translate of `v` beyond `R + 1`.

If `u` and `v` are regular in the sense that the formal adjoints `D^*_u` and `D^*_v` satisfy
injectivity estimates, the formal adjoint along `w_R` satisfies an injectivity estimate whose
constant does not depend on `R`
(`eventually_adjointEnergy_le_floerLinearizationAdjoint_associativityPerturbation_preglueEnd` in
the namespace `TauCeti.SymplecticForm` at the output end, and its `preglueAffineEnd` form at an
input end). This file draws the
consequence for the realization `D_{w_R} : W^{1,2}_0 → L²` of the linearized Floer operator of
`K_τ` along `w_R` on the sphere minus the centers `c_i`, for the weight
`TauCeti.Floer.movingEndsWeight`: for every large `R` at which its coefficient field is essentially
bounded, the orthogonal complement of its range is zero. So the cokernel of the linearized operator
along the pre-glued map vanishes for long necks: the range of `D_{w_R}` is dense, and `D_{w_R}` is
onto whenever its range is closed. This is the linear surjectivity on which gluing a Floer cylinder
to an end of the associativity family rests.

The proof applies the vanishing of the cokernel under an injectivity estimate on a sphere with
moving input ends,
`TauCeti.SymplecticForm.orthogonal_range_floerConformalSobolevOperator_movingEnds_eq_bot`, to
`w_R`, which is `C³` on the sphere minus the centers when `u`, `v` and the orbit `x` are
(`TauCeti.Floer.contDiffOn_preglueAffineEnd`, `TauCeti.Floer.contDiffOn_preglueAffineEnd_inf`).
The configurations of the associativity path satisfy the separation hypotheses of that criterion
(`TauCeti.Floer.associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le`).

## Main results

In the namespace `TauCeti.SymplecticForm`, the cokernel along the associativity family pre-glued
at its output end, respectively at the input end `i`, vanishes for long necks:

`eventually_orthogonal_range_floerConformalSobolevOperator_preglueEnd_eq_bot_of_associativity`,
`eventually_orthogonal_range_floerConformalSobolevOperator_preglueAffineEnd_eq_bot_of_associativity`

The target is a symplectic vector space. A bound on the norm of a right inverse of `D_{w_R}` that
is uniform in `R`, which the Newton iteration needs, is not treated here.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the associativity of the pair-of-pants product through spheres with moving
  input ends, and on gluing Floer cylinders to their ends.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Chapter 10,
  on the linearized operator along a pre-glued curve.
-/

public section

open Filter Set Function MeasureTheory Real TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped ENNReal
open TauCeti.Complex (realChart equivRealProdCLM_symm_realChart)

namespace TauCeti.SymplecticForm

open Floer

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {H : Fin 3 → ℝ → V → ℝ} {Hout G G' : ℝ → V → ℝ} {L : ℝ}

/-- **The cokernel along the associativity family pre-glued at its output end vanishes for long
necks.** Let the Hamiltonians `H i`, `Hout`, `G` and `G'` be jointly `C⁴` of period one, let
`L > 4`, and let `K_τ` be the associativity family at a parameter `τ`, on the sphere minus the
centers `c_i` of the associativity path. Let `J` be a family of almost complex structures, `C³` on
the sphere minus the centers jointly with the target point, which far out on the output end, beyond
the height `2` of the positive end chart `φ'_∞`, is a `C²` family of structures `J_∞(t)`. Let `x` be
a one-periodic orbit of the Hamiltonian `H'(t, y) = -Hout(-t, y)` of the output end read in its
positive end chart. Let `u` be `C³` on the sphere minus the centers and a solution of the Floer
equation of `K_τ` far out on the output end, and let `v` be a `C³` Floer cylinder for `J_∞(t)` and
`H'(t) dt`, of period one in `t`. Suppose that `u` read in `φ'_∞` converges to `x` in `C¹` at the
exponential rate `κ > 0` as `s → ∞`, and `v` as `s → -∞`, and that

* `D^*_u` satisfies the injectivity estimate `E_u(η) ≤ C₀ ∫ ρ⁻¹ ‖D^*_u η‖²` for every `C²`
  covector field `η` with compact support in the sphere minus the centers, where `E_u(η)` is the
  energy `TauCeti.SymplecticForm.adjointEnergy` of `η` beyond the height `T ≥ 1` in the end charts
  `TauCeti.Floer.movingEndChart` plus its energy on the truncation `Σ_T`, and `ρ` is the weight
  `TauCeti.Floer.movingEndsWeight` of the centers;
* `D^*_v` satisfies the injectivity estimate `‖η‖²_{W^{1,2}} ≤ Cv ‖D^*_v η‖²_{L²}` on `C²`
  covector fields of period one in `t` vanishing outside a strip.

Then for every large gluing parameter `R` at which the coefficient field of the linearized Floer
operator of `(J, K_τ)` along `w_R = preglueEnd ∞ x u v R` on conformal jets is essentially bounded
on the sphere minus the centers, the orthogonal complement of the range of the realization
`D_{w_R} : W^{1,2}_0 → L²` is zero. -/
theorem
  eventually_orthogonal_range_floerConformalSobolevOperator_preglueEnd_eq_bot_of_associativity
    (ω : SymplecticForm V) (hL : 4 < L) (τ : ℝ) (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContDiff ℝ 4 (uncurry (H i))) (hHout : Periodic Hout 1)
    (hHouts : ContDiff ℝ 4 (uncurry Hout)) (hG : Periodic G 1) (hGs : ContDiff ℝ 4 (uncurry G))
    (hG' : Periodic G' 1) (hG's : ContDiff ℝ 4 (uncurry G'))
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Je : ℝ → V → AlmostComplexStructure V}
    (hJ : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i) → ∀ y, ContDiffAt ℝ 3
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    (hJe : ContDiff ℝ 2 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJeq : ∀ ζ : ℝ × ℝ, 2 < ζ.1 → J (positiveEndChart inf ζ) = Je ζ.2)
    {x : ℝ → V} (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V}
    (hu : ContDiffOn ℝ 3 u {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i})
    (hF : ∀ ζ : ℝ × ℝ, 2 < ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (positiveEndChart inf ζ) (u (positiveEndChart inf ζ)))
      (ω.perturbedFDeriv
        (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦
          associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y Complex.I)
        u (positiveEndChart inf ζ) : ℝ × ℝ →ₗ[ℝ] V))
    (hv : ContDiff ℝ 3 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p y ↦ -Hout (-p.2) y) v z = 0)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u (positiveEndChart inf (s, t)) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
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
            (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
            (fun p y ↦ -Hout (-p.2) y) v η z‖ ^ 2) :
    ∀ᶠ R in atTop, MemLp (ω.floerConformalJetCoeff
        (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦
          associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y Complex.I)
        (preglueEnd inf x u v R)) ∞ (volume.restrict {z : ℝ × ℝ | ∀ i,
          Complex.equivRealProdCLM.symm z ≠
            associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}) →
      (ω.floerConformalSobolevOperator {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
        (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦
          associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y Complex.I)
        (preglueEnd inf x u v R)).rangeᗮ = ⊥ := by
  obtain ⟨ha, hsep, hout⟩ :=
    associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le (L := L)
      (by linarith) τ
  have hU :=
    (isWeight_movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)).isOpen
  -- The orbit `x` is `C³`, as an integral curve of a `C³` time-dependent Hamiltonian.
  have hx₃ : ContDiff ℝ 3 x := ω.contDiff_of_hasDerivAt_hamiltonianVectorField (n := 2)
    (((hHouts.comp (contDiff_fst.neg.prodMk contDiff_snd)).neg).of_le (by norm_num)) hx
  -- Beyond the height `2`, the output end avoids the centers, so `u` is `C²` there.
  have hu₂ (ζ : ℝ × ℝ) (hζ : 2 < ζ.1) : ContDiffAt ℝ 2 u (positiveEndChart inf ζ) :=
    (hu.contDiffAt (hU.mem_nhds (equivRealProdCLM_symm_positiveEndChart_inf_ne
      (fun i ↦ (le_add_of_nonneg_right (by positivity)).trans (hout i))
      (by linarith)))).of_le (by norm_num)
  -- The uniform injectivity estimate of the formal adjoint along `w_R`.
  have hunif :=
    eventually_adjointEnergy_le_floerLinearizationAdjoint_associativityPerturbation_preglueEnd ω hL
      τ hH (fun i ↦ (hHs i).of_le (by norm_num)) hHout (hHouts.of_le (by norm_num)) hG
      (hGs.of_le (by norm_num)) hG' (hG's.of_le (by norm_num))
      (fun z hz y ↦ (hJ z hz y).of_le (by norm_num)) hJe hJeq hx hxp (hu.of_le (by norm_num)) hu₂
      hF (hv.of_le (by norm_num)) hvp hvF hκ hux hdux hvx hdvx hT hC₀ hCv hest hestv
  filter_upwards [hunif, eventually_ge_atTop 1] with R hR hR1 hM
  -- The pre-glued map is `C³` on the sphere minus the centers.
  have hw : ContDiffOn ℝ 3 (preglueEnd inf x u v R) {z : ℝ × ℝ | ∀ i,
      Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i} := by
    rw [← preglueAffineEnd_zero_one]
    exact contDiffOn_preglueAffineEnd_inf (n := 3) one_ne_zero hx₃ hxp hv hvp hR1 hU hu
  exact ω.orthogonal_range_floerConformalSobolevOperator_movingEnds_eq_bot ha hsep hout
    (fun z hz ↦ hJ z hz _)
    (fun z hz ↦ contDiffAt_uncurry_associativityPerturbation hH hHs hHout hHouts hG hGs hG' hG's
      hL hz _ 1)
    (fun z hz ↦ contDiffAt_uncurry_associativityPerturbation hH hHs hHout hHouts hG hGs hG' hG's
      hL hz _ Complex.I)
    (fun z hz ↦ hw.contDiffAt (hU.mem_nhds hz)) hM hT hR

/-- **The cokernel along the associativity family pre-glued at an input end vanishes for long
necks.** Let the Hamiltonians `H i`, `Hout`, `G` and `G'` be jointly `C⁴` of period one, let
`L > 4`, and let `K_τ` be the associativity family at a parameter `τ`, on the sphere minus the
centers `c_j` of the associativity path, with scales `a_j`. Let `i` be an input end, with chart
`ψ_i = realChart (z ↦ c_i + a_i φ₀(z))`. Let `J` be a family of almost complex structures, `C³` on
the sphere minus the centers jointly with the target point, which beyond the height `2` of `ψ_i`
is a `C²` family of structures `J_i(t)`, and let `x` be a one-periodic orbit of `H i`. Let `u` be
`C³` on the sphere minus the centers and a solution of the Floer equation of `K_τ` far out on the
end `i`, and let `v` be a `C³` Floer cylinder for `J_i(t)` and `H i (t) dt`, of period one in `t`.
Suppose that `u` read in `ψ_i` converges to `x` in `C¹` at the exponential rate `κ > 0` as
`s → ∞`, and `v` as `s → -∞`, and that `D^*_u` and `D^*_v` satisfy the injectivity estimates of
`eventually_orthogonal_range_floerConformalSobolevOperator_preglueEnd_eq_bot_of_associativity`.

Then for every large gluing parameter `R` at which the coefficient field of the linearized Floer
operator of `(J, K_τ)` along `w_R = preglueAffineEnd c_i a_i 0 x u v R` on conformal jets is
essentially bounded on the sphere minus the centers, the orthogonal complement of the range of the
realization `D_{w_R} : W^{1,2}_0 → L²` is zero. -/
theorem
  eventually_orthogonal_range_floerConformalSobolevOperator_preglueAffineEnd_eq_bot_of_associativity
    (ω : SymplecticForm V) (hL : 4 < L) (τ : ℝ) (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContDiff ℝ 4 (uncurry (H i))) (hHout : Periodic Hout 1)
    (hHouts : ContDiff ℝ 4 (uncurry Hout)) (hG : Periodic G 1) (hGs : ContDiff ℝ 4 (uncurry G))
    (hG' : Periodic G' 1) (hG's : ContDiff ℝ 4 (uncurry G')) (i : Fin 3)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Je : ℝ → V → AlmostComplexStructure V}
    (hJ : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i) → ∀ y, ContDiffAt ℝ 3
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    (hJe : ContDiff ℝ 2 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJeq : ∀ ζ : ℝ × ℝ, 2 < ζ.1 →
      J (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z) ζ) =
          Je ζ.2)
    {x : ℝ → V} (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H i t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V}
    (hu : ContDiffOn ℝ 3 u {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i})
    (hF : ∀ ζ : ℝ × ℝ, 2 < ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
          associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z) ζ)
        (u (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
          associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z) ζ)))
      (ω.perturbedFDeriv
        (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦
          associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y Complex.I)
        u (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
          associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z) ζ) :
        ℝ × ℝ →ₗ[ℝ] V))
    (hv : ContDiff ℝ 3 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H i p.2) v z = 0)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
          associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z)
          (s, t)) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ realChart fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
          associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z)
          (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H i t) (x t))‖ ≤
        C * Real.exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H i t) (x t))‖ ≤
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
            (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
            (fun p ↦ H i p.2) v η z‖ ^ 2) :
    ∀ᶠ R in atTop, MemLp (ω.floerConformalJetCoeff
        (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦
          associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y Complex.I)
        (preglueAffineEnd (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i)
          (associativityScale (Real.exp (-(2 * π * L)) / 4) τ i) zero x u v R)) ∞
        (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}) →
      (ω.floerConformalSobolevOperator {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
        (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦
          associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y Complex.I)
        (preglueAffineEnd (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i)
          (associativityScale (Real.exp (-(2 * π * L)) / 4) τ i) zero x u v R)).rangeᗮ = ⊥ := by
  obtain ⟨ha, hsep, hout⟩ :=
    associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le (L := L)
      (by linarith) τ
  have hU :=
    (isWeight_movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)).isOpen
  -- The orbit `x` is `C³`, as an integral curve of a `C³` time-dependent Hamiltonian.
  have hx₃ : ContDiff ℝ 3 x :=
    ω.contDiff_of_hasDerivAt_hamiltonianVectorField (n := 2) ((hHs i).of_le (by norm_num)) hx
  -- Beyond the height `0`, the end `i` avoids the centers, so `u` is `C²` there.
  have hu₂ (ζ : ℝ × ℝ) (hζ : 2 < ζ.1) : ContDiffAt ℝ 2 u
      (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z) ζ) :=
    (hu.contDiffAt (hU.mem_nhds fun j ↦ by
      rw [equivRealProdCLM_symm_realChart]
      exact add_mul_cylindricalEndLift_ne hsep (ha i) (by simpa using (by linarith : 0 < ζ.1)) j
      )).of_le (by norm_num)
  -- The uniform injectivity estimate of the formal adjoint along `w_R`.
  have hunif :=
    eventually_adjointEnergy_le_floerLinearizationAdjoint_associativityPerturbation_preglueAffineEnd
      ω hL τ hH (fun i ↦ (hHs i).of_le (by norm_num)) hHout (hHouts.of_le (by norm_num)) hG
      (hGs.of_le (by norm_num)) hG' (hG's.of_le (by norm_num)) i
      (fun z hz y ↦ (hJ z hz y).of_le (by norm_num)) hJe hJeq hx hxp (hu.of_le (by norm_num)) hu₂
      hF (hv.of_le (by norm_num)) hvp hvF hκ hux hdux hvx hdvx hT hC₀ hCv hest hestv
  filter_upwards [hunif, eventually_ge_atTop 1] with R hR hR1 hM
  -- The pre-glued map is `C³` on the sphere minus the centers, which avoids the center `c_i`.
  have hw := contDiffOn_preglueAffineEnd (n := 3) (q := zero) (ha i) hx₃ hxp hv hvp hR1 hU
    (fun z hz ↦ by simpa [endCenter_zero] using hz i) hu
  exact ω.orthogonal_range_floerConformalSobolevOperator_movingEnds_eq_bot ha hsep hout
    (fun z hz ↦ hJ z hz _)
    (fun z hz ↦ contDiffAt_uncurry_associativityPerturbation hH hHs hHout hHouts hG hGs hG' hG's
      hL hz _ 1)
    (fun z hz ↦ contDiffAt_uncurry_associativityPerturbation hH hHs hHout hHouts hG hGs hG' hG's
      hL hz _ Complex.I)
    (fun z hz ↦ hw.contDiffAt (hU.mem_nhds hz)) hM hT hR

end TauCeti.SymplecticForm

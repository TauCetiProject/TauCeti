/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Associativity.Pregluing.Adjoint
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Cokernel
import TauCeti.Analysis.Complex.ThricePuncturedSphere.MovingEnds
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds
import TauCeti.Geometry.Symplectic.Hamiltonian.Variation
import TauCeti.Topology.Separation.Basic

/-!
# The cokernel along the associativity family pre-glued at an end

The associativity family `K_τ = TauCeti.Floer.associativityPerturbation H Hout G G' L τ` lives on
spheres with three input ends at the moving punctures `c_i = associativityCenter f τ i`, of scales
`a_i = associativityScale f τ i` for the plumbing factor `f = e^{-2πL} / 4`, and an output end at
`∞`. Let `u` solve the Floer equation of `K_τ`, converging along an end to an orbit `x`, and let
`v` be a Floer cylinder breaking off there. Gluing the broken configuration starts from the map
`w_R` pre-glued at that end: `TauCeti.Floer.preglueEnd ∞ x u v R` at the output end,
`TauCeti.Floer.preglueAffineEnd c_i a_i 0 x u v R` at the input end `i`.

If `u` and `v` are regular in the sense that the formal adjoints `D^*_u` and `D^*_v` satisfy
injectivity estimates, the formal adjoint along `w_R` satisfies an injectivity estimate whose
constant does not depend on `R`
(`eventually_adjointEnergy_le_floerLinearizationAdjoint_associativityPerturbation_preglueEnd`,
`eventually_adjointEnergy_le_floerLinearizationAdjoint_associativityPerturbation_preglueAffineEnd`,
in the namespace `TauCeti.SymplecticForm`). This file draws the consequence for the realization
`D_{w_R} : W^{1,2}_0(ℂ ∖ {c i}, V) → L²(ℂ ∖ {c i}, V)` of the linearized Floer operator along `w_R`
for the cylindrical weight `ρ = TauCeti.Floer.movingEndsWeight c`: for every large `R` at which its
coefficient field is essentially bounded, the orthogonal complement of its range is zero. So the
cokernel of the linearized operator along the pre-glued map vanishes for long necks: the range of
`D_{w_R}` is dense, and `D_{w_R}` is onto whenever its range is closed.

The configuration of the family at every `τ` has nonzero scales and pairwise disjoint input discs
inside the disc of radius `2 e^{2π}`
(`TauCeti.Floer.associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le`), which
is what the vanishing of the cokernel from the injectivity estimate on spheres with moving input
ends asks (`orthogonal_range_floerConformalSobolevOperator_of_movingEnds_eq_bot`, in the namespace
`TauCeti.SymplecticForm`).

## Main results

In the namespace `TauCeti.SymplecticForm`:

* `eventually_orthogonal_range_floerConformalSobolevOperator_preglueEnd_eq_bot_of_associativity`:
  at the output end, the cokernel along `w_R` vanishes for every large `R`.
* The same at the input end `i`:
`eventually_orthogonal_range_floerConformalSobolevOperator_preglueAffineEnd_eq_bot_of_associativity`

The target is a symplectic vector space. The closedness of the range along `w_R` and a bound on a
right inverse of `D_{w_R}` that is uniform in `R`, which the Newton iteration needs, are not treated
here.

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
open TauCeti.Complex (realChart)

namespace TauCeti.SymplecticForm

open Floer

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {H : Fin 3 → ℝ → V → ℝ} {Hout G G' : ℝ → V → ℝ} {L : ℝ}

/-- **The cokernel along the associativity family pre-glued at its output end vanishes for long
necks.** Let `L > 4`, let the Hamiltonians `H i`, `Hout`, `G` and `G'` be jointly `C⁴` of period
one, and write `c_i` for the centers of the input ends of the configuration at `τ`. Let `J(z, y)` be
structures, `C³` on the plane minus the centers times `V`, which are `J_e(t)` at the points
`φ'_∞(ζ)` beyond the height `2`, for a `C²` family `J_e`. Let `x` be a one-periodic orbit of the
Hamiltonian `H'(t, y) = -Hout(-t, y)` of the output end read in its positive end chart, let `u` be
`C³` on the plane minus the centers and a solution of the Floer equation of
`K_τ = TauCeti.Floer.associativityPerturbation H Hout G G' L τ` at the points `φ'_∞(ζ)` beyond the
height `2`, and let `v` be a `C³` Floer cylinder for `J_e(t)` and `H'(t) dt`, of period one in `t`.
Suppose that `u ∘ φ'_∞` converges to `x` in `C¹` at the exponential rate `κ > 0` as `s → ∞`, and
`v` as `s → -∞`, and that

* `D^*_u` satisfies the injectivity estimate `E_u(η) ≤ C₀ ∫ ρ⁻¹ ‖D^*_u η‖²` for every `C²`
  covector field `η` with compact support in the plane minus the centers, where `E_u(η)` is the
  energy `TauCeti.SymplecticForm.adjointEnergy` of `η` read beyond the height `T ≥ 1` in the end
  charts `TauCeti.Floer.movingEndChart c a` plus its energy on the truncation `Σ_T`, and `ρ` is
  the cylindrical weight `TauCeti.Floer.movingEndsWeight c`;
* `D^*_v` satisfies the injectivity estimate `‖η‖²_{W^{1,2}} ≤ Cv ‖D^*_v η‖²_{L²}` on `C²` covector
  fields of period one in `t` vanishing outside a strip.

Then for every large gluing parameter `R` at which the coefficient field of the linearized Floer
operator of `(J, K_τ)` along `w_R = TauCeti.Floer.preglueEnd ∞ x u v R` on conformal jets is
essentially bounded on the plane minus the centers, the orthogonal complement of the range of the
realization `D_{w_R} : W^{1,2}_0(ℂ ∖ {c i}, V) → L²(ℂ ∖ {c i}, V)` is zero. -/
theorem eventually_orthogonal_range_floerConformalSobolevOperator_preglueEnd_eq_bot_of_associativity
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
        (preglueEnd inf x u v R)) ∞
        (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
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
  set c := associativityCenter (Real.exp (-(2 * π * L)) / 4) τ
  set a := associativityScale (Real.exp (-(2 * π * L)) / 4) τ
  have hc (j : Fin 3) : ‖c j‖ ≤ 2 * Real.exp (2 * π) := by linarith [hout j, norm_nonneg (a j)]
  have hU := isOpen_forall_ne (c := c) Complex.equivRealProdCLM.symm.continuous
  -- The orbit `x` is `C³`, as an integral curve of a `C³` time-dependent Hamiltonian.
  have hHe : ContDiff ℝ 3 (uncurry fun t y ↦ -Hout (-t) y) :=
    (hHouts.comp ((contDiff_neg.comp contDiff_fst).prodMk contDiff_snd)).neg.of_le
      (by norm_num)
  have hx₃ : ContDiff ℝ 3 x := ω.contDiff_of_hasDerivAt_hamiltonianVectorField (n := 2) hHe hx
  -- The uniform injectivity estimate of the formal adjoint along `w_R`.
  have hunif :=
    eventually_adjointEnergy_le_floerLinearizationAdjoint_associativityPerturbation_preglueEnd ω
      hL τ hH (fun i ↦ (hHs i).of_le (by norm_num)) hHout (hHouts.of_le (by norm_num)) hG
      (hGs.of_le (by norm_num)) hG' (hG's.of_le (by norm_num))
      (fun z hz y ↦ (hJ z hz y).of_le (by norm_num)) hJe hJeq hx hxp (hu.of_le (by norm_num))
      (fun ζ hζ ↦ (hu.contDiffAt (hU.mem_nhds
        (equivRealProdCLM_symm_positiveEndChart_inf_ne hc (by linarith)))).of_le (by norm_num))
      hF (hv.of_le (by norm_num)) hvp hvF hκ hux hdux hvx hdvx hT hC₀ hCv hest hestv
  filter_upwards [hunif, eventually_ge_atTop 1] with R hR hR1 hM
  -- The pre-glued map is `C³` on the plane minus the centers.
  have hw : ContDiffOn ℝ 3 (preglueEnd inf x u v R) {z : ℝ × ℝ | ∀ i,
      Complex.equivRealProdCLM.symm z ≠ c i} := by
    have h := contDiffOn_preglueAffineEnd_inf (n := 3) (c := 0) one_ne_zero hx₃ hxp hv hvp hR1 hU
      hu
    rwa [preglueAffineEnd_zero_one] at h
  exact ω.orthogonal_range_floerConformalSobolevOperator_of_movingEnds_eq_bot ha hsep hout
    (fun z hz ↦ hJ z hz _)
    (fun z hz ↦ contDiffAt_uncurry_associativityPerturbation hH hHs hHout hHouts hG hGs hG' hG's
      hL hz _ 1)
    (fun z hz ↦ contDiffAt_uncurry_associativityPerturbation hH hHs hHout hHouts hG hGs hG' hG's
      hL hz _ Complex.I)
    (fun z hz ↦ hw.contDiffAt (hU.mem_nhds hz)) hM hT hR

/-- **The cokernel along the associativity family pre-glued at an input end vanishes for long
necks.** Let `L > 4`, let the Hamiltonians `H i`, `Hout`, `G` and `G'` be jointly `C⁴` of period
one, and write `c_i`, `a_i` for the centers and scales of the input ends of the configuration at
`τ` and `ψ_i = realChart (z ↦ c_i + a_i φ₀(z))` for the chart of the input end `i`. Let `J(z, y)`
be structures, `C³` on the plane minus the centers times `V`, which are `J_e(t)` at the points
`ψ_i(ζ)` beyond the height `2`, for a `C²` family `J_e`. Let `x` be a one-periodic orbit of `H_i`,
let `u` be `C³` on the plane minus the centers and a solution of the Floer equation of
`K_τ = TauCeti.Floer.associativityPerturbation H Hout G G' L τ` at the points `ψ_i(ζ)` beyond the
height `2`, and let `v` be a `C³` Floer cylinder for `J_e(t)` and `H_i(t) dt`, of period one in
`t`. Suppose that `u ∘ ψ_i` converges to `x` in `C¹` at the exponential rate `κ > 0` as `s → ∞`,
and `v` as `s → -∞`, and that `D^*_u` and `D^*_v` satisfy the injectivity estimates of
`eventually_orthogonal_range_floerConformalSobolevOperator_preglueEnd_eq_bot_of_associativity`,
with constants `C₀` and `Cv` and a height `T ≥ 1`.

Then for every large gluing parameter `R` at which the coefficient field of the linearized Floer
operator of `(J, K_τ)` along `w_R = TauCeti.Floer.preglueAffineEnd c_i a_i 0 x u v R` on conformal
jets is essentially bounded on the plane minus the centers, the orthogonal complement of the range
of the realization `D_{w_R} : W^{1,2}_0(ℂ ∖ {c i}, V) → L²(ℂ ∖ {c i}, V)` is zero. -/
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
  set c := associativityCenter (Real.exp (-(2 * π * L)) / 4) τ
  set a := associativityScale (Real.exp (-(2 * π * L)) / 4) τ
  have hU := isOpen_forall_ne (c := c) Complex.equivRealProdCLM.symm.continuous
  -- The orbit `x` is `C³`, as an integral curve of a `C³` time-dependent Hamiltonian.
  have hx₃ : ContDiff ℝ 3 x :=
    ω.contDiff_of_hasDerivAt_hamiltonianVectorField (n := 2) ((hHs i).of_le (by norm_num)) hx
  -- The uniform injectivity estimate of the formal adjoint along `w_R`.
  have hunif :=
    eventually_adjointEnergy_le_floerLinearizationAdjoint_associativityPerturbation_preglueAffineEnd
      ω hL τ hH (fun i ↦ (hHs i).of_le (by norm_num)) hHout (hHouts.of_le (by norm_num)) hG
      (hGs.of_le (by norm_num)) hG' (hG's.of_le (by norm_num)) i
      (fun z hz y ↦ (hJ z hz y).of_le (by norm_num)) hJe hJeq hx hxp (hu.of_le (by norm_num))
      (fun ζ hζ ↦ (hu.contDiffAt (hU.mem_nhds
        (equivRealProdCLM_symm_realChart_add_mul_cylindricalEndLift_ne hsep (ha i)
          (by linarith)))).of_le (by norm_num))
      hF (hv.of_le (by norm_num)) hvp hvF hκ hux hdux hvx hdvx hT hC₀ hCv hest hestv
  filter_upwards [hunif, eventually_ge_atTop 1] with R hR hR1 hM
  -- The pre-glued map is `C³` on the plane minus the centers.
  have hw : ContDiffOn ℝ 3 (preglueAffineEnd (c i) (a i) zero x u v R)
      {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} :=
    contDiffOn_preglueAffineEnd (ha i) hx₃ hxp hv hvp hR1 hU
      (fun z hz ↦ by rw [endCenter_zero, mul_zero, add_zero]; exact hz i) hu
  exact ω.orthogonal_range_floerConformalSobolevOperator_of_movingEnds_eq_bot ha hsep hout
    (fun z hz ↦ hJ z hz _)
    (fun z hz ↦ contDiffAt_uncurry_associativityPerturbation hH hHs hHout hHouts hG hGs hG' hG's
      hL hz _ 1)
    (fun z hz ↦ contDiffAt_uncurry_associativityPerturbation hH hHs hHout hHouts hG hGs hG' hG's
      hL hz _ Complex.I)
    (fun z hz ↦ hw.contDiffAt (hU.mem_nhds hz)) hM hT hR

end TauCeti.SymplecticForm

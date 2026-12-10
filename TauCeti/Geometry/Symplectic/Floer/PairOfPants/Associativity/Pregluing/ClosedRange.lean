/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Associativity.Sobolev
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Pregluing.Affine
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Chart
import TauCeti.Analysis.Complex.RealChart
import TauCeti.Topology.Separation.Basic

/-!
# The linearized operator along the associativity family pre-glued at an end has closed range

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
`TauCeti.Floer.movingEndsWeight`, to be onto. This file proves that for `R > 2` the coefficient
field of `D_{w_R}` is essentially bounded, and that its range is closed when the end orbits of
`w_R` are nondegenerate.

* **The ends of the pre-glued map.** For `R > 2`, beyond the height `1` of every end other than the
  glued one the longitudinal coordinate of the glued end is at most `1`
  (`TauCeti.Floer.movingEndCoord_le_one_of_ne`), so `w_R` agrees with `u` there; beyond the height
  `R + 1` of the glued end it is the translate `v(s - 2R, t)`. Hence `w_R` solves the Floer
  equation of `K_τ` far out on every end
  (`isComplexLinearMap_perturbedFDeriv_associativityPerturbation_preglueEnd` and
  `isComplexLinearMap_perturbedFDeriv_associativityPerturbation_preglueAffineEnd`), and its end
  loops are those of `u`, except on the glued end, where they are those of `v` as `s → ∞`.
* **The coefficient field is bounded.** So the coefficient field of `D_{w_R}` is essentially
  bounded (`memLp_floerConformalJetCoeff_preglueEnd_of_associativity` and
  `memLp_floerConformalJetCoeff_preglueAffineEnd_of_associativity`), by the boundedness of the
  realization on spheres with moving input ends
  (`TauCeti.SymplecticForm.memLp_floerConformalJetCoeff_of_movingEnds`).
* **The range is closed.** When the end orbits of `w_R` are nondegenerate the range of `D_{w_R}`
  is closed (`isClosed_range_floerConformalSobolevOperator_preglueEnd_of_associativity` and
  `isClosed_range_floerConformalSobolevOperator_preglueAffineEnd_of_associativity`), by the
  Fredholm theory of the family
  (`TauCeti.SymplecticForm.isClosed_range_floerConformalSobolevOperator_associativityPerturbation`).

All results are in the namespace `TauCeti.SymplecticForm`. The target is a symplectic vector
space. The surjectivity of `D_{w_R}` for long necks is
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Associativity.Pregluing.Surjective`.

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
open TauCeti.Complex (realChart realChart_zero_add_one_mul)

namespace TauCeti.SymplecticForm

open Floer

section OutputEnd

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {H : Fin 3 → ℝ → V → ℝ} {Hout G G' : ℝ → V → ℝ} {L : ℝ}

omit [FiniteDimensional ℝ V] in
/-- Beyond the height `1` of an input end of the associativity configuration, the map pre-glued
at the output end with gluing parameter `R > 2` agrees with `u`: there the longitudinal coordinate
of the output end is at most `1`. -/
private theorem preglueEnd_inf_eventuallyEq_realChart_of_associativity (hL : 2 < L) (τ : ℝ)
    (i : Fin 3) {ζ : ℝ × ℝ} (hζ : 1 < ζ.1) {x : ℝ → V} {u v : ℝ × ℝ → V} {R : ℝ} (hR : 2 < R) :
    preglueEnd inf x u v R =ᶠ[𝓝 (realChart (fun z ↦
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z) ζ)]
      u := by
  obtain ⟨ha, hsep, hout⟩ :=
    associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le (L := L)
      (by linarith) τ
  have h := movingEndCoord_le_one_of_ne hsep hout (e := some i) (e' := none) (by simp)
    (by rw [movingEndCoord_movingEndChart fun j _ ↦ ha j]; exact hζ)
  rw [movingEndChart_some, movingEndCoord_none] at h
  exact preglueEnd_inf_eventuallyEq_of_lt (by linarith) (by linarith)

/-- **The map pre-glued at the output end of the associativity family solves the Floer equation
far out on every end.** Let `L > 2`, let `K_τ` be the associativity family at the parameter `τ`,
with the input ends charted by `ψ_i = realChart (z ↦ c_i + a_i φ₀(z))`, and let `Hout` be a
one-periodic Hamiltonian differentiable in the target point, whose end Hamiltonian in the positive
end chart `φ'_∞` is `H'(t, y) = -Hout(-t, y)`. Let the structure be `J_∞(t)` beyond the height `2`
of `φ'_∞`. Let `u` be `C¹` on the sphere minus the centers `c_i` and solve the Floer equation of
`K_τ` beyond the height `2` of each input end, and let `v` be a `C¹` Floer cylinder for `J_∞(t)`
and `H'(t) dt`, of period one in `t` like the `C¹` loop `x`. Then for `R > 2` the map
`w_R = preglueEnd ∞ x u v R` solves the Floer equation of `K_τ` beyond the height `2` of each
input end, where it is `u`, and beyond the height `R + 1` of the output end, where it is the
translate of `v`. -/
theorem isComplexLinearMap_perturbedFDeriv_associativityPerturbation_preglueEnd
    (ω : SymplecticForm V) (hL : 2 < L) (τ : ℝ) (hHout : Periodic Hout 1)
    (hHoutd : ∀ t, Differentiable ℝ (Hout t)) {J : ℝ × ℝ → V → AlmostComplexStructure V}
    {Jout : ℝ → V → AlmostComplexStructure V}
    (hJoutq : ∀ ζ : ℝ × ℝ, 2 < ζ.1 → J (positiveEndChart inf ζ) = Jout ζ.2)
    {x : ℝ → V} (hx : ContDiff ℝ 1 x) (hxp : Periodic x 1) {u v : ℝ × ℝ → V}
    (hu : ContDiffOn ℝ 1 u {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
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
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Jout p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p y ↦ -Hout (-p.2) y) v z = 0)
    {R : ℝ} (hR : 2 < R) :
    (∀ i (ζ : ℝ × ℝ), 2 < ζ.1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
            associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z) ζ)
          (preglueEnd inf x u v R
            (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
              associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z)
              ζ)))
        (ω.perturbedFDeriv
          (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y
            1)
          (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y
            Complex.I) (preglueEnd inf x u v R)
          (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
            associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z) ζ) :
          ℝ × ℝ →ₗ[ℝ] V)) ∧
    ∀ ζ : ℝ × ℝ, R + 1 < ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (positiveEndChart inf ζ) (preglueEnd inf x u v R (positiveEndChart inf ζ)))
      (ω.perturbedFDeriv
        (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y
          Complex.I) (preglueEnd inf x u v R) (positiveEndChart inf ζ) : ℝ × ℝ →ₗ[ℝ] V) := by
  obtain ⟨-, -, hout⟩ :=
    associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le (L := L)
      (by linarith) τ
  refine ⟨fun i ζ hζ ↦ ?_, fun ζ hζ ↦ ?_⟩
  · -- On an input end, `w_R` agrees with `u` near the point.
    have heq := preglueEnd_inf_eventuallyEq_realChart_of_associativity (x := x) (u := u) (v := v)
      hL τ i (by linarith) hR
    rw [ω.perturbedFDeriv_congr_of_eventuallyEq _ _ heq, heq.eq_of_nhds]
    exact hF i ζ hζ
  · -- On the output end, beyond the height `R + 1`, `w_R` is the translate of `v`, read through
    -- the output end moved by the identity `w ↦ 0 + 1 w`.
    have hc (j : Fin 3) : ‖associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j‖ ≤
        2 * Real.exp (2 * π) := by
      linarith [hout j, norm_nonneg (associativityScale (Real.exp (-(2 * π * L)) / 4) τ j)]
    have hw : ContDiffOn ℝ 1 (preglueEnd inf x u v R) {z : ℝ × ℝ | ∀ i,
        Complex.equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i} := by
      rw [← preglueAffineEnd_zero_one]
      exact contDiffOn_preglueAffineEnd_inf one_ne_zero hx hxp hv hvp (by linarith)
        (isOpen_forall_ne Complex.equivRealProdCLM.symm.continuous) hu
    have hHe : positiveEndHamiltonian (fun _ : Puncture ↦ Hout) inf = fun t y ↦ -Hout (-t) y :=
      positiveEndHamiltonian_of_endSign_eq_neg_one _ endSign_inf
    have h :=
      ω.isComplexLinearMap_perturbedFDeriv_preglueAffineEnd_realChart_add_mul_positiveEndChart
      (q := inf) (c := 0) (a := 1) one_ne_zero (K := associativityPerturbation H Hout G G' L τ)
      (H := fun _ ↦ Hout) (T₀ := 2)
      (fun w y hw ↦ associativityPerturbation_zero_add_one_mul_comp_mul_eq_smul_endAngularForm_inf
        hL τ hHout hw y) hHout hHoutd (J := J) (Jq := Jout) hxp hvp
      (by simpa only [hHe] using hvF) (by linarith : (0 : ℝ) ≤ R) (by linarith) hζ
      (by rw [realChart_zero_add_one_mul]; exact hJoutq ζ (by linarith))
      (by
        rw [realChart_zero_add_one_mul, preglueAffineEnd_zero_one]
        exact (hw.differentiableOn one_ne_zero).differentiableAt
          ((isOpen_forall_ne Complex.equivRealProdCLM.symm.continuous).mem_nhds
            (equivRealProdCLM_symm_positiveEndChart_inf_ne hc (by linarith))))
    simpa only [realChart_zero_add_one_mul, preglueAffineEnd_zero_one] using h

omit [FiniteDimensional ℝ V] in
/-- The loops and slice defects on the input ends of the map pre-glued at the output end of the
associativity family, for `R > 2`, are those of `u`. -/
private theorem tendstoUniformlyOn_preglueEnd_realChart_of_associativity (hL : 2 < L) (τ : ℝ)
    {X : Fin 3 → ℝ → V → V} {x : ℝ → V} {xin : Fin 3 → ℝ → V} {u v : ℝ × ℝ → V}
    (hux : ∀ i, TendstoUniformlyOn
      (fun s t ↦ u (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z) (s, t)))
      (xin i) atTop (Icc 0 1))
    (hδ : ∀ i, TendstoUniformlyOn (fun s t ↦ sliceDefect (X i)
      (u ∘ realChart fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z) (s, t))
      0 atTop (Icc 0 1)) {R : ℝ} (hR : 2 < R) :
    (∀ i, TendstoUniformlyOn (fun s t ↦ preglueEnd inf x u v R
      (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z) (s, t)))
      (xin i) atTop (Icc 0 1)) ∧
    ∀ i, TendstoUniformlyOn (fun s t ↦ sliceDefect (X i)
      (preglueEnd inf x u v R ∘ realChart fun z ↦
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
          associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z)
        (s, t)) 0 atTop (Icc 0 1) :=
  ⟨fun i ↦ (hux i).congr ((eventually_gt_atTop 1).mono fun s hs t _ ↦
      ((preglueEnd_inf_eventuallyEq_realChart_of_associativity hL τ i (ζ := (s, t)) hs
        hR).eq_of_nhds).symm),
    fun i ↦ tendstoUniformlyOn_sliceDefect_comp_of_eventuallyEq (a := 1)
      (TauCeti.Complex.contDiff_realChart (n := 0) (by fun_prop)).continuous
      (fun ζ hζ ↦ preglueEnd_inf_eventuallyEq_realChart_of_associativity hL τ i hζ hR) (hδ i)⟩

/-- **The coefficient field along the associativity family pre-glued at its output end is
essentially bounded.** Let the Hamiltonians `H i`, `Hout`, `G` and `G'` be jointly `C²` of period
one, let `L > 4`, and let `K_τ` be the associativity family at the parameter `τ`, with input-end
charts `ψ_i = realChart (z ↦ c_i + a_i φ₀(z))` and output-end chart `φ'_∞`. Let `J` be `C¹` on the
sphere minus the centers jointly with the target point, equal beyond the height `2` of `ψ_i` to the
`C¹` family `J_e,i(t)` and beyond the height `2` of `φ'_∞` to the `C¹` family `J_∞(t)`. Let `u` be
`C¹` on the sphere minus the centers and solve the Floer equation of `K_τ` beyond the height `2` of
each input end, with loops converging there uniformly to loops `x_i` continuous on `[0, 1]` and
slice defects tending uniformly to zero. Let `v` be a `C¹` Floer cylinder for `J_∞(t)` and the end
Hamiltonian `H'(t, y) = -Hout(-t, y)`, of period one in `t` like the `C¹` loop `x`, whose loops
converge uniformly to a loop `y` continuous on `[0, 1]` as `s → ∞`, with slice defects tending to
zero. Then for `R > 2` the coefficient field of the linearized Floer operator of `K_τ` on conformal
jets along `w_R = preglueEnd ∞ x u v R` is essentially bounded on the sphere minus the centers. -/
theorem memLp_floerConformalJetCoeff_preglueEnd_of_associativity (ω : SymplecticForm V)
    (hL : 4 < L) (τ : ℝ) (hH : ∀ i, Periodic (H i) 1) (hHs : ∀ i, ContDiff ℝ 2 (uncurry (H i)))
    (hHout : Periodic Hout 1) (hHouts : ContDiff ℝ 2 (uncurry Hout)) (hG : Periodic G 1)
    (hGs : ContDiff ℝ 2 (uncurry G)) (hG' : Periodic G' 1) (hG's : ContDiff ℝ 2 (uncurry G'))
    {xin : Fin 3 → ℝ → V} (hxin : ∀ i, ContinuousOn (xin i) (Icc 0 1))
    {Je : Fin 3 → ℝ → V → AlmostComplexStructure V}
    (hJe : ∀ i, ContDiff ℝ 1 fun p : ℝ × V ↦ (Je i p.1 p.2).toLinearMap.toContinuousLinearMap)
    {Jout : ℝ → V → AlmostComplexStructure V}
    (hJout : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jout p.1 p.2).toLinearMap.toContinuousLinearMap)
    {J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJ : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i) → ∀ y, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    (hJeq : ∀ i (ζ : ℝ × ℝ), 2 < ζ.1 →
      J (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z) ζ) =
        Je i ζ.2)
    (hJoutq : ∀ ζ : ℝ × ℝ, 2 < ζ.1 → J (positiveEndChart inf ζ) = Jout ζ.2)
    {x : ℝ → V} (hx : ContDiff ℝ 1 x) (hxp : Periodic x 1) {u v : ℝ × ℝ → V}
    (hu : ContDiffOn ℝ 1 u {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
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
    (hux : ∀ i, TendstoUniformlyOn
      (fun s t ↦ u (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z) (s, t)))
      (xin i) atTop (Icc 0 1))
    (hδ : ∀ i, TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (H i t))
      (u ∘ realChart fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z) (s, t))
      0 atTop (Icc 0 1))
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Jout p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p y ↦ -Hout (-p.2) y) v z = 0)
    {y : ℝ → V} (hy : ContinuousOn y (Icc 0 1))
    (hvy : TendstoUniformlyOn (fun s t ↦ v (s, t)) y atTop (Icc 0 1))
    (hδv : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField fun y ↦ -Hout (-t) y) v (s, t)) 0 atTop (Icc 0 1))
    {R : ℝ} (hR : 2 < R) :
    MemLp (ω.floerConformalJetCoeff
        (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦
          associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y Complex.I)
        (preglueEnd inf x u v R)) ∞ (volume.restrict {z : ℝ × ℝ | ∀ i,
          Complex.equivRealProdCLM.symm z ≠
            associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}) := by
  obtain ⟨ha, hsep, hout⟩ :=
    associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le (L := L)
      (by linarith) τ
  have hU := isOpen_forall_ne (ι := Fin 3) Complex.equivRealProdCLM.symm.continuous
    (c := associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)
  have hHoutd (t : ℝ) : Differentiable ℝ (Hout t) :=
    (hHouts.differentiable two_ne_zero).comp (differentiable_const t |>.prodMk differentiable_id)
  obtain ⟨hFw, hFwout⟩ := ω.isComplexLinearMap_perturbedFDeriv_associativityPerturbation_preglueEnd
    (H := H) (G := G) (G' := G') (by linarith) τ hHout hHoutd hJoutq hx hxp hu hF hv hvp hvF hR
  obtain ⟨huxw, hδw⟩ := tendstoUniformlyOn_preglueEnd_realChart_of_associativity (x := x) (v := v)
    (by linarith) τ hux hδ hR
  have hw : ContDiffOn ℝ 1 (preglueEnd inf x u v R) {z : ℝ × ℝ | ∀ i,
      Complex.equivRealProdCLM.symm z ≠ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i} := by
    rw [← preglueAffineEnd_zero_one]
    exact contDiffOn_preglueAffineEnd_inf one_ne_zero hx hxp hv hvp (by linarith) hU hu
  -- Beyond the height `R + 2` of every end, the family is the datum of the moving input ends and
  -- `w_R` solves its Floer equation.
  exact ω.memLp_floerConformalJetCoeff_of_movingEnds hH hHs hHout hHouts ha hsep hout hxin hJe hy
    hJout (R₁ := R + 2) (fun i ζ hζ ↦ hJeq i ζ (by linarith)) (fun ζ hζ ↦ hJoutq ζ (by linarith))
    (fun i ζ hζ ↦ associativityPerturbation_realChart_apply_one_eq_and_apply_I_eq (by linarith) hH
      i (by linarith))
    (fun ζ hζ ↦ associativityPerturbation_positiveEndChart_inf_apply_one_eq_and_apply_I_eq
      (by linarith) hHout (by linarith)) (fun z hz ↦ hJ z hz _)
    (fun z hz ↦ contDiffAt_uncurry_associativityPerturbation hH hHs hHout hHouts hG hGs hG' hG's
      hL hz _ 1)
    (fun z hz ↦ contDiffAt_uncurry_associativityPerturbation hH hHs hHout hHouts hG hGs hG' hG's
      hL hz _ Complex.I) (fun z hz ↦ hw.contDiffAt (hU.mem_nhds hz))
    (fun i ζ hζ ↦ hFw i ζ (by linarith)) (fun ζ hζ ↦ hFwout ζ (by linarith)) huxw hδw
    (tendstoUniformlyOn_preglueEnd_positiveEndChart_self hxp hvp hvy (by linarith))
    (tendstoUniformlyOn_sliceDefect_preglueEnd_positiveEndChart_self hxp hvp _ hδv (by linarith))

/-- **The linearized operator along the associativity family pre-glued at its output end has
closed range.** Under the hypotheses of `memLp_floerConformalJetCoeff_preglueEnd_of_associativity`,
let `J` be compatible with `ω` on the sphere minus the centers, let the loops `x_i` be orbits of
`H_i` starting at nondegenerate fixed points of their time-one maps, let `x` and `y` be orbits of
the end Hamiltonian `H'(t, y) = -Hout(-t, y)` of the output end, with `y` nondegenerate, and let
these Hamiltonians have globally Lipschitz suspended vector fields. Then for `R > 2` the
realization `D_{w_R} : W^{1,2}_0 → L²` of the linearized Floer operator of `K_τ` along
`w_R = preglueEnd ∞ x u v R` on the sphere minus the centers has closed range. -/
theorem isClosed_range_floerConformalSobolevOperator_preglueEnd_of_associativity
    (ω : SymplecticForm V) (hL : 4 < L) (τ : ℝ) (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContDiff ℝ 2 (uncurry (H i))) (hHout : Periodic Hout 1)
    (hHouts : ContDiff ℝ 2 (uncurry Hout)) (hG : Periodic G 1) (hGs : ContDiff ℝ 2 (uncurry G))
    (hG' : Periodic G' 1) (hG's : ContDiff ℝ 2 (uncurry G')) {Λ : Fin 3 → ℝ≥0}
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
    (hJout : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jout p.1 p.2).toLinearMap.toContinuousLinearMap)
    {J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJ : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i) → ∀ y, ContDiffAt ℝ 1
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
    (hu : ContDiffOn ℝ 1 u {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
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
    (hux : ∀ i, TendstoUniformlyOn
      (fun s t ↦ u (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z) (s, t)))
      (xin i) atTop (Icc 0 1))
    (hδ : ∀ i, TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (H i t))
      (u ∘ realChart fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z) (s, t))
      0 atTop (Icc 0 1))
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Jout p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p y ↦ -Hout (-p.2) y) v z = 0)
    {y : ℝ → V} (hy : ∀ t, HasDerivAt y (ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y) (y t)) t)
    (hndy : IsNondegenerateFixedPt 𝓘(ℝ, V)
      (ω.timeDependentHamiltonianFlow (fun t y ↦ -Hout (-t) y) hXout 0 1) (y 0))
    (hvy : TendstoUniformlyOn (fun s t ↦ v (s, t)) y atTop (Icc 0 1))
    (hδv : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField fun y ↦ -Hout (-t) y) v (s, t)) 0 atTop (Icc 0 1))
    {R : ℝ} (hR : 2 < R) :
    IsClosed ((ω.floerConformalSobolevOperator
      {z | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
      (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y
        Complex.I) (preglueEnd inf x u v R)).range :
      Set (Lp V 2 (volume.restrict
        {z | ∀ i, Complex.equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}))) := by
  obtain ⟨ha, hsep, hout⟩ :=
    associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le (L := L)
      (by linarith) τ
  have hc (j : Fin 3) : ‖associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j‖ ≤
      2 * Real.exp (2 * π) := by
    linarith [hout j, norm_nonneg (associativityScale (Real.exp (-(2 * π * L)) / 4) τ j)]
  have hU := isOpen_forall_ne (ι := Fin 3) Complex.equivRealProdCLM.symm.continuous
    (c := associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)
  have hHoutd (t : ℝ) : Differentiable ℝ (Hout t) :=
    (hHouts.differentiable two_ne_zero).comp (differentiable_const t |>.prodMk differentiable_id)
  have hHe : ContDiff ℝ 1 (uncurry fun t y ↦ -Hout (-t) y) :=
    (hHouts.comp ((contDiff_neg.comp contDiff_fst).prodMk contDiff_snd)).neg.of_le one_le_two
  have hx₁ : ContDiff ℝ 1 x := ω.contDiff_one_of_hasDerivAt_hamiltonianVectorField hHe hx
  obtain ⟨hFw, hFwout⟩ := ω.isComplexLinearMap_perturbedFDeriv_associativityPerturbation_preglueEnd
    (H := H) (G := G) (G' := G') (by linarith) τ hHout hHoutd hJoutq hx₁ hxp hu hF hv hvp hvF hR
  obtain ⟨huxw, hδw⟩ := tendstoUniformlyOn_preglueEnd_realChart_of_associativity (x := x) (v := v)
    (by linarith) τ hux hδ hR
  have hw : ContDiffOn ℝ 1 (preglueEnd inf x u v R) {z : ℝ × ℝ | ∀ i,
      Complex.equivRealProdCLM.symm z ≠ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i} := by
    rw [← preglueAffineEnd_zero_one]
    exact contDiffOn_preglueAffineEnd_inf one_ne_zero hx₁ hxp hv hvp (by linarith) hU hu
  -- The end structures are compatible with `ω`, as values of `J` off the centers.
  have hJex (i : Fin 3) (t : ℝ) : ω.Compatible (Je i t (xin i t)) := by
    rw [← hJeq i (3, t) (by norm_num)]
    exact hJc _ (equivRealProdCLM_symm_realChart_add_mul_cylindricalEndLift_ne hsep (ha i)
      (by norm_num)) _
  have hJouty (t : ℝ) : ω.Compatible (Jout t (y t)) := by
    rw [← hJoutq (3, t) (by norm_num)]
    exact hJc _ (equivRealProdCLM_symm_positiveEndChart_inf_ne hc (by norm_num)) _
  -- Beyond the height `R + 2` of every end, `w_R` solves the Floer equation; its end orbits are
  -- those of `u` on the input ends and `y` on the output end.
  exact ω.isClosed_range_floerConformalSobolevOperator_associativityPerturbation hH hHs hHout
    hHouts hG hGs hG' hG's hL τ hX hxin hnd hJe hJex hXout hy hndy hJout hJouty (R₁ := R + 2)
    (fun i ζ hζ ↦ hJeq i ζ (by linarith)) (fun ζ hζ ↦ hJoutq ζ (by linarith))
    (fun z hz ↦ hJ z hz _) (fun z hz ↦ hw.contDiffAt (hU.mem_nhds hz)) (fun z hz ↦ hJc z hz _)
    (fun i ζ hζ ↦ hFw i ζ (by linarith)) (fun ζ hζ ↦ hFwout ζ (by linarith)) huxw hδw
    (tendstoUniformlyOn_preglueEnd_positiveEndChart_self hxp hvp hvy (by linarith))
    (tendstoUniformlyOn_sliceDefect_preglueEnd_positiveEndChart_self hxp hvp _ hδv (by linarith))

end OutputEnd

section InputEnd

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {H : Fin 3 → ℝ → V → ℝ} {Hout G G' : ℝ → V → ℝ} {L : ℝ}

omit [FiniteDimensional ℝ V] in
/-- Beyond the height `1` of an end `e` other than the input end `i` of the associativity
configuration, the map pre-glued at the input end `i` with gluing parameter `R > 2` agrees with
`u`: there the longitudinal coordinate of the end `i` is at most `1`. -/
private theorem preglueAffineEnd_eventuallyEq_movingEndChart_of_associativity (hL : 2 < L)
    (τ : ℝ) (i : Fin 3) {e : Option (Fin 3)} (he : e ≠ some i) {ζ : ℝ × ℝ} (hζ : 1 < ζ.1)
    {x : ℝ → V} {u v : ℝ × ℝ → V} {R : ℝ} (hR : 2 < R) :
    preglueAffineEnd (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i)
      (associativityScale (Real.exp (-(2 * π * L)) / 4) τ i) zero x u v R =ᶠ[𝓝
        (movingEndChart (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)
          (associativityScale (Real.exp (-(2 * π * L)) / 4) τ) e ζ)] u := by
  obtain ⟨ha, hsep, hout⟩ :=
    associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le (L := L)
      (by linarith) τ
  have h := movingEndCoord_le_one_of_ne hsep hout (e := e) (e' := some i) he
    (by rw [movingEndCoord_movingEndChart fun j _ ↦ ha j]; exact hζ)
  rw [movingEndCoord_some_eq_fst_positiveEndCoord] at h
  refine preglueAffineEnd_eventuallyEq_of_lt (ha i) ?_ (by linarith)
  rw [endCenter_zero, mul_zero, add_zero]
  cases e with
  | none =>
    rw [movingEndChart_none]
    exact equivRealProdCLM_symm_positiveEndChart_inf_ne
      (fun j ↦ by linarith [hout j, norm_nonneg (associativityScale (Real.exp (-(2 * π * L)) / 4)
        τ j)]) hζ i
  | some j =>
    rw [movingEndChart_some]
    exact equivRealProdCLM_symm_realChart_add_mul_cylindricalEndLift_ne hsep (ha j)
      (by linarith) i

/-- **The map pre-glued at an input end of the associativity family solves the Floer equation far
out on every end.** Let `L > 2`, let `K_τ` be the associativity family at the parameter `τ`, with
the input ends charted by `ψ_j = realChart (z ↦ c_j + a_j φ₀(z))`, and let `H_i` be a one-periodic
Hamiltonian differentiable in the target point. Let the structure be `J_i(t)` beyond the height `2`
of `ψ_i`. Let `u` be `C¹` on the sphere minus the centers `c_j` and solve the Floer equation of
`K_τ` beyond the height `2` of the other input ends and of the output end, and let `v` be a `C¹`
Floer cylinder for `J_i(t)` and `H_i(t) dt`, of period one in `t` like the `C¹` loop `x`. Then for
`R > 2` the map `w_R = preglueAffineEnd c_i a_i 0 x u v R` solves the Floer equation of `K_τ`
beyond the height `2` of the other input ends and of the output end, where it is `u`, and beyond
the height `R + 1` of the end `i`, where it is the translate of `v`. -/
theorem isComplexLinearMap_perturbedFDeriv_associativityPerturbation_preglueAffineEnd
    (ω : SymplecticForm V) (hL : 2 < L) (τ : ℝ) (i : Fin 3) (hH : Periodic (H i) 1)
    (hHd : ∀ t, Differentiable ℝ (H i t)) {J : ℝ × ℝ → V → AlmostComplexStructure V}
    {Ji : ℝ → V → AlmostComplexStructure V}
    (hJi : ∀ ζ : ℝ × ℝ, 2 < ζ.1 →
      J (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z) ζ) =
          Ji ζ.2)
    {x : ℝ → V} (hx : ContDiff ℝ 1 x) (hxp : Periodic x 1) {u v : ℝ × ℝ → V}
    (hu : ContDiffOn ℝ 1 u {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i})
    (hF : ∀ j, j ≠ i → ∀ ζ : ℝ × ℝ, 2 < ζ.1 →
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
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Ji p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H i p.2) v z = 0)
    {R : ℝ} (hR : 2 < R) :
    (∀ j, j ≠ i → ∀ ζ : ℝ × ℝ, 2 < ζ.1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j +
            associativityScale (Real.exp (-(2 * π * L)) / 4) τ j * zero.cylindricalEndLift z) ζ)
          (preglueAffineEnd (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i)
            (associativityScale (Real.exp (-(2 * π * L)) / 4) τ i) zero x u v R
            (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j +
              associativityScale (Real.exp (-(2 * π * L)) / 4) τ j * zero.cylindricalEndLift z)
              ζ)))
        (ω.perturbedFDeriv
          (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y
            1)
          (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y
            Complex.I)
          (preglueAffineEnd (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i)
            (associativityScale (Real.exp (-(2 * π * L)) / 4) τ i) zero x u v R)
          (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j +
            associativityScale (Real.exp (-(2 * π * L)) / 4) τ j * zero.cylindricalEndLift z) ζ) :
          ℝ × ℝ →ₗ[ℝ] V)) ∧
    (∀ ζ : ℝ × ℝ, R + 1 < ζ.1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
            associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z) ζ)
          (preglueAffineEnd (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i)
            (associativityScale (Real.exp (-(2 * π * L)) / 4) τ i) zero x u v R
            (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
              associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z)
              ζ)))
        (ω.perturbedFDeriv
          (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y
            1)
          (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y
            Complex.I)
          (preglueAffineEnd (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i)
            (associativityScale (Real.exp (-(2 * π * L)) / 4) τ i) zero x u v R)
          (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
            associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z) ζ) :
          ℝ × ℝ →ₗ[ℝ] V)) ∧
    ∀ ζ : ℝ × ℝ, 2 < ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (positiveEndChart inf ζ)
        (preglueAffineEnd (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i)
          (associativityScale (Real.exp (-(2 * π * L)) / 4) τ i) zero x u v R
          (positiveEndChart inf ζ)))
      (ω.perturbedFDeriv
        (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y
          Complex.I)
        (preglueAffineEnd (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i)
          (associativityScale (Real.exp (-(2 * π * L)) / 4) τ i) zero x u v R)
        (positiveEndChart inf ζ) : ℝ × ℝ →ₗ[ℝ] V) := by
  obtain ⟨ha, hsep, -⟩ :=
    associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le (L := L)
      (by linarith) τ
  refine ⟨fun j hj ζ hζ ↦ ?_, fun ζ hζ ↦ ?_, fun ζ hζ ↦ ?_⟩
  · -- On another input end, `w_R` agrees with `u` near the point.
    have heq := preglueAffineEnd_eventuallyEq_movingEndChart_of_associativity (x := x) (u := u)
      (v := v) hL τ i (e := some j) (by simpa using hj) (by linarith : 1 < ζ.1) hR
    rw [movingEndChart_some] at heq
    rw [ω.perturbedFDeriv_congr_of_eventuallyEq _ _ heq, heq.eq_of_nhds]
    exact hF j hj ζ hζ
  · -- On the end `i`, beyond the height `R + 1`, `w_R` is the translate of `v`.
    have hw : ContDiffOn ℝ 1
        (preglueAffineEnd (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i)
        (associativityScale (Real.exp (-(2 * π * L)) / 4) τ i) zero x u v R) {z : ℝ × ℝ | ∀ i,
          Complex.equivRealProdCLM.symm z ≠
            associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i} :=
      contDiffOn_preglueAffineEnd (ha i) hx hxp hv hvp (by linarith)
        (isOpen_forall_ne Complex.equivRealProdCLM.symm.continuous)
        (fun z hz ↦ by rw [endCenter_zero, mul_zero, add_zero]; exact hz i) hu
    have hHe : positiveEndHamiltonian (fun _ : Puncture ↦ H i) zero = H i :=
      positiveEndHamiltonian_of_endSign_eq_one _ endSign_zero
    have h :=
      ω.isComplexLinearMap_perturbedFDeriv_preglueAffineEnd_realChart_add_mul_positiveEndChart
      (q := zero) (ha i) (K := associativityPerturbation H Hout G G' L τ) (H := fun _ ↦ H i)
      (T₀ := 2) (fun w y hw ↦ associativityPerturbation_add_mul_comp_mul_eq_smul_endAngularForm hL
        τ hH hw y) hH hHd (J := J) (Jq := Ji) hxp hvp (by simpa only [hHe] using hvF)
      (by linarith : (0 : ℝ) ≤ R) (by linarith) hζ
      (by rw [realChart_add_mul_positiveEndChart_zero]; exact hJi ζ (by linarith))
      (by
        rw [realChart_add_mul_positiveEndChart_zero]
        exact (hw.differentiableOn one_ne_zero).differentiableAt
          ((isOpen_forall_ne Complex.equivRealProdCLM.symm.continuous).mem_nhds
            (equivRealProdCLM_symm_realChart_add_mul_cylindricalEndLift_ne hsep (ha i)
              (by linarith))))
    simpa only [realChart_add_mul_positiveEndChart_zero] using h
  · -- On the output end, `w_R` agrees with `u` near the point.
    have heq := preglueAffineEnd_eventuallyEq_movingEndChart_of_associativity (x := x) (u := u)
      (v := v) hL τ i (e := none) (by simp) (by linarith : 1 < ζ.1) hR
    rw [movingEndChart_none] at heq
    rw [ω.perturbedFDeriv_congr_of_eventuallyEq _ _ heq, heq.eq_of_nhds]
    exact hFout ζ hζ

omit [FiniteDimensional ℝ V] in
/-- The end loops and slice defects of the map pre-glued at the input end `i` of the associativity
family, for `R > 2`: on the other ends they are those of `u`, and on the end `i` those of `v` as
`s → ∞`. -/
private theorem tendstoUniformlyOn_preglueAffineEnd_of_associativity (hL : 2 < L) (τ : ℝ)
    (i : Fin 3) {X : Fin 3 → ℝ → V → V} {Xout : ℝ → V → V} {x y xout : ℝ → V}
    {xin : Fin 3 → ℝ → V} {u v : ℝ × ℝ → V}
    (hux : ∀ j, j ≠ i → TendstoUniformlyOn
      (fun s t ↦ u (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ j * zero.cylindricalEndLift z) (s, t)))
      (xin j) atTop (Icc 0 1))
    (hδ : ∀ j, j ≠ i → TendstoUniformlyOn (fun s t ↦ sliceDefect (X j)
      (u ∘ realChart fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ j * zero.cylindricalEndLift z) (s, t))
      0 atTop (Icc 0 1))
    (huxout : TendstoUniformlyOn (fun s t ↦ u (positiveEndChart inf (s, t))) xout atTop
      (Icc 0 1))
    (hδout : TendstoUniformlyOn (fun s t ↦ sliceDefect Xout (u ∘ positiveEndChart inf) (s, t)) 0
      atTop (Icc 0 1))
    (hxp : Periodic x 1) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvy : TendstoUniformlyOn (fun s t ↦ v (s, t)) y atTop (Icc 0 1))
    (hδv : TendstoUniformlyOn (fun s t ↦ sliceDefect (X i) v (s, t)) 0 atTop (Icc 0 1))
    {R : ℝ} (hR : 2 < R) :
    (∀ j, TendstoUniformlyOn (fun s t ↦
      preglueAffineEnd (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i)
        (associativityScale (Real.exp (-(2 * π * L)) / 4) τ i) zero x u v R
        (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j +
          associativityScale (Real.exp (-(2 * π * L)) / 4) τ j * zero.cylindricalEndLift z)
          (s, t)))
      (update xin i y j) atTop (Icc 0 1)) ∧
    (∀ j, TendstoUniformlyOn (fun s t ↦ sliceDefect (X j)
      (preglueAffineEnd (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i)
        (associativityScale (Real.exp (-(2 * π * L)) / 4) τ i) zero x u v R ∘ realChart fun z ↦
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j +
            associativityScale (Real.exp (-(2 * π * L)) / 4) τ j * zero.cylindricalEndLift z)
        (s, t)) 0 atTop (Icc 0 1)) ∧
    TendstoUniformlyOn (fun s t ↦
      preglueAffineEnd (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i)
        (associativityScale (Real.exp (-(2 * π * L)) / 4) τ i) zero x u v R
        (positiveEndChart inf (s, t))) xout atTop (Icc 0 1) ∧
    TendstoUniformlyOn (fun s t ↦ sliceDefect Xout
      (preglueAffineEnd (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i)
        (associativityScale (Real.exp (-(2 * π * L)) / 4) τ i) zero x u v R ∘
          positiveEndChart inf) (s, t)) 0 atTop (Icc 0 1) := by
  obtain ⟨ha, -, -⟩ :=
    associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le (L := L)
      (by linarith) τ
  -- Beyond the height `1` of the other ends, `w_R` agrees with `u`.
  have hin (j : Fin 3) (hj : j ≠ i) (ζ : ℝ × ℝ) (hζ : 1 < ζ.1) :=
    preglueAffineEnd_eventuallyEq_movingEndChart_of_associativity (x := x) (u := u) (v := v) hL τ
      i (e := some j) (by simpa using hj) hζ hR
  have hout (ζ : ℝ × ℝ) (hζ : 1 < ζ.1) :=
    preglueAffineEnd_eventuallyEq_movingEndChart_of_associativity (x := x) (u := u) (v := v) hL τ
      i (e := none) (by simp) hζ hR
  simp only [movingEndChart_some, movingEndChart_none] at hin hout
  refine ⟨fun j ↦ ?_, fun j ↦ ?_, (huxout.congr ((eventually_gt_atTop 1).mono
    fun s hs t _ ↦ (hout (s, t) hs).eq_of_nhds.symm)),
    tendstoUniformlyOn_sliceDefect_comp_of_eventuallyEq (a := 1)
      (contDiff_positiveEndChart inf 0).continuous hout hδout⟩
  · rcases eq_or_ne j i with rfl | hj
    · -- On the end `j`, beyond the height `R + 1`, the loops are those of `v`.
      rw [update_self]
      simpa only [realChart_add_mul_positiveEndChart_zero] using
        tendstoUniformlyOn_preglueAffineEnd_realChart_add_mul_positiveEndChart (q := zero)
          (c := associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j) (u := u) (ha j) hxp hvp hvy
          (by linarith)
    · rw [update_of_ne hj]
      exact (hux j hj).congr ((eventually_gt_atTop 1).mono
        fun s hs t _ ↦ (hin j hj (s, t) hs).eq_of_nhds.symm)
  · rcases eq_or_ne j i with rfl | hj
    · simpa only [realChart_add_mul_comp_positiveEndChart_zero] using
        tendstoUniformlyOn_sliceDefect_preglueAffineEnd_realChart_add_mul_positiveEndChart
          (q := zero) (c := associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j) (u := u) (ha j)
          hxp hvp (X j) hδv (by linarith)
    · exact tendstoUniformlyOn_sliceDefect_comp_of_eventuallyEq (a := 1)
        (TauCeti.Complex.contDiff_realChart (n := 0) (by fun_prop)).continuous (hin j hj) (hδ j hj)

/-- **The coefficient field along the associativity family pre-glued at an input end is
essentially bounded.** Let the Hamiltonians `H j`, `Hout`, `G` and `G'` be jointly `C²` of period
one, let `L > 4`, and let `K_τ` be the associativity family at the parameter `τ`, with input-end
charts `ψ_j = realChart (z ↦ c_j + a_j φ₀(z))` and output-end chart `φ'_∞`. Let `J` be `C¹` on the
sphere minus the centers jointly with the target point, equal beyond the height `2` of `ψ_j` to the
`C¹` family `J_e,j(t)` and beyond the height `2` of `φ'_∞` to the `C¹` family `J_∞(t)`. Let `u` be
`C¹` on the sphere minus the centers and solve the Floer equation of `K_τ` beyond the height `2` of
the input ends `j ≠ i` and of the output end, with loops converging there uniformly to loops
continuous on `[0, 1]` and slice defects tending uniformly to zero. Let `v` be a `C¹` Floer cylinder
for `J_e,i(t)` and `H_i(t) dt`, of period one in `t` like the `C¹` loop `x_i`, whose loops converge
uniformly to a loop `y` continuous on `[0, 1]` as `s → ∞`, with slice defects tending to zero. Then
for `R > 2` the coefficient field of the linearized Floer operator of `K_τ` on conformal jets along
`w_R = preglueAffineEnd c_i a_i 0 x_i u v R` is essentially bounded on the sphere minus the
centers. -/
theorem memLp_floerConformalJetCoeff_preglueAffineEnd_of_associativity (ω : SymplecticForm V)
    (hL : 4 < L) (τ : ℝ) (hH : ∀ i, Periodic (H i) 1) (hHs : ∀ i, ContDiff ℝ 2 (uncurry (H i)))
    (hHout : Periodic Hout 1) (hHouts : ContDiff ℝ 2 (uncurry Hout)) (hG : Periodic G 1)
    (hGs : ContDiff ℝ 2 (uncurry G)) (hG' : Periodic G' 1) (hG's : ContDiff ℝ 2 (uncurry G'))
    (i : Fin 3) {xin : Fin 3 → ℝ → V} (hxin : ∀ j, j ≠ i → ContinuousOn (xin j) (Icc 0 1))
    (hx : ContDiff ℝ 1 (xin i)) (hxp : Periodic (xin i) 1) {xout : ℝ → V}
    (hxout : ContinuousOn xout (Icc 0 1)) {Je : Fin 3 → ℝ → V → AlmostComplexStructure V}
    (hJe : ∀ j, ContDiff ℝ 1 fun p : ℝ × V ↦ (Je j p.1 p.2).toLinearMap.toContinuousLinearMap)
    {Jout : ℝ → V → AlmostComplexStructure V}
    (hJout : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jout p.1 p.2).toLinearMap.toContinuousLinearMap)
    {J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJ : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i) → ∀ y, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    (hJeq : ∀ j (ζ : ℝ × ℝ), 2 < ζ.1 →
      J (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ j * zero.cylindricalEndLift z) ζ) =
        Je j ζ.2)
    (hJoutq : ∀ ζ : ℝ × ℝ, 2 < ζ.1 → J (positiveEndChart inf ζ) = Jout ζ.2) {u v : ℝ × ℝ → V}
    (hu : ContDiffOn ℝ 1 u {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i})
    (hF : ∀ j, j ≠ i → ∀ ζ : ℝ × ℝ, 2 < ζ.1 →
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
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je i p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H i p.2) v z = 0)
    {y : ℝ → V} (hy : ContinuousOn y (Icc 0 1))
    (hvy : TendstoUniformlyOn (fun s t ↦ v (s, t)) y atTop (Icc 0 1))
    (hδv : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (H i t)) v (s, t)) 0 atTop (Icc 0 1))
    {R : ℝ} (hR : 2 < R) :
    MemLp (ω.floerConformalJetCoeff
        (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦
          associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y Complex.I)
        (preglueAffineEnd (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i)
          (associativityScale (Real.exp (-(2 * π * L)) / 4) τ i) zero (xin i) u v R)) ∞
        (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}) := by
  obtain ⟨ha, hsep, hout⟩ :=
    associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le (L := L)
      (by linarith) τ
  have hU := isOpen_forall_ne (ι := Fin 3) Complex.equivRealProdCLM.symm.continuous
    (c := associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)
  have hHd (t : ℝ) : Differentiable ℝ (H i t) :=
    ((hHs i).differentiable two_ne_zero).comp (differentiable_const t |>.prodMk differentiable_id)
  obtain ⟨hFw, hFwi, hFwout⟩ :=
    ω.isComplexLinearMap_perturbedFDeriv_associativityPerturbation_preglueAffineEnd (G := G)
      (G' := G') (by linarith) τ i (hH i) hHd (hJeq i) hx hxp hu hF hFout hv hvp hvF hR
  obtain ⟨huxw, hδw, huxoutw, hδoutw⟩ := tendstoUniformlyOn_preglueAffineEnd_of_associativity
    (X := fun j t ↦ ω.hamiltonianVectorField (H j t)) (by linarith) τ i hux hδ huxout hδout hxp
    hvp hvy hδv hR
  have hw := contDiffOn_preglueAffineEnd (ha i) hx hxp hv hvp (by linarith) hU
    (fun z hz ↦ by rw [endCenter_zero, mul_zero, add_zero]; exact hz i) hu
  -- Beyond the height `R + 2` of every end, the family is the datum of the moving input ends and
  -- `w_R` solves its Floer equation; its end loops are `y` on the end `i` and those of `u`
  -- elsewhere.
  refine ω.memLp_floerConformalJetCoeff_of_movingEnds hH hHs hHout hHouts ha hsep hout (x := update
    xin i y) (fun j ↦ ?_) hJe hxout hJout (R₁ := R + 2) (fun j ζ hζ ↦ hJeq j ζ (by linarith))
    (fun ζ hζ ↦ hJoutq ζ (by linarith))
    (fun j ζ hζ ↦ associativityPerturbation_realChart_apply_one_eq_and_apply_I_eq (by linarith) hH
      j (by linarith))
    (fun ζ hζ ↦ associativityPerturbation_positiveEndChart_inf_apply_one_eq_and_apply_I_eq
      (by linarith) hHout (by linarith)) (fun z hz ↦ hJ z hz _)
    (fun z hz ↦ contDiffAt_uncurry_associativityPerturbation hH hHs hHout hHouts hG hGs hG' hG's
      hL hz _ 1)
    (fun z hz ↦ contDiffAt_uncurry_associativityPerturbation hH hHs hHout hHouts hG hGs hG' hG's
      hL hz _ Complex.I) (fun z hz ↦ hw.contDiffAt (hU.mem_nhds hz))
    (fun j ζ hζ ↦ ?_) (fun ζ hζ ↦ hFwout ζ (by linarith)) huxw hδw huxoutw hδoutw
  · rcases eq_or_ne j i with rfl | hj
    · rwa [update_self]
    · rw [update_of_ne hj]
      exact hxin j hj
  · rcases eq_or_ne j i with rfl | hj
    · exact hFwi ζ (by linarith)
    · exact hFw j hj ζ (by linarith)

/-- **The linearized operator along the associativity family pre-glued at an input end has closed
range.** Under the hypotheses of
`memLp_floerConformalJetCoeff_preglueAffineEnd_of_associativity`, let `J` be compatible with `ω` on
the sphere minus the centers, let the loops `x_j` be orbits of `H_j`, starting at nondegenerate
fixed points of their time-one maps for `j ≠ i`, let `y` be an orbit of `H_i` starting at a
nondegenerate fixed point, let the output loop be an orbit of the end Hamiltonian
`H'(t, y) = -Hout(-t, y)` starting at a nondegenerate fixed point, and let these Hamiltonians have
globally Lipschitz suspended vector fields. Then for `R > 2` the realization
`D_{w_R} : W^{1,2}_0 → L²` of the linearized Floer operator of `K_τ` along
`w_R = preglueAffineEnd c_i a_i 0 x_i u v R` on the sphere minus the centers has closed range. -/
theorem isClosed_range_floerConformalSobolevOperator_preglueAffineEnd_of_associativity
    (ω : SymplecticForm V) (hL : 4 < L) (τ : ℝ) (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContDiff ℝ 2 (uncurry (H i))) (hHout : Periodic Hout 1)
    (hHouts : ContDiff ℝ 2 (uncurry Hout)) (hG : Periodic G 1) (hGs : ContDiff ℝ 2 (uncurry G))
    (hG' : Periodic G' 1) (hG's : ContDiff ℝ 2 (uncurry G')) (i : Fin 3) {Λ : Fin 3 → ℝ≥0}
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
    {Jout : ℝ → V → AlmostComplexStructure V}
    (hJout : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jout p.1 p.2).toLinearMap.toContinuousLinearMap)
    {J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJ : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i) → ∀ y, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    (hJc : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i) → ∀ y, ω.Compatible (J z y))
    (hJeq : ∀ j (ζ : ℝ × ℝ), 2 < ζ.1 →
      J (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ j * zero.cylindricalEndLift z) ζ) =
        Je j ζ.2)
    (hJoutq : ∀ ζ : ℝ × ℝ, 2 < ζ.1 → J (positiveEndChart inf ζ) = Jout ζ.2) {u v : ℝ × ℝ → V}
    (hu : ContDiffOn ℝ 1 u {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i})
    (hF : ∀ j, j ≠ i → ∀ ζ : ℝ × ℝ, 2 < ζ.1 →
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
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je i p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H i p.2) v z = 0)
    {y : ℝ → V} (hy : ∀ t, HasDerivAt y (ω.hamiltonianVectorField (H i t) (y t)) t)
    (hndy : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow (H i) (hX i) 0 1) (y 0))
    (hvy : TendstoUniformlyOn (fun s t ↦ v (s, t)) y atTop (Icc 0 1))
    (hδv : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (H i t)) v (s, t)) 0 atTop (Icc 0 1))
    {R : ℝ} (hR : 2 < R) :
    IsClosed ((ω.floerConformalSobolevOperator
      {z | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
      (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y
        Complex.I)
      (preglueAffineEnd (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i)
        (associativityScale (Real.exp (-(2 * π * L)) / 4) τ i) zero (xin i) u v R)).range :
      Set (Lp V 2 (volume.restrict
        {z | ∀ i, Complex.equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}))) := by
  obtain ⟨ha, hsep, hout⟩ :=
    associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le (L := L)
      (by linarith) τ
  have hU := isOpen_forall_ne (ι := Fin 3) Complex.equivRealProdCLM.symm.continuous
    (c := associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)
  have hHd (t : ℝ) : Differentiable ℝ (H i t) :=
    ((hHs i).differentiable two_ne_zero).comp (differentiable_const t |>.prodMk differentiable_id)
  have hx₁ : ContDiff ℝ 1 (xin i) :=
    ω.contDiff_one_of_hasDerivAt_hamiltonianVectorField ((hHs i).of_le one_le_two) (hxin i)
  obtain ⟨hFw, hFwi, hFwout⟩ :=
    ω.isComplexLinearMap_perturbedFDeriv_associativityPerturbation_preglueAffineEnd (G := G)
      (G' := G') (by linarith) τ i (hH i) hHd (hJeq i) hx₁ hxp hu hF hFout hv hvp hvF hR
  obtain ⟨huxw, hδw, huxoutw, hδoutw⟩ := tendstoUniformlyOn_preglueAffineEnd_of_associativity
    (X := fun j t ↦ ω.hamiltonianVectorField (H j t)) (by linarith) τ i hux hδ huxout hδout hxp
    hvp hvy hδv hR
  have hw := contDiffOn_preglueAffineEnd (ha i) hx₁ hxp hv hvp (by linarith) hU
    (fun z hz ↦ by rw [endCenter_zero, mul_zero, add_zero]; exact hz i) hu
  -- The end orbits of `w_R` are `y` on the end `i` and those of `u` elsewhere.
  have hxin' : ∀ j t, HasDerivAt (update xin i y j)
      (ω.hamiltonianVectorField (H j t) (update xin i y j t)) t :=
    (forall_update_iff xin fun j xj ↦ ∀ t, HasDerivAt xj
      (ω.hamiltonianVectorField (H j t) (xj t)) t).2 ⟨hy, fun j _ ↦ hxin j⟩
  have hnd' : ∀ j, IsNondegenerateFixedPt 𝓘(ℝ, V)
      (ω.timeDependentHamiltonianFlow (H j) (hX j) 0 1) (update xin i y j 0) :=
    (forall_update_iff xin fun j xj ↦ IsNondegenerateFixedPt 𝓘(ℝ, V)
      (ω.timeDependentHamiltonianFlow (H j) (hX j) 0 1) (xj 0)).2 ⟨hndy, hnd⟩
  -- The end structures are compatible with `ω`, as values of `J` off the centers.
  have hJex (j : Fin 3) (t : ℝ) : ω.Compatible (Je j t (update xin i y j t)) := by
    rw [← hJeq j (3, t) (by norm_num)]
    exact hJc _ (equivRealProdCLM_symm_realChart_add_mul_cylindricalEndLift_ne hsep (ha j)
      (by norm_num)) _
  have hJoutx (t : ℝ) : ω.Compatible (Jout t (xout t)) := by
    rw [← hJoutq (3, t) (by norm_num)]
    exact hJc _ (equivRealProdCLM_symm_positiveEndChart_inf_ne (fun j ↦ by
      linarith [hout j, norm_nonneg (associativityScale (Real.exp (-(2 * π * L)) / 4) τ j)])
      (by norm_num)) _
  refine ω.isClosed_range_floerConformalSobolevOperator_associativityPerturbation hH hHs hHout
    hHouts hG hGs hG' hG's hL τ hX hxin' hnd' hJe hJex hXout hxout hndout hJout hJoutx
    (R₁ := R + 2) (fun j ζ hζ ↦ hJeq j ζ (by linarith)) (fun ζ hζ ↦ hJoutq ζ (by linarith))
    (fun z hz ↦ hJ z hz _) (fun z hz ↦ hw.contDiffAt (hU.mem_nhds hz)) (fun z hz ↦ hJc z hz _)
    (fun j ζ hζ ↦ ?_) (fun ζ hζ ↦ hFwout ζ (by linarith)) huxw hδw huxoutw hδoutw
  rcases eq_or_ne j i with rfl | hj
  · exact hFwi ζ (by linarith)
  · exact hFw j hj ζ (by linarith)

end InputEnd

end TauCeti.SymplecticForm

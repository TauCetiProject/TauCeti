/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Plane.Fredholm
public import TauCeti.Geometry.Symplectic.Floer.Plane.Pregluing

import TauCeti.Geometry.Symplectic.Floer.Plane.End.Lift
import TauCeti.MeasureTheory.Group.Measure

/-!
# The linearized operator along a pre-glued PSS plane is Fredholm

Let `u` be a map on the positive PSS plane `ℂ`, in the real coordinates `ℝ × ℝ ≃ ℂ`, and let `v`
be a Floer cylinder for a period-one Hamiltonian `H` and a family `J_q(t)` of almost complex
structures, of finite energy and with values in a compact set `K`. Read in the end lift
`φ(s, t) = exp (2π (s + i t))` of the plane, the pre-glued plane
`w_R = TauCeti.Floer.PSSPlane.preglueEnd x u v R` of `u` and `v` through a loop `x` is `u` up to
the height `R - 1` and the translate `v(s - 2R, t)` beyond the height `R + 1`
(`TauCeti.Floer.PSSPlane.preglueEnd_realChart_of_add_one_le`). This file proves that the
realization `D_{w_R} : W^{1,2}(ℂ, V) → L²(ℂ, V)` of the linearized Floer operator of the PSS
plane along `w_R` (`TauCeti.SymplecticForm.floerConformalSobolevOperator` for the cylindrical
weight) is Fredholm for every `R ≥ 1`
(`TauCeti.Floer.PSSPlane.isFredholm_floerConformalSobolevOperator_preglueEnd`), when the
one-periodic orbits of `H` in `K` are nondegenerate.

The Fredholm property of the operator of a PSS plane only involves the end of the plane
(`TauCeti.SymplecticForm.isFredholm_floerConformalSobolevOperator_of_finite_energy_positive`), and
the end of `w_R` is the end of the cylinder `v`. So the plane `u` need not solve the Floer
equation, and `x` need not be an orbit: they only enter through the smoothness of `w_R`
(`TauCeti.Floer.PSSPlane.contDiff_preglueEnd`). On the part `‖z‖ > exp (2π (R + 1))` of the plane:

* `w_R` solves the Floer equation of the PSS plane
  (`TauCeti.Floer.PSSPlane.isComplexLinearMap_perturbedFDeriv_preglueEnd`): read in the end lift it
  is a translate of `v`, which solves the Floer equation of the cylinder, and the end lift carries
  the Floer equation of the cylinder back to the plane
  (`TauCeti.SymplecticForm.`
  `isComplexLinearMap_perturbedFDeriv_of_comp_realChart_cylindricalEndLift`);
* the energy of `w_R` is at most that of `v`
  (`TauCeti.Floer.PSSPlane.setLIntegral_floerEnergyDensity_preglueEnd_le`), by the invariance of the
  energy under the end lift and under translations of the cylinder.

The same two facts show that the coefficient field of `D_{w_R}` on conformal jets is essentially
bounded (`TauCeti.Floer.PSSPlane.memLp_floerConformalJetCoeff_preglueEnd`), the hypothesis under
which the cokernel of `D_{w_R}` vanishes for long necks.

This supplies the closed range of `D_{w_R}`, which together with a vanishing cokernel gives its
surjectivity, the linear step of gluing a Floer cylinder to the end of a PSS plane.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  gluing of Floer cylinders to the ends of the PSS planes.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Chapter 10
  and Appendix B, on pre-glued maps and the Fredholm theory of Cauchy–Riemann operators on
  surfaces with cylindrical ends.
-/

public section

open Set Function Filter MeasureTheory
open TauCeti.Complex (realChart contDiff_realChart)
open scoped Topology ENNReal NNReal Real Manifold

namespace TauCeti.Floer.PSSPlane

open SymplecticForm

variable {V : Type*} [NormedAddCommGroup V]

section End

variable [NormedSpace ℝ V] [FiniteDimensional ℝ V] {ω : SymplecticForm V} {H : ℝ → V → ℝ}
  {Jq : ℝ → V → AlmostComplexStructure V} {x : ℝ → V} {u v : ℝ × ℝ → V} {R : ℝ}

/-- **The pre-glued plane solves the Floer equation on its end.** Let `v` be a `C¹` map of period
one in `t` solving the Floer equation `∂_s v + J_q(t) (∂_t v - X_{H_t}(v)) = 0` of the cylinder on
`ℝ × [0, 1]`, for a `C¹` Hamiltonian `H` and a family `J_q` of almost complex structures, both of
period one in time. If `x`, of period one, and `u` are `C¹` and `R ≥ 1`, then the pre-glued plane
`w_R` solves the Floer equation of the positive PSS plane for `H` and the structure `J_q(t)`,
with `t` the angular coordinate, at every point `z` with `‖z‖ > exp (2π (R + 1))`. -/
theorem isComplexLinearMap_perturbedFDeriv_preglueEnd (hH : Periodic H 1)
    (hHs : ContDiff ℝ 1 (uncurry H)) (hJqper : Periodic Jq 1) (hx : ContDiff ℝ 1 x)
    (hxper : Periodic x 1) (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hvper : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jq z.2 (v z))
        (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) v z : ℝ × ℝ →ₗ[ℝ] V))
    (hR : 1 ≤ R) {z : ℝ × ℝ}
    (hz : Real.exp (2 * π * (R + 1)) < ‖Complex.equivRealProdCLM.symm z‖) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (Jq (positive.endCoord (Complex.equivRealProdCLM.symm z)).im (preglueEnd x u v R z))
      (ω.perturbedFDeriv
        (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
        (preglueEnd x u v R) z : ℝ × ℝ →ₗ[ℝ] V) := by
  obtain ⟨ζ, hζ, hζt, rfl⟩ := positive.exists_realChart_cylindricalEndLift_eq hz
  rw [endSign_positive, one_mul] at hζ
  have hw := preglueEnd_realChart_of_add_one_le (u := u) hxper hvper (by linarith) hζ.le ζ.2
  -- Read in the end lift, the pre-glued plane is the translate of `v` by `(-2R, 0)` near `ζ`.
  have heq := ω.perturbedFDeriv_comp_add_right (fun _ _ ↦ 0) (fun w ↦ H w.2) v (-(2 * R), 0) ζ
  simp only [Prod.snd_add, add_zero] at heq
  rw [TauCeti.Complex.equivRealProdCLM_symm_realChart,
    positive.apply_im_endCoord_cylindricalEndLift hJqper, Complex.equivRealProdCLM_symm_apply_im]
  refine isComplexLinearMap_perturbedFDeriv_of_comp_realChart_cylindricalEndLift (T₀ := 2)
    (fun _ y _ hw ↦ perturbation_eq_smul_endAngularForm hw y) hH
    (by rw [endSign_positive, one_mul]; linarith)
    ((contDiff_preglueEnd hx hxper hu hv hvper hR).differentiable one_ne_zero _)
    (fun c ↦ (((contDiff_uncurry_perturbation (p := positive) hH hHs c).comp
      (contDiff_const.prodMk contDiff_id)).differentiable one_ne_zero) _) ?_
  have hloc := preglueEnd_comp_realChart_eventuallyEq (u := u) hxper hvper (by linarith) hζ
  simp only [sub_eq_add_neg, Prod.neg_mk, neg_zero] at hloc
  rw [ω.perturbedFDeriv_congr_of_eventuallyEq _ _ hloc, heq, hw]
  rw [show ζ + (-(2 * R), 0) = (ζ.1 - 2 * R, ζ.2) by ext <;> simp [sub_eq_add_neg]]
  exact hvF _ ⟨mem_univ _, Ico_subset_Icc_self hζt⟩

/-- **The energy of the end of the pre-glued plane.** Let `v` be a `C¹` map of period one in `t`,
for a `C¹` Hamiltonian `H` of period one. If `x`, of period one, and `u` are `C¹` and `R ≥ 1`, the
energy of the pre-glued plane `w_R` for the perturbation of the positive PSS plane over the part
`‖z‖ > exp (2π (R + 1))` of the plane is at most the energy of `v` over the cylinder
`ℝ × [0, 1]` for the cylindrical datum `H(t) dt`. -/
theorem setLIntegral_floerEnergyDensity_preglueEnd_le (hH : Periodic H 1)
    (hHs : ContDiff ℝ 1 (uncurry H)) (hx : ContDiff ℝ 1 x) (hxper : Periodic x 1)
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) (hvper : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hR : 1 ≤ R) :
    ∫⁻ z in {z | Real.exp (2 * π * (R + 1)) < ‖Complex.equivRealProdCLM.symm z‖},
        ENNReal.ofReal (ω.floerEnergyDensity
          (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
          (preglueEnd x u v R) z) ≤
      ∫⁻ z in (univ : Set ℝ) ×ˢ Icc 0 1,
        ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) v z) := by
  set S : Set (ℝ × ℝ) := {s : ℝ | R + 1 < positive.endSign * s} ×ˢ Ico 0 1
  have hS : MeasurableSet S := (measurableSet_lt measurable_const (by fun_prop)).prod
    measurableSet_Ico
  have hS₁ (ζ : ℝ × ℝ) (hζ : ζ ∈ S) : R + 1 < ζ.1 := by simpa using hζ.1
  set f : ℝ × ℝ → ENNReal := fun z ↦
    ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) v z)
  rw [← positive.image_realChart_cylindricalEndLift_prod_Ico (R + 1),
    ← ω.setLIntegral_floerEnergyDensity_comp_realChart_cylindricalEndLift_eq (T₀ := 2) (t₀ := 0)
      (fun _ y _ hw ↦ perturbation_eq_smul_endAngularForm hw y) hH hS
      (fun ζ hζ ↦ by rw [endSign_positive, one_mul]; linarith [hS₁ ζ hζ])
      (fun ζ hζ ↦ by simpa using hζ.2)
      (fun _ _ ↦ (contDiff_preglueEnd hx hxper hu hv hvper hR).differentiable one_ne_zero _)
      (fun _ _ ↦ ((hHs.differentiable one_ne_zero).comp
        (differentiable_const _ |>.prodMk differentiable_id)) _)]
  -- On `S` the energy density of the pre-glued plane in the end lift is that of the translate
  -- of `v`, so its integral over `S` is at most the integral of `f` over the translate of `S`.
  have hfS : ∀ ζ ∈ S, ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2)
      (preglueEnd x u v R ∘ realChart positive.cylindricalEndLift) ζ) =
      ((univ : Set ℝ) ×ˢ Icc 0 1).indicator f (ζ + (-(2 * R), 0)) := fun ζ hζ ↦ by
    have hloc := preglueEnd_comp_realChart_eventuallyEq (u := u) hxper hvper (by linarith)
      (hS₁ ζ hζ)
    simp only [sub_eq_add_neg, Prod.neg_mk, neg_zero] at hloc
    rw [ω.floerEnergyDensity_congr_of_eventuallyEq _ _ hloc,
      floerEnergyDensity_cylindrical_comp_add_right, indicator_of_mem]
    exact ⟨mem_univ _, by simpa using Ico_subset_Icc_self hζ.2⟩
  rw [setLIntegral_congr_fun hS hfS, ← lintegral_indicator
    (MeasurableSet.univ.prod measurableSet_Icc)]
  calc ∫⁻ ζ in S, ((univ : Set ℝ) ×ˢ Icc 0 1).indicator f (ζ + (-(2 * R), 0))
      ≤ ∫⁻ ζ, ((univ : Set ℝ) ×ˢ Icc 0 1).indicator f (ζ + (-(2 * R), 0)) :=
        setLIntegral_le_lintegral _ _
    _ = ∫⁻ ζ, ((univ : Set ℝ) ×ˢ Icc 0 1).indicator f ζ := lintegral_add_right_eq_self _ _

end End

variable [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {H : ℝ → V → ℝ}
  {Jq : ℝ → V → AlmostComplexStructure V} {x : ℝ → V} {u v : ℝ × ℝ → V} {R : ℝ}

omit [FiniteDimensional ℝ V] in
/-- On the part `‖z‖ > exp (2π (R + 1))` of the plane the pre-glued plane is a translate of `v`, so
it takes values in every set containing the values of `v`. -/
private theorem preglueEnd_mem_of_exp_lt {K : Set V} (hxper : Periodic x 1)
    (hvper : ∀ s, Periodic (fun t ↦ v (s, t)) 1) (hvK : ∀ z, v z ∈ K) (hR : 1 ≤ R) {z : ℝ × ℝ}
    (hz : Real.exp (2 * π * (R + 1)) < ‖Complex.equivRealProdCLM.symm z‖) :
    preglueEnd x u v R z ∈ K := by
  obtain ⟨ζ, hζ, -, rfl⟩ := positive.exists_realChart_cylindricalEndLift_eq hz
  rw [endSign_positive, one_mul] at hζ
  rw [preglueEnd_realChart_of_add_one_le hxper hvper (by linarith) hζ.le]
  exact hvK _

/-- **The coefficient field along a pre-glued PSS plane is essentially bounded.** Let `H` be a `C³`
Hamiltonian of period one in time, with globally Lipschitz suspended vector field, whose
one-periodic orbits in a compact set `K` are nondegenerate. Let `J` be a `C¹` family of almost
complex structures on the plane, equal beyond the radius `r₀` to a `C²` family `J_q(t)` of period
one in the angular coordinate, taming `ω` on `K`. Let `v` be a `C³` Floer cylinder for `H` and
`J_q`, of period one in `t`, with finite energy on `ℝ × [0, 1]` and values in `K`. Then for every
`C³` map `u` of the plane, every `C³` loop `x` of period one and every `R ≥ 1`, the coefficient
field on conformal jets of the linearized Floer operator of the positive PSS plane for `H`, for the
cylindrical weight of the plane, along the pre-glued plane
`w_R = TauCeti.Floer.PSSPlane.preglueEnd x u v R` is essentially bounded. -/
theorem memLp_floerConformalJetCoeff_preglueEnd (ω : SymplecticForm V)
    (hH : Periodic H 1) (hHs : ContDiff ℝ 3 (uncurry H)) {L : ℝ≥0}
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H)) {K : Set V}
    (hK : IsCompact K)
    (hJq : ContDiff ℝ 2 fun q : ℝ × V ↦ (Jq q.1 q.2).toLinearMap.toContinuousLinearMap)
    (hJqper : Periodic Jq 1) (hJqK : ∀ t, ∀ y ∈ K, ω.Tames (Jq t y))
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {r₀ : ℝ}
    (hJ : ContDiff ℝ 1 fun q : (ℝ × ℝ) × V ↦ (J q.1 q.2).toLinearMap.toContinuousLinearMap)
    (hJr : ∀ z, r₀ < ‖Complex.equivRealProdCLM.symm z‖ →
      J z = Jq (positive.endCoord (Complex.equivRealProdCLM.symm z)).im)
    (hx : ContDiff ℝ 3 x) (hxper : Periodic x 1) (hu : ContDiff ℝ 3 u) (hv : ContDiff ℝ 3 v)
    (hvper : ∀ s, Periodic (fun t ↦ v (s, t)) 1) (hvK : ∀ z, v z ∈ K)
    (hvF : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jq z.2 (v z))
        (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) v z : ℝ × ℝ →ₗ[ℝ] V))
    (hvE : ∫⁻ z in (univ : Set ℝ) ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) v z) ≠ ⊤)
    (hnd : ∀ x : ℝ → V, Periodic x 1 →
      (∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) → (∀ t, x t ∈ K) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (x 0))
    (hR : 1 ≤ R) :
    MemLp (ω.floerConformalJetCoeff cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
      (preglueEnd x u v R)) ∞ (volume.restrict univ) := by
  have hHs1 : ContDiff ℝ 1 (uncurry H) := hHs.of_le (by norm_num)
  have hw : ContDiff ℝ 3 (preglueEnd x u v R) := contDiff_preglueEnd hx hxper hu hv hvper hR
  -- Beyond the radius `r`, the structure is `J_q(t)` and the pre-glued plane is a translate of `v`.
  set r := max r₀ (Real.exp (2 * π * (R + 1)))
  have hrR {z : ℝ × ℝ} (hz : r < ‖Complex.equivRealProdCLM.symm z‖) :
      Real.exp (2 * π * (R + 1)) < ‖Complex.equivRealProdCLM.symm z‖ :=
    (le_max_right _ _).trans_lt hz
  refine ω.memLp_floerConformalJetCoeff_of_finite_energy_positive hH hHs hL hK hJq hJqper hJqK
    (r := r) (fun _ ↦ hJ.contDiffAt) (fun z hz ↦ hJr z ((le_max_left _ _).trans_lt hz))
    (hw.of_le (by norm_num)) hw.contDiffOn
    (fun z hz ↦ preglueEnd_mem_of_exp_lt hxper hvper hvK hR (hrR hz)) (fun z hz ↦ ?_) ?_ hnd
  · rw [hJr z ((le_max_left _ _).trans_lt hz)]
    exact isComplexLinearMap_perturbedFDeriv_preglueEnd hH hHs1 hJqper (hx.of_le (by norm_num))
      hxper (hu.of_le (by norm_num)) (hv.of_le (by norm_num)) hvper hvF hR (hrR hz)
  · refine ne_top_of_le_ne_top hvE (le_trans ?_ (setLIntegral_floerEnergyDensity_preglueEnd_le hH
      hHs1 (hx.of_le (by norm_num)) hxper (hu.of_le (by norm_num)) (hv.of_le (by norm_num)) hvper
      hR))
    exact lintegral_mono_set fun z hz ↦ hrR hz

/-- **The linearized operator along a pre-glued PSS plane is Fredholm.** Let `H` be a `C⁴`
Hamiltonian of period one in time, with globally Lipschitz suspended vector field, whose
one-periodic orbits in a compact set `K` are nondegenerate. Let `J` be a `C³` family of almost
complex structures on the plane, compatible with `ω` on the disc `‖z‖ ≤ r₀` and equal beyond it to
a `C²` family `J_q(t)` of period one in the angular coordinate, compatible with `ω`. Let `v` be a
`C³` Floer cylinder for `H` and `J_q`, of period one in `t`, with finite energy on `ℝ × [0, 1]`
and values in `K`. Then for every `C³` map `u` of the plane, every `C³` loop `x` of period one and
every `R ≥ 1`, the realization `D_{w_R} : W^{1,2}(ℂ, V) → L²(ℂ, V)` of the linearized Floer
operator of the positive PSS plane for `H` along the pre-glued plane
`w_R = TauCeti.Floer.PSSPlane.preglueEnd x u v R` is Fredholm. -/
theorem isFredholm_floerConformalSobolevOperator_preglueEnd (ω : SymplecticForm V)
    (hH : Periodic H 1) (hHs : ContDiff ℝ 4 (uncurry H)) {L : ℝ≥0}
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H)) {K : Set V}
    (hK : IsCompact K)
    (hJq : ContDiff ℝ 2 fun q : ℝ × V ↦ (Jq q.1 q.2).toLinearMap.toContinuousLinearMap)
    (hJqper : Periodic Jq 1) (hJqc : ∀ t y, ω.Compatible (Jq t y))
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {r₀ : ℝ}
    (hJ : ContDiff ℝ 3 fun q : (ℝ × ℝ) × V ↦ (J q.1 q.2).toLinearMap.toContinuousLinearMap)
    (hJr : ∀ z, r₀ < ‖Complex.equivRealProdCLM.symm z‖ →
      J z = Jq (positive.endCoord (Complex.equivRealProdCLM.symm z)).im)
    (hc : ∀ z, ‖Complex.equivRealProdCLM.symm z‖ ≤ r₀ → ∀ y, ω.Compatible (J z y))
    (hx : ContDiff ℝ 3 x) (hxper : Periodic x 1) (hu : ContDiff ℝ 3 u) (hv : ContDiff ℝ 3 v)
    (hvper : ∀ s, Periodic (fun t ↦ v (s, t)) 1) (hvK : ∀ z, v z ∈ K)
    (hvF : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jq z.2 (v z))
        (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) v z : ℝ × ℝ →ₗ[ℝ] V))
    (hvE : ∫⁻ z in (univ : Set ℝ) ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) v z) ≠ ⊤)
    (hnd : ∀ x : ℝ → V, Periodic x 1 →
      (∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) → (∀ t, x t ∈ K) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (x 0))
    (hR : 1 ≤ R) :
    (ω.floerConformalSobolevOperator univ cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
      (preglueEnd x u v R)).IsFredholm := by
  have hHs1 : ContDiff ℝ 1 (uncurry H) := hHs.of_le (by norm_num)
  -- Beyond the radius `r`, the structure is `J_q(t)` and the pre-glued plane is a translate of `v`.
  set r := max r₀ (Real.exp (2 * π * (R + 1)))
  have hr₀ {z : ℝ × ℝ} (hz : r < ‖Complex.equivRealProdCLM.symm z‖) :
      r₀ < ‖Complex.equivRealProdCLM.symm z‖ := (le_max_left _ _).trans_lt hz
  have hrR {z : ℝ × ℝ} (hz : r < ‖Complex.equivRealProdCLM.symm z‖) :
      Real.exp (2 * π * (R + 1)) < ‖Complex.equivRealProdCLM.symm z‖ :=
    (le_max_right _ _).trans_lt hz
  refine ω.isFredholm_floerConformalSobolevOperator_of_finite_energy_positive hH hHs hL hK hJq
    hJqper (fun t y _ ↦ hJqc t y) (r := r) (fun _ ↦ hJ.contDiffAt)
    (fun z hz ↦ hJr z (hr₀ hz)) (contDiff_preglueEnd hx hxper hu hv hvper hR) (fun z _ ↦ ?_)
    (fun z hz ↦ ?_) (fun z hz ↦ ?_) ?_ hnd
  · -- Compatibility on the disc: from that of `J` on the disc `‖z‖ ≤ r₀`, and of `J_q` beyond.
    rcases le_or_gt ‖Complex.equivRealProdCLM.symm z‖ r₀ with hz | hz
    · exact hc z hz _
    · rw [hJr z hz]
      exact hJqc _ _
  · exact preglueEnd_mem_of_exp_lt hxper hvper hvK hR (hrR hz)
  · rw [hJr z (hr₀ hz)]
    exact isComplexLinearMap_perturbedFDeriv_preglueEnd hH hHs1 hJqper (hx.of_le (by norm_num))
      hxper (hu.of_le (by norm_num)) (hv.of_le (by norm_num)) hvper hvF hR (hrR hz)
  · refine ne_top_of_le_ne_top hvE (le_trans ?_ (setLIntegral_floerEnergyDensity_preglueEnd_le hH
      hHs1 (hx.of_le (by norm_num)) hxper (hu.of_le (by norm_num)) (hv.of_le (by norm_num)) hvper
      hR))
    exact lintegral_mono_set fun z hz ↦ hrR hz

end TauCeti.Floer.PSSPlane

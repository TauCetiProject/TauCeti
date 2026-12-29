/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Complex.ImInner.Basic
public import TauCeti.Geometry.Symplectic.Floer.Plane.ModuliSpace.Basic
import TauCeti.Analysis.InnerProductSpace.Calculus
import TauCeti.Geometry.Symplectic.Complex.ImInner.QuadraticHamiltonian
import TauCeti.Geometry.Symplectic.Floer.Plane.Curvature.Pointwise
import TauCeti.Geometry.Symplectic.Floer.Plane.ModuliSpace.Output
import TauCeti.Geometry.Symplectic.Floer.Plane.Quadratic

/-!
# Floer planes of a nonpositive quadratic Hamiltonian

Let `F` be a finite-dimensional complex inner product space, with the symplectic form
`ω = Im ⟪·, ·⟫`, and consider the Hamiltonian `H(y) = (c / 2) ‖y‖²` with `c ≤ 0`. This file
determines the solutions of the Floer equation of the negative PSS plane of `H` whose output is the
origin, for almost complex structures `J(z, x)` of class `C²` which are tamed by `ω` and depend only
on `t` and `x` far out on the end: the constant map `0` is the only one
(`TauCeti.SymplecticForm.floerPlaneSpace_negative_div_two_mul_norm_sq_eq_singleton`). The rate `c`
may be resonant, and surjectivity of the linearized operators is not assumed.

The curvature of the perturbation is nonnegative, as `H ≤ 0`
(`TauCeti.SymplecticForm.hamiltonianCurvature_pssPlanePerturbation_nonneg`), and the action of the
origin is zero, so the energy of a solution `u` is at most zero
(`TauCeti.SymplecticForm.`
`integrable_and_integral_floerEnergyDensity_eq_of_isFloerPlane_comp_neg`). Hence `du = X_K(u)`. The
vector fields `X_K` are infinitesimal rotations, so `‖u‖` is constant, and it tends to `0` on the
end.

The count of these planes is the unit chain of `H`, which is computed for `-2π < c < 0`, as the
special case of a maximum, in `TauCeti.Geometry.Symplectic.Floer.Plane.UnitChain.Maximum`.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  energy identity of these planes.
-/

public section

open Filter Function MeasureTheory Set Topology
open TauCeti.Complex (realChart)
open TauCeti.Floer TauCeti.Floer.PSSPlane

namespace TauCeti.SymplecticForm

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {J : ℝ × ℝ → F → AlmostComplexStructure F} {Je : ℝ → F → AlmostComplexStructure F} {B : Set F}
  {T₀ c : ℝ}

attribute [local instance] InnerProductSpace.complexToReal

/-- A `C¹` map `u` of the plane with `du = X_K(u)`, for the perturbation `K` of the negative PSS
plane given by `(c / 2) ‖y‖²`, has constant norm, since the vector fields `X_K` are rotations. -/
private theorem norm_eq_of_forall_perturbedFDeriv_eq_zero {u : ℝ × ℝ → F} (hu : ContDiff ℝ 1 u)
    (h : ∀ z, (imInnerSymplecticForm F).perturbedFDeriv
      (fun z x ↦ negative.perturbation (fun _ y ↦ c / 2 * ‖y‖ ^ 2)
        (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ negative.perturbation (fun _ y ↦ c / 2 * ‖y‖ ^ 2)
        (Complex.equivRealProdCLM.symm z) x Complex.I) u z = 0) (z z' : ℝ × ℝ) :
    ‖u z‖ = ‖u z'‖ := by
  have hd := hu.differentiable one_ne_zero
  have hrot (w v : ℂ) (y : F) : inner ℝ y ((imInnerSymplecticForm F).hamiltonianVectorField
      (fun y ↦ negative.perturbation (fun _ y ↦ c / 2 * ‖y‖ ^ 2) w y v) y) = 0 := by
    rw [perturbation_div_two_mul_norm_sq, hamiltonianVectorField_imInnerSymplecticForm_mul_norm_sq,
      real_inner_eq_re_inner ℂ, inner_smul_right, inner_self_eq_norm_sq_to_K]
    simp [← Complex.ofReal_pow]
  have hz (z : ℝ × ℝ) : fderiv ℝ (fun z ↦ ‖u z‖ ^ 2) z = 0 := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    have hv := congrArg (inner ℝ (u z)) (DFunLike.congr_fun (h z) v)
    rw [perturbedFDeriv_apply, inner_sub_right, inner_sub_right, inner_smul_right,
      inner_smul_right, hrot, hrot, mul_zero, mul_zero, sub_zero, sub_zero] at hv
    rw [(hd z).hasFDerivAt.norm_sq.fderiv]
    simpa using hv
  have := is_const_of_fderiv_eq_zero (𝕜 := ℝ) (hd.norm_sq ℝ) hz z z'
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 this

/-- **The Floer planes of a nonpositive quadratic Hamiltonian are constant.** Let `c ≤ 0`, and let
`J(z, x)` be `C²` almost complex structures, tamed by `ω = Im ⟪·, ·⟫` for `x` in a compact set `B`,
which on the part `s ≤ -T₀` of the end of the negative plane are `J_e(t, x)`. The rate `c` may be
resonant, `c ∈ 2πℤ`, so that the origin is a degenerate orbit. Then every solution in `B` of the
Floer equation of the negative PSS plane of `(c / 2) ‖y‖²` whose loops along the end converge
uniformly to the origin is the constant map `0`. -/
theorem eq_zero_of_isFloerPlane_negative_div_two_mul_norm_sq (hc : c ≤ 0)
    (hB : IsCompact B) (hJt : ∀ z, ∀ x ∈ B, (imInnerSymplecticForm F).Tames (J z x))
    (hJeq : ∀ ζ : ℝ × ℝ, ζ.1 ≤ -T₀ → J (realChart negative.cylindricalEndLift ζ) = Je ζ.2)
    (hJ : ContDiff ℝ 2 (fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    {u : ℝ × ℝ → F}
    (hu : (imInnerSymplecticForm F).IsFloerPlane
      (negative.perturbation fun _ y ↦ c / 2 * ‖y‖ ^ 2) J B (fun _ ↦ 0) u) :
    u = 0 := by
  set ω := imInnerSymplecticForm F
  set H : ℝ → F → ℝ := fun _ y ↦ c / 2 * ‖y‖ ^ 2
  have hHper : Periodic H 1 := fun _ ↦ rfl
  have hHs {n : WithTop ℕ∞} : ContDiff ℝ n (uncurry H) := contDiff_uncurry_mul_norm_sq ℂ (c / 2)
  have hP {n : ℕ∞} (v : ℂ) := contDiff_uncurry_perturbation (n := n) (p := negative) hHper
    hHs v
  -- The energy is minus the integrated curvature, which is nonnegative as `H ≤ 0`.
  have hen := integrable_and_integral_floerEnergyDensity_eq_of_isFloerPlane_comp_neg
    (T₀ := max T₀ 2) (x := fun _ ↦ 0) (H := H) (K := negative.perturbation H) (ω := ω)
    (fun w y _ hw ↦ negative.perturbation_eq_smul_endAngularForm
      (by rw [endSign_negative]; linarith [le_max_right T₀ 2]) y) hHper hB hJt
    (fun ζ hζ ↦ hJeq ζ (hζ.trans (neg_le_neg (le_max_left _ _))))
    (hP (n := 3) 1) (hP (n := 3) Complex.I) hJ hu
  have hE0 (z : ℝ × ℝ) := ω.floerEnergyDensity_nonneg (hJt z _ (hu.mem z)) (hu.isComplexLinearMap z)
  have hA : ω.hamiltonianAction H (fun _ ↦ 0) = 0 := by simp [H, hamiltonianAction_const]
  have hR := integral_nonneg (μ := volume) (f := fun z ↦ ω.hamiltonianCurvature
    (fun z x ↦ negative.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
    (fun z x ↦ negative.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) z (u z))
    fun z ↦ ω.hamiltonianCurvature_pssPlanePerturbation_nonneg (p := negative) hHper hHs
      (fun _ ↦ by
        have : c / 2 * ‖u z‖ ^ 2 ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
        simpa [H] using this) z
  -- So the energy density vanishes, and `du = X_K(u)`.
  have hE := (integral_eq_zero_iff_of_nonneg hE0 hen.1).1
    (le_antisymm (by rw [hen.2, hA]; linarith) (integral_nonneg hE0))
  have hEc := continuousOn_univ.1 (ω.continuousOn_floerEnergyDensity isOpen_univ
    hu.contDiff.contDiffOn (by simpa using (hP (n := 1) 1).contDiffOn)
    (by simpa using (hP (n := 1) Complex.I).contDiffOn))
  have hE := (hEc.ae_eq_iff_eq volume continuous_zero).1 hE
  have hnorm := norm_eq_of_forall_perturbedFDeriv_eq_zero hu.contDiff fun z ↦
    (ω.floerEnergyDensity_eq_zero_iff (hJt z _ (hu.mem z)) (hu.isComplexLinearMap z)).1
      (congrFun hE z)
  -- The constant norm is the limit `0` along the end.
  funext z
  refine norm_eq_zero.1 (tendsto_nhds_unique (tendsto_const_nhds (x := ‖u z‖) (f := atTop (α := ℝ)))
    ?_)
  simpa [hnorm _ z] using (hu.tendstoUniformly.tendsto_at 0).norm

/-- **The moduli space of the origin is a point.** For data as in
`TauCeti.SymplecticForm.eq_zero_of_isFloerPlane_negative_div_two_mul_norm_sq`, if `B` contains the
origin, then the space of Floer planes in `B` of the negative PSS plane of `(c / 2) ‖y‖²` with the
origin as output consists of the constant map `0`. -/
theorem floerPlaneSpace_negative_div_two_mul_norm_sq_eq_singleton (hc : c ≤ 0)
    (hB : IsCompact B) (h0 : (0 : F) ∈ B)
    (hJt : ∀ z, ∀ x ∈ B, (imInnerSymplecticForm F).Tames (J z x))
    (hJeq : ∀ ζ : ℝ × ℝ, ζ.1 ≤ -T₀ → J (realChart negative.cylindricalEndLift ζ) = Je ζ.2)
    (hJ : ContDiff ℝ 2 (fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)) :
    (imInnerSymplecticForm F).floerPlaneSpace
      (negative.perturbation fun _ y ↦ c / 2 * ‖y‖ ^ 2) J B (fun _ ↦ 0) = {0} := by
  refine Set.ext fun u ↦ ⟨fun hu ↦ FunLike.coe_zero_iff.1 <|
    eq_zero_of_isFloerPlane_negative_div_two_mul_norm_sq hc hB hJt hJeq hJ
      (mem_floerPlaneSpace.1 hu), ?_⟩
  rintro rfl
  refine mem_floerPlaneSpace.2 ⟨contDiff_const, fun _ ↦ h0, fun z ↦ ?_,
    fun U hU ↦ .of_forall fun _ _ ↦ refl_mem_uniformity hU⟩
  rw [FunLike.coe_zero, Pi.zero_def, perturbedFDeriv_pssPlanePerturbation_div_two_mul_norm_sq,
    ContinuousLinearMap.toLinearMap_zero]
  exact isComplexLinearMap_zero _ _

end TauCeti.SymplecticForm

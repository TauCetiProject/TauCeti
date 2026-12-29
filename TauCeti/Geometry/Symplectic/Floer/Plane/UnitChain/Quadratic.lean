/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Complex.ImInner.Basic
public import TauCeti.Geometry.Symplectic.Floer.Plane.UnitChain.Basic
import TauCeti.Analysis.InnerProductSpace.Calculus
import TauCeti.Geometry.Symplectic.Complex.ImInner.QuadraticHamiltonian
import TauCeti.Geometry.Symplectic.Floer.Plane.Action
import TauCeti.Geometry.Symplectic.Floer.Plane.Quadratic
import TauCeti.Geometry.Symplectic.Hamiltonian.NormSq.Basic

/-!
# The unit chain of a small negative quadratic Hamiltonian

Let `F` be a finite-dimensional complex inner product space, with the symplectic form
`ω = Im ⟪·, ·⟫`, and consider the Hamiltonian `H(y) = (c / 2) ‖y‖²` with `-2π < c < 0`. The origin
is its only one-periodic orbit, and has degree `dim_ℂ F`. This file computes the mod-two unit chain
`TauCeti.SymplecticForm.pssUnitChain` of `H`: its coefficient at the origin is `1`
(`TauCeti.SymplecticForm.pssUnitChain_negative_div_two_mul_norm_sq`). Here the perturbation is that
of the negative PSS plane of `H`, and the almost complex structures `J(z, x)` are any smooth family
which is tamed by `ω` and depends only on `t` and `x` far out on the end. In particular the count
which defines the unit chain is not always zero. No regularity of `J` is assumed, since the planes
are found explicitly.

The coefficient counts the solutions of the Floer equation whose output is the origin. The curvature
of the perturbation is nonnegative, as `H ≤ 0`
(`TauCeti.SymplecticForm.hamiltonianCurvature_pssPlanePerturbation_nonneg`), and the action of the
origin is zero, so the energy of a solution `u` is at most zero. Hence `du = X_K(u)`. The vector
fields `X_K` are infinitesimal rotations, so `‖u‖` is constant, and it tends to `0` on the end. So
the constant map `0` is the only solution
(`TauCeti.SymplecticForm.floerPlaneSpace_negative_div_two_mul_norm_sq_eq_singleton`). This part of
the argument holds for all `c < 0` with `c ∉ 2πℤ`.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  energy identity of the planes counted here.
-/

public section

open Filter Function MeasureTheory Set Topology
open TauCeti.Complex (realChart)
open TauCeti.Floer TauCeti.Floer.PSSPlane
open scoped NNReal Manifold

namespace TauCeti.SymplecticForm

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {J : ℝ × ℝ → F → AlmostComplexStructure F} {Je : ℝ → F → AlmostComplexStructure F} {B : Set F}
  {T₀ c : ℝ}

attribute [local instance] InnerProductSpace.complexToReal

/-- For `c ∉ 2πℤ`, the only one-periodic orbit of `(c / 2) ‖y‖²` is the origin. -/
private theorem eq_zero_of_hasDerivAt_hamiltonianVectorField_div_two_mul_norm_sq_of_periodic
    (hc : ∀ k : ℤ, c ≠ 2 * Real.pi * k) {y : ℝ → F}
    (hy : ∀ t, HasDerivAt y
      ((imInnerSymplecticForm F).hamiltonianVectorField (fun y ↦ c / 2 * ‖y‖ ^ 2) (y t)) t)
    (hyp : Periodic y 1) : y = fun _ ↦ 0 :=
  eq_zero_of_hasDerivAt_hamiltonianVectorField_mul_norm_sq_of_periodic
    imInnerSymplecticForm_apply_ofComplexModule_eq_inner (fun k hk ↦ hc k (by linarith)) hy hyp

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

/-- **The Floer planes of a negative quadratic Hamiltonian are constant.** Let `c < 0` with
`c ∉ 2πℤ`, and let `J(z, x)` be smooth almost complex structures, tamed by `ω = Im ⟪·, ·⟫` for `x`
in a compact set `B`, which on the part `s ≤ -T₀` of the end of the negative plane are `J_e(t, x)`.
Then the constant map `0` is the only solution in `B` of the Floer equation of the negative PSS
plane of `(c / 2) ‖y‖²` whose loops along the end converge uniformly to the origin. -/
theorem eq_zero_of_isFloerPlane_negative_div_two_mul_norm_sq (hc : c < 0)
    (hc' : ∀ k : ℤ, c ≠ 2 * Real.pi * k) (hB : IsCompact B)
    (hJt : ∀ z, ∀ x ∈ B, (imInnerSymplecticForm F).Tames (J z x))
    (hJeq : ∀ ζ : ℝ × ℝ, ζ.1 ≤ -T₀ → J (realChart negative.cylindricalEndLift ζ) = Je ζ.2)
    (hJ : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)) {u : ℝ × ℝ → F}
    (hu : (imInnerSymplecticForm F).IsFloerPlane
      (negative.perturbation fun _ y ↦ c / 2 * ‖y‖ ^ 2) J B (fun _ ↦ 0) u) :
    u = 0 := by
  set ω := imInnerSymplecticForm F
  set H : ℝ → F → ℝ := fun _ y ↦ c / 2 * ‖y‖ ^ 2
  have hHper : Periodic H 1 := fun _ ↦ rfl
  have hHs {n : WithTop ℕ∞} : ContDiff ℝ n (uncurry H) := contDiff_uncurry_mul_norm_sq ℂ (c / 2)
  have hP {n : ℕ∞} (v : ℂ) := contDiff_uncurry_perturbation (n := n) (p := negative) hHper
    hHs v
  let x : ω.periodicOrbitsIn H B := ⟨fun _ ↦ 0, mem_periodicOrbitsIn.2 ⟨fun _ ↦ rfl,
    hasDerivAt_const_zero_hamiltonianVectorField_mul_norm_sq (c / 2),
    hu.asymptotic_mem hB.isClosed⟩⟩
  -- The energy is minus the integrated curvature, which is nonnegative as `H ≤ 0`.
  have hen := integrable_and_integral_floerEnergyDensity_eq_of_isFloerPlane_comp_neg
    (T₀ := max T₀ 2) (x := x) (H := H) (K := negative.perturbation H) (ω := ω)
    (fun w y _ hw ↦ negative.perturbation_eq_smul_endAngularForm
      (by rw [endSign_negative]; linarith [le_max_right T₀ 2]) y) hHper hHs hB hJt
    (fun ζ hζ ↦ hJeq ζ (hζ.trans (neg_le_neg (le_max_left _ _))))
    (lipschitzWith_timeDependentHamiltonianSuspension_mul_norm_sq (c / 2))
    (fun y hyp hy _ ↦ by
      rw [eq_zero_of_hasDerivAt_hamiltonianVectorField_div_two_mul_norm_sq_of_periodic hc' hy hyp]
      exact isNondegenerateFixedPt_timeDependentHamiltonianFlow_div_two_mul_norm_sq_zero _ hc')
    (hP 1) (hP Complex.I) hJ hu
  have hE0 (z : ℝ × ℝ) := ω.floerEnergyDensity_nonneg (hJt z _ (hu.mem z)) (hu.isComplexLinearMap z)
  have hA : ω.hamiltonianAction H x = 0 := by
    simp [x, H, hamiltonianAction_const]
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
theorem floerPlaneSpace_negative_div_two_mul_norm_sq_eq_singleton (hc : c < 0)
    (hc' : ∀ k : ℤ, c ≠ 2 * Real.pi * k) (hB : IsCompact B) (h0 : (0 : F) ∈ B)
    (hJt : ∀ z, ∀ x ∈ B, (imInnerSymplecticForm F).Tames (J z x))
    (hJeq : ∀ ζ : ℝ × ℝ, ζ.1 ≤ -T₀ → J (realChart negative.cylindricalEndLift ζ) = Je ζ.2)
    (hJ : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)) :
    (imInnerSymplecticForm F).floerPlaneSpace
      (negative.perturbation fun _ y ↦ c / 2 * ‖y‖ ^ 2) J B (fun _ ↦ 0) = {0} := by
  refine Set.ext fun u ↦ ⟨fun hu ↦ DFunLike.coe_injective <|
    eq_zero_of_isFloerPlane_negative_div_two_mul_norm_sq hc hc' hB hJt hJeq hJ
      (mem_floerPlaneSpace.1 hu), ?_⟩
  rintro rfl
  refine mem_floerPlaneSpace.2 ⟨contDiff_const, fun _ ↦ h0, fun z ↦ ?_,
    fun U hU ↦ .of_forall fun _ _ ↦ refl_mem_uniformity hU⟩
  exact (congrArg (fun A : ℝ × ℝ →L[ℝ] F ↦ IsComplexLinearMap (AlmostComplexStructure.product ℝ)
    (J z 0) (A : ℝ × ℝ →ₗ[ℝ] F))
      (perturbedFDeriv_pssPlanePerturbation_div_two_mul_norm_sq negative c z)).mpr
        (isComplexLinearMap_zero _ _)

/-- **The unit chain of a small negative quadratic Hamiltonian is its only orbit.** Let
`-2π < c < 0`, and let `J(z, x)` be smooth almost complex structures, tamed by `ω = Im ⟪·, ·⟫` for
`x` in a compact set `B`, which on the part `s ≤ -T₀` of the end of the negative plane are
`J_e(t, x)`. Then the unit chain of the negative PSS plane of `(c / 2) ‖y‖²` has coefficient `1` at
every one-periodic orbit in `B`. The only such orbit is the origin, if it lies in `B`. -/
theorem pssUnitChain_negative_div_two_mul_norm_sq (hc : c ∈ Ioo (-(2 * Real.pi)) 0)
    (hB : IsCompact B) (hJt : ∀ z, ∀ x ∈ B, (imInnerSymplecticForm F).Tames (J z x))
    (hJeq : ∀ ζ : ℝ × ℝ, ζ.1 ≤ -T₀ → J (realChart negative.cylindricalEndLift ζ) = Je ζ.2)
    (hJ : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hH : ContDiff ℝ 2 (uncurry fun (_ : ℝ) (y : F) ↦ c / 2 * ‖y‖ ^ 2)) :
    (imInnerSymplecticForm F).pssUnitChain
      (negative.perturbation fun _ y ↦ c / 2 * ‖y‖ ^ 2) J B hH = 1 := by
  have hπ := Real.pi_pos
  have hc' (k : ℤ) : c ≠ 2 * Real.pi * k := by
    rintro rfl
    have h₁ : (-1 : ℝ) < k := by nlinarith [hc.1]
    have h₂ : (k : ℝ) < 0 := by nlinarith [hc.2]
    norm_cast at h₁ h₂
    omega
  funext x
  have hx : x.val = fun _ ↦ 0 :=
    eq_zero_of_hasDerivAt_hamiltonianVectorField_div_two_mul_norm_sq_of_periodic hc'
      (periodicOrbitsIn.hasDerivAt x) (periodicOrbitsIn.periodic x)
  have hdeg : floerDegree hH x = (Module.finrank ℝ F / 2 : ℕ) := by
    have h := (orbitConleyZehnderIndex_congr _ hH (periodicOrbitsIn.continuous x) hH
      continuous_const rfl hx).trans
        (orbitConleyZehnderIndex_mul_norm_sq_of_mem_Ioo (k := -1)
          ⟨by push_cast; linarith [hc.1], by push_cast; linarith [hc.2]⟩ hH)
    rw [floerDegree_def, h, finrank_real_of_complex, Nat.mul_div_cancel_left _ two_pos]
    convert Int.floor_natCast (R := ℝ) (Module.finrank ℂ F) using 2
    push_cast
    ring
  have h0 : (0 : F) ∈ B := by simpa [hx] using periodicOrbitsIn.apply_mem x 0
  rw [pssUnitChain_apply_of_floerDegree_eq hdeg]
  simp only [hx]
  rw [floerPlaneSpace_negative_div_two_mul_norm_sq_eq_singleton hc.2 hc' hB h0 hJt hJeq hJ]
  simp

end TauCeti.SymplecticForm

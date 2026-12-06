/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Complex.ImInner.QuadraticHamiltonian
public import TauCeti.Geometry.Symplectic.Floer.Plane.Sobolev
import TauCeti.Analysis.Complex.CauchyRiemann.CylinderModes
import TauCeti.Analysis.Complex.EquivRealProd
import TauCeti.Analysis.Sobolev.Conformal.Regularity
import TauCeti.Geometry.Symplectic.Floer.Linearization.Pullback
import TauCeti.Geometry.Symplectic.Floer.Plane.Curvature
import TauCeti.Geometry.Symplectic.JHolomorphic.RealChart

/-!
# The kernel of the PSS plane of a quadratic Hamiltonian

Let `F` be a finite-dimensional complex inner product space of complex dimension `n`, a symplectic
vector space for `ω = Im ⟪·, ·⟫` with the compatible complex structure `i`. For `c ∈ ℝ` the
quadratic Hamiltonian `(c / 2) ‖y‖²` has the vector field `-c i y`
(`TauCeti.hamiltonianVectorField_imInnerSymplecticForm_mul_norm_sq`), so the constant map `0`
solves the Floer equation of the positive PSS plane for `(c / 2) ‖y‖²`; for `0 < c < 2π` its
asymptotic orbit, the origin, is nondegenerate of Conley–Zehnder index `-n`
(`TauCeti.orbitConleyZehnderIndex_mul_norm_sq_of_mem_Ioo`). This file proves that for `c ≥ 0`
the realization `D : W^{1,2}(ℂ, F) → L²(ℂ, F)` of the linearized operator along this plane, for the
cylindrical weight of the plane, is injective
(`TauCeti.SymplecticForm.injective_floerConformalSobolevOperator_positive_div_two_mul_norm_sq`).
This is the kernel term of the index `dim ker D - dim coker D` of the model plane. The index of a
model plane is the reference value for the index of PSS planes, which is invariant under
deformations of the data and additive when a Floer cylinder is glued into the end of the plane.

The proof reads the operator on the end `w = e^{2π(s + it)}` of the plane, where the perturbation
is `β(s - 1) (c / 2) ‖y‖² dt` for the smooth transition `β`
(`TauCeti.Floer.PSSPlane.perturbation_cylindricalEndLift`), so that the linearized operator is
`∂s + i ∂t - c β(s - 1)`.

* **Kernel elements are classical solutions.** For an element `(√ρ ξ, ξ_s, ξ_t)` of the kernel,
  `ξ` is a weak solution of a real Cauchy–Riemann equation with smooth coefficients, so it has a
  `C¹` representative solving the equation classically
  (`TauCeti.ConformalSobolev.exists_contDiffOn_ae_eq_of_ae_cauchyRiemann`), with `∫ ρ ‖ξ‖² < ∞`.
* **Classical solutions vanish.** On the end, each complex component `⟪v, ξ⟫` solves
  `∂s f + i ∂t f = c β(s - 1) f`. It is bounded at the pole `s → -∞`, since `ξ` is continuous
  there, and square integrable at `s → +∞`, where the area factor of the cylindrical weight is
  bounded below. So it vanishes
  (`TauCeti.eq_zero_of_cauchyRiemann_of_bounded_of_integrableOn`): its Fourier modes `e^{2πikt}`
  with `k < 0` blow up at the pole, and those with `k ≥ 0` cannot decay at `s → +∞` when `c ≥ 0`.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  PSS planes and their index.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 2, on the operators `∂s + J ∂t + S(s)` and their Fourier modes.
-/

public section

open Complex Function Set MeasureTheory Filter Topology
open TauCeti.Complex (realChart contDiff_realChart)
open scoped Real ENNReal NNReal Manifold InnerProductSpace

namespace TauCeti

namespace SymplecticForm

open Floer Floer.PSSPlane

/- The real inner product `Re ⟪·, ·⟫_ℂ` of a complex inner product space is not a global instance
in Mathlib; the Sobolev realization of the linearized operator uses it. -/
attribute [local instance] InnerProductSpace.complexToReal

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-! ### The model data -/

section Data

omit [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] in
/-- The perturbation of the positive PSS plane given by `a ‖y‖²`, evaluated on a tangent vector
`v` of the domain at `w`, is a multiple of `‖x‖²`. -/
private theorem exists_perturbation_mul_norm_sq (a : ℝ) (w v : ℂ) :
    ∃ c : ℝ, (fun x : F ↦ positive.perturbation (fun _ y ↦ a * ‖y‖ ^ 2) w x v) =
      fun x ↦ c * ‖x‖ ^ 2 :=
  ⟨Real.smoothTransition (positive.endSign * (positive.endCoord w).re - 1) * a *
    positive.endAngularForm w v, funext fun x ↦ by
      rw [perturbation_def, smul_apply, smul_eq_mul]
      ring⟩

/-- The Hamiltonian vector field of the perturbation of the model plane at each point of the
domain is complex linear: it is a complex multiple of the identity. -/
private theorem exists_hamiltonianVectorField_perturbation_mul_norm_sq (a : ℝ) (w v : ℂ) :
    ∃ c : ℂ, (imInnerSymplecticForm F).hamiltonianVectorField
      (fun x : F ↦ positive.perturbation (fun _ y ↦ a * ‖y‖ ^ 2) w x v) = fun y ↦ c • y := by
  obtain ⟨c, hc⟩ := exists_perturbation_mul_norm_sq (F := F) a w v
  exact ⟨(-2 * c : ℝ) * I, by rw [hc, hamiltonianVectorField_imInnerSymplecticForm_mul_norm_sq]⟩

omit [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] in
/-- **The model data read on the end.** Along the end lift `ψ` of the positive plane in real
coordinates, the perturbation of `a ‖y‖²` pulls back to `β(s - 1) a ‖y‖² dt`, for the smooth
transition `β`: its value on a tangent vector `v` of the cylinder at `ζ` is
`v₂ β(ζ₁ - 1) a ‖x‖²`. -/
private theorem perturbationPullback_mul_norm_sq (a : ℝ) (v ζ : ℝ × ℝ) :
    perturbationPullback (realChart positive.cylindricalEndLift)
      (fun z x ↦ positive.perturbation (fun _ y ↦ a * ‖y‖ ^ 2)
        (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ positive.perturbation (fun _ y ↦ a * ‖y‖ ^ 2)
        (Complex.equivRealProdCLM.symm z) x I) v ζ =
      fun x : F ↦ (v.2 * Real.smoothTransition (ζ.1 - 1) * a) * ‖x‖ ^ 2 := by
  funext x
  rw [perturbationPullback_realChart (P := positive.perturbation (fun _ y ↦ a * ‖y‖ ^ 2))
    (positive.hasDerivAt_cylindricalEndLift _).differentiableAt.hasDerivAt v x,
    perturbation_cylindricalEndLift (fun _ ↦ rfl)]
  simp only [endSign_positive, one_mul, Complex.equivRealProdCLM_symm_apply_re,
    Complex.equivRealProdCLM_symm_apply_im]
  ring

/-- The Hamiltonian vector field of the pulled-back model datum: multiplication by
`-2 v₂ β(ζ₁ - 1) a i`. -/
private theorem hamiltonianVectorField_perturbationPullback_mul_norm_sq (a : ℝ) (v ζ : ℝ × ℝ) :
    (imInnerSymplecticForm F).hamiltonianVectorField
      (perturbationPullback (realChart positive.cylindricalEndLift)
        (fun z x ↦ positive.perturbation (fun _ y ↦ a * ‖y‖ ^ 2)
          (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ positive.perturbation (fun _ y ↦ a * ‖y‖ ^ 2)
          (Complex.equivRealProdCLM.symm z) x I) v ζ) =
      fun y ↦ ((-2 * (v.2 * Real.smoothTransition (ζ.1 - 1) * a) : ℝ) * I : ℂ) • y := by
  rw [perturbationPullback_mul_norm_sq, hamiltonianVectorField_imInnerSymplecticForm_mul_norm_sq]

/-- **The zeroth-order part of the linearized operator on the end.** For the constant structure
`i`, along the constant map `0`, the zeroth-order part of the linearized operator of the pulled-back
model datum `β(s - 1) a ‖y‖² dt` is multiplication by `-2 a β(s - 1)`. -/
private theorem floerLinearizationCoeff_perturbationPullback_mul_norm_sq (a : ℝ) (ζ : ℝ × ℝ)
    (v : F) :
    (imInnerSymplecticForm F).floerLinearizationCoeff
        (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
        (perturbationPullback (realChart positive.cylindricalEndLift)
          (fun z x ↦ positive.perturbation (fun _ y ↦ a * ‖y‖ ^ 2)
            (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ positive.perturbation (fun _ y ↦ a * ‖y‖ ^ 2)
            (Complex.equivRealProdCLM.symm z) x I) stdComplexLineReal)
        (perturbationPullback (realChart positive.cylindricalEndLift)
          (fun z x ↦ positive.perturbation (fun _ y ↦ a * ‖y‖ ^ 2)
            (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ positive.perturbation (fun _ y ↦ a * ‖y‖ ^ 2)
            (Complex.equivRealProdCLM.symm z) x I) stdComplexLineImag) 0 ζ v =
      -(2 * a * Real.smoothTransition (ζ.1 - 1)) • v := by
  have hX (c : ℂ) : fderiv ℝ (fun y : F ↦ c • y) 0 v = c • v := by
    have h : HasFDerivAt (fun y : F ↦ c • y) (c • ContinuousLinearMap.id ℝ F) (0 : F) :=
      (hasFDerivAt_id (0 : F)).const_smul c
    rw [h.fderiv, smul_apply, ContinuousLinearMap.id_apply]
  rw [floerLinearizationCoeff_apply, hamiltonianVectorField_perturbationPullback_mul_norm_sq,
    hamiltonianVectorField_perturbationPullback_mul_norm_sq]
  simp only [Pi.zero_apply]
  rw [hX, hX]
  have hc : I * (((-2 * (1 * Real.smoothTransition (ζ.1 - 1) * a) : ℝ) : ℂ) * I) =
      ((2 * a * Real.smoothTransition (ζ.1 - 1) : ℝ) : ℂ) := by
    push_cast
    linear_combination (-2 * a * Real.smoothTransition (ζ.1 - 1) : ℂ) * I_sq
  simp only [fderiv_fun_const, Pi.zero_apply, zero_apply, stdComplexLineReal, stdComplexLineImag,
    zero_mul, mul_zero, ofReal_zero, zero_smul, sub_zero, zero_sub, smul_zero,
    LinearMap.coe_toContinuousLinearMap', AlmostComplexStructure.ofComplexModule_apply, smul_smul]
  rw [hc, Complex.coe_smul, neg_smul]

omit [FiniteDimensional ℂ F] in
/-- The perturbation of the model plane is differentiable in the target point. -/
private theorem differentiable_perturbation_mul_norm_sq (a : ℝ) (w v : ℂ) :
    Differentiable ℝ fun x : F ↦ positive.perturbation (fun _ y ↦ a * ‖y‖ ^ 2) w x v := by
  obtain ⟨c, hc⟩ := exists_perturbation_mul_norm_sq (F := F) a w v
  rw [hc]
  exact (contDiff_const.mul (contDiff_norm_sq ℝ (n := 1))).differentiable one_ne_zero

/-- The Hamiltonian vector field of the perturbation of the model plane is differentiable and
vanishes at the origin. -/
private theorem differentiable_hamiltonianVectorField_perturbation_mul_norm_sq (a : ℝ) (w v : ℂ) :
    Differentiable ℝ ((imInnerSymplecticForm F).hamiltonianVectorField
      fun x : F ↦ positive.perturbation (fun _ y ↦ a * ‖y‖ ^ 2) w x v) ∧
    (imInnerSymplecticForm F).hamiltonianVectorField
      (fun x : F ↦ positive.perturbation (fun _ y ↦ a * ‖y‖ ^ 2) w x v) 0 = 0 := by
  obtain ⟨c, hc⟩ := exists_hamiltonianVectorField_perturbation_mul_norm_sq (F := F) a w v
  rw [hc]
  exact ⟨fun y ↦ (differentiableAt_id.const_smul c), smul_zero c⟩

/-- **The constant map is a solution.** The constant map `0` solves the Floer equation of the model
plane everywhere. -/
private theorem floerOperator_zero_mul_norm_sq (a : ℝ) (J : ℝ × ℝ → F → F →L[ℝ] F) (z : ℝ × ℝ) :
    (imInnerSymplecticForm F).floerOperator J
      (fun z x ↦ positive.perturbation (fun _ y ↦ a * ‖y‖ ^ 2)
        (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ positive.perturbation (fun _ y ↦ a * ‖y‖ ^ 2)
        (Complex.equivRealProdCLM.symm z) x I)
      0 z = 0 := by
  rw [floerOperator_def, Pi.zero_apply,
    (differentiable_hamiltonianVectorField_perturbation_mul_norm_sq a _ 1).2,
    (differentiable_hamiltonianVectorField_perturbation_mul_norm_sq a _ I).2]
  simp

end Data

/-! ### Classical solutions -/

section Classical

/-- **The model operator on the end.** Along the end lift `ψ`, a section `ξ` annihilated by the
linearized operator of the model plane solves `∂s (ξ ∘ ψ) + i ∂t (ξ ∘ ψ) = 2 a β(s - 1) (ξ ∘ ψ)`. -/
private theorem fderiv_comp_realChart_add_I_smul_eq {a : ℝ} {ξ : ℝ × ℝ → F}
    (hξ : ContDiff ℝ 1 ξ)
    (hD : ∀ z, (imInnerSymplecticForm F).floerLinearization
      (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ positive.perturbation (fun _ y ↦ a * ‖y‖ ^ 2)
        (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ positive.perturbation (fun _ y ↦ a * ‖y‖ ^ 2)
        (Complex.equivRealProdCLM.symm z) x I)
      0 ξ z = 0) (ζ : ℝ × ℝ) :
    fderiv ℝ (ξ ∘ realChart positive.cylindricalEndLift) ζ (1, 0) +
        I • fderiv ℝ (ξ ∘ realChart positive.cylindricalEndLift) ζ (0, 1) =
      (2 * a * Real.smoothTransition (ζ.1 - 1) : ℝ) •
        (ξ ∘ realChart positive.cylindricalEndLift) ζ := by
  set ψ := realChart positive.cylindricalEndLift
  have hψ : ContDiff ℝ ⊤ ψ := contDiff_realChart positive.contDiff_cylindricalEndLift
  have h := (imInnerSymplecticForm F).floerLinearization_perturbationPullback (φ := ψ) (w := ζ)
    (J := fun _ _ ↦ AlmostComplexStructure.ofComplexModule F) (u := 0)
    ((hψ.differentiable (by simp)) ζ)
    (isComplexLinearMap_fderiv_realChart (positive.hasDerivAt_cylindricalEndLift _))
    (differentiableAt_const _) ((hξ.differentiable one_ne_zero) _)
    (Eventually.of_forall fun _ ↦ differentiable_perturbation_mul_norm_sq a _ 1 _)
    (Eventually.of_forall fun _ ↦ differentiable_perturbation_mul_norm_sq a _ I _)
    ((differentiable_hamiltonianVectorField_perturbation_mul_norm_sq a _ 1).1 _)
    ((differentiable_hamiltonianVectorField_perturbation_mul_norm_sq a _ I).1 _)
    (floerOperator_zero_mul_norm_sq a _ _)
  rw [hD (ψ ζ), smul_zero, map_zero, smul_zero, sub_zero, floerLinearization_eq_add,
    Pi.zero_comp, floerLinearizationCoeff_perturbationPullback_mul_norm_sq] at h
  simp only [LinearMap.coe_toContinuousLinearMap',
    AlmostComplexStructure.ofComplexModule_apply, stdComplexLineReal, stdComplexLineImag,
    neg_smul] at h
  rw [← sub_eq_zero, ← h]
  abel

omit [FiniteDimensional ℂ F] in
/-- The complex components `⟪w, ξ ∘ ψ⟫` of a `C¹` section `ξ` of the plane with `∫ ρ ‖ξ‖² < ∞`,
solving `∂s (ξ ∘ ψ) + i ∂t (ξ ∘ ψ) = 2 a β(s - 1) (ξ ∘ ψ)` on the end for some `a ≥ 0`, vanish: they
are bounded at the pole and square integrable at `s → +∞`. -/
private theorem inner_comp_realChart_eq_zero {a : ℝ} (ha : 0 ≤ a) {ξ : ℝ × ℝ → F}
    (hξ : ContDiff ℝ 1 ξ)
    (hD : ∀ ζ, fderiv ℝ (ξ ∘ realChart positive.cylindricalEndLift) ζ (1, 0) +
        I • fderiv ℝ (ξ ∘ realChart positive.cylindricalEndLift) ζ (0, 1) =
      (2 * a * Real.smoothTransition (ζ.1 - 1) : ℝ) •
        (ξ ∘ realChart positive.cylindricalEndLift) ζ)
    (hi : Integrable fun z ↦ cylindricalWeight z * ‖ξ z‖ ^ 2) (w : F) :
    (fun ζ ↦ ⟪w, (ξ ∘ realChart positive.cylindricalEndLift) ζ⟫_ℂ) = 0 := by
  set ψ := realChart positive.cylindricalEndLift
  have hξψ : ContDiff ℝ 1 (ξ ∘ ψ) :=
    hξ.comp ((contDiff_realChart positive.contDiff_cylindricalEndLift).of_le le_top)
  set L : F →L[ℝ] ℂ := (innerSL ℂ w).restrictScalars ℝ
  have hfc : ContDiff ℝ 1 (L ∘ (ξ ∘ ψ)) := L.contDiff.comp hξψ
  have hfd (ζ e : ℝ × ℝ) : fderiv ℝ (L ∘ (ξ ∘ ψ)) ζ e = ⟪w, fderiv ℝ (ξ ∘ ψ) ζ e⟫_ℂ := by
    rw [L.fderiv_comp_left ((hξψ.differentiable one_ne_zero) ζ)]
    simp [L]
  have hper (s t : ℝ) : (L ∘ (ξ ∘ ψ)) (s, t + 1) = (L ∘ (ξ ∘ ψ)) (s, t) := by
    simp only [Function.comp_apply, ψ, realChart_cylindricalEndLift_add_one]
  have hν (z : ℝ × ℝ) : fderiv ℝ (L ∘ (ξ ∘ ψ)) z (1, 0) + I * fderiv ℝ (L ∘ (ξ ∘ ψ)) z (0, 1) =
      ((2 * a * Real.smoothTransition (z.1 - 1) : ℝ) : ℂ) * (L ∘ (ξ ∘ ψ)) z := by
    rw [hfd, hfd, ← inner_smul_right, ← inner_add_right, hD z, ← Complex.coe_smul,
      inner_smul_right]
    simp [L]
  -- A bound on the pole disc `‖w‖ ≤ e^{2π}`, the image of `s ≤ 1`.
  obtain ⟨M, hM⟩ := (isCompact_setOf_norm_equivRealProdCLM_symm_le
    (Real.exp (2 * π))).exists_bound_of_continuousOn hξ.continuous.continuousOn
  have hC (s : ℝ) (hs : s ≤ 1) (t : ℝ) : ‖(L ∘ (ξ ∘ ψ)) (s, t)‖ ≤ ‖w‖ * M := by
    have hψ : ‖Complex.equivRealProdCLM.symm (ψ (s, t))‖ ≤ Real.exp (2 * π) := by
      rw [norm_symm_realChart_cylindricalEndLift, endSign_positive, one_mul]
      exact Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (hM (ψ (s, t)) hψ) (norm_nonneg _))
  -- On `s > 0` the area factor of `ψ` is at least `2π²`.
  have hi2 : IntegrableOn (fun z ↦ ‖(L ∘ (ξ ∘ ψ)) z‖ ^ 2) (Ioi 0 ×ˢ Icc 0 1) := by
    refine ((positive.integrableOn_det_mul_comp_realChart_cylindricalEndLift hi
      measurableSet_Ioi).const_mul (‖w‖ ^ 2 / (2 * π ^ 2))).mono'
      (hfc.continuous.norm.pow 2).aestronglyMeasurable
      (ae_restrict_of_forall_mem (measurableSet_Ioi.prod measurableSet_Icc) fun ζ hζ ↦ ?_)
    have h1 := two_mul_pi_sq_le_cylindricalWeight_mul_det_fderiv_realChart_cylindricalEndLift
      positive (ζ := ζ) (by rw [endSign_positive, one_mul]; exact le_of_lt hζ.1)
    have h2 : ‖(L ∘ (ξ ∘ ψ)) ζ‖ ^ 2 ≤ ‖w‖ ^ 2 * ‖ξ (ψ ζ)‖ ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    refine h2.trans ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ ‖w‖ ^ 2 * ‖ξ (ψ ζ)‖ ^ 2)]
  exact eq_zero_of_cauchyRiemann_of_bounded_of_integrableOn hfc hper
    (ν := fun s ↦ 2 * a * Real.smoothTransition (s - 1))
    (continuous_const.mul (Real.smoothTransition.continuous.comp (continuous_sub_right 1))) hν
    (s₁ := 1) (s₂ := 0) Real.two_pi_pos
    (fun s hs ↦ by rw [Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero])
    (fun s _ ↦ mul_nonneg (by positivity) (Real.smoothTransition.nonneg _)) hC hi2

/-- **Classical solutions of the model operator vanish.** Let `a ≥ 0` and let `ξ` be a `C¹` section
of the plane annihilated by the linearized operator of the model plane along the constant map `0`,
with `∫ ρ ‖ξ‖² < ∞` for the cylindrical weight `ρ`. Then `ξ = 0`. Read on the end, `ξ` solves
`∂s ξ + i ∂t ξ = 2 a β(s - 1) ξ`; its Fourier modes `e^{2πikt}` with `k ≥ 0` cannot decay at
`s → +∞`, and those with `k < 0` blow up at the pole `s → -∞`, where `ξ` is bounded. -/
private theorem eq_zero_of_floerLinearization_mul_norm_sq_eq_zero {a : ℝ} (ha : 0 ≤ a)
    {ξ : ℝ × ℝ → F} (hξ : ContDiff ℝ 1 ξ)
    (hD : ∀ z, (imInnerSymplecticForm F).floerLinearization
      (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ positive.perturbation (fun _ y ↦ a * ‖y‖ ^ 2)
        (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ positive.perturbation (fun _ y ↦ a * ‖y‖ ^ 2)
        (Complex.equivRealProdCLM.symm z) x I)
      0 ξ z = 0)
    (hi : Integrable fun z ↦ cylindricalWeight z * ‖ξ z‖ ^ 2) : ξ = 0 := by
  have hf := inner_comp_realChart_eq_zero ha hξ (fderiv_comp_realChart_add_I_smul_eq hξ hD) hi
  refine positive.eq_zero_of_forall_apply_realChart_cylindricalEndLift_eq_zero hξ.continuous
    fun ζ ↦ ?_
  exact inner_self_eq_zero.1 (congrFun (hf _) ζ)

end Classical

/-! ### The Sobolev realization -/

section Sobolev

omit [FiniteDimensional ℂ F] in
/-- The quadratic Hamiltonian is smooth. -/
private theorem contDiff_uncurry_mul_norm_sq (a : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (uncurry fun (_ : ℝ) (y : F) ↦ a * ‖y‖ ^ 2) :=
  contDiff_const.mul ((contDiff_norm_sq ℝ).comp contDiff_snd)

/-- The perturbed derivative of the constant map `0` vanishes for the model data. -/
private theorem perturbedFDeriv_zero_mul_norm_sq (a : ℝ) (z : ℝ × ℝ) :
    (imInnerSymplecticForm F).perturbedFDeriv
      (fun z x ↦ positive.perturbation (fun _ y ↦ a * ‖y‖ ^ 2)
        (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ positive.perturbation (fun _ y ↦ a * ‖y‖ ^ 2)
        (Complex.equivRealProdCLM.symm z) x I)
      0 z = 0 := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  rw [perturbedFDeriv_apply, Pi.zero_apply,
    (differentiable_hamiltonianVectorField_perturbation_mul_norm_sq a _ 1).2,
    (differentiable_hamiltonianVectorField_perturbation_mul_norm_sq a _ I).2]
  simp

/-- The coefficient field of the linearized operator of the model plane on conformal jets is
essentially bounded. -/
private theorem memLp_floerConformalJetCoeff_mul_norm_sq (a : ℝ) :
    MemLp ((imInnerSymplecticForm F).floerConformalJetCoeff PSSPlane.cylindricalWeight
      (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ positive.perturbation (fun _ y ↦ a * ‖y‖ ^ 2)
        (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ positive.perturbation (fun _ y ↦ a * ‖y‖ ^ 2)
        (Complex.equivRealProdCLM.symm z) x I)
      0) ∞ (volume.restrict univ) :=
  (imInnerSymplecticForm F).memLp_floerConformalJetCoeff_pssPlane (p := positive) (fun _ ↦ rfl)
    (contDiff_uncurry_mul_norm_sq a) (J := fun _ _ ↦ AlmostComplexStructure.ofComplexModule F)
    (fun _ ↦ contDiffAt_const) contDiff_const
    (Jq := fun _ _ ↦ AlmostComplexStructure.ofComplexModule F) contDiff_const (T := 0)
    (fun _ _ ↦ rfl)
    (fun ζ _ ↦ by
      rw [perturbedFDeriv_zero_mul_norm_sq]
      exact (isComplexLinearMap_iff_apply _ _ _).2 fun v ↦ by simp)
    (Cu := 0) (fun _ _ ↦ by simp) (Cδ := 0) fun ζ _ ↦ by
      rw [sliceDefect_def, hamiltonianVectorField_imInnerSymplecticForm_mul_norm_sq]
      simp

/-- **Kernel elements are classical solutions.** An element `x = (√ρ ξ, ξ_s, ξ_t)` of the kernel of
the linearized operator of the model plane has a `C¹` representative of `ξ`, annihilated by the
linearized operator at every point
(`TauCeti.ConformalSobolev.exists_contDiffOn_ae_eq_of_ae_cauchyRiemann`). -/
private theorem exists_contDiff_ae_eq_of_floerConformalSobolevOperator_eq_zero (a : ℝ)
    {x : ConformalSobolev.H1 F univ PSSPlane.cylindricalWeight}
    (hx : (imInnerSymplecticForm F).floerConformalSobolevOperator univ PSSPlane.cylindricalWeight
      (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ positive.perturbation (fun _ y ↦ a * ‖y‖ ^ 2)
        (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ positive.perturbation (fun _ y ↦ a * ‖y‖ ^ 2)
        (Complex.equivRealProdCLM.symm z) x I)
      0 x = 0) :
    ∃ ξ : ℝ × ℝ → F, ContDiff ℝ 1 ξ ∧
      (fun z ↦ (√(PSSPlane.cylindricalWeight z))⁻¹ •
        ((x : Lp (F × F × F) 2 (volume.restrict univ)) z).1) =ᵐ[volume.restrict univ] ξ ∧
      ∀ z, (imInnerSymplecticForm F).floerLinearization
        (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ positive.perturbation (fun _ y ↦ a * ‖y‖ ^ 2)
          (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ positive.perturbation (fun _ y ↦ a * ‖y‖ ^ 2)
          (Complex.equivRealProdCLM.symm z) x I)
        0 ξ z = 0 := by
  set ω := imInnerSymplecticForm F
  set J₀ := (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap
  set Ks : ℝ × ℝ → F → ℝ := fun z x ↦
    positive.perturbation (fun _ y ↦ a * ‖y‖ ^ 2) (Complex.equivRealProdCLM.symm z) x 1
  set Kt : ℝ × ℝ → F → ℝ := fun z x ↦
    positive.perturbation (fun _ y ↦ a * ‖y‖ ^ 2) (Complex.equivRealProdCLM.symm z) x I
  -- The zeroth-order part `C` of the operator is smooth.
  have hC : ContDiff ℝ 1 (ω.floerLinearizationCoeff (fun _ _ ↦ J₀) Ks Kt 0) :=
    contDiff_iff_contDiffAt.2 fun z ↦
      ω.contDiffAt_floerLinearizationCoeff (n := 1) contDiffAt_const
        ((contDiff_uncurry_perturbation (p := positive) (fun _ ↦ rfl)
          (contDiff_uncurry_mul_norm_sq a (n := 3)) 1).contDiffAt.of_le (by norm_num))
        ((contDiff_uncurry_perturbation (p := positive) (fun _ ↦ rfl)
          (contDiff_uncurry_mul_norm_sq a (n := 3)) I).contDiffAt.of_le (by norm_num))
        contDiffAt_const
  -- `D x = 0` is the weak equation `ξ_s + i ξ_t + C ξ = 0`.
  have hCR : ∀ᵐ z ∂(volume.restrict univ),
      ((x : Lp (F × F × F) 2 (volume.restrict univ)) z).2.1 +
        J₀ ((x : Lp (F × F × F) 2 (volume.restrict univ)) z).2.2 +
        ω.floerLinearizationCoeff (fun _ _ ↦ J₀) Ks Kt 0 z
          ((√(PSSPlane.cylindricalWeight z))⁻¹ •
            ((x : Lp (F × F × F) 2 (volume.restrict univ)) z).1) = 0 := by
    have h := ω.coeFn_floerConformalSobolevOperator (memLp_floerConformalJetCoeff_mul_norm_sq a) x
    rw [hx] at h
    filter_upwards [h.symm.trans (Lp.coeFn_zero F 2 (volume.restrict univ))] with z hz
    rw [floerConformalJetCoeff_apply] at hz
    rw [map_smul]
    exact hz
  obtain ⟨ξ, hξ, hξae, hD⟩ := ConformalSobolev.exists_contDiffOn_ae_eq_of_ae_cauchyRiemann
    isWeight_cylindricalWeight x.property le_rfl (J := fun _ ↦ J₀) contDiffOn_const hC.contDiffOn
    (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toContinuousLinearMap_mul_self) hCR
  refine ⟨ξ, contDiffOn_univ.1 hξ, hξae, fun z ↦ ?_⟩
  rw [floerLinearization_eq_add]
  exact hD z (mem_univ z)

/-- **The linearized operator of the quadratic model plane is injective.** Let `F` be a
finite-dimensional complex inner product space with the symplectic form `Im ⟪·, ·⟫` and the
complex structure `i`, and let `c ≥ 0`. Along the constant map `0`, which solves the Floer equation
of the positive PSS plane for the Hamiltonian `(c / 2) ‖y‖²`, the realization
`D : W^{1,2}(ℂ, F) → L²(ℂ, F)` of the linearized operator is injective. -/
theorem injective_floerConformalSobolevOperator_positive_div_two_mul_norm_sq {c : ℝ}
    (hc : 0 ≤ c) :
    Injective ((imInnerSymplecticForm F).floerConformalSobolevOperator univ
      PSSPlane.cylindricalWeight
      (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ positive.perturbation (fun _ y ↦ c / 2 * ‖y‖ ^ 2)
        (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ positive.perturbation (fun _ y ↦ c / 2 * ‖y‖ ^ 2)
        (Complex.equivRealProdCLM.symm z) x I)
      (fun _ ↦ 0)) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  obtain ⟨ξ, hξ, hξae, hD⟩ :=
    exists_contDiff_ae_eq_of_floerConformalSobolevOperator_eq_zero (c / 2) hx
  set X : Lp (F × F × F) 2 (volume.restrict (univ : Set (ℝ × ℝ))) := x.val
  have hX1 : MemLp (fun z ↦ (X z).1) 2 volume :=
    ((ContinuousLinearMap.fst ℝ F (F × F)).comp_memLp' (Lp.memLp X)).mono_measure
      Measure.restrict_univ.ge
  -- `x₁ = √ρ ξ` almost everywhere.
  have hX1ξ : (fun z ↦ (X z).1) =ᵐ[volume] fun z ↦ √(PSSPlane.cylindricalWeight z) • ξ z := by
    simpa only [Measure.restrict_univ] using
      ConformalSobolev.fst_ae_eq_sqrt_smul_of_ae_eq isWeight_cylindricalWeight hξae
  -- So `∫ ρ ‖ξ‖² = ‖x₁‖² < ∞`.
  have hi : Integrable fun z ↦ PSSPlane.cylindricalWeight z * ‖ξ z‖ ^ 2 := by
    refine ((memLp_two_iff_integrable_sq_norm hX1.aestronglyMeasurable).1 hX1).congr ?_
    filter_upwards [hX1ξ] with z hz
    rw [hz, norm_smul, mul_pow, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (isWeight_cylindricalWeight.pos z (mem_univ z)).le]
  have hξ0 := eq_zero_of_floerLinearization_mul_norm_sq_eq_zero (by positivity) hξ hD hi
  -- The weighted value of `x` vanishes, hence so does `x`.
  refine ConformalSobolev.weightedValueL_injective isWeight_cylindricalWeight ?_
  rw [map_zero]
  refine Lp.ext ?_
  filter_upwards [ConformalSobolev.coeFn_weightedValueL x, Lp.coeFn_zero F 2 _,
    ae_restrict_of_ae hX1ξ] with z h₁ h₂ h₃
  rw [h₁, h₂]
  simpa [hξ0] using h₃

end Sobolev

end SymplecticForm

end TauCeti

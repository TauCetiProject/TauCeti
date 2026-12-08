/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Linearization.Basic
public import TauCeti.Geometry.Symplectic.Complex.ImInner.Basic
import TauCeti.Geometry.Symplectic.Complex.ImInner.QuadraticHamiltonian

/-!
# The linearized Floer operator of quadratic Hamiltonians

Let `F` be a finite-dimensional complex inner product space, with the symplectic form
`ω = Im ⟪·, ·⟫` (`TauCeti.imInnerSymplecticForm`) and the complex structure `i`. For a Hamiltonian
perturbation `K = A ‖y‖² ds + B ‖y‖² dt` with real coefficients `A`, `B` depending on the point of
the domain, the Hamiltonian vector fields `-2 A i y` and `-2 B i y` are complex linear, so the
zeroth-order part of the linearized Floer operator is multiplication by the complex scalar
`2 (A i - B)`, along every map
(`TauCeti.SymplecticForm.floerLinearizationCoeff_imInnerSymplecticForm_mul_norm_sq`). The quadratic
model operators on the plane, on the pair of pants and on spheres with moving input ends, whose
perturbations take this form, are computed from it.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, where
  the linearized operators of quadratic Hamiltonians serve as models for the index.
-/

public section

open Complex ContinuousLinearMap

namespace TauCeti.SymplecticForm

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-- **The zeroth-order coefficient for quadratic Hamiltonians.** For the symplectic form
`Im ⟪·, ·⟫`, the complex structure `i` and the perturbation `A ‖y‖² ds + B ‖y‖² dt`, the
zeroth-order part of the linearized Floer operator along any map `u` is
`C v = 2 A (i v) - 2 B v`. -/
theorem floerLinearizationCoeff_imInnerSymplecticForm_mul_norm_sq (A B : ℝ × ℝ → ℝ)
    (u : ℝ × ℝ → F) (z : ℝ × ℝ) (v : F) :
    (imInnerSymplecticForm F).floerLinearizationCoeff
        (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ A z * ‖y‖ ^ 2) (fun z y ↦ B z * ‖y‖ ^ 2) u z v =
      (2 * A z) • (I • v) - (2 * B z) • v := by
  rw [floerLinearizationCoeff_apply, hamiltonianVectorField_imInnerSymplecticForm_mul_norm_sq,
    hamiltonianVectorField_imInnerSymplecticForm_mul_norm_sq]
  simp only [fderiv_fun_const, Pi.zero_apply, zero_apply,
    fderiv_fun_const_smul differentiableAt_fun_id, fderiv_fun_id, smul_apply,
    ContinuousLinearMap.id_apply, LinearMap.coe_toContinuousLinearMap',
    AlmostComplexStructure.ofComplexModule_apply, zero_sub, smul_smul, ← Complex.coe_smul,
    ← sub_smul, ← neg_smul]
  congr 1
  push_cast
  linear_combination (2 * (B z : ℂ)) * I_sq

end TauCeti.SymplecticForm

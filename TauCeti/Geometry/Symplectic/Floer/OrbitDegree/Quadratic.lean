/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Complex.ImInner.QuadraticHamiltonian
public import TauCeti.Geometry.Symplectic.Floer.OrbitDegree
import TauCeti.Algebra.Order.Field.Basic
import TauCeti.Geometry.Symplectic.Hamiltonian.NormSq.Basic

/-!
# The Floer degree of the origin for quadratic Hamiltonians

Let `F` be a complex inner product space of finite dimension `n`, with the symplectic form
`ω = Im ⟪·, ·⟫` (`TauCeti.imInnerSymplecticForm`). If `a` is not a multiple of `2π`, the only
one-periodic orbit of the quadratic Hamiltonian `(a / 2) ‖y‖²` is the constant orbit at the origin
(`TauCeti.SymplecticForm.eq_zero_of_hasDerivAt_hamiltonianVectorField_mul_norm_sq_of_periodic`).
This file computes its degree in the Floer complex: for `2π k < a < 2π (k + 1)` it is `-n (2 k + 1)`
(`TauCeti.SymplecticForm.floerDegree_div_two_mul_norm_sq_of_mem_Ioo`). In particular the origin has
degree `n` for `-2π < a < 0`, where it is a maximum, and degree `-n` for `0 < a < 2π`, where it is a
minimum.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Section 2.4 (the Conley–Zehnder index) and Section 3.2 (the grading of the
  Floer complex).
-/

public section

noncomputable section

open Function Real Set

namespace TauCeti.SymplecticForm

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {B : Set F}

attribute [local instance] InnerProductSpace.complexToReal

/-- **The degree of the origin.** For `2π k < a < 2π (k + 1)`, the one-periodic orbit of the
quadratic Hamiltonian `(a / 2) ‖y‖²` has degree `-n (2 k + 1)`, where `n` is the complex dimension
of `F`. -/
theorem floerDegree_div_two_mul_norm_sq_of_mem_Ioo {a : ℝ} {k : ℤ}
    (ha : a ∈ Ioo (2 * π * k) (2 * π * (k + 1)))
    (hH : ContDiff ℝ 2 (uncurry fun (_ : ℝ) (y : F) ↦ a / 2 * ‖y‖ ^ 2))
    (x : (imInnerSymplecticForm F).periodicOrbitsIn (fun _ y ↦ a / 2 * ‖y‖ ^ 2) B) :
    floerDegree hH x = -(Module.finrank ℂ F : ℤ) * (2 * k + 1) := by
  have hx : x.val = 0 := eq_zero_of_hasDerivAt_hamiltonianVectorField_mul_norm_sq_of_periodic
    imInnerSymplecticForm_apply_ofComplexModule_eq_inner
    (fun m hm ↦ ne_mul_intCast_of_mem_Ioo two_pi_pos ha m (by linarith))
    (periodicOrbitsIn.hasDerivAt x) (periodicOrbitsIn.periodic x)
  have h := orbitConleyZehnderIndex_mul_norm_sq_of_mem_Ioo (k := k)
    ⟨by linarith [ha.1], by linarith [ha.2]⟩ hH
  rw [floerDegree_def, orbitConleyZehnderIndex_congr _ hH (periodicOrbitsIn.continuous x) hH
    (x' := fun _ ↦ 0) continuous_const rfl hx, h]
  exact_mod_cast Int.floor_intCast (R := ℝ) (-(Module.finrank ℂ F : ℤ) * (2 * k + 1))

end TauCeti.SymplecticForm

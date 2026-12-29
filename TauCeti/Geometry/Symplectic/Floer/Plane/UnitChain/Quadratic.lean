/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Complex.ImInner.Basic
public import TauCeti.Geometry.Symplectic.Floer.Plane.UnitChain.Basic
import TauCeti.Algebra.Order.Field.Basic
import TauCeti.Geometry.Symplectic.Complex.ImInner.QuadraticHamiltonian
import TauCeti.Geometry.Symplectic.Floer.Plane.ModuliSpace.Quadratic
import TauCeti.Geometry.Symplectic.Hamiltonian.NormSq.Basic

/-!
# The unit chain of a small negative quadratic Hamiltonian

Let `F` be a finite-dimensional complex inner product space, with the symplectic form
`ω = Im ⟪·, ·⟫`, and consider the Hamiltonian `H(y) = (c / 2) ‖y‖²` with `-2π < c < 0`. The origin
is its only one-periodic orbit, and has degree `dim_ℂ F`. This file computes the mod-two unit chain
`TauCeti.SymplecticForm.pssUnitChain` of `H`: its coefficient at the origin is `1`
(`TauCeti.SymplecticForm.pssUnitChain_negative_div_two_mul_norm_sq`). Here the perturbation is that
of the negative PSS plane of `H`, and the almost complex structures `J(z, x)` are any `C²` family
which is tamed by `ω` and depends only on `t` and `x` far out on the end. In particular the count
which defines the unit chain is not always zero. Surjectivity of the linearized operators is not
assumed, since the planes are found explicitly.

The coefficient counts the solutions of the Floer equation whose output is the origin. The constant
map `0` is the only one
(`TauCeti.SymplecticForm.floerPlaneSpace_negative_div_two_mul_norm_sq_eq_singleton`).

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

/-- **The unit chain of a small negative quadratic Hamiltonian is its only orbit.** Let
`-2π < c < 0`, and let `J(z, x)` be `C²` almost complex structures, tamed by `ω = Im ⟪·, ·⟫` for
`x` in a compact set `B`, which on the part `s ≤ -T₀` of the end of the negative plane are
`J_e(t, x)`. Then the unit chain of the negative PSS plane of `(c / 2) ‖y‖²` has coefficient `1` at
every one-periodic orbit in `B`. The only such orbit is the origin, if it lies in `B`. -/
theorem pssUnitChain_negative_div_two_mul_norm_sq (hc : c ∈ Ioo (-(2 * Real.pi)) 0)
    (hB : IsCompact B) (hJt : ∀ z, ∀ x ∈ B, (imInnerSymplecticForm F).Tames (J z x))
    (hJeq : ∀ ζ : ℝ × ℝ, ζ.1 ≤ -T₀ → J (realChart negative.cylindricalEndLift ζ) = Je ζ.2)
    (hJ : ContDiff ℝ 2 (fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hH : ContDiff ℝ 2 (uncurry fun (_ : ℝ) (y : F) ↦ c / 2 * ‖y‖ ^ 2)) :
    (imInnerSymplecticForm F).pssUnitChain
      (negative.perturbation fun _ y ↦ c / 2 * ‖y‖ ^ 2) J B hH = 1 := by
  have hc' := ne_mul_intCast_of_mem_Ioo Real.two_pi_pos (m := -1)
    ⟨by simpa using hc.1, by simpa using hc.2⟩
  funext x
  -- As `c / 2 ∉ πℤ`, the only one-periodic orbit is the origin.
  have hx : x.val = fun _ ↦ 0 :=
    eq_zero_of_hasDerivAt_hamiltonianVectorField_mul_norm_sq_of_periodic
      imInnerSymplecticForm_apply_ofComplexModule_eq_inner (fun k hk ↦ hc' k (by linarith))
      (periodicOrbitsIn.hasDerivAt x) (periodicOrbitsIn.periodic x)
  have hdeg : floerDegree hH x = Module.finrank ℂ F := by
    have h := (orbitConleyZehnderIndex_congr _ hH (periodicOrbitsIn.continuous x) hH
      continuous_const rfl hx).trans
        (orbitConleyZehnderIndex_mul_norm_sq_of_mem_Ioo (k := -1)
          ⟨by push_cast; linarith [hc.1], by push_cast; linarith [hc.2]⟩ hH)
    rw [floerDegree_def, h]
    convert Int.floor_natCast (R := ℝ) (Module.finrank ℂ F) using 2
    push_cast
    ring
  have h0 : (0 : F) ∈ B := by simpa [hx] using periodicOrbitsIn.apply_mem x 0
  rw [pssUnitChain_apply_of_floerDegree_eq_finrank hdeg]
  simp only [hx]
  rw [floerPlaneSpace_negative_div_two_mul_norm_sq_eq_singleton hc.2.le hB h0 hJt hJeq hJ]
  simp

end TauCeti.SymplecticForm

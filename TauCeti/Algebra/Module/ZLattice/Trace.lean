/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.LinearAlgebra.Matrix.Basis
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Trace
import TauCeti.LinearAlgebra.Matrix.Basis.Basic
import TauCeti.Algebra.Module.ZLattice.BaseChange
import TauCeti.Algebra.Module.ZLattice.Basic
import Mathlib.RingTheory.Complex
import TauCeti.LinearAlgebra.Trace.Basic
import TauCeti.LinearAlgebra.Trace.RestrictScalars

/-!
# Traces of endomorphisms of full lattices

If a real-linear endomorphism restricts to an endomorphism of a full lattice, both endomorphisms
have the same trace (`Submodule.intCast_trace_eq_of_forall_apply_eq`). If a complex-linear
endomorphism restricts to an endomorphism of a full lattice, the integral trace is twice the real
part of the complex trace. The period equation criterion from
`TauCeti.LinearAlgebra.Matrix.Basis.Basic` expresses this restriction in coordinates.

## Main results in the namespace `Submodule`

* `intCast_trace_eq_of_forall_apply_eq`: a lattice endomorphism and its real-linear extension have
  the same trace.
* `intCast_trace_eq_two_mul_re_of_forall_apply_eq` gives the trace identity for complex-linear
  endomorphisms without choosing bases.
* `intCast_trace_linearMap_toMatrix_eq_two_mul_re_of_linearMap_toMatrix_mul_basis_toMatrix_eq`
  gives the matrix trace identity under the period equation `κ P = P ρ`.
-/

public section

open Module

namespace Submodule

/-- An endomorphism of a full lattice has the same trace as a real-linear extension. -/
theorem intCast_trace_eq_of_forall_apply_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (f : E →ₗ[ℝ] E) (u : L →ₗ[ℤ] L) (h : ∀ x : L, f x = (u x : E)) :
    (LinearMap.trace ℤ L u : ℝ) = LinearMap.trace ℝ E f := by
  by_cases hE : FiniteDimensional ℝ E
  · have := ZLattice.module_free ℝ L
    have := ZLattice.module_finite ℝ L
    -- `f` is the base change of `u`, read through the identification `ℝ ⊗[ℤ] L ≃ E`.
    have hu : (TauCeti.ZLattice.baseChangeEquiv ℝ L).conj (u.baseChange ℝ) = f :=
      (ZLattice.isBaseChange_subtype ℝ L).algHom_ext _ _ fun x ↦ by
        simp [LinearEquiv.conj_apply, h]
    rw [← hu, LinearMap.trace_conj', LinearMap.trace_baseChange, eq_intCast]
  · have hL : ¬Module.Finite ℤ L := fun _ ↦ hE (ZLattice.finiteDimensional_of_isZLattice L)
    simp [TauCeti.LinearMap.trace_eq_zero_of_not_finite hL,
      TauCeti.LinearMap.trace_eq_zero_of_not_finite hE]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- If a complex-linear endomorphism `f` restricts to an endomorphism `u` of a full lattice,
the trace of `u` is twice the real part of the trace of `f`. -/
theorem intCast_trace_eq_two_mul_re_of_forall_apply_eq (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] (f : E →ₗ[ℂ] E) (u : L →ₗ[ℤ] L)
    (h : ∀ x : L, f x = (u x : E)) :
    (LinearMap.trace ℤ L u : ℝ) = 2 * (LinearMap.trace ℂ E f).re := by
  rw [L.intCast_trace_eq_of_forall_apply_eq (f.restrictScalars ℝ) u h,
    LinearMap.trace_restrictScalars, Algebra.trace_complex_apply]

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- If the analytic matrix `κ` of `f` and the integral matrix `ρ` of `u` satisfy `κ P = P ρ`
for the period matrix `P` of a full lattice, the trace of `ρ` is twice the real part of
the trace of `κ`. -/
theorem intCast_trace_linearMap_toMatrix_eq_two_mul_re_of_linearMap_toMatrix_mul_basis_toMatrix_eq
    (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] (b : Basis ι ℤ L) (e : Basis κ ℂ E)
    (f : E →ₗ[ℂ] E) (u : L →ₗ[ℤ] L)
    (h : LinearMap.toMatrix e e f * e.toMatrix (L.subtype ∘ b) =
      e.toMatrix (L.subtype ∘ b) * (LinearMap.toMatrix b b u).map (Int.castRingHom ℂ)) :
    ((LinearMap.toMatrix b b u).trace : ℝ) = 2 * (LinearMap.toMatrix e e f).trace.re := by
  have hf :=
    (L.linearMap_toMatrix_mul_basis_toMatrix_eq_mul_map_toMatrix_iff L b b e e f u).mp h
  rw [← LinearMap.trace_eq_matrix_trace ℤ b, ← LinearMap.trace_eq_matrix_trace ℂ e]
  exact L.intCast_trace_eq_two_mul_re_of_forall_apply_eq f u hf

end Submodule

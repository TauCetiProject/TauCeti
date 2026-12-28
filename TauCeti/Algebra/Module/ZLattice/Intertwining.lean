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
import TauCeti.Algebra.Module.LinearMap.CompHom
import TauCeti.LinearAlgebra.Trace.Semilinear
import TauCeti.Algebra.Module.ZLattice.Basic
import TauCeti.LinearAlgebra.Trace.Basic
import Mathlib.RingTheory.Complex
import TauCeti.LinearAlgebra.Trace.RestrictScalars

/-!
# Intertwining analytic and integral representations of complex tori

In complex coordinates given by a basis `e`, the columns of the period matrix are the
coordinates of an integral basis `b` of the lattice. The equation `κ P = P' ρ` says exactly
that the complex map with matrix `κ` induces the lattice map with matrix `ρ`. This works
between different tori and requires no polarization. For endomorphisms the integral trace
is twice the real part of the analytic trace.

The coordinate criterion is `Submodule.toMatrix_mul_toMatrix_eq_mul_map_toMatrix_iff`.
The trace comparison first identifies the integral and real traces without choosing
coordinates in the statement, then restricts scalars from the complex numbers.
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
    let j : L →ₛₗ[algebraMap ℤ ℝ] E :=
      L.subtype.toSemilinearMapOfCompHom fun r x => (algebraMap_smul ℝ r x).symm
    have hj : ⇑j = L.subtype := LinearMap.coe_toSemilinearMapOfCompHom _ _
    have hspan : span ℝ (Set.range j) = ⊤ := by
      rw [hj, coe_subtype, Subtype.range_coe]
      exact IsZLattice.span_top
    symm
    apply LinearMap.trace_eq_map_of_comp_eq (f := u) hspan (ZLattice.rank ℝ L)
    simpa only [hj, subtype_apply] using h
  · have hL : ¬Module.Finite ℤ L := fun _ => hE (ZLattice.finiteDimensional_of_isZLattice L)
    simp [TauCeti.LinearMap.trace_eq_zero_of_not_finite hL,
      TauCeti.LinearMap.trace_eq_zero_of_not_finite hE]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- On a full lattice the integral trace is twice the real part of the complex trace. -/
theorem intCast_trace_eq_two_mul_re_of_forall_apply_eq (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] (f : E →ₗ[ℂ] E) (u : L →ₗ[ℤ] L)
    (h : ∀ x : L, f x = (u x : E)) :
    (LinearMap.trace ℤ L u : ℝ) = 2 * (LinearMap.trace ℂ E f).re := by
  rw [L.intCast_trace_eq_of_forall_apply_eq (f.restrictScalars ℝ) u h,
    LinearMap.trace_restrictScalars, Algebra.trace_complex_apply]

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- For a full lattice in a complex vector space, the trace of the integral matrix is
twice the real part of the trace of the analytic matrix. -/
theorem trace_toMatrix_eq_two_mul_re_of_toMatrix_mul_toMatrix_eq (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] (b : Basis ι ℤ L) (e : Basis κ ℂ E)
    (f : E →ₗ[ℂ] E) (u : L →ₗ[ℤ] L)
    (h : LinearMap.toMatrix e e f * e.toMatrix (L.subtype ∘ b) =
      e.toMatrix (L.subtype ∘ b) * (LinearMap.toMatrix b b u).map (Int.castRingHom ℂ)) :
    ((LinearMap.toMatrix b b u).trace : ℝ) = 2 * (LinearMap.toMatrix e e f).trace.re := by
  have hf := (L.toMatrix_mul_toMatrix_eq_mul_map_toMatrix_iff L b b e e f u).mp h
  rw [← LinearMap.trace_eq_matrix_trace ℤ b, ← LinearMap.trace_eq_matrix_trace ℂ e]
  exact L.intCast_trace_eq_two_mul_re_of_forall_apply_eq f u hf

end Submodule

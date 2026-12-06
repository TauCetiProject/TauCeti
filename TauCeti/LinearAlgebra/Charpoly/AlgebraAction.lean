/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.Trace
import Mathlib.Algebra.Group.Torsion
import TauCeti.LinearAlgebra.Matrix.Charpoly.Newton

/-!
# Characteristic polynomials of algebra actions

Agreement of traces on an algebra gives agreement of the characteristic polynomials of each
operator: the unit tests the ranks and powers in the algebra test the power traces.
-/

public section

namespace AlgHom

/-- Over a commutative ring without additive torsion, finite free actions with equal traces
have the same characteristic polynomial at every element of the algebra. -/
theorem charpoly_apply_eq_of_trace_eq {R A V W : Type*} [CommRing R]
    [IsAddTorsionFree R] [Semiring A] [Algebra R A]
    [AddCommGroup V] [Module R V] [Module.Free R V] [Module.Finite R V]
    [AddCommGroup W] [Module R W] [Module.Free R W] [Module.Finite R W]
    (ρ : A →ₐ[R] Module.End R V) (σ : A →ₐ[R] Module.End R W)
    (htrace : ∀ a, LinearMap.trace R V (ρ a) = LinearMap.trace R W (σ a)) (a : A) :
    (ρ a).charpoly = (σ a).charpoly := by
  nontriviality R
  have hrank : Module.finrank R V = Module.finrank R W := by
    apply IsAddTorsionFree.nsmul_left_injective (one_ne_zero : (1 : R) ≠ 0)
    simpa only [map_one, LinearMap.trace_one, nsmul_one] using htrace 1
  refine LinearMap.charpoly_eq_of_trace_pow_eq hrank fun n _ _ ↦ ?_
  simpa only [map_pow] using htrace (a ^ n)

end AlgHom

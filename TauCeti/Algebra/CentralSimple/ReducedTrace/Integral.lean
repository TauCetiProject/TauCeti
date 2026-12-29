/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs
public import TauCeti.Algebra.CentralSimple.ReducedTrace
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.Algebra.CentralSimple.Splitting
import TauCeti.LinearAlgebra.Matrix.Trace.IsIntegral

/-!
# Integrality of the reduced trace of a central simple algebra

Let `B` be a finite-dimensional central simple algebra over a field `F` which is an algebra over a
commutative ring `R`. The reduced trace of an element of `B` integral over `R` is integral over `R`
(`TauCeti.Algebra.isIntegral_reducedTrace`): over a splitting field it is the trace of an integral
matrix.
-/

public section

open scoped TensorProduct

namespace TauCeti.Algebra

variable {R F B : Type*} [CommRing R] [Field F] [Algebra R F] [Ring B] [Algebra F B] [Algebra R B]
  [IsScalarTower R F B] [FiniteDimensional F B]

/-- **Reduced traces of integral elements of a central simple algebra are integral.** -/
theorem isIntegral_reducedTrace [Algebra.IsCentral F B] [IsSimpleRing B] {b : B}
    (hb : IsIntegral R b) : IsIntegral R (reducedTrace F B b) := by
  classical
  let L := AlgebraicClosure F
  obtain ⟨e⟩ := (isSplittingField_of_isSepClosed F B L).nonempty_algEquiv_matrix_deg
  -- The image of `b` in a matrix algebra over `L` is integral over `R`, hence so is its trace.
  let f : B →ₐ[R] Matrix (Fin (deg F B)) (Fin (deg F B)) L :=
    ((e : L ⊗[F] B →ₐ[L] _).restrictScalars R).comp
      ((Algebra.TensorProduct.includeRight : B →ₐ[F] L ⊗[F] B).restrictScalars R)
  have h := Matrix.isIntegral_trace (hb.map f)
  rw [← isIntegral_algebraMap_iff (B := L), algebraMap_reducedTrace e]
  exact h

end TauCeti.Algebra

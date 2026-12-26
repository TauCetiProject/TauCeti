/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Killing
public import Mathlib.Algebra.Lie.SerreConstruction
public import Mathlib.LinearAlgebra.Matrix.Cartan.Basic
import TauCeti.Algebra.Lie.Basis.Reindex
import TauCeti.Algebra.Lie.Chevalley.Basis
import TauCeti.Algebra.Lie.Chevalley.Existence
import TauCeti.Algebra.Lie.Chevalley.Frame.Components
import TauCeti.Algebra.Lie.Killing.Basic
import TauCeti.Algebra.Lie.Presentation.Serre.Injective
import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.FiniteType.Basic
import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.Symmetrizable

/-!
# The Serre algebra of a Cartan matrix of finite type

Let `CM` be a Cartan matrix of finite type, possibly decomposable, and `K` a field of characteristic
zero. The Lie algebra `Matrix.ToLieAlgebra K CM` presented by Serre's relations for `CM` is
finite-dimensional and its Killing form is nondegenerate.

Every Cartan matrix of finite type is, up to transposition and the numbering of its rows, the
Cartan matrix of a base of a finite reduced root datum: take the simply connected Cartan datum with
Cartan matrix `CM`. The derived ideal of a Chevalley Lie algebra of this root datum over `K` is
Killing, and by Serre's theorem it is isomorphic to `Matrix.ToLieAlgebra K CM`.

## Main results

* `Matrix.IsFiniteCartan.isKilling_toLieAlgebra`: over a field of characteristic zero, the Lie
  algebra presented by Serre's relations for a Cartan matrix of finite type is Killing.
* `Matrix.IsFiniteCartan.finite_toLieAlgebra`: it is finite-dimensional.

## References

* [J.P. Serre, *Complex Semisimple Lie Algebras*][serre1965], chapter VI, §4 and appendix
* [J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*][humphreys1972],
  §18.3
-/

public section

open LieAlgebra TauCeti TensorProduct
open scoped Matrix

namespace Matrix.IsFiniteCartan

variable {n : Type*} [Fintype n] [DecidableEq n] {CM : Matrix n n ℤ} (K : Type*) [Field K]
  [CharZero K]

/-- **The Lie algebra presented by Serre's relations for a Cartan matrix of finite type has
nondegenerate Killing form**, over any field of characteristic zero. The matrix may be
decomposable. -/
theorem isKilling_toLieAlgebra (hCM : CM.IsFiniteCartan) :
    IsKilling K (Matrix.ToLieAlgebra K CM) := by
  have hdet : hCM.toSymmetrizableDatum.cartan.det ≠ 0 := by
    rw [toSymmetrizableDatum_cartan]
    exact hCM.det_ne_zero
  -- The simply connected Cartan datum with Cartan matrix `CM`, and its root datum.
  let D := hCM.toSymmetrizableDatum.simplyConnectedCartanDatum hdet
  have hcartan : D.cartan = CM := by
    rw [SymmetrizableDatum.cartan_simplyConnectedCartanDatum, toSymmetrizableDatum_cartan]
  have hD : D.IsFiniteType := by rwa [CartanDatum.isFiniteType_iff, hcartan]
  let c := hD.base.chevalleyConstants
  -- The simple root vectors of its Chevalley Lie algebra, numbered by the rows of `CM`.
  let B := (hD.base.chevalleyLieBasis c K).reindex hD.toRealisation.rootPairingBaseEquiv.symm
  have hB : B.Aᵀ = CM := by
    have h : B.A = hD.toRealisation.matrix := by
      rw [LieAlgebra.Basis.reindex_A, RootPairing.Base.chevalleyLieBasis_A]
      exact hD.toRealisation.rootPairingBase_cartanMatrix_eq
    rw [h, hD.toRealisation_matrix, Matrix.transpose_transpose, hcartan]
  have : Module.Finite K (derivedSeries K (K ⊗[ℤ] RootPairing.ChevalleyLieAlgebra c) 1) :=
    finite_of_isKilling
  exact (B.serreLiftEquiv hB).symm.isKilling

/-- **The Lie algebra presented by Serre's relations for a Cartan matrix of finite type is
finite-dimensional**, over any field of characteristic zero. The matrix may be decomposable. -/
theorem finite_toLieAlgebra (hCM : CM.IsFiniteCartan) :
    Module.Finite K (Matrix.ToLieAlgebra K CM) :=
  have := hCM.isKilling_toLieAlgebra K
  finite_of_isKilling

end Matrix.IsFiniteCartan

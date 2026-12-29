/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Basis.Basic
public import Mathlib.Algebra.Lie.Killing
public import Mathlib.LinearAlgebra.Matrix.Cartan.Basic
public import TauCeti.Algebra.Lie.Presentation.Serre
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
finite-dimensional, its Killing form is nondegenerate, and its generators `Hᵢ`, `Eᵢ`, `Fᵢ` form a
`LieAlgebra.Basis`, so that the theory of highest-weight modules applies to it.

Every Cartan matrix of finite type is, up to transposition and the numbering of its rows, the
Cartan matrix of a base of a finite reduced root datum: take the simply connected Cartan datum with
Cartan matrix `CM`. The derived ideal of a Chevalley Lie algebra of this root datum over `K` is
Killing, and by Serre's theorem it is isomorphic to `Matrix.ToLieAlgebra K CM`.

## Main results

* `Matrix.IsFiniteCartan.isKilling_toLieAlgebra`: over a field of characteristic zero, the Lie
  algebra presented by Serre's relations for a Cartan matrix of finite type is Killing.
* `Matrix.IsFiniteCartan.finite_toLieAlgebra`: it is finite-dimensional.
* `Matrix.IsFiniteCartan.linearIndependent_serreH`: its generators `Hᵢ` are linearly independent.
* `Matrix.IsFiniteCartan.toLieAlgebraBasis`: its generators as a `LieAlgebra.Basis`.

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

/-- The Serre algebra of a Cartan matrix of finite type is isomorphic to the derived ideal of a
Chevalley Lie algebra. So it is Killing, and its Cartan generators are linearly independent. -/
private theorem isKilling_and_linearIndependent_serreH (hCM : CM.IsFiniteCartan) :
    IsKilling K (Matrix.ToLieAlgebra K CM) ∧ LinearIndependent K (serreH K CM) := by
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
  exact ⟨(B.serreLiftEquiv hB).symm.isKilling,
    TauCeti.linearIndependent_serreH (hB ▸ isSerreSystem_lieBasis B) B.linInd⟩

/-- **The Lie algebra presented by Serre's relations for a Cartan matrix of finite type has
nondegenerate Killing form**, over any field of characteristic zero. The matrix may be
decomposable. -/
theorem isKilling_toLieAlgebra (hCM : CM.IsFiniteCartan) :
    IsKilling K (Matrix.ToLieAlgebra K CM) :=
  (hCM.isKilling_and_linearIndependent_serreH K).1

/-- **The Lie algebra presented by Serre's relations for a Cartan matrix of finite type is
finite-dimensional**, over any field of characteristic zero. The matrix may be decomposable. -/
theorem finite_toLieAlgebra (hCM : CM.IsFiniteCartan) :
    Module.Finite K (Matrix.ToLieAlgebra K CM) :=
  have := hCM.isKilling_toLieAlgebra K
  finite_of_isKilling

/-- The generators `Hᵢ` of the Lie algebra presented by Serre's relations for a Cartan matrix of
finite type are linearly independent, over any field of characteristic zero. -/
theorem linearIndependent_serreH (hCM : CM.IsFiniteCartan) :
    LinearIndependent K (serreH K CM) :=
  (hCM.isKilling_and_linearIndependent_serreH K).2

/-- **The generators of the Serre algebra of a Cartan matrix of finite type as a Lie algebra
basis**, over any field of characteristic zero. Its Cartan subalgebra is generated by the `Hᵢ`. Its
matrix is `CMᵀ`, because `LieAlgebra.Basis` and Serre's relations have opposite conventions. -/
noncomputable def toLieAlgebraBasis (hCM : CM.IsFiniteCartan) :
    LieAlgebra.Basis n (LieSubalgebra.lieSpan K _ (Set.range (serreH K CM))) where
  A := CMᵀ
  h := serreH K CM
  e := serreE K CM
  f := serreF K CM
  -- The Cartan subalgebra in the type is given as this span.
  cartan_eq_lieSpan := rfl
  span_ef := lieSpan_serreE_union_serreF_eq_top K CM
  linInd := hCM.linearIndependent_serreH K
  nondegen := by
    rw [Matrix.nondegenerate_iff_det_ne_zero, Matrix.det_transpose]
    exact hCM.det_ne_zero
  sl2 i := (isSerreSystem_serre K CM).isSl2Triple (hCM.diag i)
    ((hCM.linearIndependent_serreH K).ne_zero i)
  lie_h_h := lie_serreH_serreH K CM
  -- In the next two fields, `CMᵀ i j` is `CM j i` by definition of the transpose.
  lie_h_e i j := lie_serreH_serreE K CM j i
  lie_h_f i j := (lie_serreH_serreF K CM j i).trans (neg_smul _ _).symm
  lie_e_f_ne _ _ hij := lie_serreE_serreF_of_ne K CM hij

/-- The matrix of `Matrix.IsFiniteCartan.toLieAlgebraBasis` is `CMᵀ`. -/
@[simp]
theorem toLieAlgebraBasis_A (hCM : CM.IsFiniteCartan) : (hCM.toLieAlgebraBasis K).A = CMᵀ := (rfl)

/-- The Cartan generators of `Matrix.IsFiniteCartan.toLieAlgebraBasis` are the `Hᵢ`. -/
@[simp]
theorem toLieAlgebraBasis_h (hCM : CM.IsFiniteCartan) :
    (hCM.toLieAlgebraBasis K).h = serreH K CM := (rfl)

/-- The raising generators of `Matrix.IsFiniteCartan.toLieAlgebraBasis` are the `Eᵢ`. -/
@[simp]
theorem toLieAlgebraBasis_e (hCM : CM.IsFiniteCartan) :
    (hCM.toLieAlgebraBasis K).e = serreE K CM := (rfl)

/-- The lowering generators of `Matrix.IsFiniteCartan.toLieAlgebraBasis` are the `Fᵢ`. -/
@[simp]
theorem toLieAlgebraBasis_f (hCM : CM.IsFiniteCartan) :
    (hCM.toLieAlgebraBasis K).f = serreF K CM := (rfl)

end Matrix.IsFiniteCartan

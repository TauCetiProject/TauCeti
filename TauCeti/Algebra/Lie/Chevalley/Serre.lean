/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Chevalley.Basis
public import TauCeti.Algebra.Lie.Presentation.Serre.BaseChange
public import TauCeti.Algebra.Lie.Presentation.Serre.Injective
import TauCeti.Algebra.Lie.Basis.Reindex
import TauCeti.Algebra.Lie.Chevalley.Existence
import TauCeti.Algebra.Lie.Chevalley.Frame.Components
import TauCeti.Algebra.Lie.Killing.Basic
import TauCeti.LinearAlgebra.BilinearForm.BaseChange
import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.FiniteType
import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.Symmetrizable

/-!
# Serre's presentation for an arbitrary Cartan matrix of finite type

Let `CM` be a Cartan matrix of finite type, possibly decomposable, and `K` a commutative
`ℚ`-algebra. This file proves that the Lie algebra `Matrix.ToLieAlgebra K CM` presented by Serre's
relations is a finitely generated `K`-module with nondegenerate Killing form.

The proof goes through the Chevalley Lie algebra of a finite reduced root datum `P` with base `b`.
Its derived ideal over `ℚ` is Killing
(`RootPairing.ChevalleyLieAlgebra.isKilling_derivedSeries_one`).
The root vectors of the simple roots and of their negatives form a `LieAlgebra.Basis` of it with
matrix `b.cartanMatrix` (`RootPairing.Base.chevalleyLieBasis`), and Serre's theorem identifies it
with the presentation. Every Cartan matrix of finite type is the matrix of such a base, and
extension of scalars passes from `ℚ` to `K`.

## Main definitions

* `RootPairing.Base.serreDerivedEquiv`: the presentation of the derived ideal by Serre's relations.

## Main results

* `Matrix.IsFiniteCartan.finite_toLieAlgebra` and `Matrix.IsFiniteCartan.isKilling_toLieAlgebra`:
  for a Cartan matrix of finite type, the Lie algebra presented by Serre's relations is finitely
  generated and Killing over every commutative `ℚ`-algebra.

## References

* [J.P. Serre, *Complex Semisimple Lie Algebras*][serre1965], chapter VI, §4 and appendix
* [J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*][humphreys1972],
  §§18, 25
-/

public section

open LieAlgebra Module Set TauCeti TensorProduct
open RootPairing.ChevalleyLieAlgebra
open scoped Matrix

/-! ### Serre's presentation of the derived ideal -/

namespace RootPairing.Base

variable {ι X Y : Type*} [Finite ι] [AddCommGroup X] [AddCommGroup Y] {P : RootPairing ι ℤ X Y}
  (b : P.Base) (c : P.ChevalleyConstants) [Module.Finite ℤ Y]

/-- **The derived ideal of the rational Chevalley Lie algebra is presented by Serre's relations**
for the transposed Cartan matrix of a base, for every table `c` of Chevalley constants of a finite
root datum with finitely generated cocharacter lattice `Y`. The generators go to the coroots and the
root vectors of the simple roots and their negatives. -/
noncomputable def serreDerivedEquiv [DecidableEq b.support] :
    Matrix.ToLieAlgebra ℚ b.cartanMatrixᵀ ≃ₗ⁅ℚ⁆
      derivedSeries ℚ (ℚ ⊗[ℤ] RootPairing.ChevalleyLieAlgebra c) 1 :=
  (b.chevalleyLieBasis c).serreLiftEquiv (by simp)

section SerreDerivedEquiv

variable [DecidableEq b.support] (i : b.support)

@[simp]
theorem serreDerivedEquiv_serreH :
    b.serreDerivedEquiv c (serreH ℚ b.cartanMatrixᵀ i) = c.derivedCoroot i := by
  simp [serreDerivedEquiv]

@[simp]
theorem serreDerivedEquiv_serreE :
    b.serreDerivedEquiv c (serreE ℚ b.cartanMatrixᵀ i) = c.derivedRoot i := by
  simp [serreDerivedEquiv]

@[simp]
theorem serreDerivedEquiv_serreF :
    b.serreDerivedEquiv c (serreF ℚ b.cartanMatrixᵀ i) =
      c.derivedRoot (P.reflectionPerm i i) := by
  simp [serreDerivedEquiv]

@[simp]
theorem serreDerivedEquiv_symm_derivedCoroot :
    (b.serreDerivedEquiv c).symm (c.derivedCoroot i) = serreH ℚ b.cartanMatrixᵀ i :=
  (b.serreDerivedEquiv c).symm_apply_eq.2 (b.serreDerivedEquiv_serreH c i).symm

@[simp]
theorem serreDerivedEquiv_symm_derivedRoot :
    (b.serreDerivedEquiv c).symm (c.derivedRoot i) = serreE ℚ b.cartanMatrixᵀ i :=
  (b.serreDerivedEquiv c).symm_apply_eq.2 (b.serreDerivedEquiv_serreE c i).symm

@[simp]
theorem serreDerivedEquiv_symm_derivedRoot_reflectionPerm :
    (b.serreDerivedEquiv c).symm (c.derivedRoot (P.reflectionPerm i i)) =
      serreF ℚ b.cartanMatrixᵀ i :=
  (b.serreDerivedEquiv c).symm_apply_eq.2 (b.serreDerivedEquiv_serreF c i).symm

end SerreDerivedEquiv

end RootPairing.Base

/-! ### Cartan matrices of finite type -/

namespace Matrix.IsFiniteCartan

variable {n : Type*} [Fintype n] [DecidableEq n] {CM : Matrix n n ℤ}

private theorem finite_and_isKilling_rat (hCM : CM.IsFiniteCartan) :
    Module.Finite ℚ (Matrix.ToLieAlgebra ℚ CM) ∧ IsKilling ℚ (Matrix.ToLieAlgebra ℚ CM) := by
  have hdet : hCM.toSymmetrizableDatum.cartan.det ≠ 0 := by
    rw [toSymmetrizableDatum_cartan]
    exact (isFiniteType_iff_isFiniteCartan.2 hCM).det_ne_zero
  -- The simply connected root datum with Cartan matrix `CM`.
  let D := hCM.toSymmetrizableDatum.simplyConnectedCartanDatum hdet
  have hcartan : D.cartan = CM := by
    rw [SymmetrizableDatum.cartan_simplyConnectedCartanDatum, toSymmetrizableDatum_cartan]
  have hD : D.IsFiniteType := by rwa [CartanDatum.isFiniteType_iff, hcartan]
  let c := hD.base.chevalleyConstants
  let B := (hD.base.chevalleyLieBasis c).reindex hD.toRealisation.rootPairingBaseEquiv.symm
  have hA : B.Aᵀ = CM := by
    have h : B.A = hD.toRealisation.matrix := by
      rw [LieAlgebra.Basis.reindex_A, RootPairing.Base.chevalleyLieBasis_A]
      exact hD.toRealisation.rootPairingBase_cartanMatrix_eq
    rw [h, hD.toRealisation_matrix, Matrix.transpose_transpose, hcartan]
  let φ := B.serreLiftEquiv hA
  exact ⟨.equiv φ.symm.toLinearEquiv, φ.symm.isKilling⟩

variable (K : Type*) [CommRing K] [Algebra ℚ K]

/-- **The Lie algebra presented by Serre's relations for a Cartan matrix of finite type is finitely
generated as a module**, over any commutative `ℚ`-algebra. -/
theorem finite_toLieAlgebra (hCM : CM.IsFiniteCartan) :
    Module.Finite K (Matrix.ToLieAlgebra K CM) :=
  have := hCM.finite_and_isKilling_rat.1
  .equiv (serreBaseChangeEquiv ℚ K CM).symm.toLinearEquiv

/-- **The Lie algebra presented by Serre's relations for a Cartan matrix of finite type has
nondegenerate Killing form**, over any commutative `ℚ`-algebra. The matrix may be decomposable. -/
theorem isKilling_toLieAlgebra (hCM : CM.IsFiniteCartan) :
    IsKilling K (Matrix.ToLieAlgebra K CM) :=
  have := hCM.finite_and_isKilling_rat.1
  have hℚ := hCM.finite_and_isKilling_rat.2
  -- The Killing form of a base change is the base change of the Killing form, and `K` is free over
  -- `ℚ`. The equation is stated for `killingForm`, which abbreviates a trace form.
  have hform : killingForm K (K ⊗[ℚ] Matrix.ToLieAlgebra ℚ CM) =
      (killingForm ℚ (Matrix.ToLieAlgebra ℚ CM)).baseChange K :=
    LieModule.traceForm_baseChange ℚ _ _ K
  have : IsKilling K (K ⊗[ℚ] Matrix.ToLieAlgebra ℚ CM) := by
    rw [isKilling_iff_killingForm_nondegenerate, hform]
    exact ((isKilling_iff_killingForm_nondegenerate ℚ _).1 hℚ).baseChange K
  (serreBaseChangeEquiv ℚ K CM).symm.isKilling

end Matrix.IsFiniteCartan

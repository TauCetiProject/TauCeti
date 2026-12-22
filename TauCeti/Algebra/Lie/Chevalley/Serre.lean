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
import TauCeti.Algebra.Lie.Killing.BaseChange
import TauCeti.LinearAlgebra.Matrix.Cartan.Realization.FiniteType

/-!
# Serre's presentation for an arbitrary Cartan matrix of finite type

Let `CM` be a Cartan matrix of finite type, possibly decomposable, and `K` a commutative
`ℚ`-algebra. This file proves that the Lie algebra `Matrix.ToLieAlgebra K CM` presented by Serre's
relations is a finitely generated `K`-module, and that its Killing form is nondegenerate if `K` is a
domain, for instance a field of characteristic zero.

The proof goes through the Chevalley Lie algebra of a finite reduced root datum `P` with base `b`.
Its derived ideal over `ℚ` is Killing (`RootPairing.ChevalleyLieAlgebra.isKilling_derivedSeries`).
The root vectors of the simple roots and of their negatives form a `LieAlgebra.Basis` of it with
matrix `b.cartanMatrix` (`RootPairing.Base.chevalleyLieBasis`), and Serre's theorem identifies it
with the presentation. Every Cartan matrix of finite type is the matrix of such a base, and
extension of scalars passes from `ℚ` to `K`.

## Main definitions

* `RootPairing.Base.serreDerivedEquiv`: the presentation of the derived ideal by Serre's relations.

## Main results

* `Matrix.IsFiniteCartan.finite_toLieAlgebra` and `Matrix.IsFiniteCartan.isKilling_toLieAlgebra`:
  for a Cartan matrix of finite type, the Lie algebra presented by Serre's relations is finitely
  generated over every commutative `ℚ`-algebra, and Killing over every domain among these.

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
  have := finite_derivedSeries c ℚ
  have := isKilling_derivedSeries c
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

end SerreDerivedEquiv

end RootPairing.Base

/-! ### Cartan matrices of finite type -/

namespace Matrix.IsFiniteCartan

variable {n : Type*} [Fintype n] [DecidableEq n] {CM : Matrix n n ℤ}

private theorem finite_and_isKilling_rat (hCM : CM.IsFiniteCartan) :
    Module.Finite ℚ (Matrix.ToLieAlgebra ℚ CM) ∧ IsKilling ℚ (Matrix.ToLieAlgebra ℚ CM) := by
  let rl := hCM.transpose.rowRealisation ℤ
  let b := rl.rootPairingBase
  let c := b.chevalleyConstants
  have := finite_derivedSeries c ℚ
  have := isKilling_derivedSeries c
  let B := (b.chevalleyLieBasis c).reindex rl.rootPairingBaseEquiv.symm
  have hA : B.Aᵀ = CM := by
    have h : B.A = rl.matrix := by
      rw [LieAlgebra.Basis.reindex_A, RootPairing.Base.chevalleyLieBasis_A]
      exact rl.rootPairingBase_cartanMatrix_eq
    rw [h]
    exact (congrArg Matrix.transpose (hCM.transpose.rowRealisation_matrix ℤ)).trans
      CM.transpose_transpose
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
nondegenerate Killing form**, over any integral domain that is a `ℚ`-algebra. The matrix may be
decomposable. -/
theorem isKilling_toLieAlgebra [IsDomain K] (hCM : CM.IsFiniteCartan) :
    IsKilling K (Matrix.ToLieAlgebra K CM) :=
  have := hCM.finite_and_isKilling_rat.1
  have : FaithfulSMul ℚ K :=
    (faithfulSMul_iff_algebraMap_injective ℚ K).mpr (algebraMap ℚ K).injective
  have := (isKilling_baseChange_iff ℚ K _).mpr hCM.finite_and_isKilling_rat.2
  (serreBaseChangeEquiv ℚ K CM).symm.isKilling

end Matrix.IsFiniteCartan

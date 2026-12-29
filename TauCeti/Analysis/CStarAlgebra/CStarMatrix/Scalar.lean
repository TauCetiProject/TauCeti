/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.CStarMatrix

/-!
# Matrices over an algebra of scalars

Let `A` be a complex star algebra whose elements are the scalars, that is `algebraMap ℂ A` is
bijective. Then the square matrices over `A` are the complex matrices, as a star algebra
(`CStarMatrix.starAlgEquivOfBijective`), by `algebraMap ℂ A` in each entry.
-/

public noncomputable section

namespace CStarMatrix

variable {m A : Type*} [Fintype m] [Semiring A] [StarRing A] [Algebra ℂ A]

/-- The entrywise `algebraMap ℂ A`, as an algebra isomorphism. -/
private def algEquivOfBijective (hA : Function.Bijective (algebraMap ℂ A)) :
    CStarMatrix m m ℂ ≃ₐ[ℂ] Matrix m m A :=
  ofMatrixStarAlgEquiv.symm.toAlgEquiv.trans
    (AlgEquiv.ofBijective (Algebra.ofId ℂ A) (by simpa only [Function.Bijective,
      Function.Injective, Function.Surjective, Algebra.ofId_apply] using hA)).mapMatrix

omit [StarRing A] in
private theorem algEquivOfBijective_apply (hA : Function.Bijective (algebraMap ℂ A))
    (M : CStarMatrix m m ℂ) (i j : m) :
    algEquivOfBijective hA M i j = algebraMap ℂ A (M i j) := by
  simp only [algEquivOfBijective, AlgEquiv.trans_apply, AlgEquiv.mapMatrix_apply, Matrix.map_apply,
    AlgEquiv.ofBijective_apply, Algebra.ofId_apply, StarAlgEquiv.coe_toAlgEquiv]
  rw [ofMatrixStarAlgEquiv_symm_apply, ofMatrix_symm_apply]

variable [StarModule ℂ A]

/-- If `algebraMap ℂ A` is bijective, it induces a star algebra isomorphism from the complex
matrices to the matrices over `A`, entry by entry. -/
def starAlgEquivOfBijective (hA : Function.Bijective (algebraMap ℂ A)) :
    CStarMatrix m m ℂ ≃⋆ₐ[ℂ] Matrix m m A :=
  .ofAlgEquiv (algEquivOfBijective hA) fun M ↦ by
    ext i j
    simp only [algEquivOfBijective_apply, Matrix.star_apply, star_apply, algebraMap_star_comm]

/-- `CStarMatrix.starAlgEquivOfBijective` applies `algebraMap ℂ A` to each entry. -/
@[simp]
theorem starAlgEquivOfBijective_apply (hA : Function.Bijective (algebraMap ℂ A))
    (M : CStarMatrix m m ℂ) (i j : m) :
    starAlgEquivOfBijective hA M i j = algebraMap ℂ A (M i j) :=
  algEquivOfBijective_apply hA M i j

/-- The entries of the inverse of `CStarMatrix.starAlgEquivOfBijective` are the scalars of the
entries. -/
@[simp]
theorem algebraMap_starAlgEquivOfBijective_symm_apply (hA : Function.Bijective (algebraMap ℂ A))
    (M : Matrix m m A) (i j : m) :
    algebraMap ℂ A ((starAlgEquivOfBijective hA).symm M i j) = M i j := by
  rw [← starAlgEquivOfBijective_apply hA, StarAlgEquiv.apply_symm_apply]

end CStarMatrix

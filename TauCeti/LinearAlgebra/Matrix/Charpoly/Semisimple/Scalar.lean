/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Semisimple

/-!
# Recognizing scalar matrices by characteristic polynomial

A semisimple matrix with the characteristic polynomial of a scalar matrix is that scalar matrix.
Indeed, subtracting the scalar gives a nilpotent semisimple endomorphism, which must be zero. This
recognition result is used to classify semisimple conjugacy classes by characteristic polynomial.

## Main results

* `Matrix.eq_scalar_of_charpoly_eq_of_isFinitelySemisimple` — a semisimple matrix with the same
  characteristic polynomial as a scalar matrix equals that scalar matrix.
-/

public section

open Polynomial

namespace Matrix

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- A matrix whose action on `ι → R` is semisimple and whose characteristic polynomial equals
that of `Matrix.scalar ι a` is itself `Matrix.scalar ι a`. -/
theorem eq_scalar_of_charpoly_eq_of_isFinitelySemisimple {A : Matrix ι ι R} {a : R}
    (h : A.charpoly = (scalar ι a).charpoly) (hs : Module.End.IsFinitelySemisimple A.mulVecLin) :
    A = scalar ι a := by
  have hc : (A - scalar ι a).charpoly = X ^ Fintype.card ι := by
    rw [charpoly_sub_scalar, h, ← charpoly_sub_scalar, sub_self, charpoly_zero]
  have hn : IsNilpotent (A - scalar ι a) := by
    refine ⟨Fintype.card ι, ?_⟩
    simpa only [hc, aeval_X_pow] using aeval_self_charpoly (A - scalar ι a)
  have he : toLinAlgEquiv' (scalar ι a) = algebraMap R (Module.End R (ι → R)) a := by
    simpa only [algebraMap_eq_diagonal, Pi.algebraMap_def, Algebra.algebraMap_self_apply,
      scalar_apply] using
      (toLinAlgEquiv' : Matrix ι ι R ≃ₐ[R] Module.End R (ι → R)).commutes a
  have hlin : toLinAlgEquiv' A = A.mulVecLin := by
    apply LinearMap.ext
    intro v
    rw [toLinAlgEquiv'_apply, mulVecLin_apply]
  have hf : Module.End.IsFinitelySemisimple (toLinAlgEquiv' (A - scalar ι a)) := by
    rw [map_sub, he, Module.End.isFinitelySemisimple_sub_algebraMap_iff, hlin]
    exact hs
  have hz : toLinAlgEquiv' (A - scalar ι a) = 0 :=
    Module.End.eq_zero_of_isNilpotent_of_isFinitelySemisimple (hn.map toLinAlgEquiv') hf
  exact sub_eq_zero.mp (toLinAlgEquiv'.injective (hz.trans (map_zero toLinAlgEquiv').symm))

end Matrix

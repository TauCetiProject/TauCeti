/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Kronecker.Pi
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Splitting a Kronecker product along a set of indices

Adapted from `New.exists_weylRep_eq_submatrix_kronecker` in
`src/Lib/GaloisRep/WeightCongruence.lean` of the Riemann Hypothesis project of the Lean community
(bc0e48a9c6).
-/

public section

open scoped Kronecker

namespace Matrix

variable {S : Type*} [Fintype S] {a b : S → Type*} {R : Type*} [CommMonoid R]
  (P : S → Prop) [DecidablePred P]

/-- **A Kronecker product splits along a set of indices.** The Kronecker product of a family of
matrices is, after regrouping the indices of `P` and of `¬P`, the Kronecker product of the two
partial products. -/
theorem kroneckerPi_eq_submatrix_kronecker (A : ∀ s, Matrix (a s) (b s) R) :
    kroneckerPi A = (kroneckerPi (fun s : {s // P s} ↦ A s) ⊗ₖ
      kroneckerPi (fun s : {s // ¬P s} ↦ A s)).submatrix
        (Equiv.piEquivPiSubtypeProd P a) (Equiv.piEquivPiSubtypeProd P b) := by
  ext x y
  simp only [kroneckerPi_apply, submatrix_apply, kroneckerMap_apply,
    Equiv.piEquivPiSubtypeProd_apply]
  exact (Fintype.prod_subtype_mul_prod_subtype P fun s ↦ A s (x s) (y s)).symm

end Matrix

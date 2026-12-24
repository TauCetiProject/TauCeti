/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Isometry
public import TauCeti.LinearAlgebra.SesquilinearForm.Signature
public import TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.Basic
import TauCeti.Algebra.Star.Pi
import TauCeti.LinearAlgebra.Matrix.SesquilinearForm

/-!
# The hermitian form of signature `(p, q)` as a sesquilinear map

The indefinite unitary group `U(p, q)` preserves the form `⟨z, w⟩ = star z ⬝ᵥ J *ᵥ w` on
`p ⊕ q → R`, with `J = diag(1, -1)` the matrix `LieAlgebra.Orthogonal.indefiniteDiagonal p q R`.
This file names that form as a sesquilinear map, conjugate-linear in the first variable, so that
restrictions to subspaces, orthogonal complements and isometry groups are available for it.

## Main definitions

* `TauCeti.Matrix.indefiniteForm`: the form, as a sesquilinear map.
* `TauCeti.Matrix.indefiniteHermitianSpace`: over a field, the hermitian space it defines.

## Main results

* `TauCeti.Matrix.indefiniteUnitaryGroup.indefiniteForm_mulVec_mulVec`: `U(p, q)` preserves the
  form.
* `TauCeti.Matrix.isRefl_indefiniteForm` and `TauCeti.Matrix.separatingLeft_indefiniteForm`: the
  form is reflexive and nondegenerate.
-/

public section

open LieAlgebra.Orthogonal Matrix

namespace TauCeti.Matrix

section CommRing

variable (p q R : Type*) [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q] [CommRing R]
  [StarRing R]

/-- The form `⟨z, w⟩ = star z ⬝ᵥ J *ᵥ w` of signature `(p, q)` on `p ⊕ q → R`, as a sesquilinear
map. It is an abbreviation, so that `Matrix.unitaryGroupOf.equivIsometryGroup` applies to it. -/
noncomputable abbrev indefiniteForm : (p ⊕ q → R) →ₛₗ[starRingEnd R] (p ⊕ q → R) →ₗ[R] R :=
  Matrix.toLinearMapₛₗ₂' R (starRingEnd R) (RingHom.id R) (indefiniteDiagonal p q R)

variable {p q R}

/-- The value of the form in terms of its matrix. -/
theorem indefiniteForm_apply (z w : p ⊕ q → R) :
    indefiniteForm p q R z w = star z ⬝ᵥ indefiniteDiagonal p q R *ᵥ w := by
  rw [Matrix.toLinearMapₛₗ₂'_apply', TauCeti.starRingEnd_comp_eq_star]

/-- The form as the difference of two sums over the coordinates. -/
theorem indefiniteForm_apply_eq_sum (z w : p ⊕ q → R) :
    indefiniteForm p q R z w =
      ∑ i, star (z (Sum.inl i)) * w (Sum.inl i) - ∑ j, star (z (Sum.inr j)) * w (Sum.inr j) := by
  simp [indefiniteForm_apply, dotProduct, indefiniteDiagonal, mulVec_diagonal, sub_eq_add_neg]

/-- The form is hermitian. -/
theorem indefiniteForm_swap (z w : p ⊕ q → R) :
    indefiniteForm p q R w z = starRingEnd R (indefiniteForm p q R z w) := by
  simp [indefiniteForm_apply, dotProduct, indefiniteDiagonal, mulVec_diagonal, starRingEnd_apply,
    mul_comm]

/-- The form is reflexive. -/
theorem isRefl_indefiniteForm : (indefiniteForm p q R).IsRefl := fun z w h ↦ by
  rw [indefiniteForm_swap, h, map_zero]

/-- The form is nondegenerate. -/
theorem separatingLeft_indefiniteForm : (indefiniteForm p q R).SeparatingLeft := by
  refine fun z hz ↦ funext fun i ↦ ?_
  have h := hz (Pi.single i 1)
  rcases i with i | i <;>
    simpa [indefiniteForm_apply, indefiniteDiagonal, ← diagonal_apply] using h

/-- Elements of `U(p, q)` preserve the form. -/
@[simp]
theorem indefiniteUnitaryGroup.indefiniteForm_mulVec_mulVec (g : indefiniteUnitaryGroup p q R)
    (z w : p ⊕ q → R) :
    indefiniteForm p q R (((g : GL (p ⊕ q) R) : Matrix (p ⊕ q) (p ⊕ q) R) *ᵥ z)
        (((g : GL (p ⊕ q) R) : Matrix (p ⊕ q) (p ⊕ q) R) *ᵥ w) = indefiniteForm p q R z w := by
  rw [indefiniteForm_apply, indefiniteForm_apply,
    mem_unitaryGroupOf_iff_forall_dotProduct.1 g.property]

end CommRing

section Field

variable (p q K : Type*) [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q] [Field K]
  [StarRing K]

/-- The hermitian space `K^(p ⊕ q)` with the form of signature `(p, q)`. -/
noncomputable abbrev indefiniteHermitianSpace :
    SignedHermitianSpace K (p ⊕ q → K) (starRingEnd K) 1 where
  form := indefiniteForm p q K
  form_swap z w := by rw [one_smul, indefiniteForm_swap]
  separatingLeft := separatingLeft_indefiniteForm

end Field

end TauCeti.Matrix

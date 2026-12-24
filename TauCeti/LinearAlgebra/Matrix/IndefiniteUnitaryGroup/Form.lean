/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup
public import TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.Basic
import TauCeti.Algebra.Star.Pi
import TauCeti.LinearAlgebra.Matrix.SesquilinearForm

/-!
# The hermitian form of signature `(p, q)` as a sesquilinear map

The indefinite unitary group `U(p, q)` preserves the form `⟨z, w⟩ = star z ⬝ᵥ J *ᵥ w` on
`p ⊕ q → R`, with `J = diag(1, -1)` the matrix `LieAlgebra.Orthogonal.indefiniteDiagonal p q R`.
This file names that form as a sesquilinear map, conjugate-linear in the first variable, so that
restrictions to subspaces, orthogonal complements and isometry groups are available for it. Since
the form is hermitian and nondegenerate, it makes `p ⊕ q → R` a hermitian space.

## Main definitions

* `TauCeti.Matrix.indefiniteForm`: the form, as a sesquilinear map.
* `TauCeti.Matrix.indefiniteHermitianSpace`: the hermitian space `p ⊕ q → R` with this form.

## Main results

* `TauCeti.Matrix.indefiniteUnitaryGroup.indefiniteForm_mulVec_mulVec`: `U(p, q)` preserves the
  form.
* `TauCeti.Matrix.isRefl_indefiniteForm`: the form is reflexive.
-/

public section

open LieAlgebra.Orthogonal Matrix

namespace TauCeti.Matrix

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

variable (p q R) in
/-- The **hermitian space of signature `(p, q)`**: the module `p ⊕ q → R` with the form
`TauCeti.Matrix.indefiniteForm p q R`, which is hermitian and nondegenerate. -/
noncomputable def indefiniteHermitianSpace :
    SignedHermitianSpace R (p ⊕ q → R) (starRingEnd R) 1 :=
  .ofMatrix (indefiniteDiagonal p q R) isHermitian_indefiniteDiagonal <|
    separatingLeft_def.2 fun v h ↦ dotProduct_eq_zero v fun w ↦ by
      simpa only [mulVec_mulVec, indefiniteDiagonal_mul_indefiniteDiagonal, one_mulVec] using
        h (indefiniteDiagonal p q R *ᵥ w)

@[simp]
theorem indefiniteHermitianSpace_form :
    (indefiniteHermitianSpace p q R).form = indefiniteForm p q R :=
  SignedHermitianSpace.ofMatrix_form _ _ _

/-- The form is reflexive. -/
theorem isRefl_indefiniteForm : (indefiniteForm p q R).IsRefl :=
  indefiniteHermitianSpace_form (p := p) (q := q) (R := R) ▸ (indefiniteHermitianSpace p q R).isRefl

/-- Elements of `U(p, q)` preserve the form. -/
@[simp]
theorem indefiniteUnitaryGroup.indefiniteForm_mulVec_mulVec (g : indefiniteUnitaryGroup p q R)
    (z w : p ⊕ q → R) :
    indefiniteForm p q R (((g : GL (p ⊕ q) R) : Matrix (p ⊕ q) (p ⊕ q) R) *ᵥ z)
        (((g : GL (p ⊕ q) R) : Matrix (p ⊕ q) (p ⊕ q) R) *ᵥ w) = indefiniteForm p q R z w := by
  rw [indefiniteForm_apply, indefiniteForm_apply,
    mem_unitaryGroupOf_iff_forall_dotProduct.1 g.property]

end TauCeti.Matrix

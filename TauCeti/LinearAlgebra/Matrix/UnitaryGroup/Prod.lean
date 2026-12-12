/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Prod
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Form

/-!
# Unitary groups over a product of rings

For rings with involution `A` and `B` and a matrix `M` over `A × B`, an invertible matrix over
`A × B` preserves the form of `M` exactly when its two components preserve the forms of the two
components of `M`: through `TauCeti.prodEquivGL : GL_n(A × B) ≃* GL_n(A) × GL_n(B)`, the group
`Matrix.unitaryGroupOf M` is the product of `Matrix.unitaryGroupOf (M.map Prod.fst)` and
`Matrix.unitaryGroupOf (M.map Prod.snd)`.

## Main results

* `TauCeti.prodEquivGL_symm_mem_unitaryGroupOf_iff`: the pair `(g, h)` of invertible matrices
  over `A` and `B` lies in the unitary group of `M` exactly when `g` and `h` lie in the unitary
  groups of the components of `M`.
-/

public section

open Matrix

namespace TauCeti

variable {n A B : Type*} [Fintype n] [DecidableEq n] [Semiring A] [StarRing A] [Semiring B]
  [StarRing B]

/-- **Unitary groups over a product of rings.** An invertible matrix over `A × B` with components
`g` and `h` preserves the form of `M` exactly when `g` and `h` preserve the forms of the components
of `M`. -/
theorem prodEquivGL_symm_mem_unitaryGroupOf_iff {M : Matrix n n (A × B)} {p : GL n A × GL n B} :
    (prodEquivGL n A B).symm p ∈ unitaryGroupOf M ↔
      p.1 ∈ unitaryGroupOf (M.map Prod.fst) ∧ p.2 ∈ unitaryGroupOf (M.map Prod.snd) := by
  have hp : ((prodEquivGL n A B).symm p : Matrix n n (A × B)) =
      (prodRingEquiv n A B).symm ((p.1 : Matrix n n A), (p.2 : Matrix n n B)) :=
    coe_prodEquivGL_symm_apply p
  -- Apply the ring isomorphism `M_n(A × B) ≃ M_n(A) × M_n(B)`, which commutes with conjugate
  -- transposition, to the equation `star g * M * g = M`.
  have hstar (X : Matrix n n (A × B)) :
      prodRingEquiv n A B (star X) =
        (star (prodRingEquiv n A B X).1, star (prodRingEquiv n A B X).2) := by
    ext <;> simp [star_eq_conjTranspose]
  rw [mem_unitaryGroupOf_iff, mem_unitaryGroupOf_iff, mem_unitaryGroupOf_iff, hp,
    ← (prodRingEquiv n A B).injective.eq_iff, map_mul, map_mul, hstar, RingEquiv.apply_symm_apply,
    prodRingEquiv_apply, Prod.mk_mul_mk, Prod.mk_mul_mk, Prod.mk.injEq]

end TauCeti

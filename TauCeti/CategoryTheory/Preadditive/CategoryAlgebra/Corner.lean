/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Preadditive.CategoryAlgebra.Basic
public import TauCeti.RingTheory.Idempotents.Corner.Basic
public import TauCeti.RingTheory.Idempotents.Semiperfect

/-!
# Corners of the category algebra

For an object `x` of a preadditive category `C`, the identity `e_x = single x x (𝟙 x)` is an
idempotent of the category algebra `A = TauCeti.CategoryAlgebra C`. Its corner `e_x A e_x`
consists of the matrix units `single x x f` of the endomorphisms `f` of `x`
(`TauCeti.CategoryAlgebra.corner_val_eq_single`), and it is the opposite of the endomorphism ring
of `x` (`TauCeti.CategoryAlgebra.cornerSingleIdRingEquiv`). The opposite appears because the
category algebra multiplies diagrammatically, `single x x f * single x x g = single x x (f ≫ g)`,
whereas `f * g = g ≫ f` in `End x`.

So the idempotent `e_x` is local exactly when `x` has a local endomorphism ring. When `C` has
finitely many objects, the `e_x` decompose `1`, and if every object has a local endomorphism
ring, the category algebra is semiperfect
(`TauCeti.CategoryAlgebra.isSemiperfectRing_of_forall_isLocalRing_end`). Its left ideals `A e_x`
are then projective covers of simple modules, and each simple module is covered by one of them
(`IsIdempotentElem.isProjectiveCover_of_isLocalRing_corner` and
`CompleteOrthogonalIdempotents.exists_isProjectiveCover_of_isLocalRing_corner`). This is how ring
statements about these covers are deduced from the endomorphism rings of the category, for
instance for the upper triangular matrices `T₂(k)`, the category algebra of the `k`-linear
quiver `0 → 1`.

## References

* T. Y. Lam, *A First Course in Noncommutative Rings*, 2nd ed., Graduate Texts in Mathematics 131,
  Springer, 2001, Theorem (23.6), p. 347 (a ring is semiperfect exactly when `1` is a sum of
  orthogonal local idempotents).
-/

public section

noncomputable section

universe v u

open CategoryTheory MulOpposite

namespace TauCeti.CategoryAlgebra

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- An element of the corner of the category algebra at the idempotent `e_x = single x x (𝟙 x)`
is the matrix unit of its entry at `(x, x)`. -/
theorem corner_val_eq_single {x : C} (a : (isIdempotentElem_single_id x).Corner) :
    a.val = single x x (a.val (x, x)) := by
  conv_lhs => rw [← (isIdempotentElem_single_id x).compress_val a]
  rw [IsIdempotentElem.val_compress, single_id_mul_mul_single_id]

/-- **The corner of the category algebra at an object is the opposite of its endomorphism
ring.** An element of the corner of `e_x = single x x (𝟙 x)` goes to its entry at `(x, x)`. -/
def cornerSingleIdRingEquiv (x : C) :
    (isIdempotentElem_single_id x).Corner ≃+* (End x)ᵐᵒᵖ where
  toFun a := op (.of (a.val (x, x)))
  invFun f := (isIdempotentElem_single_id x).compress (single x x f.unop.asHom)
  left_inv a := Subtype.ext <| by
    rw [IsIdempotentElem.val_compress, single_id_mul_mul_single_id, unop_op,
      single_apply_same, ← corner_val_eq_single]
  right_inv f := unop_injective <| End.ext <| by simp
  map_mul' a b := by
    rw [IsIdempotentElem.Corner.val_mul, corner_val_eq_single a, corner_val_eq_single b,
      single_mul_single_same, single_apply_same, single_apply_same, single_apply_same, ← op_mul]
    rfl
  map_add' a b := unop_injective <| End.ext <| by simp [add_apply]

@[simp]
theorem cornerSingleIdRingEquiv_apply {x : C} (a : (isIdempotentElem_single_id x).Corner) :
    cornerSingleIdRingEquiv x a = op (.of (a.val (x, x))) :=
  (rfl)

@[simp]
theorem val_cornerSingleIdRingEquiv_symm_apply {x : C} (f : (End x)ᵐᵒᵖ) :
    ((cornerSingleIdRingEquiv x).symm f).val = single x x f.unop.asHom := by
  have h : (cornerSingleIdRingEquiv x).symm f =
      (isIdempotentElem_single_id x).compress (single x x f.unop.asHom) := by
    rw [RingEquiv.symm_apply_eq]
    exact unop_injective <| End.ext <| by simp
  rw [h, IsIdempotentElem.val_compress, single_id_mul_mul_single_id, single_apply_same]

/-- The idempotent `e_x = single x x (𝟙 x)` of the category algebra is local when the
endomorphism ring of `x` is local. -/
instance isLocalRing_corner_single_id (x : C) [IsLocalRing (End x)] :
    IsLocalRing (isIdempotentElem_single_id x).Corner :=
  (cornerSingleIdRingEquiv x).symm.isLocalRing

/-- **The category algebra of a category with finitely many objects, all with local endomorphism
rings, is semiperfect**: the identities `e_x` are orthogonal local idempotents with sum `1`. -/
theorem isSemiperfectRing_of_forall_isLocalRing_end [Finite C]
    (h : ∀ x : C, IsLocalRing (End x)) : IsSemiperfectRing (CategoryAlgebra C) :=
  have := Fintype.ofFinite C
  .of_isLocalRing_corner completeOrthogonalIdempotents_single_id fun x ↦
    have := h x
    inferInstance

end TauCeti.CategoryAlgebra

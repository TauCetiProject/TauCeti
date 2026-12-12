/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Adjunction.Boundary
public import TauCeti.CategoryTheory.DoubleCategory.Adjunction.Vertical.Bicategory
public import TauCeti.CategoryTheory.Bicategory.Path.Bracketing

/-!
# Rebracketing vertical boundaries of adjunction squares

A formal composite in the free bicategory on `Bicategory.Adj B` evaluates to a
specified adjunction, retaining its unit and counit. Two formal composites with
the same normalized path give a canonical vertical globular isomorphism between
their singleton boundaries in the left-adjoint double category. This includes
arbitrary reassociations and insertion or deletion of formal identities of the
free bicategory; an identity adjunction used as a generator is not deleted.

Vertical globular cells run in the reverse direction to conjugate pairs of
adjunctions. Consequently the comparison evaluates to the opposite of the
inverse adjunction comparison. The mate of a square whose left boundary has
been rebracketed is computed using the forward right component; for a rebracketed
right boundary it is computed using the inverse right component.
No strictness of the ambient bicategory is assumed.

## References

* A. D. Fairbanks and M. Shulman, *Doubly weak double categories*, Applied
  Categorical Structures **34** (2026), article 26; Example 3.10.

The construction reuses Mathlib's bicategory of specified adjunctions (Joël Riou),
its free-bicategory coherence, and Tau Ceti's `Prefunctor.rebracketIso` and fully
faithful vertical evaluation. The construction and mate formulas follow the
horizontal model `rebracketHorizontalIso` in
`TauCeti.CategoryTheory.DoubleCategory.Adjunction.Coherence`.
-/

public section

universe w v u

namespace TauCeti.Bicategory

open CategoryTheory CategoryTheory.Bicategory Quiver StrictDoubleCategory

namespace leftAdjointDoubleCategory

variable {B : Type u} [CategoryTheory.Bicategory.{w, v} B]
  {a b : FreeBicategory (Adj B)} {f g k : a ⟶ b}

/-- The vertical comparison between two bracketings of specified adjunctions.
Its evaluation is the opposite inverse of the canonical comparison in `Adj B`. -/
def rebracketVerticalIso
    (h : FreeBicategory.normalizeAux Path.nil f = FreeBicategory.normalizeAux Path.nil g) :
    (leftAdjointDoubleCategory B).VerticalIso
      (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _
        (FreeBicategory.liftHom (Prefunctor.id (Adj B)) f))
      (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _
        (FreeBicategory.liftHom (Prefunctor.id (Adj B)) g)) :=
  (fullyFaithfulVerticalEvaluation B
    ((Prefunctor.id (Adj B)).obj a).obj ((Prefunctor.id (Adj B)).obj b).obj).preimageIso
      (Prefunctor.rebracketIso (Prefunctor.id (Adj B)) h).symm.op

/-- Vertical evaluation recovers the full conjugate comparison of specified adjunctions. -/
@[simp]
theorem verticalEvaluation_rebracketVerticalIso
    (h : FreeBicategory.normalizeAux Path.nil f = FreeBicategory.normalizeAux Path.nil g) :
    (verticalEvaluation B
      ((Prefunctor.id (Adj B)).obj a).obj ((Prefunctor.id (Adj B)).obj b).obj).mapIso
        (rebracketVerticalIso h) =
      (Prefunctor.rebracketIso (Prefunctor.id (Adj B)) h).symm.op :=
  (fullyFaithfulVerticalEvaluation B
    ((Prefunctor.id (Adj B)).obj a).obj
    ((Prefunctor.id (Adj B)).obj b).obj).isoEquiv.apply_symm_apply _

/-- Vertical evaluation sends the forward comparison to the opposite inverse
adjunction comparison. -/
@[simp]
theorem verticalEvaluation_rebracketVerticalIso_hom
    (h : FreeBicategory.normalizeAux Path.nil f = FreeBicategory.normalizeAux Path.nil g) :
    (verticalEvaluation B
      ((Prefunctor.id (Adj B)).obj a).obj ((Prefunctor.id (Adj B)).obj b).obj).map
        (rebracketVerticalIso h).hom =
      (Prefunctor.rebracketIso (Prefunctor.id (Adj B)) h).inv.op := by
  simpa only [Functor.mapIso_hom, Iso.op_hom, Iso.symm_hom] using
    congrArg Iso.hom (verticalEvaluation_rebracketVerticalIso h)

/-- Vertical evaluation sends the inverse comparison to the opposite forward
adjunction comparison. -/
@[simp]
theorem verticalEvaluation_rebracketVerticalIso_inv
    (h : FreeBicategory.normalizeAux Path.nil f = FreeBicategory.normalizeAux Path.nil g) :
    (verticalEvaluation B
      ((Prefunctor.id (Adj B)).obj a).obj ((Prefunctor.id (Adj B)).obj b).obj).map
        (rebracketVerticalIso h).inv =
      (Prefunctor.rebracketIso (Prefunctor.id (Adj B)) h).hom.op := by
  simpa only [Functor.mapIso_inv, Iso.op_inv, Iso.symm_inv] using
    congrArg Iso.inv (verticalEvaluation_rebracketVerticalIso h)

/-- Using the same formal bracketing at both ends gives the identity globular isomorphism. -/
@[simp]
theorem rebracketVerticalIso_refl (f : a ⟶ b) :
    rebracketVerticalIso (f := f) rfl = Iso.refl _ := by
  apply (verticalEvaluation B
    ((Prefunctor.id (Adj B)).obj a).obj ((Prefunctor.id (Adj B)).obj b).obj).mapIso_injective
  rw [verticalEvaluation_rebracketVerticalIso, Prefunctor.rebracketIso_refl,
    Functor.mapIso_refl, Iso.refl_symm]
  exact Iso.op_refl _

/-- Reversing a change of bracketing reverses the vertical comparison. -/
theorem rebracketVerticalIso_symm
    (h : FreeBicategory.normalizeAux Path.nil f = FreeBicategory.normalizeAux Path.nil g) :
    rebracketVerticalIso h.symm = (rebracketVerticalIso h).symm := by
  apply (verticalEvaluation B
    ((Prefunctor.id (Adj B)).obj a).obj ((Prefunctor.id (Adj B)).obj b).obj).mapIso_injective
  rw [verticalEvaluation_rebracketVerticalIso, Functor.mapIso_symm,
    verticalEvaluation_rebracketVerticalIso,
    Prefunctor.rebracketIso_symm (Prefunctor.id (Adj B)) h]
  exact Iso.op_symm _

/-- Consecutive changes of vertical bracketing compose to the canonical comparison. -/
@[simp]
theorem rebracketVerticalIso_trans
    (h : FreeBicategory.normalizeAux Path.nil f = FreeBicategory.normalizeAux Path.nil g)
    (h' : FreeBicategory.normalizeAux Path.nil g = FreeBicategory.normalizeAux Path.nil k) :
    rebracketVerticalIso h ≪≫ rebracketVerticalIso h' = rebracketVerticalIso (h.trans h') := by
  apply (verticalEvaluation B
    ((Prefunctor.id (Adj B)).obj a).obj ((Prefunctor.id (Adj B)).obj b).obj).mapIso_injective
  rw [Functor.mapIso_trans, verticalEvaluation_rebracketVerticalIso,
    verticalEvaluation_rebracketVerticalIso, verticalEvaluation_rebracketVerticalIso]
  rw [← Prefunctor.rebracketIso_trans (Prefunctor.id (Adj B)) h h',
    Iso.trans_symm, Iso.op_trans]
  -- Only the singleton evaluation endpoints remain to be reduced.
  rfl

/-- Reassociating three formal composites gives the singleton image of the vertical
generator associator on their evaluated specified adjunctions. -/
theorem rebracketVerticalIso_assoc {c d : FreeBicategory (Adj B)}
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    rebracketVerticalIso (B := B) (f := (f ≫ g) ≫ h) (g := f ≫ (g ≫ h)) rfl =
      ((leftAdjointDoubleCategory B).transpose.singletonFunctor
        ((Prefunctor.id (Adj B)).obj a).obj
        ((Prefunctor.id (Adj B)).obj d).obj).mapIso
        (@CategoryTheory.Bicategory.associator (verticalRepresentation B).GeneratorBicategory
          _ ⟨((Prefunctor.id (Adj B)).obj a).obj⟩ ⟨((Prefunctor.id (Adj B)).obj b).obj⟩
          ⟨((Prefunctor.id (Adj B)).obj c).obj⟩ ⟨((Prefunctor.id (Adj B)).obj d).obj⟩
          (FreeBicategory.liftHom (Prefunctor.id (Adj B)) f)
          (FreeBicategory.liftHom (Prefunctor.id (Adj B)) g)
          (FreeBicategory.liftHom (Prefunctor.id (Adj B)) h)) := by
  apply Iso.ext
  apply (verticalEvaluation B
    ((Prefunctor.id (Adj B)).obj a).obj ((Prefunctor.id (Adj B)).obj d).obj).map_injective
  -- Reduce the free-object synonym and singleton endpoints to match the evaluation lemmas.
  erw [← Functor.mapIso_hom, verticalEvaluation_rebracketVerticalIso,
    Prefunctor.rebracketIso_assoc]
  erw [Iso.op_hom, Iso.symm_hom, Co.op_associator_inv]
  exact (verticalEvaluation_map_associator_hom _ _ _).symm

/-- Deleting a formal identity on the left of any formal composite gives the vertical
generator left unitor on its evaluated specified adjunction. -/
theorem rebracketVerticalIso_id_comp (f : a ⟶ b) :
    rebracketVerticalIso (B := B) (f := 𝟙 a ≫ f) (g := f) rfl =
      ((leftAdjointDoubleCategory B).transpose.singletonFunctor
        ((Prefunctor.id (Adj B)).obj a).obj
        ((Prefunctor.id (Adj B)).obj b).obj).mapIso
        (@CategoryTheory.Bicategory.leftUnitor (verticalRepresentation B).GeneratorBicategory
          _ ⟨((Prefunctor.id (Adj B)).obj a).obj⟩ ⟨((Prefunctor.id (Adj B)).obj b).obj⟩
          (FreeBicategory.liftHom (Prefunctor.id (Adj B)) f)) := by
  apply Iso.ext
  apply (verticalEvaluation B
    ((Prefunctor.id (Adj B)).obj a).obj ((Prefunctor.id (Adj B)).obj b).obj).map_injective
  -- Reduce the free-object synonym and singleton endpoints to match the evaluation lemmas.
  erw [← Functor.mapIso_hom, verticalEvaluation_rebracketVerticalIso,
    Prefunctor.rebracketIso_id_comp]
  erw [Iso.op_hom, Iso.symm_hom, Co.op_leftUnitor_inv]
  exact (verticalEvaluation_map_leftUnitor_hom _).symm

/-- Deleting a formal identity on the right of any formal composite gives the vertical
generator right unitor on its evaluated specified adjunction. -/
theorem rebracketVerticalIso_comp_id (f : a ⟶ b) :
    rebracketVerticalIso (B := B) (f := f ≫ 𝟙 b) (g := f) rfl =
      ((leftAdjointDoubleCategory B).transpose.singletonFunctor
        ((Prefunctor.id (Adj B)).obj a).obj
        ((Prefunctor.id (Adj B)).obj b).obj).mapIso
        (@CategoryTheory.Bicategory.rightUnitor (verticalRepresentation B).GeneratorBicategory
          _ ⟨((Prefunctor.id (Adj B)).obj a).obj⟩ ⟨((Prefunctor.id (Adj B)).obj b).obj⟩
          (FreeBicategory.liftHom (Prefunctor.id (Adj B)) f)) := by
  apply Iso.ext
  apply (verticalEvaluation B
    ((Prefunctor.id (Adj B)).obj a).obj ((Prefunctor.id (Adj B)).obj b).obj).map_injective
  -- Reduce the free-object synonym and singleton endpoints to match the evaluation lemmas.
  erw [← Functor.mapIso_hom, verticalEvaluation_rebracketVerticalIso,
    Prefunctor.rebracketIso_comp_id]
  erw [Iso.op_hom, Iso.symm_hom, Co.op_rightUnitor_inv]
  exact (verticalEvaluation_map_rightUnitor_hom _).symm

end leftAdjointDoubleCategory

namespace rightAdjointDoubleCategory

variable {B : Type u} [CategoryTheory.Bicategory.{w, v} B]

/-- Taking mates commutes with arbitrary rebracketing of the left specified adjunction.
The right-adjoint component has the forward direction of the adjunction comparison. -/
theorem mates_map_changeLeft_rebracketVerticalIso
    {a b : FreeBicategory (Adj B)} {c d : B} {f g : a ⟶ b}
    (h : FreeBicategory.normalizeAux Path.nil f = FreeBicategory.normalizeAux Path.nil g)
    {p : Path ((Prefunctor.id (Adj B)).obj a).obj c}
    {q : Path ((Prefunctor.id (Adj B)).obj b).obj d}
    {r : @Path B (adjunctionQuiver B) c d}
    (α : (leftAdjointDoubleCategory B).Cell p q
      (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _
        (FreeBicategory.liftHom (Prefunctor.id (Adj B)) f)) r) :
    (matesDoubleIso B).hom.map
        ((leftAdjointDoubleCategory B).changeLeft
          (leftAdjointDoubleCategory.rebracketVerticalIso h) α) =
      (Prefunctor.rebracketIso (Prefunctor.id (Adj B)) h).hom.τr ▷ p.eval ≫
        (matesDoubleIso B).hom.map α := by
  rw [mates_map_changeLeft, ← Functor.mapIso_inv,
    leftAdjointDoubleCategory.verticalEvaluation_rebracketVerticalIso]
  rw [Iso.op_inv, Iso.symm_inv]
  -- Reduce the Co hom-category endpoints to match opposite cancellation.
  erw [Quiver.Hom.unop_op]
  rfl

/-- Taking mates commutes with arbitrary rebracketing of the right specified adjunction.
The right-adjoint component has the inverse direction of the adjunction comparison. -/
theorem mates_map_changeRight_rebracketVerticalIso
    {a b : FreeBicategory (Adj B)} {c d : B} {f g : a ⟶ b}
    (h : FreeBicategory.normalizeAux Path.nil f = FreeBicategory.normalizeAux Path.nil g)
    {p : Path c ((Prefunctor.id (Adj B)).obj a).obj}
    {q : Path d ((Prefunctor.id (Adj B)).obj b).obj}
    {l : @Path B (adjunctionQuiver B) c d}
    (α : (leftAdjointDoubleCategory B).Cell p q l
      (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _
        (FreeBicategory.liftHom (Prefunctor.id (Adj B)) f))) :
    (matesDoubleIso B).hom.map
        ((leftAdjointDoubleCategory B).changeRight
          (leftAdjointDoubleCategory.rebracketVerticalIso h) α) =
      (matesDoubleIso B).hom.map α ≫
        q.eval ◁ (Prefunctor.rebracketIso (Prefunctor.id (Adj B)) h).inv.τr := by
  rw [mates_map_changeRight, ← Functor.mapIso_hom,
    leftAdjointDoubleCategory.verticalEvaluation_rebracketVerticalIso]
  rw [Iso.op_hom, Iso.symm_hom]
  -- Reduce the Co hom-category endpoints to match opposite cancellation.
  erw [Quiver.Hom.unop_op]
  rfl

end rightAdjointDoubleCategory

end TauCeti.Bicategory

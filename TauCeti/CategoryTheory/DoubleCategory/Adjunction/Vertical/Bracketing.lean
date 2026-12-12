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
arbitrary reassociations and insertion or deletion of identity adjunctions.

Vertical globular cells run in the reverse direction to conjugate pairs of
adjunctions. Consequently the comparison evaluates to the opposite of the
inverse adjunction comparison. Taking mates changes a left boundary by the
forward right component and a right boundary by the inverse right component.
No strictness of the ambient bicategory is assumed.

## References

* A. D. Fairbanks and M. Shulman, *Doubly weak double categories*, Applied
  Categorical Structures **34** (2026), article 26; Example 3.10.

The construction reuses Mathlib's bicategory of specified adjunctions (Joël Riou),
its free-bicategory coherence, and Tau Ceti's `Prefunctor.rebracketIso` and fully
faithful vertical evaluation.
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
  Iso.ext ((fullyFaithfulVerticalEvaluation B
    ((Prefunctor.id (Adj B)).obj a).obj ((Prefunctor.id (Adj B)).obj b).obj).map_preimage _)

/-- Rebracketing a vertical boundary to itself is the identity globular isomorphism. -/
@[simp]
theorem rebracketVerticalIso_refl (f : a ⟶ b) :
    rebracketVerticalIso (f := f) rfl = Iso.refl _ := by
  apply (verticalEvaluation B
    ((Prefunctor.id (Adj B)).obj a).obj ((Prefunctor.id (Adj B)).obj b).obj).mapIso_injective
  rw [verticalEvaluation_rebracketVerticalIso, Prefunctor.rebracketIso_refl]
  rw [Functor.mapIso_refl]
  apply Iso.ext
  apply Quiver.Hom.unop_inj
  rfl

/-- Reversing a change of bracketing reverses the vertical comparison. -/
theorem rebracketVerticalIso_symm
    (h : FreeBicategory.normalizeAux Path.nil f = FreeBicategory.normalizeAux Path.nil g) :
    rebracketVerticalIso h.symm = (rebracketVerticalIso h).symm := by
  apply (verticalEvaluation B
    ((Prefunctor.id (Adj B)).obj a).obj ((Prefunctor.id (Adj B)).obj b).obj).mapIso_injective
  rw [verticalEvaluation_rebracketVerticalIso, Functor.mapIso_symm,
    verticalEvaluation_rebracketVerticalIso, Prefunctor.rebracketIso_symm]
  rfl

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
  exact congrArg (fun e ↦ e.symm.op)
    (Prefunctor.rebracketIso_trans (Prefunctor.id (Adj B)) h h')

/-- On three specified adjunctions the general comparison is the singleton image of the
vertical generator associator. -/
theorem rebracketVerticalIso_assoc {a b c d : B}
    (F : Adj.Hom a b) (G : Adj.Hom b c) (H : Adj.Hom c d) :
    rebracketVerticalIso (B := B)
        (a := FreeBicategory.of.obj (⟨a⟩ : Adj B))
        (b := FreeBicategory.of.obj (⟨d⟩ : Adj B))
        (f := (FreeBicategory.Hom.of F ≫ FreeBicategory.Hom.of G) ≫ FreeBicategory.Hom.of H)
        (g := FreeBicategory.Hom.of F ≫ (FreeBicategory.Hom.of G ≫ FreeBicategory.Hom.of H))
        rfl =
      ((leftAdjointDoubleCategory B).transpose.singletonFunctor a d).mapIso
        (@CategoryTheory.Bicategory.associator (verticalRepresentation B).GeneratorBicategory
          _ ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩ F G H) := by
  apply Iso.ext
  apply (verticalEvaluation B a d).map_injective
  have ha := verticalEvaluation_map_associator_hom F G H
  erw [← Functor.mapIso_hom, verticalEvaluation_rebracketVerticalIso,
    Prefunctor.rebracketIso_assoc]
  exact ha.symm

/-- Deleting a formal identity adjunction on the left gives the vertical generator
left unitor, including its full specified-adjunction comparison. -/
theorem rebracketVerticalIso_id_comp {a b : B} (F : Adj.Hom a b) :
    rebracketVerticalIso (B := B)
        (a := FreeBicategory.of.obj (⟨a⟩ : Adj B))
        (b := FreeBicategory.of.obj (⟨b⟩ : Adj B))
        (f := 𝟙 (FreeBicategory.of.obj (⟨a⟩ : Adj B)) ≫ FreeBicategory.Hom.of F)
        (g := FreeBicategory.Hom.of F) rfl =
      ((leftAdjointDoubleCategory B).transpose.singletonFunctor a b).mapIso
        (@CategoryTheory.Bicategory.leftUnitor (verticalRepresentation B).GeneratorBicategory
          _ ⟨a⟩ ⟨b⟩ F) := by
  apply Iso.ext
  apply (verticalEvaluation B a b).map_injective
  have hF := verticalEvaluation_map_leftUnitor_hom F
  erw [← Functor.mapIso_hom, verticalEvaluation_rebracketVerticalIso,
    Prefunctor.rebracketIso_id_comp]
  exact hF.symm

/-- Deleting a formal identity adjunction on the right gives the vertical generator
right unitor, including its full specified-adjunction comparison. -/
theorem rebracketVerticalIso_comp_id {a b : B} (F : Adj.Hom a b) :
    rebracketVerticalIso (B := B)
        (a := FreeBicategory.of.obj (⟨a⟩ : Adj B))
        (b := FreeBicategory.of.obj (⟨b⟩ : Adj B))
        (f := FreeBicategory.Hom.of F ≫ 𝟙 (FreeBicategory.of.obj (⟨b⟩ : Adj B)))
        (g := FreeBicategory.Hom.of F) rfl =
      ((leftAdjointDoubleCategory B).transpose.singletonFunctor a b).mapIso
        (@CategoryTheory.Bicategory.rightUnitor (verticalRepresentation B).GeneratorBicategory
          _ ⟨a⟩ ⟨b⟩ F) := by
  apply Iso.ext
  apply (verticalEvaluation B a b).map_injective
  have hF := verticalEvaluation_map_rightUnitor_hom F
  erw [← Functor.mapIso_hom, verticalEvaluation_rebracketVerticalIso,
    Prefunctor.rebracketIso_comp_id]
  exact hF.symm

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
  rfl

end rightAdjointDoubleCategory

end TauCeti.Bicategory

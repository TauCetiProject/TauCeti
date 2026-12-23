/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AlgebraicSpace.GroupSpaceProperty
public import TauCeti.AlgebraicGeometry.Stack.AutomorphismGroupSpace
public import TauCeti.AlgebraicGeometry.Stack.PointSet

/-!
# Properties of the automorphism group of a point of a stack

Let `X` be a stack in groupoids over schemes whose diagonal is representable by algebraic spaces.
The automorphism group space `G_x` of a field-valued object `x : Spec k ⟶ X` depends on the object,
not only on the point of `X` it represents. Let `P` be a property of group algebraic spaces over
fields which is invariant under isomorphism and under extension of the ground field
(`GroupSpaceProperty.IsInvariant`), for instance being trivial, smooth or étale. If two field-valued
objects represent the same point, then `G_x` has `P` for one of them exactly when it has `P` for the
other (Stacks, Lemma 101.19.2), because the base change of `G_x` along a field extension is the
automorphism group space of the base change of `x`. So "the automorphism group of `X` at the point
`p` has `P`" is well defined.

## Main declarations

* `TauCeti.AlgebraicGeometry.StackInGroupoids.automorphismPresheaf_iff_of_related`: the
  independence of the representative.
* `TauCeti.AlgebraicGeometry.StackInGroupoids.AutomorphismGroupHas`: the automorphism group of `X`
  at a point of `X` has the property `P`.

## References

* Stacks Project, Morphisms of Stacks, Section 101.19, Lemma 101.19.2 and Remark 101.19.3
-/

public section

open CategoryTheory Limits Opposite
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

namespace StackInGroupoids

open SchPseudofunctor GroupSpaceProperty

variable {X Y : StackInGroupoids.{u}} {P : GroupSpaceProperty.{u}}

/-- For a field extension `x.K ⟶ L`, the automorphism group of the base change of `x` to `L` has an
invariant property exactly when that of `x` has it. -/
theorem automorphismPresheaf_restrict_iff (hP : P.IsInvariant)
    (hX : IsRepresentableBySpaces (diagonal X)) (x : X.toSchPseudofunctor.FieldValuedObject)
    {L : Type u} [Field L] (i : x.K →+* L) :
    P L (X.toSchPseudofunctor.automorphismPresheaf (x.restrict i)) ↔
      P x.K (X.toSchPseudofunctor.automorphismPresheaf x.obj) := by
  let e := X.toSchPseudofunctor.overMapCompAutomorphismPresheafIso x.obj
    (Spec.map (CommRingCat.ofHom i))
  exact Iff.trans ⟨hP.of_iso e.symm, hP.of_iso e⟩
    (hP.baseChange_iff i _ (isAlgebraicSpaceOver_automorphismPresheafOfSets x.obj hX))

/-- **Independence of the representative** (Stacks, Lemma 101.19.2). Let `P` be an invariant
property of group algebraic spaces over fields. If two field-valued objects of `X` represent the
same point, then the automorphism group of one has `P` exactly when that of the other does. -/
theorem automorphismPresheaf_iff_of_related
    (hP : P.IsInvariant) (hX : IsRepresentableBySpaces (diagonal X))
    {x y : X.toSchPseudofunctor.FieldValuedObject} (h : x.Related y) :
    P x.K (X.toSchPseudofunctor.automorphismPresheaf x.obj) ↔
      P y.K (X.toSchPseudofunctor.automorphismPresheaf y.obj) := by
  obtain ⟨L, _, i, j, ⟨e⟩⟩ := FieldValuedObject.related_iff.1 h
  let e' := X.toSchPseudofunctor.automorphismPresheafIso e
  exact (automorphismPresheaf_restrict_iff hP hX x i).symm.trans
    (Iff.trans ⟨hP.of_iso e', hP.of_iso e'.symm⟩ (automorphismPresheaf_restrict_iff hP hX y j))

variable (P) in
/-- **The automorphism group of `X` at the point `p` has the property `P`** (Stacks, Remark
101.19.3) if the automorphism group of some representative of `p` has it. For an invariant property
and a stack whose diagonal is representable by algebraic spaces, this is a condition on every
representative (`automorphismGroupHas_iff_forall`). -/
def AutomorphismGroupHas (p : X.toSchPseudofunctor.pointSet) : Prop :=
  ∃ x : X.toSchPseudofunctor.FieldValuedObject, x.toPoint = p ∧
    P x.K (X.toSchPseudofunctor.automorphismPresheaf x.obj)

lemma automorphismGroupHas_iff_exists (p : X.toSchPseudofunctor.pointSet) :
    AutomorphismGroupHas P p ↔ ∃ x : X.toSchPseudofunctor.FieldValuedObject, x.toPoint = p ∧
      P x.K (X.toSchPseudofunctor.automorphismPresheaf x.obj) :=
  Iff.rfl

/-- For an invariant property `P`, the automorphism group of `X` at the point represented by `x` has
`P` exactly when the automorphism group of `x` does. -/
theorem automorphismGroupHas_toPoint_iff (hP : P.IsInvariant)
    (hX : IsRepresentableBySpaces (diagonal X)) (x : X.toSchPseudofunctor.FieldValuedObject) :
    AutomorphismGroupHas P x.toPoint ↔
      P x.K (X.toSchPseudofunctor.automorphismPresheaf x.obj) :=
  ⟨fun ⟨_, h, hy⟩ ↦
      (automorphismPresheaf_iff_of_related hP hX (FieldValuedObject.toPoint_eq_iff.1 h)).1 hy,
    fun h ↦ ⟨x, rfl, h⟩⟩

/-- For an invariant property `P`, the automorphism group of `X` at `p` has `P` exactly when that of
every representative of `p` does. -/
theorem automorphismGroupHas_iff_forall (hP : P.IsInvariant)
    (hX : IsRepresentableBySpaces (diagonal X)) (p : X.toSchPseudofunctor.pointSet) :
    AutomorphismGroupHas P p ↔ ∀ x : X.toSchPseudofunctor.FieldValuedObject, x.toPoint = p →
      P x.K (X.toSchPseudofunctor.automorphismPresheaf x.obj) := by
  obtain ⟨x, rfl⟩ := FieldValuedObject.toPoint_surjective _ p
  exact ⟨fun h y hy ↦ (automorphismGroupHas_toPoint_iff hP hX y).1 (hy.symm ▸ h),
    fun h ↦ ⟨x, rfl, h x rfl⟩⟩

/-- **Morphisms inducing isomorphisms of automorphism groups.** If `f : X ⟶ Y` induces an
isomorphism of automorphism groups at every field-valued object representing the point `p`, for
instance if `f` is a monomorphism, then the automorphism group of `X` at `p` has an invariant
property `P` exactly when that of `Y` at `f p` does. -/
theorem automorphismGroupHas_pointSetMap_iff (hP : P.IsInvariant)
    (hY : IsRepresentableBySpaces (diagonal Y)) (f : X.Hom Y)
    (p : X.toSchPseudofunctor.pointSet)
    (hf : ∀ x : X.toSchPseudofunctor.FieldValuedObject, x.toPoint = p →
      f.InducesIsoOnAutomorphismGroups x.obj) :
    AutomorphismGroupHas (X := Y) P (pointSetMap f p) ↔ AutomorphismGroupHas P p := by
  have h (x : X.toSchPseudofunctor.FieldValuedObject) (hx : x.toPoint = p) :
      P x.K (X.toSchPseudofunctor.automorphismPresheaf x.obj) ↔
        P x.K (Y.toSchPseudofunctor.automorphismPresheaf (x.map f).obj) := by
    have := (f.inducesIsoOnAutomorphismGroups_iff x.obj).1 (hf x hx)
    let e := asIso (Pseudofunctor.StrongTrans.automorphismPresheafMap f x.obj)
    exact ⟨hP.of_iso e, hP.of_iso e.symm⟩
  constructor
  · obtain ⟨x, rfl⟩ := FieldValuedObject.toPoint_surjective _ p
    rw [pointSetMap_toPoint, automorphismGroupHas_toPoint_iff hP hY]
    exact fun hx ↦ ⟨x, rfl, (h x rfl).2 hx⟩
  · rintro ⟨x, rfl, hx⟩
    exact ⟨x.map f, (pointSetMap_toPoint f x).symm, (h x rfl).1 hx⟩

/-- The automorphism group of `X` at the point represented by `x` is trivial exactly when the
structure morphism of the automorphism group space of `x` is an isomorphism. -/
theorem automorphismGroupHas_isTrivial_toPoint_iff (hX : IsRepresentableBySpaces (diagonal X))
    (x : X.toSchPseudofunctor.FieldValuedObject) :
    AutomorphismGroupHas isTrivial x.toPoint ↔ IsIso (automorphismGroupSpace.toBase x.obj) := by
  rw [automorphismGroupHas_toPoint_iff isInvariant_isTrivial hX, isTrivial_iff,
    automorphismGroupSpace.isIso_toBase_iff]
  -- The sections of the presheaf over `f : U ⟶ Spec k` are the automorphisms of `f^* x`.
  -- An object `T` of `Over (Spec k)` and `Over.mk T.hom` agree by eta.
  exact ⟨fun h U f ↦ h (op (Over.mk f)), fun h T ↦ h T.unop.hom⟩

/-- The automorphism group of the stack of an fppf sheaf, for instance of an algebraic space, is
trivial at every point. -/
theorem automorphismGroupHas_isTrivial_ofSheaf (F : Sheaf Scheme.fppfTopology.{u} (Type u))
    (p : (ofSheaf F).toSchPseudofunctor.pointSet) :
    AutomorphismGroupHas (X := ofSheaf F) isTrivial p := by
  obtain ⟨x, rfl⟩ := FieldValuedObject.toPoint_surjective _ p
  -- An object `T` of `Over (Spec k)` and `Over.mk T.hom` agree by eta.
  exact ⟨x, rfl, (isTrivial_iff _).2 fun T ↦
    (automorphismGroupSpace.isIso_toBase_iff (X := ofSheaf F) x.obj).1 inferInstance T.unop.hom⟩

end StackInGroupoids

end TauCeti.AlgebraicGeometry

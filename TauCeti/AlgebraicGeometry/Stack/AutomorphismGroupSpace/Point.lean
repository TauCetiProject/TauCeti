/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AlgebraicSpace.EtaleLocal
public import TauCeti.AlgebraicGeometry.Stack.AutomorphismGroupSpace
public import TauCeti.AlgebraicGeometry.Stack.PointSet
public import TauCeti.CategoryTheory.Sites.Over.SigmaRestrict
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
import TauCeti.AlgebraicGeometry.AlgebraicSpace.EtaleLocal.Descent
import TauCeti.AlgebraicGeometry.AlgebraicSpace.FpqcSeparated

/-!
# Properties of the automorphism group of a point of a stack

Let `X` be a stack in groupoids over schemes whose diagonal is representable by algebraic spaces.
The automorphism group space `G_x` of a field-valued object `x : Spec k ⟶ X` depends on the object,
not only on the point of `X` it represents. Let `P` be a property of group algebraic spaces over
fields which is invariant under isomorphism and under extension of the ground field, in the sense
that `G` has `P` exactly when its base change to a field extension has `P`. If two field-valued
objects represent the same point, then `G_x` has `P` for one of them exactly when it has `P` for the
other (Stacks, Lemma 101.19.2), because the base change of `G_x` along a field extension is the
automorphism group space of the base change of `x`. So "the automorphism group of `X` at the point
`p` has `P`" is well defined.

A group algebraic space over `k` is given by the presheaf of groups `G` on schemes over `Spec k`.
Examples of invariant properties are being trivial, and being smooth or étale over the field, or
more generally having étale locally a property of morphisms of schemes which satisfies fpqc descent.
The group of `k`-points is not invariant: triviality has to be asked for the sections of `G` over
all schemes over `k`.

## Main declarations

* `TauCeti.AlgebraicGeometry.GroupSpaceProperty`: properties of presheaves of groups on schemes over
  the spectra of fields.
* `TauCeti.AlgebraicGeometry.GroupSpaceProperty.IsInvariant`: invariance under isomorphism and under
  extension of the ground field.
* `TauCeti.AlgebraicGeometry.GroupSpaceProperty.isTrivial`,
  `TauCeti.AlgebraicGeometry.GroupSpaceProperty.etaleLocal`: the examples, with their invariance.
* `TauCeti.AlgebraicGeometry.StackInGroupoids.automorphismGroup_iff_of_related`: the independence of
  the representative.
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

/-! ### Properties of group spaces over fields -/

/-- A property of group spaces over fields, given by presheaves of groups on the schemes over the
spectra of fields. -/
abbrev GroupSpaceProperty : Type (u + 1) :=
  ∀ (k : Type u) [Field k], ((Over (Spec (.of k)))ᵒᵖ ⥤ GrpCat.{u}) → Prop

namespace GroupSpaceProperty

/-- A property `P` of group spaces over fields is *invariant* if it is invariant under isomorphism
and, for every field extension `k ⟶ L` and every group algebraic space `G` over `k`, the group `G`
has `P` exactly when its base change to `L`, which is its restriction to schemes over `L`, has
`P`. -/
structure IsInvariant (P : GroupSpaceProperty.{u}) : Prop where
  /-- An invariant property is invariant under isomorphism. -/
  of_iso {k : Type u} [Field k] {G H : (Over (Spec (.of k)))ᵒᵖ ⥤ GrpCat.{u}} (e : G ≅ H)
    (h : P k G) : P k H
  /-- An invariant property can be tested after an extension of the ground field. -/
  baseChange_iff {k L : Type u} [Field k] [Field L] (i : k →+* L)
    (G : (Over (Spec (.of k)))ᵒᵖ ⥤ GrpCat.{u})
    (hG : Spaces.IsAlgebraicSpaceOver (Spec (.of k)) (G ⋙ forget GrpCat)) :
    P L ((Over.map (Spec.map (CommRingCat.ofHom i))).op ⋙ G) ↔ P k G

/-- The property of being trivial: over every scheme, the only section is the identity. -/
def isTrivial : GroupSpaceProperty.{u} :=
  fun _ _ G ↦ ∀ T, Subsingleton (G.obj T)

lemma isTrivial_iff {k : Type u} [Field k] (G : (Over (Spec (.of k)))ᵒᵖ ⥤ GrpCat.{u}) :
    isTrivial k G ↔ ∀ T, Subsingleton (G.obj T) :=
  Iff.rfl

/-- For a property `Q` of morphisms of schemes, the property of group spaces `G` over a field `k`
that the structure morphism `G ⟶ Spec k` has `Q` étale locally. -/
def etaleLocal (Q : MorphismProperty Scheme.{u}) : GroupSpaceProperty.{u} :=
  fun _ _ G ↦ Spaces.EtaleLocal Q (Over.sigmaPresheafFst (G ⋙ forget GrpCat))

lemma etaleLocal_iff (Q : MorphismProperty Scheme.{u}) {k : Type u} [Field k]
    (G : (Over (Spec (.of k)))ᵒᵖ ⥤ GrpCat.{u}) :
    etaleLocal Q k G ↔ Spaces.EtaleLocal Q (Over.sigmaPresheafFst (G ⋙ forget GrpCat)) :=
  Iff.rfl

section Extension

variable {k L : Type u} [Field k] [Field L] (i : k →+* L)

private lemma surjective_specMap : Surjective (Spec.map (CommRingCat.ofHom i)) :=
  ⟨fun _ ↦ ⟨default, Subsingleton.elim _ _⟩⟩

private lemma flat_specMap : Flat (Spec.map (CommRingCat.ofHom i)) := by
  rw [Flat.SpecMap_iff]
  algebraize [i]
  exact (inferInstance : Module.Flat k L)

end Extension

/-- **Being trivial is invariant under extension of the ground field.** Sections of an algebraic
space which agree after a field extension are equal. -/
theorem isInvariant_isTrivial : isTrivial.{u}.IsInvariant where
  of_iso e h T :=
    have := h T
    ((forget GrpCat).mapIso (e.app T)).toEquiv.symm.subsingleton
  baseChange_iff {k L _ _} i G hG := by
    refine ⟨fun h ⟨T⟩ ↦ ⟨fun a b ↦ ?_⟩, fun h T ↦ h _⟩
    have := surjective_specMap i
    have := flat_specMap i
    let q := Spec.map (CommRingCat.ofHom i)
    -- The pairs of `T.hom` and the two sections agree over the base change of `T` to `L`.
    have hF := (Spaces.isAlgebraicSpaceOver_iff_isAlgebraicSpace_sigmaPresheaf _).1 hG
    have hab := hF.representableDiagonal.map_injective_of_fpqc (pullback.fst T.hom q)
      (a₁ := ⟨T.hom, a⟩) (a₂ := ⟨T.hom, b⟩) ?_
    · exact sigma_mk_injective (β := fun h : T.left ⟶ _ ↦ G.obj (op (Over.mk h))) hab
    · let T' : Over (Spec (.of L)) := Over.mk (pullback.snd T.hom q)
      let p : (Over.map q).obj T' ⟶ T := Over.homMk (pullback.fst T.hom q) pullback.condition
      have := h (op T')
      have hp : G.map p.op a = G.map p.op b :=
        Subsingleton.elim (α := ((Over.map q).op ⋙ G).obj (op T')) _ _
      have key (c : G.obj (op T)) := Over.sigmaPresheaf_map_left_mk (P := G ⋙ forget GrpCat) p c
      exact (key a).trans ((congrArg (Sigma.mk (β := fun h : pullback T.hom q ⟶ Spec (.of k) ↦
        G.obj (op (Over.mk h))) ((Over.map q).obj T').hom) hp).trans (key b).symm)

/-- **Étale-local properties are invariant under extension of the ground field.** Let `Q` be a
property of morphisms of schemes which is étale local on the source and on the target, stable under
base change and under postcomposition with open immersions, and satisfies fpqc descent. For a group
algebraic space `G` over a field, having `Q` étale locally over the field is invariant. -/
theorem isInvariant_etaleLocal (Q : MorphismProperty Scheme.{u})
    [Q.IsLocalAtSource Scheme.etalePrecoverage] [Q.IsLocalAtTarget Scheme.etalePrecoverage]
    [Q.RespectsRight @IsOpenImmersion]
    [Q.IsStableUnderBaseChange] [Q.DescendsAlong (@Surjective ⊓ @Flat ⊓ @QuasiCompact)] :
    (etaleLocal Q).IsInvariant where
  of_iso {k _ G H} e h := by
    let e' := Over.sigmaPresheafMapIso (Functor.isoWhiskerRight e (forget GrpCat))
    refine ((Spaces.EtaleLocal Q).cancel_left_of_respectsIso e'.hom _).1 ?_
    simpa [e', etaleLocal_iff] using h
  baseChange_iff {k L _ _} i G hG := by
    have := surjective_specMap i
    have := flat_specMap i
    exact Spaces.EtaleLocal.iff_of_isPullback_yoneda _
      (Over.isPullback_sigmaPresheafRestrict _ (G ⋙ forget GrpCat))
      ((Spaces.isAlgebraicSpaceOver_iff_isAlgebraicSpace_sigmaPresheaf _).1 hG).exists_etaleAtlas

/-- Being smooth is an invariant property of group algebraic spaces over fields. -/
theorem isInvariant_etaleLocal_smooth : (etaleLocal @Smooth.{u}).IsInvariant :=
  isInvariant_etaleLocal _

/-- Being étale is an invariant property of group algebraic spaces over fields. -/
theorem isInvariant_etaleLocal_etale : (etaleLocal @Etale.{u}).IsInvariant :=
  isInvariant_etaleLocal _

end GroupSpaceProperty

/-! ### The automorphism group of a point -/

namespace StackInGroupoids

open SchPseudofunctor GroupSpaceProperty

variable {X Y : StackInGroupoids.{u}} {P : GroupSpaceProperty.{u}}

/-- For a field extension `x.K ⟶ L`, the automorphism group of the base change of `x` to `L` has an
invariant property exactly when that of `x` has it. -/
theorem automorphismGroup_restrict_iff (hP : P.IsInvariant)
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
theorem automorphismGroup_iff_of_related
    (hP : P.IsInvariant) (hX : IsRepresentableBySpaces (diagonal X))
    {x y : X.toSchPseudofunctor.FieldValuedObject} (h : x.Related y) :
    P x.K (X.toSchPseudofunctor.automorphismPresheaf x.obj) ↔
      P y.K (X.toSchPseudofunctor.automorphismPresheaf y.obj) := by
  obtain ⟨L, _, i, j, ⟨e⟩⟩ := FieldValuedObject.related_iff.1 h
  let e' := X.toSchPseudofunctor.automorphismPresheafIso e
  exact (automorphismGroup_restrict_iff hP hX x i).symm.trans
    (Iff.trans ⟨hP.of_iso e', hP.of_iso e'.symm⟩ (automorphismGroup_restrict_iff hP hX y j))

variable (P) in
/-- **The automorphism group of `X` at the point `p` has the property `P`** (Stacks, Remark
101.19.3) if the automorphism group of some representative of `p` has it. For an invariant property
this is a condition on every representative (`automorphismGroupHas_toPoint_iff`). -/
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
      (automorphismGroup_iff_of_related hP hX (FieldValuedObject.toPoint_eq_iff.1 h)).1 hy,
    fun h ↦ ⟨x, rfl, h⟩⟩

/-- For an invariant property `P`, the automorphism group of `X` at `p` has `P` exactly when that of
every representative of `p` does. -/
theorem automorphismGroupHas_iff_forall (hP : P.IsInvariant)
    (hX : IsRepresentableBySpaces (diagonal X)) (p : X.toSchPseudofunctor.pointSet) :
    AutomorphismGroupHas P p ↔ ∀ x : X.toSchPseudofunctor.FieldValuedObject, x.toPoint = p →
      P x.K (X.toSchPseudofunctor.automorphismPresheaf x.obj) := by
  obtain ⟨x, rfl⟩ := FieldValuedObject.toPoint_surjective _ p
  exact ⟨fun ⟨_, h, hy⟩ _ hz ↦
    (automorphismGroup_iff_of_related hP hX
      (FieldValuedObject.toPoint_eq_iff.1 (h.trans hz.symm))).1 hy,
    fun h ↦ ⟨x, rfl, h x rfl⟩⟩

/-- **Morphisms inducing isomorphisms of automorphism groups.** If `f : X ⟶ Y` induces an
isomorphism of automorphism groups at every field-valued object, for instance if `f` is a
monomorphism, then the automorphism group of `X` at `p` has an invariant property `P` exactly when
that of `Y` at `f p` does. -/
theorem automorphismGroupHas_pointSetMap_iff (hP : P.IsInvariant)
    (hX : IsRepresentableBySpaces (diagonal X)) (hY : IsRepresentableBySpaces (diagonal Y))
    (f : X.Hom Y) (hf : ∀ x : X.toSchPseudofunctor.FieldValuedObject,
      f.InducesIsoOnAutomorphismGroups x.obj) (p : X.toSchPseudofunctor.pointSet) :
    AutomorphismGroupHas (X := Y) P (pointSetMap f p) ↔ AutomorphismGroupHas P p := by
  obtain ⟨x, rfl⟩ := FieldValuedObject.toPoint_surjective _ p
  rw [pointSetMap_toPoint, automorphismGroupHas_toPoint_iff hP hY,
    automorphismGroupHas_toPoint_iff hP hX]
  have : IsIso (Pseudofunctor.StrongTrans.automorphismPresheafMap f x.obj) :=
    (f.inducesIsoOnAutomorphismGroups_iff x.obj).1 (hf x)
  let e := asIso (Pseudofunctor.StrongTrans.automorphismPresheafMap f x.obj)
  exact ⟨hP.of_iso e.symm, hP.of_iso e⟩

/-- The automorphism group of `X` at the point represented by `x` is trivial exactly when the
structure morphism of the automorphism group space of `x` is an isomorphism. -/
theorem automorphismGroupHas_isTrivial_toPoint_iff (hX : IsRepresentableBySpaces (diagonal X))
    (x : X.toSchPseudofunctor.FieldValuedObject) :
    AutomorphismGroupHas isTrivial x.toPoint ↔ IsIso (automorphismGroupSpace.toBase x.obj) := by
  rw [automorphismGroupHas_toPoint_iff isInvariant_isTrivial hX, isTrivial_iff,
    automorphismGroupSpace.isIso_toBase_iff]
  -- The sections of the presheaf over `f : U ⟶ Spec k` are the automorphisms of `f^* x`.
  exact ⟨fun h U f ↦ h (op (Over.mk f)), fun h T ↦ h T.unop.hom⟩

/-- The automorphism group of the stack of an fppf sheaf, for instance of an algebraic space, is
trivial at every point. -/
theorem automorphismGroupHas_isTrivial_ofSheaf (F : Sheaf Scheme.fppfTopology.{u} (Type u))
    (p : (ofSheaf F).toSchPseudofunctor.pointSet) :
    AutomorphismGroupHas (X := ofSheaf F) isTrivial p := by
  obtain ⟨x, rfl⟩ := FieldValuedObject.toPoint_surjective _ p
  exact ⟨x, rfl, fun T ↦ (automorphismGroupSpace.isIso_toBase_iff (X := ofSheaf F) x.obj).1
    inferInstance T.unop.hom⟩

end StackInGroupoids

end TauCeti.AlgebraicGeometry

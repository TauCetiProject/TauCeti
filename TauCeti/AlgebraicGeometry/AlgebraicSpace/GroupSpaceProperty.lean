/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AlgebraicSpace.EtaleLocal
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Over
public import TauCeti.AlgebraicGeometry.Sites.Etale.Unramified
public import TauCeti.CategoryTheory.Sites.Over.Sigma.Restrict
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
import TauCeti.AlgebraicGeometry.AlgebraicSpace.EtaleLocal.Descent
import TauCeti.AlgebraicGeometry.AlgebraicSpace.Fpqc.Separated

/-!
# Invariant properties of group algebraic spaces over fields

A property `P` of group algebraic spaces over fields is *invariant* if it is invariant under
isomorphism and under extension of the ground field, in the sense that `G` has `P` exactly when its
base change to a field extension has `P`. For such a property it makes sense to ask whether the
automorphism group at a point of an algebraic stack has it, although the point has representatives
over different fields.

A group algebraic space over `k` is given by the presheaf of groups `G` on schemes over `Spec k`.
Examples of invariant properties are being trivial, and being smooth, étale or unramified over the field, or
more generally having étale locally a property of morphisms of schemes which is étale local on the
source and on the target, stable under base change and under postcomposition with open immersions,
and satisfies fpqc descent (`GroupSpaceProperty.isInvariant_etaleLocal`).
The group of `k`-points is not invariant: triviality has to be asked for the sections of `G` over
all schemes over `k`.

## Main declarations

* `TauCeti.AlgebraicGeometry.GroupSpaceProperty`: properties of presheaves of groups on schemes over
  the spectra of fields.
* `TauCeti.AlgebraicGeometry.GroupSpaceProperty.IsInvariant`: invariance under isomorphism and under
  extension of the ground field.
* `TauCeti.AlgebraicGeometry.GroupSpaceProperty.IsInvariant.iff_of_iso`: an invariant property holds
  for a group space exactly when it holds for an isomorphic one.
* `TauCeti.AlgebraicGeometry.GroupSpaceProperty.isTrivial`,
  `TauCeti.AlgebraicGeometry.GroupSpaceProperty.etaleLocal`: the examples, with their invariance.
-/

public section

open CategoryTheory Limits Opposite

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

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

/-- Isomorphic group spaces over a field both have an invariant property, or both fail it. -/
theorem IsInvariant.iff_of_iso {P : GroupSpaceProperty.{u}} (hP : P.IsInvariant) {k : Type u}
    [Field k] {G H : (Over (Spec (.of k)))ᵒᵖ ⥤ GrpCat.{u}} (e : G ≅ H) : P k G ↔ P k H :=
  ⟨hP.of_iso e, hP.of_iso e.symm⟩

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

/-- **Being trivial is invariant under extension of the ground field.** -/
theorem isInvariant_isTrivial : isTrivial.{u}.IsInvariant where
  of_iso {k _ G H} e h := by
    rw [isTrivial_iff] at h ⊢
    intro T
    have := h T
    exact ((forget GrpCat).mapIso (e.app T)).toEquiv.symm.subsingleton
  baseChange_iff {k L _ _} i G hG := by
    rw [isTrivial_iff, isTrivial_iff]
    simp only [Functor.comp_obj]
    refine ⟨fun h ⟨T⟩ ↦ ⟨fun a b ↦ ?_⟩, fun h T ↦ h _⟩
    -- Two sections over `T` agree over the base change `T'` of `T` to `L`, hence are equal.
    let q := Spec.map (CommRingCat.ofHom i)
    let T' : Over (Spec (.of L)) := Over.mk (pullback.snd T.hom q)
    let p : (Over.map q).obj T' ⟶ T := Over.homMk (pullback.fst T.hom q) pullback.condition
    have hp : p.left = pullback.fst T.hom q := Over.homMk_left _ _
    have : IsFpqcCover p.left := hp ▸ inferInstance
    have hF := (Spaces.isAlgebraicSpaceOver_iff_isAlgebraicSpace_sigmaPresheaf _).1 hG
    have : Subsingleton (G.obj (op ((Over.map q).obj T'))) := h (op T')
    exact hF.representableDiagonal.over_map_injective_of_fpqc p
      (Subsingleton.elim (G.map p.op a) (G.map p.op b))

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
    rw [etaleLocal_iff] at h ⊢
    refine ((Spaces.EtaleLocal Q).cancel_left_of_respectsIso e'.hom _).1 ?_
    simpa [e'] using h
  baseChange_iff i G hG := by
    rw [etaleLocal_iff, etaleLocal_iff, Functor.assoc]
    exact Spaces.EtaleLocal.iff_of_isPullback_yoneda _
      (Over.isPullback_sigmaPresheafRestrict _ (G ⋙ forget GrpCat))
      ((Spaces.isAlgebraicSpaceOver_iff_isAlgebraicSpace_sigmaPresheaf _).1 hG).exists_etaleAtlas

/-- Being smooth is an invariant property of group algebraic spaces over fields. -/
theorem isInvariant_etaleLocal_smooth : (etaleLocal @Smooth.{u}).IsInvariant :=
  isInvariant_etaleLocal _

/-- Being étale is an invariant property of group algebraic spaces over fields. -/
theorem isInvariant_etaleLocal_etale : (etaleLocal @Etale.{u}).IsInvariant :=
  isInvariant_etaleLocal _

/-- Being unramified is an invariant property of group algebraic spaces over fields. -/
theorem isInvariant_etaleLocal_unramified : (etaleLocal @Unramified.{u}).IsInvariant :=
  isInvariant_etaleLocal _

end GroupSpaceProperty

end TauCeti.AlgebraicGeometry

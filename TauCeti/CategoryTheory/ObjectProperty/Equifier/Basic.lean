/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.ColimitsOfShape
public import TauCeti.CategoryTheory.NatTrans

/-!
# Equifiers of natural transformations

The equifier of two natural transformations `φ, ψ : F ⟶ G` is the object property of those `X`
for which `φ.app X = ψ.app X`. The joint equifier of an indexed family of such pairs imposes these
equations simultaneously. The index type is arbitrary; no smallness condition is needed for the
definition.

The category associated to either property is its existing `ObjectProperty.FullSubcategory`. An
object consists of an object of the ambient category and a proof of the component equation or
family of equations. A morphism is just a morphism between the underlying objects, constructed by
`ObjectProperty.homMk`; there is no additional equivariance condition. The fully faithful inclusion
into the ambient category is `ObjectProperty.ι`.

An equifier is closed under isomorphisms, under every colimit preserved by the source functor and
under every limit preserved by the target functor; a joint equifier is so when this holds for every
index. Hence such limits and colimits of objects of the equifier, computed in the ambient category,
are again objects of the equifier.
-/

public section

namespace CategoryTheory

universe v v' u u' t

variable {K : Type u} [Category.{v} K] {L : Type u'} [Category.{v'} L]

namespace NatTrans

/-- The equifier of `φ, ψ : F ⟶ G` is the property of objects `X` at which their components
`φ.app X` and `ψ.app X` are equal. -/
def equifier {F G : K ⥤ L} (φ ψ : F ⟶ G) : ObjectProperty K :=
  fun X ↦ φ.app X = ψ.app X

/-- Membership in an equifier is equality of the two components at the object. -/
@[simp]
lemma prop_equifier_iff {F G : K ⥤ L} (φ ψ : F ⟶ G) (X : K) :
    equifier φ ψ X ↔ φ.app X = ψ.app X :=
  Iff.rfl

/-- Introduce a membership proof for an equifier from equality of components. -/
lemma prop_equifier {F G : K ⥤ L} (φ ψ : F ⟶ G) {X : K}
    (h : φ.app X = ψ.app X) : equifier φ ψ X :=
  (prop_equifier_iff φ ψ X).2 h

/-- Extract equality of components from membership in an equifier. -/
lemma app_eq_of_prop_equifier {F G : K ⥤ L} {φ ψ : F ⟶ G} {X : K}
    (h : equifier φ ψ X) : φ.app X = ψ.app X :=
  (prop_equifier_iff φ ψ X).1 h

/-- The equifier of a natural transformation with itself contains every object. -/
@[simp]
lemma equifier_self {F G : K ⥤ L} (φ : F ⟶ G) : equifier φ φ = ⊤ := by
  apply top_unique
  intro X _
  exact prop_equifier φ φ rfl

end NatTrans

/-- The joint equifier of families `φ, ψ : ∀ i, F i ⟶ G i` is the property of objects `X` at
which `(φ i).app X = (ψ i).app X` for every index `i`. -/
def jointEquifier {ι : Type t} {F G : ι → K ⥤ L}
    (φ ψ : ∀ i, F i ⟶ G i) : ObjectProperty K :=
  fun X ↦ ∀ i, (φ i).app X = (ψ i).app X

/-- Membership in a joint equifier is exactly the family of component equalities. -/
@[simp]
lemma prop_jointEquifier_iff {ι : Type t} {F G : ι → K ⥤ L}
    (φ ψ : ∀ i, F i ⟶ G i) (X : K) :
    jointEquifier φ ψ X ↔ ∀ i, (φ i).app X = (ψ i).app X :=
  Iff.rfl

/-- Introduce a membership proof for a joint equifier from all component equalities. -/
lemma prop_jointEquifier {ι : Type t} {F G : ι → K ⥤ L}
    (φ ψ : ∀ i, F i ⟶ G i) {X : K} (h : ∀ i, (φ i).app X = (ψ i).app X) :
    jointEquifier φ ψ X :=
  (prop_jointEquifier_iff φ ψ X).2 h

/-- Extract any component equality from membership in a joint equifier. -/
lemma app_eq_of_prop_jointEquifier {ι : Type t} {F G : ι → K ⥤ L}
    {φ ψ : ∀ i, F i ⟶ G i} {X : K} (h : jointEquifier φ ψ X) (i : ι) :
    (φ i).app X = (ψ i).app X :=
  (prop_jointEquifier_iff φ ψ X).1 h i

/-- The joint equifier of a family of natural transformations with itself contains every object. -/
@[simp]
lemma jointEquifier_self {ι : Type t} {F G : ι → K ⥤ L}
    (φ : ∀ i, F i ⟶ G i) : jointEquifier φ φ = ⊤ := by
  apply top_unique
  intro X _
  exact prop_jointEquifier φ φ (fun _ ↦ rfl)

/-- The joint equifier is the intersection of the equifiers of the individual pairs. -/
lemma jointEquifier_eq_iInf {ι : Type t} {F G : ι → K ⥤ L} (φ ψ : ∀ i, F i ⟶ G i) :
    jointEquifier φ ψ = ⨅ i, NatTrans.equifier (φ i) (ψ i) := by
  ext X
  simp only [prop_jointEquifier_iff, iInf_apply, iInf_Prop_eq, NatTrans.prop_equifier_iff]

/-- A constant family with nonempty index type has the ordinary equifier as its joint equifier. -/
@[simp]
lemma NatTrans.jointEquifier_const {ι : Type t} [Nonempty ι] {F G : K ⥤ L} (φ ψ : F ⟶ G) :
    jointEquifier (F := fun _ : ι ↦ F) (G := fun _ : ι ↦ G)
      (fun _ ↦ φ) (fun _ ↦ ψ) = equifier φ ψ := by
  rw [jointEquifier_eq_iInf, iInf_const]

open Limits

universe w w'

namespace NatTrans

/-- The equifier of two natural transformations is closed under isomorphisms. -/
instance isClosedUnderIsomorphisms_equifier {F G : K ⥤ L} (φ ψ : F ⟶ G) :
    (equifier φ ψ).IsClosedUnderIsomorphisms where
  of_iso e hX := prop_equifier φ ψ (app_eq_of_iso φ ψ e (app_eq_of_prop_equifier hX))

/-- If `F` preserves a colimit cocone whose diagram objects lie in the equifier of `φ` and `ψ`,
then its cocone point also lies in that equifier. -/
lemma prop_equifier_of_isColimit {F G : K ⥤ L} (φ ψ : F ⟶ G)
    {J : Type w} [Category.{w'} J] {D : J ⥤ K} {c : Cocone D}
    [PreservesColimit D F] (hc : IsColimit c) (hD : ∀ j, equifier φ ψ (D.obj j)) :
    equifier φ ψ c.pt := by
  apply prop_equifier φ ψ
  -- The preserved `F`-colimit reduces the equality to precomposition with every diagram leg.
  apply (isColimitOfPreserves F hc).hom_ext
  intro j
  -- Expose the leg of `F.mapCocone c`; no colimit on `G` is needed for the common postcomposite.
  change F.map (c.ι.app j) ≫ φ.app c.pt = F.map (c.ι.app j) ≫ ψ.app c.pt
  calc
    F.map (c.ι.app j) ≫ φ.app c.pt =
        φ.app (D.obj j) ≫ G.map (c.ι.app j) := by
      -- Reduce the constant diagram's object in the naturality square to the cocone point.
      simpa only [Functor.const_obj_obj] using φ.naturality (c.ι.app j)
    _ = ψ.app (D.obj j) ≫ G.map (c.ι.app j) := by rw [app_eq_of_prop_equifier (hD j)]
    _ = F.map (c.ι.app j) ≫ ψ.app c.pt := by
      simpa only [Functor.const_obj_obj] using (ψ.naturality (c.ι.app j)).symm

/-- If `G` preserves a limit cone whose diagram objects lie in the equifier of `φ` and `ψ`,
then its cone point also lies in that equifier. -/
lemma prop_equifier_of_isLimit {F G : K ⥤ L} (φ ψ : F ⟶ G)
    {J : Type w} [Category.{w'} J] {D : J ⥤ K} {c : Cone D}
    [PreservesLimit D G] (hc : IsLimit c) (hD : ∀ j, equifier φ ψ (D.obj j)) :
    equifier φ ψ c.pt := by
  apply prop_equifier φ ψ
  -- The preserved `G`-limit reduces the equality to postcomposition with every diagram leg.
  apply (isLimitOfPreserves G hc).hom_ext
  intro j
  -- Expose the leg of `G.mapCone c`; no limit on `F` is needed for the common precomposite.
  change φ.app c.pt ≫ G.map (c.π.app j) = ψ.app c.pt ≫ G.map (c.π.app j)
  calc
    φ.app c.pt ≫ G.map (c.π.app j) =
        F.map (c.π.app j) ≫ φ.app (D.obj j) := by
      -- Reduce the constant diagram's object in the naturality square to the cone point.
      simpa only [Functor.const_obj_obj] using (φ.naturality (c.π.app j)).symm
    _ = F.map (c.π.app j) ≫ ψ.app (D.obj j) := by rw [app_eq_of_prop_equifier (hD j)]
    _ = ψ.app c.pt ≫ G.map (c.π.app j) := by
      simpa only [Functor.const_obj_obj] using ψ.naturality (c.π.app j)

/-- If `F` preserves all colimits of shape `J`, then the equifier of `φ` and `ψ` is closed under
colimits of shape `J`. -/
instance isClosedUnderColimitsOfShape_equifier {F G : K ⥤ L} (φ ψ : F ⟶ G)
    (J : Type w) [Category.{w'} J] [PreservesColimitsOfShape J F] :
    (equifier φ ψ).IsClosedUnderColimitsOfShape J where
  colimitsOfShape_le := by
    rintro X ⟨h⟩
    -- A colimit presentation supplies exactly the cocone and diagramwise membership hypotheses.
    exact prop_equifier_of_isColimit φ ψ h.isColimit h.prop_diag_obj

/-- If `G` preserves all limits of shape `J`, then the equifier of `φ` and `ψ` is closed under
limits of shape `J`. -/
instance isClosedUnderLimitsOfShape_equifier {F G : K ⥤ L} (φ ψ : F ⟶ G)
    (J : Type w) [Category.{w'} J] [PreservesLimitsOfShape J G] :
    (equifier φ ψ).IsClosedUnderLimitsOfShape J where
  limitsOfShape_le := by
    rintro X ⟨h⟩
    -- A limit presentation supplies exactly the cone and diagramwise membership hypotheses.
    exact prop_equifier_of_isLimit φ ψ h.isLimit h.prop_diag_obj

end NatTrans

/-- If every `F i` preserves a colimit cocone whose diagram objects lie in the joint equifier of
`φ` and `ψ`, then its cocone point also lies in that joint equifier. -/
lemma prop_jointEquifier_of_isColimit {ι : Type t} {F G : ι → K ⥤ L} (φ ψ : ∀ i, F i ⟶ G i)
    {J : Type w} [Category.{w'} J] {D : J ⥤ K} {c : Cocone D}
    [∀ i, PreservesColimit D (F i)] (hc : IsColimit c)
    (hD : ∀ j, jointEquifier φ ψ (D.obj j)) : jointEquifier φ ψ c.pt :=
  prop_jointEquifier φ ψ fun i ↦ NatTrans.app_eq_of_prop_equifier <|
    NatTrans.prop_equifier_of_isColimit (φ i) (ψ i) hc fun j ↦
      NatTrans.prop_equifier _ _ (app_eq_of_prop_jointEquifier (hD j) i)

/-- If every `G i` preserves a limit cone whose diagram objects lie in the joint equifier of `φ`
and `ψ`, then its cone point also lies in that joint equifier. -/
lemma prop_jointEquifier_of_isLimit {ι : Type t} {F G : ι → K ⥤ L} (φ ψ : ∀ i, F i ⟶ G i)
    {J : Type w} [Category.{w'} J] {D : J ⥤ K} {c : Cone D}
    [∀ i, PreservesLimit D (G i)] (hc : IsLimit c)
    (hD : ∀ j, jointEquifier φ ψ (D.obj j)) : jointEquifier φ ψ c.pt :=
  prop_jointEquifier φ ψ fun i ↦ NatTrans.app_eq_of_prop_equifier <|
    NatTrans.prop_equifier_of_isLimit (φ i) (ψ i) hc fun j ↦
      NatTrans.prop_equifier _ _ (app_eq_of_prop_jointEquifier (hD j) i)

/-- A joint equifier is closed under isomorphisms. -/
instance isClosedUnderIsomorphisms_jointEquifier {ι : Type t} {F G : ι → K ⥤ L}
    (φ ψ : ∀ i, F i ⟶ G i) : (jointEquifier φ ψ).IsClosedUnderIsomorphisms := by
  rw [jointEquifier_eq_iInf]
  infer_instance

/-- If every `F i` preserves colimits of shape `J`, then the joint equifier of `φ` and `ψ` is closed
under colimits of shape `J`. -/
instance isClosedUnderColimitsOfShape_jointEquifier {ι : Type t} {F G : ι → K ⥤ L}
    (φ ψ : ∀ i, F i ⟶ G i) (J : Type w) [Category.{w'} J]
    [∀ i, PreservesColimitsOfShape J (F i)] :
    (jointEquifier φ ψ).IsClosedUnderColimitsOfShape J := by
  rw [jointEquifier_eq_iInf]
  infer_instance

/-- If every `G i` preserves limits of shape `J`, then the joint equifier of `φ` and `ψ` is closed
under limits of shape `J`. -/
instance isClosedUnderLimitsOfShape_jointEquifier {ι : Type t} {F G : ι → K ⥤ L}
    (φ ψ : ∀ i, F i ⟶ G i) (J : Type w) [Category.{w'} J]
    [∀ i, PreservesLimitsOfShape J (G i)] :
    (jointEquifier φ ψ).IsClosedUnderLimitsOfShape J := by
  rw [jointEquifier_eq_iInf]
  infer_instance

end CategoryTheory

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Stack.PointSet.Topology
public import TauCeti.AlgebraicGeometry.Stack.Substack
import TauCeti.AlgebraicGeometry.Stack.Monomorphism.FieldValuedPoint

/-!
# Supports of substacks

The support of a substack is the image of its inclusion on field-valued points
(Stacks Project, Definition 100.4.2). This forgets scheme structure, so different
closed substacks can have the same support.

For arbitrary substacks, membership can be tested after extending the field of a
representative. For inclusions representable by algebraic spaces, in particular for
locally closed substacks, the original field suffices. Supports
commute with inverse images, and a factorization through a substack is surjective
on points exactly when the substack has the prescribed image as support. The support of
the substack given by a monomorphism of schemes is the image of the monomorphism.

The supports of open and closed substacks are open and closed subsets of `|X|`, and the support of a
locally closed substack of a stack with a smooth atlas is locally closed (Stacks, Lemma 100.9.6).
-/

public section

open CategoryTheory Opposite
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.AlgebraicGeometry.Substack

open _root_.AlgebraicGeometry SchPseudofunctor

universe u

variable {X Y : StackInGroupoids.{u}} (Z : Substack X)

/-- The subset of points of the ambient stack represented by objects of the substack. -/
noncomputable def support : Set X.toSchPseudofunctor.pointSet :=
  Set.range (pointSetMap Z.ι)

/-- The support is the image of the inclusion on points. -/
theorem support_def : Z.support = Set.range (pointSetMap Z.ι) := (rfl)

/-- A point belongs to the support exactly when it lifts to the substack. -/
theorem mem_support_iff {p : X.toSchPseudofunctor.pointSet} :
    p ∈ Z.support ↔ ∃ q, pointSetMap Z.ι q = p := by
  rw [support_def, Set.mem_range]

/-- A field-valued object represents a point of the support exactly when it belongs
to the substack after some field extension. -/
theorem toPoint_mem_support_iff (x : X.toSchPseudofunctor.FieldValuedObject) :
    x.toPoint ∈ Z.support ↔
      ∃ (L : Type u) (_ : Field L) (i : x.K →+* L), Z.prop _ (x.restrict i) := by
  rw [support_def, toPoint_mem_range_pointSetMap_iff_exists_essImage]
  exact exists_congr fun _ ↦ exists_congr fun _ ↦ exists_congr fun _ ↦ Z.essImage_ι_app_iff _

/-- If the inclusion is representable by algebraic spaces, membership is detected
over the original field. This applies in particular to locally closed substacks. -/
theorem toPoint_mem_support_iff_of_isRepresentableBySpaces (h : IsRepresentableBySpaces Z.ι)
    (x : X.toSchPseudofunctor.FieldValuedObject) :
    x.toPoint ∈ Z.support ↔ Z.prop _ x.obj := by
  have hm := (StackInGroupoids.Hom.isMonomorphism_iff Z.ι).mpr
    ⟨h, Z.isFiberwiseFullyFaithful_ι⟩
  rw [support_def, hm.toPoint_mem_range_pointSetMap_iff, essImage_ι_app_iff]

/-- Inclusion of substacks implies inclusion of their supports. -/
theorem support_mono : Monotone (support (X := X)) := by
  intro V W h p
  induction p using pointSetInductionOn with
  | _ x =>
    rw [toPoint_mem_support_iff, toPoint_mem_support_iff]
    rintro ⟨L, _, i, hi⟩
    exact ⟨L, inferInstance, i, le_iff.mp h _ hi⟩

/-- Support commutes with arbitrary base change. -/
@[simp]
theorem support_comap (f : Y.Hom X) :
    (Z.comap f).support = pointSetMap f ⁻¹' Z.support := by
  ext p
  induction p using pointSetInductionOn with
  | _ y =>
    rw [Set.mem_preimage, pointSetMap_toPoint, toPoint_mem_support_iff, toPoint_mem_support_iff]
    refine exists_congr fun L ↦ exists_congr fun _ ↦ exists_congr fun i ↦ ?_
    rw [comap_prop_iff]
    exact (Z.prop _).prop_iff_of_iso (f.naturalityObjIso (Spec.map (CommRingCat.ofHom i)).op.toLoc
      y.obj)

/-- A factorization through a substack is surjective on points precisely when
the image of the original morphism is the support of the substack. -/
theorem surjective_pointSetMap_iff_of_comp_ι_iso {S : SchPseudofunctor.{u}}
    {f : S ⟶ X.toSchPseudofunctor} {g : S ⟶ Z.toStack.toSchPseudofunctor}
    (e : g ≫ Z.ι ≅ f) :
    Function.Surjective (pointSetMap g) ↔ Set.range (pointSetMap f) = Z.support := by
  rw [← pointSetMap_eq_of_iso e, pointSetMap_comp, Set.range_comp, support_def,
    ← Set.range_eq_univ, ← Set.image_univ (f := pointSetMap Z.ι),
    Set.image_eq_image Z.isFiberwiseFullyFaithful_ι.pointSetMap_injective]

/-- The support of the range substack is the image on points. -/
@[simp]
theorem support_range (f : Y.Hom X) (hf : f.IsFiberwiseFullyFaithful) :
    (range f hf).support = Set.range (pointSetMap f) := by
  apply Eq.symm
  apply ((range f hf).surjective_pointSetMap_iff_of_comp_ι_iso (toRangeCompιIso f hf)).mp
  obtain ⟨g, _, _, ⟨e⟩⟩ := (isFiberwiseEquiv_toRange f hf).exists_inv
  have he := pointSetMap_eq_of_iso e
  rw [pointSetMap_comp, pointSetMap_id] at he
  exact Function.RightInverse.surjective (g := pointSetMap g) (congrFun he)

/-- The support of the substack given by a monomorphism of schemes `j` is the image of `j`. -/
@[simp]
theorem preimage_support_ofMono {S U : Scheme.{u}} (j : U ⟶ S) [Mono j] :
    schemeEquivPointSet S ⁻¹' (ofMono j).support = Set.range j := by
  -- `ofSheafMap` is a morphism between the stacks `ofScheme U` and `ofScheme S`, which are by
  -- definition the stacks of the sheaves represented by `U` and `S`.
  let f : (StackInGroupoids.ofScheme U).Hom (StackInGroupoids.ofScheme S) :=
    StackInGroupoids.ofSheafMap (Scheme.fppfTopology.yoneda.map j)
  have hf (v : U) : pointSetMap f (schemeEquivPointSet U v) = schemeEquivPointSet S (j v) :=
    (pointSetMap_schemeEquivPointSet f v).trans (pointSetOfHom_ofSheafMap_yoneda_map j v)
  have hs : (ofMono j).support = Set.range (pointSetMap f) := by
    rw [ofMono_eq_range]
    exact support_range f _
  ext x
  rw [hs, Set.mem_preimage, Set.mem_range, (schemeEquivPointSet U).surjective.exists]
  simp only [hf, (schemeEquivPointSet S).injective.eq_iff, Set.mem_range]

@[simp]
theorem support_top : (⊤ : Substack X).support = Set.univ := by
  rw [← range_id, support_range]
  -- The categorical identity in pointSetMap_id is the StrongTrans.id used by range_id.
  exact (congrArg Set.range (pointSetMap_id X.toSchPseudofunctor)).trans Set.range_id

/-- For a morphism restricted to a substack, the image of its support is precisely
the support of a proposed image substack iff the induced map is surjective on points. -/
theorem image_support_eq_iff_of_comp_ι_iso (V : Substack Y)
    (f : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    {g : V.toStack.toSchPseudofunctor ⟶ Z.toStack.toSchPseudofunctor}
    (e : g ≫ Z.ι ≅ V.ι ≫ f) :
    pointSetMap f '' V.support = Z.support ↔ Function.Surjective (pointSetMap g) := by
  rw [Z.surjective_pointSetMap_iff_of_comp_ι_iso e, pointSetMap_comp, Set.range_comp,
    V.support_def]

/-! ### Topology of supports -/

variable {Z}

/-- The support of an open substack is open. -/
theorem IsOpen.isOpen_support (hZ : Z.IsOpen) : _root_.IsOpen Z.support :=
  (StackInGroupoids.Hom.IsOpenImmersion.isOpenEmbedding_pointSetMap
    (Z.isOpen_iff.1 hZ)).isOpen_range

/-- The support of a closed substack is closed. -/
theorem IsClosed.isClosed_support (hZ : Z.IsClosed) : _root_.IsClosed Z.support :=
  (StackInGroupoids.Hom.IsClosedImmersion.isClosedEmbedding_pointSetMap
    (Z.isClosed_iff.1 hZ)).isClosed_range

/-- A locally closed substack is closed exactly when its support is. -/
theorem IsLocallyClosed.isClosed_iff_isClosed_support (hZ : Z.IsLocallyClosed) :
    Z.IsClosed ↔ _root_.IsClosed Z.support := by
  rw [isClosed_iff, support_def]
  exact StackInGroupoids.Hom.IsImmersion.isClosedImmersion_iff_isClosed_range_pointSetMap
    (Z.isLocallyClosed_iff.1 hZ)

/-- The support of a locally closed substack of a stack with a smooth atlas, for instance of an
algebraic stack, is locally closed. -/
theorem IsLocallyClosed.isLocallyClosed_support (hZ : Z.IsLocallyClosed) {U : Scheme.{u}}
    {a : (StackInGroupoids.ofScheme U).toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    (ha : SmoothAtlas a) : _root_.IsLocallyClosed Z.support :=
  StackInGroupoids.Hom.IsImmersion.isLocallyClosed_range_pointSetMap
    (Z.isLocallyClosed_iff.1 hZ) ha

end TauCeti.AlgebraicGeometry.Substack

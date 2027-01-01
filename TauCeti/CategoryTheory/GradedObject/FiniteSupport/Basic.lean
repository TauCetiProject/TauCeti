/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Finite.Prod
public import Mathlib.CategoryTheory.GradedObject.Monoidal
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero
public import Mathlib.CategoryTheory.ObjectProperty.EpiMono
public import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
public import TauCeti.CategoryTheory.GradedObject
public import TauCeti.CategoryTheory.Limits.Shapes.Products
import TauCeti.CategoryTheory.Limits.Preserves.Finite

/-!
# Finitely supported graded objects

The equality `support_characterShift` computes the support after translation by a weight.

The support of a graded object consists of the degrees of its nonzero components, where zero means
`Limits.IsZero`, so that support is invariant under isomorphism. In a category with zero morphisms,
finite support is preserved by reindexing via coproducts. If moreover tensoring on each side
preserves zero morphisms, it is preserved by convolution tensor products. In any category with
finite coproducts, the coproducts that reindex a finitely supported object exist, even when the
grading type and the fibres of the reindexing map are infinite; the coproducts in the convolution
of finitely supported objects exist when, in addition, the category has zero morphisms and
tensoring on each side preserves them. If tensoring also preserves finite coproducts, then
finitely supported objects satisfy the conditions under which Mathlib constructs
the associator (`HasFiniteSupport.hasGoodTensor₁₂Tensor`,
`HasFiniteSupport.hasGoodTensorTensor₂₃`) and proves the pentagon
(`HasFiniteSupport.hasTensor₄ObjExt`).

These results allow convolution of finitely supported graded modules with finite (projective)
components without requiring infinite coproducts in the category of such modules.
They depend only on the tensor product, not on the choice of associator, and thus also apply
when the associator is twisted by a cocycle.

Finitely supported graded objects are closed under isomorphisms and, under the corresponding
existence of zero objects, finite limits or finite colimits in `C`, contain a zero object and are
closed under subobjects, quotients and finite products in `GradedObject I C`. When `C` is abelian
they therefore form an abelian full subcategory of the pointwise abelian category, by Mathlib's
`CategoryTheory.ObjectProperty` closure criterion: for a field `k`, the finitely supported
`I`-graded finite-dimensional vector spaces are the abelian category `⊕_{i ∈ I} Vec_k`.
-/

public section

open CategoryTheory Limits MonoidalCategory

namespace CategoryTheory.GradedObject

variable {I J C : Type*} [Category* C]

/-- The degrees in which a graded object is not a zero object. -/
def support (X : GradedObject I C) : Set I := {i | ¬ IsZero (X i)}

@[simp]
lemma mem_support (X : GradedObject I C) (i : I) :
    i ∈ X.support ↔ ¬ IsZero (X i) := Iff.rfl

/-- Isomorphic graded objects have the same support. -/
lemma support_eq_of_iso {X Y : GradedObject I C} (e : X ≅ Y) : X.support = Y.support := by
  ext i
  exact not_congr ((eval i).mapIso e).isZero_iff

/-- A graded object is finitely supported if only finitely many components are nonzero. -/
def HasFiniteSupport (X : GradedObject I C) : Prop := X.support.Finite

/-- Finite support is equivalent to finiteness of the categorical support. -/
lemma hasFiniteSupport_iff_finite (X : GradedObject I C) :
    X.HasFiniteSupport ↔ X.support.Finite := Iff.rfl

/-- Finite support is equivalent to being zero outside a finite set of degrees. -/
lemma hasFiniteSupport_iff (X : GradedObject I C) :
    X.HasFiniteSupport ↔ ∃ s : Finset I, ∀ i ∉ s, IsZero (X i) := by
  classical
  constructor
  · intro h
    exact ⟨h.toFinset, fun i hi => not_not.mp (mt h.mem_toFinset.mpr hi)⟩
  · rintro ⟨s, hs⟩
    exact s.finite_toSet.subset fun i hi => by
      by_contra hn
      exact hi (hs i hn)

/-- Finite support is invariant under isomorphism. -/
lemma hasFiniteSupport_iff_of_iso {X Y : GradedObject I C} (e : X ≅ Y) :
    X.HasFiniteSupport ↔ Y.HasFiniteSupport := by
  unfold HasFiniteSupport
  rw [support_eq_of_iso e]

/-- A graded object `Z` is finitely supported when `X` is and, along an injective map `f`, each
`Z j` is a zero object as soon as `X (f j)` is. -/
lemma HasFiniteSupport.of_injective {X : GradedObject I C} {Z : GradedObject J C}
    (hX : X.HasFiniteSupport) {f : J → I} (hf : Function.Injective f)
    (h : ∀ j, IsZero (X (f j)) → IsZero (Z j)) : Z.HasFiniteSupport :=
  (hX.preimage hf.injOn).subset fun j hj hXj ↦ hj (h j hXj)

/-- Along an injective map `e`, only finitely many components `X (e j)` of a finitely supported
graded object are nonzero. -/
lemma HasFiniteSupport.finite_setOf_not_isZero_comp {X : GradedObject I C}
    (hX : X.HasFiniteSupport) {e : J → I} (he : Function.Injective e) :
    {j | ¬ IsZero (X (e j))}.Finite :=
  hX.of_injective (Z := fun j ↦ X (e j)) he fun _ ↦ id

variable (I C) in
/-- The category of finitely supported `I`-graded objects of `C`. -/
abbrev FinitelySupported :=
  ObjectProperty.FullSubcategory (C := GradedObject I C) HasFiniteSupport

/-- An object concentrated in one degree has support contained in that singleton. -/
lemma support_single_subset [DecidableEq I] [HasInitial C] [HasZeroMorphisms C]
    (i : I) (A : C) : ((single i).obj A).support ⊆ {i} := by
  intro j hj
  by_contra h
  exact hj ((isInitialSingleObjApply i A j h).isZero)

/-- A nonzero object concentrated in one degree has support exactly that singleton. -/
@[simp]
lemma support_single [DecidableEq I] [HasInitial C] [HasZeroMorphisms C]
    (i : I) (A : C) (hA : ¬ IsZero A) : ((single i).obj A).support = {i} := by
  refine Set.Subset.antisymm (support_single_subset i A) (Set.singleton_subset_iff.mpr ?_)
  exact fun h ↦ hA ((singleObjApplyIso i A).isZero_iff.mp h)

/-- An object concentrated in one degree is finitely supported. -/
lemma hasFiniteSupport_single [DecidableEq I] [HasInitial C] [HasZeroMorphisms C]
    (i : I) (A : C) : ((single i).obj A).HasFiniteSupport :=
  (Set.finite_singleton i).subset (support_single_subset i A)

/-- The support is translated by the weight of the character. -/
lemma support_characterShift {M : Type*} [AddGroup M] (m : M) (X : GradedObject M C) :
    ((characterShift C m).obj X).support = (· + m) '' X.support := by
  ext n
  rw [mem_support, characterShift_obj_apply, ← mem_support]
  exact (Set.mem_image_iff_of_inverse (f := (· + m)) (g := (· - m))
    (fun d => add_sub_cancel_right d m) (fun d => sub_add_cancel d m)).symm

section Reindex

variable [HasZeroMorphisms C] (X : GradedObject I C) (p : I → J) [X.HasMap p]

/-- In a category with zero morphisms, reindexing by coproducts cannot introduce a nonzero component
outside the image of the original support. -/
lemma support_mapObj_subset : (X.mapObj p).support ⊆ p '' X.support := by
  intro j hj
  by_contra h
  apply hj
  rw [IsZero.iff_id_eq_zero]
  refine mapObj_ext _ _ _ _ fun i hi => ?_
  have hXi : IsZero (X i) := by
    by_contra hXi
    exact h ⟨i, hXi, hi⟩
  exact hXi.eq_of_src _ _

/-- In a category with zero morphisms, reindexing a finitely supported graded object by coproducts
preserves finite support. -/
lemma HasFiniteSupport.mapObj {X : GradedObject I C} (hX : X.HasFiniteSupport)
    (p : I → J) [X.HasMap p] : (X.mapObj p).HasFiniteSupport :=
  (hX.image p).subset (X.support_mapObj_subset p)

end Reindex

/-- Finite coproducts suffice to reindex a finitely supported graded object along any map,
even when its fibres are infinite. -/
lemma HasFiniteSupport.hasMap [HasFiniteCoproducts C] {X : GradedObject I C}
    (hX : X.HasFiniteSupport) (p : I → J) : X.HasMap p := by
  intro j
  apply TauCeti.hasCoproduct_of_finite_setOf_not_isZero
  simpa [support] using hX.preimage Subtype.val_injective.injOn

section Bifunctor

variable {D E : Type*} [Category* D] [Category* E]
  [HasZeroMorphisms C] [HasZeroMorphisms D] [HasZeroMorphisms E]
  (F : C ⥤ D ⥤ E) [∀ A, (F.obj A).PreservesZeroMorphisms]
  [∀ B, (F.flip.obj B).PreservesZeroMorphisms]

/-- A bifunctor preserving zero morphisms in each variable has external-product support
contained in the product of the supports. No nonvanishing assertion is assumed. -/
lemma support_mapBifunctor_subset (X : GradedObject I C) (Y : GradedObject J D) :
    (((mapBifunctor F I J).obj X).obj Y).support ⊆ X.support ×ˢ Y.support := by
  rintro ⟨i, j⟩ h
  constructor
  · exact fun hi => h ((F.flip.obj (Y j)).map_isZero hi)
  · exact fun hj => h ((F.obj (X i)).map_isZero hj)

/-- Applying a bifunctor preserving zero morphisms in each variable to finitely supported
objects gives a finitely supported external product. -/
lemma HasFiniteSupport.mapBifunctor {X : GradedObject I C} {Y : GradedObject J D}
    (hX : X.HasFiniteSupport) (F : C ⥤ D ⥤ E)
    [∀ A, (F.obj A).PreservesZeroMorphisms] [∀ B, (F.flip.obj B).PreservesZeroMorphisms]
    (hY : Y.HasFiniteSupport) :
    (((mapBifunctor F I J).obj X).obj Y).HasFiniteSupport :=
  (hX.prod hY).subset (support_mapBifunctor_subset F X Y)

end Bifunctor

section Tensor

variable [MonoidalCategory C] [HasZeroMorphisms C]
  [∀ A : C, (tensorLeft A).PreservesZeroMorphisms]
  [∀ A : C, (tensorRight A).PreservesZeroMorphisms]
  [AddMonoid I]

/-- When tensoring on each side preserves zero morphisms, convolution has support contained in the
pairwise sums of the original supports. -/
lemma support_tensorObj_subset (X Y : GradedObject I C) [HasTensor X Y] :
    (Monoidal.tensorObj X Y).support ⊆
      (fun ij : I × I => ij.1 + ij.2) '' (X.support ×ˢ Y.support) := by
  unfold Monoidal.tensorObj mapBifunctorMapObj
  exact (support_mapObj_subset _ _).trans
    (Set.image_mono (support_mapBifunctor_subset (curriedTensor C) X Y))

/-- When tensoring on each side preserves zero morphisms, the convolution tensor product preserves
finite support, regardless of whether the grading monoid itself is finite. -/
lemma HasFiniteSupport.tensorObj {X Y : GradedObject I C}
    (hX : X.HasFiniteSupport) (hY : Y.HasFiniteSupport) [HasTensor X Y] :
    (Monoidal.tensorObj X Y).HasFiniteSupport :=
  ((hX.prod hY).image _).subset (support_tensorObj_subset X Y)

/-- When tensoring on each side preserves zero morphisms, finite coproducts suffice to construct the
convolution of finitely supported graded objects; no finiteness of the fibres of addition is
required. -/
lemma HasFiniteSupport.hasTensor [HasFiniteCoproducts C] {X Y : GradedObject I C}
    (hX : X.HasFiniteSupport) (hY : Y.HasFiniteSupport) : HasTensor X Y :=
  (hX.mapBifunctor (curriedTensor C) hY).hasMap _

/-! Mathlib's conditions on the associator and the pentagon. The factor that is tensored with a
coproduct need not be finitely supported. -/

/-- If `X` and `Y` are finitely supported and tensoring on the right with each `Z k` preserves
finite coproducts, then it preserves the coproducts of the objects `X i ⊗ Y j` over the fibres of
addition. -/
lemma HasFiniteSupport.hasGoodTensor₁₂Tensor {X Y : GradedObject I C} (hX : X.HasFiniteSupport)
    (hY : Y.HasFiniteSupport) (Z : GradedObject I C)
    [∀ k, PreservesFiniteCoproducts (tensorRight (Z k))] : HasGoodTensor₁₂Tensor X Y Z :=
  fun _ _ ↦ preservesColimit_of_finite_setOf_not_isZero _ _
    ((hX.mapBifunctor (curriedTensor C) hY).finite_setOf_not_isZero_comp Subtype.val_injective)

/-- If `Y` and `Z` are finitely supported and tensoring on the left with each `X i` preserves finite
coproducts, then it preserves the coproducts of the objects `Y j ⊗ Z k` over the fibres of
addition. -/
lemma HasFiniteSupport.hasGoodTensorTensor₂₃ {Y Z : GradedObject I C} (hY : Y.HasFiniteSupport)
    (hZ : Z.HasFiniteSupport) (X : GradedObject I C)
    [∀ i, PreservesFiniteCoproducts (tensorLeft (X i))] : HasGoodTensorTensor₂₃ X Y Z :=
  fun _ _ ↦ preservesColimit_of_finite_setOf_not_isZero _ _
    ((hY.mapBifunctor (curriedTensor C) hZ).finite_setOf_not_isZero_comp Subtype.val_injective)

/-- If `X`, `Y` and `Z` are finitely supported and tensoring on the left with each `W i` preserves
finite coproducts, then it preserves the coproducts of the objects `X j ⊗ (Y k ⊗ Z l)` over the
fibres of the threefold addition. -/
lemma HasFiniteSupport.hasTensor₄ObjExt {X Y Z : GradedObject I C} (hX : X.HasFiniteSupport)
    (hY : Y.HasFiniteSupport) (hZ : Z.HasFiniteSupport) (W : GradedObject I C)
    [∀ i, PreservesFiniteCoproducts (tensorLeft (W i))] : HasTensor₄ObjExt W X Y Z :=
  fun _ _ ↦ preservesColimit_of_finite_setOf_not_isZero _ _
    ((hX.mapBifunctor (curriedTensor C)
      (hY.mapBifunctor (curriedTensor C) hZ)).finite_setOf_not_isZero_comp Subtype.val_injective)

end Tensor

section Closure

open ZeroObject

/-- Finite support of graded objects is invariant under isomorphism. -/
instance : ObjectProperty.IsClosedUnderIsomorphisms (C := GradedObject I C) HasFiniteSupport where
  of_iso e h := (hasFiniteSupport_iff_of_iso e).1 h

/-- The graded object which is zero in every degree is a finitely supported zero object. -/
instance [HasZeroObject C] [HasZeroMorphisms C] :
    ObjectProperty.ContainsZero (C := GradedObject I C) HasFiniteSupport where
  exists_zero := ⟨fun _ ↦ 0, by
    rw [IsZero.iff_id_eq_zero]
    funext i
    exact (isZero_zero C).eq_of_src _ _, by
    simp [HasFiniteSupport, support, isZero_zero]⟩

/-- A subobject of a finitely supported graded object is finitely supported. -/
instance [HasZeroMorphisms C] [HasFiniteLimits C] :
    ObjectProperty.IsClosedUnderSubobjects (C := GradedObject I C) HasFiniteSupport where
  prop_of_mono f _ hY :=
    hY.subset fun i hi hYi ↦ hi (hYi.of_mono ((eval i).map f))

/-- A quotient of a finitely supported graded object is finitely supported. -/
instance [HasZeroMorphisms C] [HasFiniteColimits C] :
    ObjectProperty.IsClosedUnderQuotients (C := GradedObject I C) HasFiniteSupport where
  prop_of_epi f _ hX :=
    hX.subset fun i hi hXi ↦ hi (hXi.of_epi ((eval i).map f))

/-- A binary product of finitely supported graded objects is finitely supported. -/
instance [HasZeroMorphisms C] [HasFiniteLimits C] :
    ObjectProperty.IsClosedUnderBinaryProducts (C := GradedObject I C) HasFiniteSupport where
  limitsOfShape_le := by
    rintro X ⟨p⟩
    obtain ⟨s, hs⟩ := (hasFiniteSupport_iff _).1 (p.prop_diag_obj ⟨.left⟩)
    obtain ⟨t, ht⟩ := (hasFiniteSupport_iff _).1 (p.prop_diag_obj ⟨.right⟩)
    classical
    refine (hasFiniteSupport_iff _).2 ⟨s ∪ t, fun i hi ↦ ?_⟩
    rw [Finset.mem_union, not_or] at hi
    -- In degree `i` the cone point is a product of two zero objects.
    have hl := isLimitOfPreserves (eval i) p.isLimit
    rw [IsZero.iff_id_eq_zero]
    refine hl.hom_ext fun ⟨j⟩ ↦ ?_
    cases j
    · exact (hs i hi.1).eq_of_tgt _ _
    · exact (ht i hi.2).eq_of_tgt _ _

/-- Finite products of finitely supported graded objects are finitely supported. -/
instance [HasZeroObject C] [HasZeroMorphisms C] [HasFiniteLimits C] :
    ObjectProperty.IsClosedUnderFiniteProducts (C := GradedObject I C) HasFiniteSupport :=
  .mk'

end Closure

end CategoryTheory.GradedObject

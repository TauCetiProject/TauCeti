/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.CategoryTheory.ObjectProperty.ColimitsClosure
public import Mathlib.CategoryTheory.ObjectProperty.ContainsZero

import Mathlib.Logic.Equiv.Option
import Mathlib.CategoryTheory.Limits.Constructions.Filtered
import Mathlib.CategoryTheory.Limits.FullSubcategory

/-!
# Colimit closure of object properties

In a category with zero morphisms, a colimit of zero objects is a zero object: the zero objects
are closed under colimits of every shape. Combined with the closure of kernels and cokernels under
colimits of morphisms (`CategoryTheory.ObjectProperty.prop_kernel_colimMap`), this says that a
colimit of isomorphisms is an isomorphism when colimits are exact.

A property closed under colimits, or limits, of one connected shape is closed under isomorphisms,
since an object is the colimit and the limit of the constant diagram with that value. This applies
to coproducts and products indexed by a type with one element.

For coproducts or products indexed by a nonempty type, the same conclusion holds if the
property contains a zero object
(`CategoryTheory.ObjectProperty.isClosedUnderIsomorphisms_of_isClosedUnderCoproducts`).

The intersection of two properties closed under colimits, or limits, of a shape is again closed
under them.

Closure under finite and filtered colimits suffices for closure under all colimits
of the given size, by expressing coproducts as filtered colimits of finite sums.

When colimits of a shape exist, closure under them can be checked on the chosen colimits
(`CategoryTheory.ObjectProperty.isClosedUnderColimitsOfShape_iff_forall_prop_colimit`), and in
this form it transfers along an equivalence of categories
(`CategoryTheory.Equivalence.forall_prop_colimit_iff`).

The closure of a property under colimits of a family of shapes is contained in a property closed
under isomorphisms and under these colimits exactly when the original property is
(`CategoryTheory.ObjectProperty.colimitsClosure_le_iff`).
-/

public section

namespace CategoryTheory.ObjectProperty

open Limits

/-- A colimit of zero objects is a zero object. -/
instance {C : Type*} [Category* C] [HasZeroMorphisms C] {J : Type*} [Category* J] :
    IsClosedUnderColimitsOfShape (IsZero (C := C)) J where
  colimitsOfShape_le := by
    rintro X ⟨h⟩
    rw [IsZero.iff_id_eq_zero]
    exact h.isColimit.hom_ext fun j ↦ (h.prop_diag_obj j).eq_of_src _ _

universe w

variable {C : Type*} [Category* C]

/-- A property closed under colimits of a connected shape is closed under isomorphisms. -/
lemma isClosedUnderIsomorphisms_of_isClosedUnderColimitsOfShape (P : ObjectProperty C) (J : Type*)
    [Category* J] [IsConnected J] [P.IsClosedUnderColimitsOfShape J] :
    P.IsClosedUnderIsomorphisms where
  of_iso {X _} e hX :=
    P.prop_of_isColimit ((isColimitConstCocone J X).extendIso e.hom) fun _ ↦ hX

/-- A property containing a zero object and closed under coproducts indexed by a nonempty
type is closed under isomorphisms. Use one summand for the given object and zeros elsewhere. -/
theorem isClosedUnderIsomorphisms_of_isClosedUnderCoproducts
    (P : ObjectProperty C) (J : Type*) [Nonempty J] [P.ContainsZero]
    [P.IsClosedUnderColimitsOfShape (Discrete J)] : P.IsClosedUnderIsomorphisms where
  of_iso {X Y} e hX := by
    classical
    obtain ⟨i⟩ := ‹Nonempty J›
    have : P.IsClosedUnderColimitsOfShape (Discrete (Option {j // j ≠ i})) :=
      .of_equivalence (Discrete.equivalence (Equiv.optionSubtypeNe i).symm)
    obtain ⟨Z, hZ, hPZ⟩ := P.exists_prop_of_containsZero
    let G : Option {j // j ≠ i} → C := fun | none => X | some _ => Z
    let c : Cofan G := .mk Y fun | none => e.hom | some _ => hZ.to_ Y
    refine P.prop_of_isColimit (Cofan.IsColimit.mk c (fun s ↦ e.inv ≫ s.inj none) ?_ ?_) ?_
    · rintro s (_ | _)
      · exact e.hom_inv_id_assoc _
      · exact hZ.eq_of_src _ _
    · intro s m hm
      exact (e.inv_comp_eq.2 (hm none).symm).symm
    · rintro ⟨_ | _⟩
      · exact hX
      · exact hPZ

/-- A property containing a zero object and closed under products indexed by a nonempty
type is closed under isomorphisms. -/
theorem isClosedUnderIsomorphisms_of_isClosedUnderProducts
    (P : ObjectProperty C) (J : Type*) [Nonempty J] [P.ContainsZero]
    [P.IsClosedUnderLimitsOfShape (Discrete J)] : P.IsClosedUnderIsomorphisms := by
  have : P.op.IsClosedUnderColimitsOfShape (Discrete J) :=
    .of_equivalence (Discrete.opposite J)
  have := isClosedUnderIsomorphisms_of_isClosedUnderCoproducts P.op J
  exact inferInstanceAs P.op.unop.IsClosedUnderIsomorphisms

/-- A property closed under limits of a connected shape is closed under isomorphisms. -/
lemma isClosedUnderIsomorphisms_of_isClosedUnderLimitsOfShape (P : ObjectProperty C) (J : Type*)
    [Category* J] [IsConnected J] [P.IsClosedUnderLimitsOfShape J] :
    P.IsClosedUnderIsomorphisms where
  of_iso {X _} e hX :=
    P.prop_of_isLimit ((isLimitConstCone J X).extendIso e.inv) fun _ ↦ hX

/-- The intersection of two properties closed under colimits of a shape is closed under them. -/
instance isClosedUnderColimitsOfShape_inf (P Q : ObjectProperty C) (J : Type*) [Category* J]
    [P.IsClosedUnderColimitsOfShape J] [Q.IsClosedUnderColimitsOfShape J] :
    (P ⊓ Q).IsClosedUnderColimitsOfShape J where
  colimitsOfShape_le := fun _ ⟨h⟩ ↦
    ⟨P.prop_of_isColimit h.isColimit fun j ↦ (h.prop_diag_obj j).1,
      Q.prop_of_isColimit h.isColimit fun j ↦ (h.prop_diag_obj j).2⟩

/-- The intersection of two properties closed under limits of a shape is closed under them. -/
instance isClosedUnderLimitsOfShape_inf (P Q : ObjectProperty C) (J : Type*) [Category* J]
    [P.IsClosedUnderLimitsOfShape J] [Q.IsClosedUnderLimitsOfShape J] :
    (P ⊓ Q).IsClosedUnderLimitsOfShape J where
  limitsOfShape_le := fun _ ⟨h⟩ ↦
    ⟨P.prop_of_isLimit h.isLimit fun j ↦ (h.prop_diag_obj j).1,
      Q.prop_of_isLimit h.isLimit fun j ↦ (h.prop_diag_obj j).2⟩

/-- A full subcategory whose inclusion preserves finite colimits and whose objects are closed
under filtered colimits is closed under all small colimits, provided these exist in the ambient
category. -/
lemma isClosedUnderColimitsOfShape_of_finite_and_filtered (P : ObjectProperty C)
    [P.IsClosedUnderIsomorphisms] [HasColimitsOfSize.{w, w} C]
    [HasFiniteColimits P.FullSubcategory] [PreservesFiniteColimits P.ι]
    (hFiltered : ∀ (K : Type w) [SmallCategory K] [IsFiltered K],
      P.IsClosedUnderColimitsOfShape K)
    (J : Type w) [SmallCategory J] : P.IsClosedUnderColimitsOfShape J := by
  have : HasFiniteCoproducts C := hasFiniteCoproducts_of_hasCoproducts.{w} C
  have : HasFilteredColimitsOfSize.{w, w} P.FullSubcategory :=
    ⟨fun K _ _ ↦
      have := hFiltered K
      inferInstance⟩
  have : HasColimitsOfSize.{w, w} P.FullSubcategory := has_colimits_of_finite_and_filtered
  have (α : Type w) : PreservesColimitsOfShape (Discrete α) P.ι := by
    have : P.IsClosedUnderColimitsOfShape (Discrete α) := by
      refine ⟨fun X ⟨p⟩ ↦ ?_⟩
      -- The coproduct is the filtered colimit of its finite partial coproducts.
      let c := CoproductsFromFiniteFiltered.liftToFinsetColimitCocone p.diag
      refine P.prop_of_iso (c.isColimit.coconePointUniqueUpToIso p.isColimit) ?_
      have := hFiltered (Finset (Discrete α))
      refine P.prop_colimit (CoproductsFromFiniteFiltered.liftToFinsetObj p.diag) ?_
      intro S
      rw [CoproductsFromFiniteFiltered.liftToFinsetObj_obj]
      have : P.IsClosedUnderColimitsOfShape (Discrete S) :=
        P.isClosedUnderColimitsOfShape_of_preservesColimitsOfShape_ι _
      exact P.prop_colimit _ (fun s ↦ p.prop_diag_obj s.as.val)
    infer_instance
  have := preservesColimits_of_preservesCoequalizers_and_coproducts.{w} P.ι
  exact P.isClosedUnderColimitsOfShape_of_preservesColimitsOfShape_ι J

/-- When colimits of shape `J` exist, a property closed under isomorphisms is closed under colimits
of shape `J` exactly when the chosen colimit of every diagram of objects with the property has
it. -/
lemma isClosedUnderColimitsOfShape_iff_forall_prop_colimit (P : ObjectProperty C)
    [P.IsClosedUnderIsomorphisms] (J : Type*) [Category* J] [HasColimitsOfShape J C] :
    P.IsClosedUnderColimitsOfShape J ↔ ∀ F : J ⥤ C, (∀ j, P (F.obj j)) → P (colimit F) :=
  ⟨fun _ F hF ↦ P.prop_colimit F hF, fun h ↦ ⟨fun _ ⟨c⟩ ↦ P.prop_of_iso
    ((colimit.isColimit c.diag).coconePointUniqueUpToIso c.isColimit) (h _ c.prop_diag_obj)⟩⟩

/-- The colimit closure of `P` is contained in a property `Q` that is closed under isomorphisms and
under the same colimits if and only if `P` is contained in `Q`. -/
lemma colimitsClosure_le_iff {α : Type*} {J : α → Type*} [∀ a, Category* (J a)]
    {P Q : ObjectProperty C} [Q.IsClosedUnderIsomorphisms]
    [∀ a, Q.IsClosedUnderColimitsOfShape (J a)] : P.colimitsClosure J ≤ Q ↔ P ≤ Q :=
  ⟨(P.le_colimitsClosure J).trans, colimitsClosure_le⟩

end CategoryTheory.ObjectProperty

namespace CategoryTheory.Equivalence

open Limits

variable {C D : Type*} [Category* C] [Category* D]

/-- **Colimit closure along an equivalence.** For properties `P` of `C` and `Q` of `D` that
correspond under an equivalence `e : C ≌ D`, `P` is closed under colimits of shape `J` exactly
when `Q` is. This is `CategoryTheory.ObjectProperty.isClosedUnderColimitsOfShape_inverseImage_iff`,
stated for the chosen colimits. -/
lemma forall_prop_colimit_iff (e : C ≌ D) (J : Type*) [Category* J] [HasColimitsOfShape J C]
    [HasColimitsOfShape J D] {P : ObjectProperty C} {Q : ObjectProperty D}
    [Q.IsClosedUnderIsomorphisms] (hPQ : ∀ X, Q (e.functor.obj X) ↔ P X) :
    (∀ F : J ⥤ C, (∀ j, P (F.obj j)) → P (colimit F)) ↔
      ∀ G : J ⥤ D, (∀ j, Q (G.obj j)) → Q (colimit G) := by
  obtain rfl : P = Q.inverseImage e.functor := funext fun X ↦ (propext (hPQ X)).symm
  rw [← ObjectProperty.isClosedUnderColimitsOfShape_iff_forall_prop_colimit,
    ← ObjectProperty.isClosedUnderColimitsOfShape_iff_forall_prop_colimit,
    ObjectProperty.isClosedUnderColimitsOfShape_inverseImage_iff]

end CategoryTheory.Equivalence

namespace CategoryTheory.Functor

open Limits

universe w

variable {C D : Type*} [Category* C] [Category* D] (G : C ⥤ D)

/-- If `C` has the coproducts with index type `J` and `G` preserves them, then the essential image
of `G` is closed under these coproducts. -/
instance essImage_isClosedUnderColimitsOfShape_discrete (J : Type w)
    [HasColimitsOfShape (Discrete J) C] [PreservesColimitsOfShape (Discrete J) G] :
    G.essImage.IsClosedUnderColimitsOfShape (Discrete J) where
  colimitsOfShape_le := by
    rintro Y ⟨h⟩
    let X : J → C := fun j ↦ (h.prop_diag_obj ⟨j⟩).witness
    let e : Discrete.functor X ⋙ G ≅ h.diag :=
      Discrete.natIso fun j ↦ (h.prop_diag_obj j).getIso
    have hX := isColimitOfPreserves G (colimit.isColimit (Discrete.functor X))
    exact ⟨∐ X, ⟨hX.coconePointsIsoOfNatIso h.isColimit e⟩⟩

end CategoryTheory.Functor

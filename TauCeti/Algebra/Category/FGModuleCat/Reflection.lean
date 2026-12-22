/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FGModuleCat.Vertex
public import TauCeti.CategoryTheory.Comma.Reflection.Adjunction
public import TauCeti.CategoryTheory.Preadditive.Indecomposable
import TauCeti.CategoryTheory.Skeletal.Option
import Mathlib.Logic.Equiv.Option

/-!
# Reflection on all indecomposable classes

For additive adjoints `G ⊣ F` with `F` valued in finite-dimensional spaces over a division
ring, reflection pairs indecomposables away from the sink and source simples. Matching the
two remaining classes extends this to a bijection on all indecomposable classes. This
bijection preserves the number of classes even when it is infinite.

## Reference

P. Dowbor, C. M. Ringel and D. Simson, *Hereditary artinian rings of finite
representation type*, LNM 832 (1980), §1, pp. 233–234.
-/

public section

open CategoryTheory Limits Comma FGModuleCat

universe u

namespace CategoryTheory

namespace Equivalence

variable {C : Type*} [Category* C] [HasZeroMorphisms C] [HasBinaryBiproducts C]
  {D : Type*} [Category* D] [HasZeroMorphisms D] [HasBinaryBiproducts D] (e : C ≌ D)

/-- An equivalence identifies the isomorphism classes of indecomposable objects. -/
noncomputable def indecomposableSkeletonEquiv :
    Skeleton (ObjectProperty.FullSubcategory (Indecomposable (C := C))) ≃
      Skeleton (ObjectProperty.FullSubcategory (Indecomposable (C := D))) := by
  let P : ObjectProperty D := Indecomposable
  letI : P.IsClosedUnderIsomorphisms := ⟨fun i hi ↦ Indecomposable.of_iso hi i⟩
  exact (e.congrFullSubcategory (Q := P) (P := Indecomposable)
    (funext fun X ↦ propext (e.indecomposable_functor_obj_iff X))).skeletonIsoCat.objEquiv

/-- Forward transport on representatives is induced by the functor. -/
@[simp]
theorem indecomposableSkeletonEquiv_toSkeleton {X : C} (hX : Indecomposable X) :
    e.indecomposableSkeletonEquiv (toSkeleton ⟨X, hX⟩) =
      toSkeleton ⟨_, e.indecomposable_functor_obj hX⟩ := by
  unfold indecomposableSkeletonEquiv
  rw [IsoCat.objEquiv_apply]
  exact Functor.mapSkeleton_obj_toSkeleton _ _

/-- Backward transport on representatives is induced by the inverse functor. -/
@[simp]
theorem indecomposableSkeletonEquiv_symm_toSkeleton {Y : D} (hY : Indecomposable Y) :
    e.indecomposableSkeletonEquiv.symm (toSkeleton ⟨Y, hY⟩) =
      toSkeleton ⟨_, e.symm.indecomposable_functor_obj hY⟩ := by
  rw [Equiv.symm_apply_eq, indecomposableSkeletonEquiv_toSkeleton]
  exact congr_toSkeleton_of_iso (ObjectProperty.isoMk _ (e.counitIso.app Y).symm)

end Equivalence

namespace Adjunction

variable {A : Type*} [Category* A] [Preadditive A] [HasBinaryProducts A] [HasZeroObject A]
    {E : Type u} [DivisionRing E] {F : A ⥤ FGModuleCat.{u} E} {G : FGModuleCat.{u} E ⥤ A}
    [F.Additive] [G.Additive] (adj : G ⊣ F)

open CategoryTheory.MorphismProperty (epimorphisms monomorphisms)

private noncomputable def sinkClasses (F : A ⥤ FGModuleCat.{u} E) [F.Additive] :=
  ObjectProperty.optionSkeletonEquiv
    (MorphismProperty.commaObj F (𝟭 _) (epimorphisms _)) Indecomposable
    ⟨_, indecomposable_atSink⟩ (fun X ↦ FGModuleCat.epi_iff_not_iso_atSink F X.property)

private noncomputable def sourceClasses :=
  ObjectProperty.optionSkeletonEquiv
    ((MorphismProperty.commaObj (𝟭 _) F (monomorphisms _)).inverseImage
      adj.commaEquivalence.inverse) Indecomposable
    ⟨_, adj.commaEquivalence.indecomposable_functor_obj indecomposable_atSource⟩
    (fun Y ↦ adj.mono_transpose_iff_not_iso_atSource Y.property)

/-- The bijection on indecomposable classes obtained by pairing the exceptional simples
and reflecting the other classes. -/
noncomputable def indecomposableSkeletonEquiv :
    Skeleton (ObjectProperty.FullSubcategory (Indecomposable (C := Comma F (𝟭 _)))) ≃
      Skeleton (ObjectProperty.FullSubcategory (Indecomposable (C := Comma G (𝟭 _)))) :=
  (sinkClasses F).symm.trans
    ((Equiv.optionCongr adj.indecomposableCommaReflectionEquivalence.skeletonIsoCat.objEquiv).trans
      adj.sourceClasses)

/-- The sink simple is paired with the transposed source simple. -/
@[simp]
theorem indecomposableSkeletonEquiv_atSink :
    adj.indecomposableSkeletonEquiv (toSkeleton ⟨_, indecomposable_atSink⟩) =
      toSkeleton ⟨_, adj.commaEquivalence.indecomposable_functor_obj indecomposable_atSource⟩ := by
  unfold indecomposableSkeletonEquiv
  simp only [Equiv.trans_apply]
  rw [show (sinkClasses F).symm (toSkeleton ⟨_, indecomposable_atSink⟩) = none from
    ObjectProperty.optionSkeletonEquiv_symm_toSkeleton_self _ _ _ _]
  rw [Equiv.optionCongr_apply, Option.map_none]
  apply ObjectProperty.optionSkeletonEquiv_none

/-- On an epic structure map the bijection acts by sink reflection. -/
@[simp]
theorem indecomposableSkeletonEquiv_toSkeleton_of_epi {X : Comma F (𝟭 _)} (hX : Indecomposable X)
    [Epi X.hom] :
    adj.indecomposableSkeletonEquiv (toSkeleton ⟨X, hX⟩) =
      toSkeleton ⟨_, adj.indecomposable_commaSinkReflection_obj_of_epi hX⟩ := by
  let P := MorphismProperty.commaObj F (𝟭 _) (epimorphisms _)
  let X' : ObjectProperty.FullSubcategory (fun Y : P.FullSubcategory ↦ Indecomposable Y.obj) :=
    ⟨⟨X, (MorphismProperty.commaObj_iff _ _ _).mpr
      (MorphismProperty.epimorphisms.infer_property _)⟩, hX⟩
  unfold indecomposableSkeletonEquiv
  simp only [Equiv.trans_apply]
  rw [show (sinkClasses F).symm (toSkeleton ⟨X, hX⟩) = some (toSkeleton X') from
    ObjectProperty.optionSkeletonEquiv_symm_toSkeleton P Indecomposable _ _ ⟨X, hX⟩ X'.obj.property]
  rw [Equiv.optionCongr_apply, Option.map_some, IsoCat.objEquiv_apply,
    indecomposableCommaReflectionEquivalence_skeletonIsoCat_functor_obj_toSkeleton]
  apply ObjectProperty.optionSkeletonEquiv_some

/-- The inverse sends the transposed source simple to the sink simple. -/
@[simp]
theorem indecomposableSkeletonEquiv_symm_atSource :
    adj.indecomposableSkeletonEquiv.symm
        (toSkeleton ⟨_, adj.commaEquivalence.indecomposable_functor_obj indecomposable_atSource⟩) =
      toSkeleton ⟨_, indecomposable_atSink⟩ :=
  adj.indecomposableSkeletonEquiv.symm_apply_eq.mpr adj.indecomposableSkeletonEquiv_atSink.symm

/-- On a monic transpose the inverse acts by source reflection. -/
@[simp]
theorem indecomposableSkeletonEquiv_symm_toSkeleton_of_mono
    {Y : Comma G (𝟭 _)} (hY : Indecomposable Y)
    [Mono (adj.commaEquivalence.inverse.obj Y).hom] :
    adj.indecomposableSkeletonEquiv.symm (toSkeleton ⟨Y, hY⟩) =
      toSkeleton ⟨_, adj.indecomposable_commaSourceReflection_obj_of_mono hY⟩ := by
  rw [Equiv.symm_apply_eq, indecomposableSkeletonEquiv_toSkeleton_of_epi]
  let Q := (MorphismProperty.commaObj (𝟭 _) F (monomorphisms _)).inverseImage
    adj.commaEquivalence.inverse
  let Y' : Q.FullSubcategory := ⟨Y, (ObjectProperty.prop_inverseImage_iff _ _ _).mpr
    ((MorphismProperty.commaObj_iff _ _ _).mpr
      (MorphismProperty.monomorphisms.infer_property _))⟩
  have i := Q.ι.mapIso (adj.commaReflectionEquivalence.counitIso.app Y')
  simp only [ObjectProperty.ι_obj, Functor.comp_obj, commaReflectionEquivalence_functor_obj_obj,
    commaReflectionEquivalence_inverse_obj_obj] at i
  exact (ObjectProperty.toSkeleton_eq_toSkeleton_iff_nonempty_iso Indecomposable _ _).mpr
    ⟨i.symm⟩

end Adjunction

end CategoryTheory

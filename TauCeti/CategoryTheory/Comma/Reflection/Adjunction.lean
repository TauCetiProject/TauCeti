/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.Equivalence
public import TauCeti.CategoryTheory.Comma.Adjunction
public import TauCeti.CategoryTheory.Comma.Reflection.Indecomposable
public import TauCeti.CategoryTheory.Skeletal
import TauCeti.CategoryTheory.Preadditive.Indecomposable

/-!
# Reflection with a change of functor

Compose the kernel and cokernel functors of `Comma.cokernelKernelAdjunction`
with the equivalence transposing the structure map across a second adjunction.
This presents both sides as arrows out of a functor. The unit and counit
are invertible at normal monomorphisms and normal epimorphisms respectively.

## Reference

P. Dowbor, C. M. Ringel and D. Simson, *Hereditary artinian rings of finite
representation type*, LNM 832 (1980), §1, pp. 233–234.
-/

public section

open CategoryTheory Limits Comma

namespace CategoryTheory.Adjunction

section

variable {A B : Type*} [Category* A] [Category* B] {G : B ⥤ A} {F : A ⥤ B}
    [HasZeroMorphisms B] (adj : G ⊣ F)

/-- Reflect at the sink and express the kernel inclusion in adjoint coordinates. -/
noncomputable def sinkFunctor [HasKernels B] : Comma F (𝟭 B) ⥤ Comma G (𝟭 A) :=
  kernelFunctor F ⋙ adj.commaEquivalence.functor

/-- Transpose the structure map back and reflect at the source. -/
noncomputable def sourceFunctor [HasCokernels B] : Comma G (𝟭 A) ⥤ Comma F (𝟭 B) :=
  adj.commaEquivalence.inverse ⋙ cokernelFunctor F

/-- Sink reflection transposes the kernel inclusion. -/
theorem sinkFunctor_obj [HasKernels B] (X : Comma F (𝟭 B)) :
    adj.sinkFunctor.obj X = adj.commaEquivalence.functor.obj ((kernelFunctor F).obj X) :=
  (rfl)

/-- Source reflection takes the cokernel of the transposed arrow. -/
theorem sourceFunctor_obj [HasCokernels B] (Y : Comma G (𝟭 A)) :
    adj.sourceFunctor.obj Y = (cokernelFunctor F).obj (adj.commaEquivalence.inverse.obj Y) :=
  (rfl)

/-- The new source is the kernel of the old structure map. -/
@[simp]
theorem sinkFunctor_obj_left [HasKernels B] (X : Comma F (𝟭 B)) :
    (adj.sinkFunctor.obj X).left = kernel X.hom := by
  rw [sinkFunctor_obj, commaEquivalence_functor_obj_left, kernelFunctor_obj_left]

/-- The old source becomes the new sink. -/
@[simp]
theorem sinkFunctor_obj_right [HasKernels B] (X : Comma F (𝟭 B)) :
    (adj.sinkFunctor.obj X).right = X.left := by
  rw [sinkFunctor_obj, commaEquivalence_functor_obj_right, kernelFunctor_obj_right]

/-- The old sink becomes the new source. -/
@[simp]
theorem sourceFunctor_obj_left [HasCokernels B] (X : Comma G (𝟭 A)) :
    (adj.sourceFunctor.obj X).left = X.right := by
  rw [sourceFunctor_obj, cokernelFunctor_obj_left, commaEquivalence_inverse_obj_right]

/-- The new sink is the cokernel of the transposed structure map. -/
@[simp]
theorem sourceFunctor_obj_right [HasCokernels B] (X : Comma G (𝟭 A)) :
    (adj.sourceFunctor.obj X).right = cokernel (adj.homEquiv X.left X.right X.hom) := by
  rw [sourceFunctor_obj, commaEquivalence_inverse_obj, cokernelFunctor_obj_right]
  simp

/-- Sink reflection acts by the induced map of kernels on the left. -/
@[simp]
theorem sinkFunctor_map_left [HasKernels B] {X Y : Comma F (𝟭 B)} (f : X ⟶ Y) :
    (adj.sinkFunctor.map f).left =
      eqToHom (adj.sinkFunctor_obj_left X) ≫
        kernel.map X.hom Y.hom (F.map f.left) f.right f.w.symm ≫
        eqToHom (adj.sinkFunctor_obj_left Y).symm := by
  rw [conj_eqToHom_iff_heq', sinkFunctor, Functor.comp_map]
  exact (conj_eqToHom_iff_heq' ..).mp
    (adj.commaEquivalence_functor_map_left ((kernelFunctor F).map f))

/-- Sink reflection retains the old source component on the right. -/
@[simp]
theorem sinkFunctor_map_right [HasKernels B] {X Y : Comma F (𝟭 B)} (f : X ⟶ Y) :
    (adj.sinkFunctor.map f).right =
      eqToHom (adj.sinkFunctor_obj_right X) ≫ f.left ≫
        eqToHom (adj.sinkFunctor_obj_right Y).symm := by
  rw [conj_eqToHom_iff_heq', sinkFunctor, Functor.comp_map]
  exact (conj_eqToHom_iff_heq' ..).mp
    (adj.commaEquivalence_functor_map_right ((kernelFunctor F).map f))

/-- Source reflection retains the old sink component on the left. -/
@[simp]
theorem sourceFunctor_map_left [HasCokernels B] {X Y : Comma G (𝟭 A)} (f : X ⟶ Y) :
    (adj.sourceFunctor.map f).left =
      eqToHom (adj.sourceFunctor_obj_left X) ≫ f.right ≫
        eqToHom (adj.sourceFunctor_obj_left Y).symm := by
  rw [conj_eqToHom_iff_heq', sourceFunctor, Functor.comp_map, cokernelFunctor_map_left]
  exact (conj_eqToHom_iff_heq' ..).mp (adj.commaEquivalence_inverse_map_right f)

/-- Source reflection acts by the induced map of cokernels on the right. -/
@[simp]
theorem sourceFunctor_map_right [HasCokernels B] {X Y : Comma G (𝟭 A)} (f : X ⟶ Y) :
    (adj.sourceFunctor.map f).right =
      eqToHom (adj.sourceFunctor_obj_right X) ≫
        cokernel.map (adj.homEquiv X.left X.right X.hom) (adj.homEquiv Y.left Y.right Y.hom)
          f.left (F.map f.right) (adj.homEquiv_naturality_left_square _ _ _ _ f.w) ≫
        eqToHom (adj.sourceFunctor_obj_right Y).symm := by
  rw [conj_eqToHom_iff_heq', sourceFunctor, Functor.comp_map, cokernelFunctor_map_right]
  have hl := (conj_eqToHom_iff_heq' ..).mp (adj.commaEquivalence_inverse_map_left f)
  have hr := (conj_eqToHom_iff_heq' ..).mp (adj.commaEquivalence_inverse_map_right f)
  -- `congr!` uses `hl` and `hr` by assumption for the two component goals.
  -- On rewriting a transposed object,
  -- its structure map and both endpoints reduce by projection and the identity functor.
  congr! <;> rw [commaEquivalence_inverse_obj] <;> rfl

/-- Transposing the reflected arrow back gives the monic kernel inclusion. -/
instance mono_transpose_sinkFunctor_obj [HasKernels B] (X : Comma F (𝟭 B)) :
    Mono (adj.commaEquivalence.inverse.obj (adj.sinkFunctor.obj X)).hom := by
  rw [sinkFunctor_obj, commaEquivalence_functor_obj, commaEquivalence_inverse_obj]
  -- Identify the endpoints after applying the two identity functors.
  change Mono ((adj.homEquiv (kernel X.hom) X.left)
    ((adj.homEquiv _ _).symm (kernel.ι X.hom)))
  rw [Equiv.apply_symm_apply]
  infer_instance

/-- The arrow produced by source reflection is a cokernel projection. -/
instance epi_sourceFunctor_obj [HasCokernels B] (Y : Comma G (𝟭 A)) :
    Epi (adj.sourceFunctor.obj Y).hom := by
  rw [sourceFunctor_obj]
  -- The arrow of a cokernel object is the chosen cokernel projection.
  exact inferInstanceAs (Epi (cokernel.π (adj.commaEquivalence.inverse.obj Y).hom))

variable [HasKernels B] [HasCokernels B]

open CategoryTheory.MorphismProperty (epimorphisms monomorphisms)

variable [IsNormalEpiCategory B] [IsNormalMonoCategory B]

/-- Reflection restricts to an equivalence from epic arrows to arrows with monic transpose. -/
noncomputable def reflectionEquivalence :
    ((epimorphisms B).commaObj F (𝟭 B)).FullSubcategory ≌
      (((monomorphisms B).commaObj (𝟭 B) F).inverseImage
        adj.commaEquivalence.inverse).FullSubcategory := by
  let Q := (monomorphisms B).commaObj (𝟭 B) F
  refine (kernelCokernelEquivalence F).trans (adj.commaEquivalence.congrFullSubcategory ?_)
  exact funext fun X ↦ propext (Q.prop_iff_of_iso (adj.commaEquivalence.unitIso.app X)).symm

-- Each restriction uses a full-subcategory lift. Composing with the inclusion
-- forgets its property proof and recovers the original functor by definition.
/-- Forgetting the monic transpose condition gives sink reflection. -/
theorem reflectionEquivalence_functor_comp_ι :
    adj.reflectionEquivalence.functor ⋙
      (((monomorphisms B).commaObj (𝟭 B) F).inverseImage adj.commaEquivalence.inverse).ι =
    ((epimorphisms B).commaObj F (𝟭 B)).ι ⋙ adj.sinkFunctor :=
  (rfl)

/-- Forgetting the epimorphism condition gives source reflection. -/
theorem reflectionEquivalence_inverse_comp_ι :
    adj.reflectionEquivalence.inverse ⋙ ((epimorphisms B).commaObj F (𝟭 B)).ι =
    (((monomorphisms B).commaObj (𝟭 B) F).inverseImage adj.commaEquivalence.inverse).ι ⋙
      adj.sourceFunctor :=
  (rfl)

/-- Forgetting the property of the forward image recovers sink reflection. -/
@[simp]
theorem reflectionEquivalence_functor_obj_obj
    (X : ((epimorphisms B).commaObj F (𝟭 B)).FullSubcategory) :
    (adj.reflectionEquivalence.functor.obj X).obj = adj.sinkFunctor.obj X.obj :=
  Functor.congr_obj adj.reflectionEquivalence_functor_comp_ι X

/-- Forgetting the property of the inverse image recovers source reflection. -/
@[simp]
theorem reflectionEquivalence_inverse_obj_obj
    (Y : (((monomorphisms B).commaObj (𝟭 B) F).inverseImage
      adj.commaEquivalence.inverse).FullSubcategory) :
    (adj.reflectionEquivalence.inverse.obj Y).obj = adj.sourceFunctor.obj Y.obj :=
  Functor.congr_obj adj.reflectionEquivalence_inverse_comp_ι Y

/-- Two epic arrows are isomorphic exactly when their reflections are. -/
theorem nonempty_iso_sinkFunctor_obj_iff {X Y : Comma F (𝟭 _)}
    [hX : Epi X.hom] [hY : Epi Y.hom] :
    Nonempty (adj.sinkFunctor.obj X ≅ adj.sinkFunctor.obj Y) ↔ Nonempty (X ≅ Y) := by
  let P := (epimorphisms B).commaObj F (𝟭 B)
  let Q := ((monomorphisms B).commaObj (𝟭 B) F).inverseImage adj.commaEquivalence.inverse
  rw [← adj.reflectionEquivalence_functor_obj_obj ⟨X, hX⟩,
    ← adj.reflectionEquivalence_functor_obj_obj ⟨Y, hY⟩]
  let e := adj.reflectionEquivalence
  exact (Q.fullyFaithfulι.isoEquiv (X := e.functor.obj ⟨X, hX⟩)
    (Y := e.functor.obj ⟨Y, hY⟩)).nonempty_congr.symm.trans
      (e.fullyFaithfulFunctor.isoEquiv.nonempty_congr.symm.trans
        P.fullyFaithfulι.isoEquiv.nonempty_congr)

end

variable {A B : Type*} [Category* A] [Category* B] [Preadditive A] [Preadditive B]
    [HasBinaryProducts A] [HasBinaryProducts B] {G : B ⥤ A} {F : A ⥤ B}
    [F.Additive] [G.Additive] (adj : G ⊣ F)

/-- Sink reflection preserves indecomposability at epimorphisms when all are normal. -/
theorem indecomposable_sinkFunctor_obj [HasKernels B] [IsNormalEpiCategory B]
    {X : Comma F (𝟭 _)} (hX : Indecomposable X)
    [Epi X.hom] : Indecomposable (adj.sinkFunctor.obj X) := by
  let := normalEpiOfEpi X.hom
  exact adj.commaEquivalence.indecomposable_functor_obj (indecomposable_kernelFunctor_obj F X hX)

/-- Reflection at the source preserves indecomposability when the transpose is monic. -/
theorem indecomposable_sourceFunctor_obj [HasCokernels B] [IsNormalMonoCategory B]
    {Y : Comma G (𝟭 _)} (hY : Indecomposable Y)
    [Mono (adj.commaEquivalence.inverse.obj Y).hom] :
    Indecomposable (adj.sourceFunctor.obj Y) := by
  let := normalMonoOfMono (adj.commaEquivalence.inverse.obj Y).hom
  exact indecomposable_cokernelFunctor_obj F _
    (adj.commaEquivalence.symm.indecomposable_functor_obj hY)

variable [HasKernels B] [HasCokernels B] [IsNormalEpiCategory B] [IsNormalMonoCategory B]

open CategoryTheory.MorphismProperty (epimorphisms monomorphisms)

local notation "P" => CategoryTheory.MorphismProperty.commaObj F (𝟭 B) (epimorphisms B)
local notation "Q" => ObjectProperty.inverseImage
  (CategoryTheory.MorphismProperty.commaObj (𝟭 B) F (monomorphisms B))
  (Equivalence.inverse (commaEquivalence adj))

/-- Reflection restricts further to objects indecomposable in the ambient comma categories. -/
noncomputable def indecomposableReflectionEquivalence :
    ObjectProperty.FullSubcategory (fun X : (P).FullSubcategory ↦ Indecomposable X.obj) ≌
      ObjectProperty.FullSubcategory (fun Y : (Q).FullSubcategory ↦ Indecomposable Y.obj) := by
  letI : ObjectProperty.IsClosedUnderIsomorphisms
      (fun Y : (Q).FullSubcategory ↦ Indecomposable Y.obj) :=
    ⟨fun i h ↦ h.of_iso ((Q).ι.mapIso i)⟩
  refine adj.reflectionEquivalence.congrFullSubcategory (funext fun X ↦ propext ?_)
  have : Epi X.obj.hom := X.property
  -- Unfold the inverse image supplied by congrFullSubcategory. Both predicates are
  -- lambdas on the underlying objects, so evaluating them needs only beta reduction.
  change Indecomposable (adj.reflectionEquivalence.functor.obj X).obj ↔ Indecomposable X.obj
  rw [reflectionEquivalence_functor_obj_obj]
  refine ⟨fun h ↦ ?_, fun h ↦ adj.indecomposable_sinkFunctor_obj h⟩
  have e := (P).ι.mapIso (adj.reflectionEquivalence.unitIso.app X).symm
  simp only [ObjectProperty.ι_obj, Functor.comp_obj, reflectionEquivalence_inverse_obj_obj,
    reflectionEquivalence_functor_obj_obj] at e
  exact (adj.indecomposable_sourceFunctor_obj h).of_iso e

/-- The equivalence on indecomposables acts by sink reflection in the ambient category. -/
theorem indecomposableReflectionEquivalence_functor_comp_ι_comp_ι :
    adj.indecomposableReflectionEquivalence.functor ⋙
      ObjectProperty.ι (fun Y : (Q).FullSubcategory ↦ Indecomposable Y.obj) ⋙ (Q).ι =
    ObjectProperty.ι (fun X : (P).FullSubcategory ↦ Indecomposable X.obj) ⋙
      (P).ι ⋙ adj.sinkFunctor :=
  (rfl)

/-- The inverse equivalence on indecomposables acts by source reflection. -/
theorem indecomposableReflectionEquivalence_inverse_comp_ι_comp_ι :
    adj.indecomposableReflectionEquivalence.inverse ⋙
      ObjectProperty.ι (fun X : (P).FullSubcategory ↦ Indecomposable X.obj) ⋙ (P).ι =
    ObjectProperty.ι (fun Y : (Q).FullSubcategory ↦ Indecomposable Y.obj) ⋙
      (Q).ι ⋙ adj.sourceFunctor :=
  (rfl)

/-- Reflection bijects indecomposable classes with epic structure map and
indecomposable classes with monic transpose. For division rings this removes
the old sink simple and the new source simple respectively. -/
noncomputable def reflectionEquiv :
    Skeleton (ObjectProperty.FullSubcategory
      fun X : (P).FullSubcategory ↦ Indecomposable X.obj) ≃
    Skeleton (ObjectProperty.FullSubcategory
      fun Y : (Q).FullSubcategory ↦ Indecomposable Y.obj) :=
  adj.indecomposableReflectionEquivalence.skeletonIsoCat.objEquiv

/-- On representatives the class bijection is induced by kernel reflection. -/
@[simp] theorem reflectionEquiv_apply
    (X : ObjectProperty.FullSubcategory fun X : (P).FullSubcategory ↦ Indecomposable X.obj) :
    adj.reflectionEquiv (toSkeleton X) =
      toSkeleton ⟨⟨adj.sinkFunctor.obj X.obj.obj, adj.mono_transpose_sinkFunctor_obj X.obj.obj⟩,
        by
          have : Epi X.obj.obj.hom := X.obj.property
          exact adj.indecomposable_sinkFunctor_obj X.property⟩ :=
  -- Each inclusion forgets a property proof, so the two nested lifts have
  -- precisely the displayed sink reflection as their underlying object.
  adj.indecomposableReflectionEquivalence.functor.mapSkeleton_obj_toSkeleton X

/-- On representatives the inverse class bijection is induced by cokernel reflection. -/
@[simp] theorem reflectionEquiv_symm_apply
    (Y : ObjectProperty.FullSubcategory fun Y : (Q).FullSubcategory ↦ Indecomposable Y.obj) :
    adj.reflectionEquiv.symm (toSkeleton Y) =
      toSkeleton ⟨⟨adj.sourceFunctor.obj Y.obj.obj, adj.epi_sourceFunctor_obj Y.obj.obj⟩,
        by
          have : Mono (adj.commaEquivalence.inverse.obj Y.obj.obj).hom := Y.obj.property
          exact adj.indecomposable_sourceFunctor_obj Y.property⟩ := by
  rw [Equiv.symm_apply_eq]
  rw [reflectionEquiv_apply]
  -- The restricted counit forgets to the counit on the underlying source
  -- reflection, since both full-subcategory lifts preserve the objects.
  exact congr_toSkeleton_of_iso (adj.indecomposableReflectionEquivalence.counitIso.app Y).symm

end CategoryTheory.Adjunction

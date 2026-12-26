/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.Equivalence
public import TauCeti.CategoryTheory.Comma.Adjunction.Preadditive
public import TauCeti.CategoryTheory.Comma.Reflection.Indecomposable
public import TauCeti.CategoryTheory.Skeletal
import TauCeti.CategoryTheory.Preadditive.Indecomposable

/-!
# Reflection with a change of functor

Compose the kernel and cokernel functors of `Comma.cokernelKernelAdjunction`
with the equivalence transposing the structure map across a second adjunction.
Suppose the target of the original functor has kernels and cokernels and every
monomorphism and epimorphism there is normal. Reflection then gives an equivalence
between objects with epic structure map and objects whose structure map has monic
transpose.

For additive adjoints between preadditive categories with binary products, this
equivalence restricts to indecomposables and induces a bijection of their isomorphism
classes. The division-ring specialization is in
`TauCeti.Algebra.Category.FGModuleCat.Vertex`.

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
noncomputable def commaSinkReflection [HasKernels B] : Comma F (𝟭 B) ⥤ Comma G (𝟭 A) :=
  kernelFunctor F ⋙ adj.commaEquivalence.functor

/-- Transpose the structure map back and reflect at the source. -/
noncomputable def commaSourceReflection [HasCokernels B] : Comma G (𝟭 A) ⥤ Comma F (𝟭 B) :=
  adj.commaEquivalence.inverse ⋙ cokernelFunctor F

-- The functor bodies are opaque to importing modules. These equations let the Hom
-- bijections use composition without exposing either implementation.
/-- Sink reflection factors through kernel reflection and transposition. -/
theorem commaSinkReflection_def [HasKernels B] :
    adj.commaSinkReflection = kernelFunctor F ⋙ adj.commaEquivalence.functor :=
  (rfl)

/-- Source reflection factors through transposition and cokernel reflection. -/
theorem commaSourceReflection_def [HasCokernels B] :
    adj.commaSourceReflection = adj.commaEquivalence.inverse ⋙ cokernelFunctor F :=
  (rfl)

/-- Sink reflection transposes the kernel inclusion. -/
theorem commaSinkReflection_obj [HasKernels B] (X : Comma F (𝟭 B)) :
    adj.commaSinkReflection.obj X = adj.commaEquivalence.functor.obj ((kernelFunctor F).obj X) :=
  (rfl)

/-- Source reflection takes the cokernel of the transposed arrow. -/
theorem commaSourceReflection_obj [HasCokernels B] (Y : Comma G (𝟭 A)) :
    adj.commaSourceReflection.obj Y =
      (cokernelFunctor F).obj (adj.commaEquivalence.inverse.obj Y) :=
  (rfl)

/-- The new source is the kernel of the old structure map. -/
@[simp]
theorem commaSinkReflection_obj_left [HasKernels B] (X : Comma F (𝟭 B)) :
    (adj.commaSinkReflection.obj X).left = kernel X.hom := by
  rw [commaSinkReflection_obj, commaEquivalence_functor_obj_left, kernelFunctor_obj_left]

/-- The old source becomes the new sink. -/
@[simp]
theorem commaSinkReflection_obj_right [HasKernels B] (X : Comma F (𝟭 B)) :
    (adj.commaSinkReflection.obj X).right = X.left := by
  rw [commaSinkReflection_obj, commaEquivalence_functor_obj_right, kernelFunctor_obj_right]

/-- The arrow of a sink reflection is adjoint to the kernel inclusion. -/
@[simp]
theorem commaSinkReflection_obj_hom [HasKernels B] (X : Comma F (𝟭 B)) :
    (adj.commaSinkReflection.obj X).hom =
      eqToHom (congrArg G.obj (adj.commaSinkReflection_obj_left X)) ≫
        (adj.homEquiv (kernel X.hom) X.left).symm (kernel.ι X.hom) ≫
        eqToHom (adj.commaSinkReflection_obj_right X).symm := by
  rw [conj_eqToHom_iff_heq', commaSinkReflection_obj]
  exact (conj_eqToHom_iff_heq' ..).mp
    (adj.commaEquivalence_functor_obj_hom ((kernelFunctor F).obj X))

/-- The old sink becomes the new source. -/
@[simp]
theorem commaSourceReflection_obj_left [HasCokernels B] (X : Comma G (𝟭 A)) :
    (adj.commaSourceReflection.obj X).left = X.right := by
  rw [commaSourceReflection_obj, cokernelFunctor_obj_left, commaEquivalence_inverse_obj_right]

/-- The new sink is the cokernel of the transposed structure map. -/
@[simp]
theorem commaSourceReflection_obj_right [HasCokernels B] (X : Comma G (𝟭 A)) :
    (adj.commaSourceReflection.obj X).right = cokernel (adj.homEquiv X.left X.right X.hom) := by
  rw [commaSourceReflection_obj, cokernelFunctor_obj_right, commaEquivalence_inverse_obj]
  -- Projecting the arrow from the explicit comma triple gives the transpose by definition.
  rfl

/-- The arrow of a source reflection is the cokernel projection of the transpose. -/
@[simp]
theorem commaSourceReflection_obj_hom [HasCokernels B] (X : Comma G (𝟭 A)) :
    (adj.commaSourceReflection.obj X).hom =
      eqToHom (congrArg F.obj (adj.commaSourceReflection_obj_left X)) ≫
        cokernel.π (adj.homEquiv X.left X.right X.hom) ≫
        eqToHom (adj.commaSourceReflection_obj_right X).symm := by
  rw [conj_eqToHom_iff_heq', commaSourceReflection_obj, cokernelFunctor_obj_hom,
    commaEquivalence_inverse_obj]
  -- The triple has the transpose as its third field, so the two cokernel projections
  -- in the heterogeneous equality coincide without endpoint transports.
  rfl

/-- Transposing the reflected arrow back gives the monic kernel inclusion. -/
instance mono_transpose_commaSinkReflection_obj [HasKernels B] (X : Comma F (𝟭 B)) :
    Mono (adj.commaEquivalence.inverse.obj (adj.commaSinkReflection.obj X)).hom := by
  rw [commaSinkReflection_obj]
  exact (((MorphismProperty.monomorphisms B).commaObj (𝟭 B) F).prop_iff_of_iso
    (adj.commaEquivalence.unitIso.app ((kernelFunctor F).obj X))).mp
      (mono_kernelFunctor_obj_hom F X)

/-- The arrow produced by source reflection is a cokernel projection. -/
instance epi_commaSourceReflection_obj [HasCokernels B] (Y : Comma G (𝟭 A)) :
    Epi (adj.commaSourceReflection.obj Y).hom := by
  rw [commaSourceReflection_obj]
  exact epi_cokernelFunctor_obj_hom F _

/-- Sink reflection acts by the induced map of kernels on the left. -/
@[simp]
theorem commaSinkReflection_map_left [HasKernels B] {X Y : Comma F (𝟭 B)} (f : X ⟶ Y) :
    (adj.commaSinkReflection.map f).left =
      eqToHom (adj.commaSinkReflection_obj_left X) ≫
        kernel.map X.hom Y.hom (F.map f.left) f.right f.w.symm ≫
        eqToHom (adj.commaSinkReflection_obj_left Y).symm := by
  rw [conj_eqToHom_iff_heq', commaSinkReflection, Functor.comp_map]
  exact (conj_eqToHom_iff_heq' ..).mp
    (adj.commaEquivalence_functor_map_left ((kernelFunctor F).map f))

/-- Sink reflection retains the old source component on the right. -/
@[simp]
theorem commaSinkReflection_map_right [HasKernels B] {X Y : Comma F (𝟭 B)} (f : X ⟶ Y) :
    (adj.commaSinkReflection.map f).right =
      eqToHom (adj.commaSinkReflection_obj_right X) ≫ f.left ≫
        eqToHom (adj.commaSinkReflection_obj_right Y).symm := by
  rw [conj_eqToHom_iff_heq', commaSinkReflection, Functor.comp_map]
  exact (conj_eqToHom_iff_heq' ..).mp
    (adj.commaEquivalence_functor_map_right ((kernelFunctor F).map f))

/-- Source reflection retains the old sink component on the left. -/
@[simp]
theorem commaSourceReflection_map_left [HasCokernels B] {X Y : Comma G (𝟭 A)} (f : X ⟶ Y) :
    (adj.commaSourceReflection.map f).left =
      eqToHom (adj.commaSourceReflection_obj_left X) ≫ f.right ≫
        eqToHom (adj.commaSourceReflection_obj_left Y).symm := by
  rw [conj_eqToHom_iff_heq', commaSourceReflection, Functor.comp_map, cokernelFunctor_map_left]
  exact (conj_eqToHom_iff_heq' ..).mp (adj.commaEquivalence_inverse_map_right f)

/-- Source reflection acts by the induced map of cokernels on the right. -/
@[simp]
theorem commaSourceReflection_map_right [HasCokernels B] {X Y : Comma G (𝟭 A)} (f : X ⟶ Y) :
    (adj.commaSourceReflection.map f).right =
      eqToHom (adj.commaSourceReflection_obj_right X) ≫
        cokernel.map (adj.homEquiv X.left X.right X.hom) (adj.homEquiv Y.left Y.right Y.hom)
          f.left (F.map f.right) (adj.homEquiv_naturality_left_square _ _ _ _ f.w) ≫
        eqToHom (adj.commaSourceReflection_obj_right Y).symm := by
  -- The reflected square determines its right component since the projection is epic.
  apply (cancel_epi (adj.commaSourceReflection.obj X).hom).mp
  refine (adj.commaSourceReflection.map f).w.symm.trans ?_
  simp [eqToHom_map]

variable [HasKernels B] [HasCokernels B]

open CategoryTheory.MorphismProperty (epimorphisms monomorphisms)

/-- Two normal epimorphisms are isomorphic as comma objects exactly when their
sink reflections are isomorphic. -/
theorem nonempty_iso_commaSinkReflection_obj_iff {X Y : Comma F (𝟭 _)}
    [NormalEpi X.hom] [NormalEpi Y.hom] :
    Nonempty (adj.commaSinkReflection.obj X ≅ adj.commaSinkReflection.obj Y) ↔
      Nonempty (X ≅ Y) := by
  rw [commaSinkReflection_obj, commaSinkReflection_obj,
    ← adj.commaEquivalence.fullyFaithfulFunctor.isoEquiv.nonempty_congr]
  constructor
  · rintro ⟨e⟩
    exact ⟨(asIso ((cokernelKernelAdjunction F).counit.app X)).symm ≪≫
      (cokernelFunctor F).mapIso e ≪≫ asIso ((cokernelKernelAdjunction F).counit.app Y)⟩
  · exact Nonempty.map (kernelFunctor F).mapIso

variable [IsNormalEpiCategory B] [IsNormalMonoCategory B]

/-- Reflection restricts to an equivalence from epic arrows to arrows with monic transpose. -/
noncomputable def commaReflectionEquivalence :
    ((epimorphisms B).commaObj F (𝟭 B)).FullSubcategory ≌
      (((monomorphisms B).commaObj (𝟭 B) F).inverseImage
        adj.commaEquivalence.inverse).FullSubcategory := by
  let Q := (monomorphisms B).commaObj (𝟭 B) F
  refine (kernelCokernelEquivalence F).trans (adj.commaEquivalence.congrFullSubcategory ?_)
  exact funext fun X ↦ propext (Q.prop_iff_of_iso (adj.commaEquivalence.unitIso.app X)).symm

-- Each restriction uses a full-subcategory lift. Composing with the inclusion
-- forgets its property proof and recovers the original functor by definition.
/-- Forgetting the monic transpose condition gives sink reflection. -/
theorem commaReflectionEquivalence_functor_comp_ι :
    adj.commaReflectionEquivalence.functor ⋙
      (((monomorphisms B).commaObj (𝟭 B) F).inverseImage adj.commaEquivalence.inverse).ι =
    ((epimorphisms B).commaObj F (𝟭 B)).ι ⋙ adj.commaSinkReflection :=
  (rfl)

/-- Forgetting the epimorphism condition gives source reflection. -/
theorem commaReflectionEquivalence_inverse_comp_ι :
    adj.commaReflectionEquivalence.inverse ⋙ ((epimorphisms B).commaObj F (𝟭 B)).ι =
    (((monomorphisms B).commaObj (𝟭 B) F).inverseImage adj.commaEquivalence.inverse).ι ⋙
      adj.commaSourceReflection :=
  (rfl)

/-- Forgetting the property of the forward image recovers sink reflection. -/
@[simp]
theorem commaReflectionEquivalence_functor_obj_obj
    (X : ((epimorphisms B).commaObj F (𝟭 B)).FullSubcategory) :
    (adj.commaReflectionEquivalence.functor.obj X).obj = adj.commaSinkReflection.obj X.obj :=
  Functor.congr_obj adj.commaReflectionEquivalence_functor_comp_ι X

/-- Forgetting the property of the inverse image recovers source reflection. -/
@[simp]
theorem commaReflectionEquivalence_inverse_obj_obj
    (Y : (((monomorphisms B).commaObj (𝟭 B) F).inverseImage
      adj.commaEquivalence.inverse).FullSubcategory) :
    (adj.commaReflectionEquivalence.inverse.obj Y).obj = adj.commaSourceReflection.obj Y.obj :=
  Functor.congr_obj adj.commaReflectionEquivalence_inverse_comp_ι Y

end

variable {A B : Type*} [Category* A] [Category* B] [Preadditive A] [Preadditive B]
    [HasBinaryProducts A] [HasBinaryProducts B] {G : B ⥤ A} {F : A ⥤ B}
    [F.Additive] [G.Additive] (adj : G ⊣ F)

/-- Sink reflection across additive adjoints is additive. -/
instance commaSinkReflection_additive [HasKernels B] : adj.commaSinkReflection.Additive := by
  rw [commaSinkReflection]
  infer_instance

/-- Source reflection across additive adjoints is additive. -/
instance commaSourceReflection_additive [HasCokernels B] : adj.commaSourceReflection.Additive := by
  rw [commaSourceReflection]
  infer_instance

/-- Sink reflection preserves indecomposability at normal epimorphisms. -/
theorem indecomposable_commaSinkReflection_obj [HasKernels B]
    {X : Comma F (𝟭 _)} (hX : Indecomposable X)
    [NormalEpi X.hom] : Indecomposable (adj.commaSinkReflection.obj X) :=
  adj.commaEquivalence.indecomposable_functor_obj (indecomposable_kernelFunctor_obj F X hX)

/-- Reflection at the source preserves indecomposability at a normal monic transpose. -/
theorem indecomposable_commaSourceReflection_obj [HasCokernels B]
    {Y : Comma G (𝟭 _)} (hY : Indecomposable Y)
    [NormalMono (adj.commaEquivalence.inverse.obj Y).hom] :
    Indecomposable (adj.commaSourceReflection.obj Y) :=
  indecomposable_cokernelFunctor_obj F _
    (adj.commaEquivalence.symm.indecomposable_functor_obj hY)

/-- When all epimorphisms are normal, sink reflection preserves indecomposability
at any epic structure map. -/
theorem indecomposable_commaSinkReflection_obj_of_epi [HasKernels B] [IsNormalEpiCategory B]
    {X : Comma F (𝟭 _)} (hX : Indecomposable X) [Epi X.hom] :
    Indecomposable (adj.commaSinkReflection.obj X) := by
  let := normalEpiOfEpi X.hom
  exact adj.indecomposable_commaSinkReflection_obj hX

/-- When all monomorphisms are normal, source reflection preserves indecomposability
at any monic transpose. -/
theorem indecomposable_commaSourceReflection_obj_of_mono [HasCokernels B] [IsNormalMonoCategory B]
    {Y : Comma G (𝟭 _)} (hY : Indecomposable Y)
    [Mono (adj.commaEquivalence.inverse.obj Y).hom] :
    Indecomposable (adj.commaSourceReflection.obj Y) := by
  let := normalMonoOfMono (adj.commaEquivalence.inverse.obj Y).hom
  exact adj.indecomposable_commaSourceReflection_obj hY

variable [HasKernels B] [HasCokernels B] [IsNormalEpiCategory B] [IsNormalMonoCategory B]

open CategoryTheory.MorphismProperty (epimorphisms monomorphisms)

local notation "P" => CategoryTheory.MorphismProperty.commaObj F (𝟭 B) (epimorphisms B)
local notation "Q" => ObjectProperty.inverseImage
  (CategoryTheory.MorphismProperty.commaObj (𝟭 B) F (monomorphisms B))
  (Equivalence.inverse (commaEquivalence adj))

/-- Reflection restricts further to objects indecomposable in the ambient comma categories. -/
noncomputable def indecomposableCommaReflectionEquivalence :
    ObjectProperty.FullSubcategory (fun X : (P).FullSubcategory ↦ Indecomposable X.obj) ≌
      ObjectProperty.FullSubcategory (fun Y : (Q).FullSubcategory ↦ Indecomposable Y.obj) := by
  letI : ObjectProperty.IsClosedUnderIsomorphisms
      (fun Y : (Q).FullSubcategory ↦ Indecomposable Y.obj) :=
    ⟨fun i h ↦ h.of_iso ((Q).ι.mapIso i)⟩
  refine adj.commaReflectionEquivalence.congrFullSubcategory (funext fun X ↦ propext ?_)
  have : Epi X.obj.hom := X.property
  -- Unfold the inverse image supplied by congrFullSubcategory. Both predicates are
  -- lambdas on the underlying objects, so evaluating them needs only beta reduction.
  change Indecomposable (adj.commaReflectionEquivalence.functor.obj X).obj ↔ Indecomposable X.obj
  rw [commaReflectionEquivalence_functor_obj_obj]
  refine ⟨fun h ↦ ?_, fun h ↦ adj.indecomposable_commaSinkReflection_obj_of_epi h⟩
  have e := (P).ι.mapIso (adj.commaReflectionEquivalence.unitIso.app X).symm
  simp only [ObjectProperty.ι_obj, Functor.comp_obj, commaReflectionEquivalence_inverse_obj_obj,
    commaReflectionEquivalence_functor_obj_obj] at e
  exact (adj.indecomposable_commaSourceReflection_obj_of_mono h).of_iso e

/-- The equivalence on indecomposables acts by sink reflection in the ambient category. -/
theorem indecomposableCommaReflectionEquivalence_functor_comp_ι_comp_ι :
    adj.indecomposableCommaReflectionEquivalence.functor ⋙
      ObjectProperty.ι (fun Y : (Q).FullSubcategory ↦ Indecomposable Y.obj) ⋙ (Q).ι =
    ObjectProperty.ι (fun X : (P).FullSubcategory ↦ Indecomposable X.obj) ⋙
      (P).ι ⋙ adj.commaSinkReflection :=
  (rfl)

/-- The inverse equivalence on indecomposables acts by source reflection. -/
theorem indecomposableCommaReflectionEquivalence_inverse_comp_ι_comp_ι :
    adj.indecomposableCommaReflectionEquivalence.inverse ⋙
      ObjectProperty.ι (fun X : (P).FullSubcategory ↦ Indecomposable X.obj) ⋙ (P).ι =
    ObjectProperty.ι (fun Y : (Q).FullSubcategory ↦ Indecomposable Y.obj) ⋙
      (Q).ι ⋙ adj.commaSourceReflection :=
  (rfl)

/-- On representatives the class bijection is induced by kernel reflection. -/
@[simp] theorem indecomposableCommaReflectionEquivalence_skeletonIsoCat_functor_obj_toSkeleton
    (X : ObjectProperty.FullSubcategory fun X : (P).FullSubcategory ↦ Indecomposable X.obj) :
    adj.indecomposableCommaReflectionEquivalence.skeletonIsoCat.functor.obj (toSkeleton X) =
      toSkeleton ⟨⟨adj.commaSinkReflection.obj X.obj.obj,
        adj.mono_transpose_commaSinkReflection_obj X.obj.obj⟩,
        by
          have : Epi X.obj.obj.hom := X.obj.property
          exact adj.indecomposable_commaSinkReflection_obj_of_epi X.property⟩ :=
  -- Each inclusion forgets a property proof, so the two nested lifts have
  -- precisely the displayed sink reflection as their underlying object.
  adj.indecomposableCommaReflectionEquivalence.functor.mapSkeleton_obj_toSkeleton X

/-- On representatives the inverse class bijection is induced by cokernel reflection. -/
@[simp] theorem indecomposableCommaReflectionEquivalence_skeletonIsoCat_inverse_obj_toSkeleton
    (Y : ObjectProperty.FullSubcategory fun Y : (Q).FullSubcategory ↦ Indecomposable Y.obj) :
    adj.indecomposableCommaReflectionEquivalence.skeletonIsoCat.inverse.obj (toSkeleton Y) =
      toSkeleton ⟨⟨adj.commaSourceReflection.obj Y.obj.obj,
        adj.epi_commaSourceReflection_obj Y.obj.obj⟩,
        by
          have : Mono (adj.commaEquivalence.inverse.obj Y.obj.obj).hom := Y.obj.property
          exact adj.indecomposable_commaSourceReflection_obj_of_mono Y.property⟩ := by
  rw [← IsoCat.objEquiv_symm_apply, Equiv.symm_apply_eq, IsoCat.objEquiv_apply]
  rw [indecomposableCommaReflectionEquivalence_skeletonIsoCat_functor_obj_toSkeleton]
  -- The restricted counit forgets to the counit on the underlying source
  -- reflection, since both full-subcategory lifts preserve the objects.
  exact congr_toSkeleton_of_iso (adj.indecomposableCommaReflectionEquivalence.counitIso.app Y).symm

end CategoryTheory.Adjunction

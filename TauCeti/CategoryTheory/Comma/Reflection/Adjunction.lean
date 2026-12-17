/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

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
@[expose, simps! obj_left obj_right obj_hom map_left map_right]
noncomputable def sinkFunctor [HasKernels B] : Comma F (𝟭 B) ⥤ Comma G (𝟭 A) :=
  kernelFunctor F ⋙ adj.commaEquivalence.functor

/-- Transpose the structure map back and reflect at the source. -/
@[expose, simps! obj_left obj_right obj_hom map_left map_right]
noncomputable def sourceFunctor [HasCokernels B] : Comma G (𝟭 A) ⥤ Comma F (𝟭 B) :=
  adj.commaEquivalence.inverse ⋙ cokernelFunctor F

/-- Transposing the reflected arrow back gives the monic kernel inclusion. -/
instance mono_transpose_sinkFunctor_obj [HasKernels B] (X : Comma F (𝟭 B)) :
    Mono (adj.commaEquivalence.inverse.obj (adj.sinkFunctor.obj X)).hom := by
  -- Make the dependent endpoints of the hom equivalence explicit before cancellation.
  change Mono ((adj.homEquiv (kernel X.hom) X.left)
    ((adj.homEquiv _ _).symm (kernel.ι X.hom)))
  rw [Equiv.apply_symm_apply]
  infer_instance

/-- The arrow produced by source reflection is a cokernel projection. -/
instance epi_sourceFunctor_obj [HasCokernels B] (Y : Comma G (𝟭 A)) :
    Epi (adj.sourceFunctor.obj Y).hom := by
  exact inferInstanceAs (Epi (cokernel.π ((adj.homEquiv Y.left Y.right) Y.hom)))

variable [HasKernels B] [HasCokernels B]

/-- Reflection at the new source recovers the original normal epimorphism. -/
noncomputable def sourceSinkIso (X : Comma F (𝟭 B)) [NormalEpi X.hom] :
    adj.sourceFunctor.obj (adj.sinkFunctor.obj X) ≅ X :=
  (cokernelFunctor F).mapIso (adj.commaEquivalence.unitIso.app
    ((kernelFunctor F).obj X)).symm ≪≫ asIso ((cokernelKernelAdjunction F).counit.app X)

/-- Reflection at the new sink recovers a representation with normal monic transpose. -/
noncomputable def sinkSourceIso (Y : Comma G (𝟭 A))
    [NormalMono (adj.commaEquivalence.inverse.obj Y).hom] :
    adj.sinkFunctor.obj (adj.sourceFunctor.obj Y) ≅ Y :=
  adj.commaEquivalence.functor.mapIso (asIso ((cokernelKernelAdjunction F).unit.app
    (adj.commaEquivalence.inverse.obj Y))).symm ≪≫ adj.commaEquivalence.counitIso.app Y

/-- Two normal epimorphisms are isomorphic exactly when their reflections are. -/
theorem nonempty_iso_sinkFunctor_obj_iff {X Y : Comma F (𝟭 _)}
    [NormalEpi X.hom] [NormalEpi Y.hom] :
    Nonempty (adj.sinkFunctor.obj X ≅ adj.sinkFunctor.obj Y) ↔ Nonempty (X ≅ Y) := by
  exact ⟨fun ⟨e⟩ ↦ ⟨(adj.sourceSinkIso X).symm ≪≫ adj.sourceFunctor.mapIso e ≪≫
    adj.sourceSinkIso Y⟩, fun ⟨e⟩ ↦ ⟨adj.sinkFunctor.mapIso e⟩⟩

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

/-- Reflection bijects indecomposable classes with epic structure map and
indecomposable classes with monic transpose. For division rings this removes
the old sink simple and the new source simple respectively. -/
noncomputable def reflectionEquiv :
    Skeleton (ObjectProperty.FullSubcategory fun X : Comma F (𝟭 _) ↦
      Indecomposable X ∧ Epi X.hom) ≃
    Skeleton (ObjectProperty.FullSubcategory fun Y : Comma G (𝟭 _) ↦
      Indecomposable Y ∧ Mono (adj.commaEquivalence.inverse.obj Y).hom) := by
  let P : ObjectProperty (Comma F (𝟭 _)) := fun X ↦ Indecomposable X ∧ Epi X.hom
  let Q : ObjectProperty (Comma G (𝟭 _)) := fun Y ↦
    Indecomposable Y ∧ Mono (adj.commaEquivalence.inverse.obj Y).hom
  let f : P.FullSubcategory → Q.FullSubcategory := fun X ↦
    have := X.property.2
    ⟨adj.sinkFunctor.obj X.obj, adj.indecomposable_sinkFunctor_obj X.property.1,
      adj.mono_transpose_sinkFunctor_obj X.obj⟩
  have hf (X Y : P.FullSubcategory) :
      toSkeleton (f X) = toSkeleton (f Y) ↔ Nonempty (X.obj ≅ Y.obj) := by
    have := X.property.2
    have := Y.property.2
    let := normalEpiOfEpi X.obj.hom
    let := normalEpiOfEpi Y.obj.hom
    exact (Q.toSkeleton_eq_toSkeleton_iff_nonempty_iso (f X).property (f Y).property).trans
      adj.nonempty_iso_sinkFunctor_obj_iff
  refine Equiv.ofBijective (P.skeletonLift (fun X ↦ toSkeleton (f X))
    (fun X Y ↦ (hf X Y).mpr)) ⟨?_, ?_⟩
  · intro x y
    rw [← toSkeleton_fromSkeleton_obj x, ← toSkeleton_fromSkeleton_obj y]
    simp only [ObjectProperty.skeletonLift_toSkeleton]
    intro he
    exact (P.toSkeleton_eq_toSkeleton_iff_nonempty_iso _ _).mpr ((hf _ _).mp he)
  · intro y
    rw [← toSkeleton_fromSkeleton_obj y]
    let Y := (fromSkeleton Q.FullSubcategory).obj y
    have := Y.property.2
    let := normalMonoOfMono (adj.commaEquivalence.inverse.obj Y.obj).hom
    let X : P.FullSubcategory := ⟨adj.sourceFunctor.obj Y.obj,
      adj.indecomposable_sourceFunctor_obj Y.property.1, adj.epi_sourceFunctor_obj Y.obj⟩
    refine ⟨toSkeleton X, ?_⟩
    rw [ObjectProperty.skeletonLift_toSkeleton]
    exact (Q.toSkeleton_eq_toSkeleton_iff_nonempty_iso (f X).property Y.property).mpr
      ⟨adj.sinkSourceIso Y.obj⟩

/-- On representatives the class bijection is induced by kernel reflection. -/
@[simp]
theorem reflectionEquiv_apply
    (X : ObjectProperty.FullSubcategory fun X : Comma F (𝟭 _) ↦
      Indecomposable X ∧ Epi X.hom) :
    adj.reflectionEquiv (toSkeleton X) =
      toSkeleton ⟨adj.sinkFunctor.obj X.obj, by
        have := X.property.2
        exact adj.indecomposable_sinkFunctor_obj X.property.1,
        adj.mono_transpose_sinkFunctor_obj X.obj⟩ := by
  simp [reflectionEquiv, Equiv.ofBijective]

end CategoryTheory.Adjunction

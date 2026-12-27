/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.Images
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.MorphismProperty.Comma
public import TauCeti.CategoryTheory.Limits.Shapes.NormalEpi.Basic
public import TauCeti.CategoryTheory.Limits.Shapes.NormalMono.Basic
import TauCeti.CategoryTheory.Comma.Groupoid

/-!
# Reflection functors on comma categories

For `F : A ⥤ B`, regard an arrow `F.obj a ⟶ b` as the incoming map at a sink.
The functor `kernelFunctor F` replaces it by the kernel inclusion `k ⟶ F.obj a`,
keeping the object `a` and the corresponding component of each morphism.
In the other direction, `cokernelFunctor F` replaces an outgoing map by its
cokernel projection.

The two constructions are adjoint by `cokernelKernelAdjunction`. The unit
identifies a normal monomorphism with the kernel of its cokernel, and the
counit identifies the cokernel of the kernel of a normal epimorphism with
that epimorphism. When all monomorphisms and epimorphisms of `B` are normal,
`kernelCokernelEquivalence` restricts these functors to inverse equivalences
on the full subcategories of epic incoming maps and monic outgoing maps.
In particular, this applies to any abelian `B`.

## References

* P. Dowbor, C. M. Ringel and D. Simson, *Hereditary artinian rings of finite
  representation type*, LNM 832 (1980), §1, pp. 233–234.
* S. Oppermann, *Auslander-Reiten Theory of Representation-Directed Artinian Rings*,
  Construction 5.6.
-/

@[expose] public noncomputable section

namespace CategoryTheory.Comma

open Limits

variable {A B : Type*} [Category A] [Category B] (F : A ⥤ B) [HasZeroMorphisms B]

/-- Send an arrow out of `F.obj a` to its kernel inclusion, retaining `a`. -/
@[to_dual (attr := simps, implicit_reducible)
/-- Send an arrow into `F.obj a` to its cokernel projection, retaining `a`. -/]
def kernelFunctor [HasKernels B] : Comma F (𝟭 B) ⥤ Comma (𝟭 B) F where
  obj X := ⟨kernel X.hom, X.left, kernel.ι X.hom⟩
  map {X Y} f :=
    { left := kernel.map X.hom Y.hom (F.map f.left) f.right f.w.symm
      right := f.left
      w := kernel.lift_ι _ _ _ }
  map_id X := by ext <;> simp
  map_comp f g := by ext <;> simp

/-- Kernel reflection always produces an object with monic structure map. -/
@[to_dual epi_cokernelFunctor_obj_hom
/-- Cokernel reflection always produces an object with epic structure map. -/]
instance mono_kernelFunctor_obj_hom [HasKernels B] (X : Comma F (𝟭 B)) :
    Mono ((kernelFunctor F).obj X).hom := by
  rw [kernelFunctor_obj_hom]
  infer_instance

section

variable {F} [HasKernels B]

/-- Kernel reflection is injective on morphisms out of an object with epic structure map. -/
@[to_dual (reorder := X Y)
/-- Cokernel reflection is injective on morphisms into an object with monic structure map. -/]
theorem kernelFunctor_map_injective {X Y : Comma F (𝟭 B)} [Epi X.hom] :
    Function.Injective ((kernelFunctor F).map (X := X) (Y := Y)) := by
  intro f g h
  have he : f.left = g.left := congrArg CommaMorphism.right h
  exact hom_ext _ _ he ((cancel_epi X.hom).mp (f.w.symm.trans (he ▸ g.w)))

end

section

variable {F}

-- Descend the square on the unchanged vertex and use monicity to recover its other side.
@[to_dual (reorder := X Y)]
private theorem kernelFunctor_map_bijective_of_isColimit [HasKernels B]
    {X Y : Comma F (𝟭 B)}
    (hc : IsColimit (CokernelCofork.ofπ X.hom (kernel.condition X.hom))) :
    Function.Bijective ((kernelFunctor F).map (X := X) (Y := Y)) := by
  have : Epi X.hom := Cofork.IsColimit.epi hc
  refine ⟨kernelFunctor_map_injective, fun f ↦ ?_⟩
  obtain ⟨g, hg⟩ := CokernelCofork.IsColimit.desc' hc (F.map f.right ≫ Y.hom) (by
    have hw : f.left ≫ kernel.ι Y.hom = kernel.ι X.hom ≫ F.map f.right := f.w
    rw [← Category.assoc, ← hw, Category.assoc, kernel.condition, comp_zero])
  let p : X ⟶ Y := ⟨f.right, g, hg.symm⟩
  refine ⟨p, hom_ext _ _ ((cancel_mono (kernel.ι Y.hom)).mp ?_) rfl⟩
  exact ((kernelFunctor F).map p).w.trans f.w.symm

/-- Kernel reflection is bijective on morphisms from a normal epimorphism. -/
theorem kernelFunctor_map_bijective [HasKernels B] {X Y : Comma F (𝟭 B)}
    [NormalEpi X.hom] :
    Function.Bijective ((kernelFunctor F).map (X := X) (Y := Y)) :=
  kernelFunctor_map_bijective_of_isColimit (NormalEpi.isColimitCokernelCoforkKernelι X.hom)

/-- Cokernel reflection is bijective on morphisms into a normal monomorphism. -/
theorem cokernelFunctor_map_bijective [HasCokernels B] {X Y : Comma (𝟭 B) F}
    [NormalMono Y.hom] :
    Function.Bijective ((cokernelFunctor F).map (X := X) (Y := Y)) :=
  cokernelFunctor_map_bijective_of_isLimit (NormalMono.isLimitKernelForkCokernelπ Y.hom)

end

variable [HasKernels B] [HasCokernels B]

/-- The cokernel and kernel functors are adjoint on the entire comma categories. -/
@[simps]
def cokernelKernelAdjunction : cokernelFunctor F ⊣ kernelFunctor F where
  unit :=
    { app Y :=
        { left := Abelian.factorThruImage Y.hom
          right := 𝟙 _
          w := by simp [Abelian.factorThruImage] }
      naturality X Y f := by
        refine hom_ext _ _ ((cancel_mono (kernel.ι (cokernel.π Y.hom))).mp ?_) (by simp)
        simpa [Abelian.factorThruImage, kernel.map] using f.w }
  counit :=
    { app X :=
        { left := 𝟙 _
          right := Abelian.factorThruCoimage X.hom
          w := by simp [Abelian.factorThruCoimage] }
      naturality X Y f := by
        refine hom_ext _ _ (by simp) ((cancel_epi (cokernel.π (kernel.ι X.hom))).mp ?_)
        simp [Abelian.factorThruCoimage, cokernel.map] }
  left_triangle_components Y := by
    refine hom_ext _ _ (by simp) ((cancel_epi (cokernel.π Y.hom)).mp ?_)
    simp [cokernel.map, Abelian.factorThruCoimage]
  right_triangle_components X := by
    refine hom_ext _ _ ((cancel_mono (kernel.ι X.hom)).mp ?_) (by simp)
    simp [kernel.map, Abelian.factorThruImage]

/-- Cokernel reflection is a left adjoint to kernel reflection. -/
instance cokernelFunctor_isLeftAdjoint : (cokernelFunctor F).IsLeftAdjoint :=
  (cokernelKernelAdjunction F).isLeftAdjoint

/-- Kernel reflection is a right adjoint to cokernel reflection. -/
instance kernelFunctor_isRightAdjoint : (kernelFunctor F).IsRightAdjoint :=
  (cokernelKernelAdjunction F).isRightAdjoint

/-- The counit is invertible at every object whose structure map is a normal epimorphism. -/
instance isIso_cokernelKernelAdjunction_counit_app (X : Comma F (𝟭 B)) [NormalEpi X.hom] :
    IsIso ((cokernelKernelAdjunction F).counit.app X) := by
  apply +allowSynthFailures isIso_of_isIso_left_of_isIso_right
  · rw [cokernelKernelAdjunction_counit_app_left]
    infer_instance
  rw [cokernelKernelAdjunction_counit_app_right]
  exact (cokernelIsCokernel (kernel.ι X.hom)).nonempty_isColimit_iff_isIso_desc.mp
    ⟨NormalEpi.isColimitCokernelCoforkKernelι X.hom⟩

/-- The unit is invertible at every object whose structure map is a normal monomorphism. -/
instance isIso_cokernelKernelAdjunction_unit_app (Y : Comma (𝟭 B) F) [NormalMono Y.hom] :
    IsIso ((cokernelKernelAdjunction F).unit.app Y) := by
  apply +allowSynthFailures isIso_of_isIso_left_of_isIso_right
  · rw [cokernelKernelAdjunction_unit_app_left]
    exact (kernelIsKernel (cokernel.π Y.hom)).nonempty_isLimit_iff_isIso_lift.mp
      ⟨NormalMono.isLimitKernelForkCokernelπ Y.hom⟩
  · rw [cokernelKernelAdjunction_unit_app_right]
    infer_instance

open MorphismProperty (epimorphisms monomorphisms)

/-- The ambient counit is invertible on the full subcategory of epimorphisms. -/
instance isIso_cokernelKernelAdjunction_counit_app_obj [IsNormalEpiCategory B]
    (X : ((epimorphisms B).commaObj F (𝟭 B)).FullSubcategory) :
    IsIso ((cokernelKernelAdjunction F).counit.app X.obj) :=
  have : Epi X.obj.hom := X.property
  letI := normalEpiOfEpi X.obj.hom
  isIso_cokernelKernelAdjunction_counit_app F X.obj

/-- The ambient unit is invertible on the full subcategory of monomorphisms. -/
instance isIso_cokernelKernelAdjunction_unit_app_obj [IsNormalMonoCategory B]
    (Y : ((monomorphisms B).commaObj (𝟭 B) F).FullSubcategory) :
    IsIso ((cokernelKernelAdjunction F).unit.app Y.obj) :=
  have : Mono Y.obj.hom := Y.property
  letI := normalMonoOfMono Y.obj.hom
  isIso_cokernelKernelAdjunction_unit_app F Y.obj

/-- The kernel functor restricts to an equivalence from epimorphisms out of `F` to
monomorphisms into `F` whenever all epimorphisms and monomorphisms in `B` are normal. -/
@[implicit_reducible, simps! functor_obj_obj functor_map_hom inverse_obj_obj inverse_map_hom
  unitIso_hom_app_hom unitIso_inv_app_hom counitIso_hom_app_hom counitIso_inv_app_hom]
def kernelCokernelEquivalence [IsNormalEpiCategory B] [IsNormalMonoCategory B] :
    ((epimorphisms B).commaObj F (𝟭 B)).FullSubcategory ≌
      ((monomorphisms B).commaObj (𝟭 B) F).FullSubcategory :=
  let P := (epimorphisms B).commaObj F (𝟭 B)
  let Q := (monomorphisms B).commaObj (𝟭 B) F
  Equivalence.symm
    { functor := P.lift (Q.ι ⋙ cokernelFunctor F)
        (fun Y ↦ epi_cokernelFunctor_obj_hom F Y.obj)
      inverse := Q.lift (P.ι ⋙ kernelFunctor F)
        (fun X ↦ mono_kernelFunctor_obj_hom F X.obj)
      unitIso := NatIso.ofComponents (fun Y ↦
        Q.isoMk (asIso ((cokernelKernelAdjunction F).unit.app Y.obj)))
        (fun f ↦ ObjectProperty.hom_ext _ ((cokernelKernelAdjunction F).unit.naturality f.hom))
      counitIso := NatIso.ofComponents (fun X ↦
        P.isoMk (asIso ((cokernelKernelAdjunction F).counit.app X.obj)))
        (fun f ↦ ObjectProperty.hom_ext _ ((cokernelKernelAdjunction F).counit.naturality f.hom))
      functor_unitIso_comp Y :=
        ObjectProperty.hom_ext _ ((cokernelKernelAdjunction F).left_triangle_components Y.obj) }

end CategoryTheory.Comma

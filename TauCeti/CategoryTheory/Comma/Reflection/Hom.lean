/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Comma.Reflection.Adjunction
import TauCeti.CategoryTheory.Limits.Shapes.NormalMono.Basic

/-!
# Morphisms under reflection

If the incoming map of `X` is a normal epimorphism, sink reflection induces a
bijection on morphisms from `X` to **any** object. This needs only kernels.
The reflected square determines a map on the unchanged vertex and normality
allows its descent to the other vertex. The dual result for source reflection
only requires a condition on the target.
-/

public section

open CategoryTheory Limits Comma

namespace CategoryTheory

variable {A B : Type*} [Category* A] [Category* B] {G : B ⥤ A} {F : A ⥤ B}

section

variable [HasZeroMorphisms B]

namespace Comma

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

end Comma

variable (adj : G ⊣ F)

/-- Transposing the kernel inclusion preserves the bijection on morphisms. -/
theorem Adjunction.commaSinkReflection_map_bijective [HasKernels B] {X Y : Comma F (𝟭 B)}
    [NormalEpi X.hom] :
    Function.Bijective (adj.commaSinkReflection.map (X := X) (Y := Y)) := by
  rw [commaSinkReflection_eq]
  exact (adj.commaEquivalence.fullyFaithfulFunctor.map_bijective _ _).comp
    kernelFunctor_map_bijective

/-- Source reflection is bijective on morphisms into an object with normal monic transpose. -/
theorem Adjunction.commaSourceReflection_map_bijective [HasCokernels B] {X Y : Comma G (𝟭 A)}
    [NormalMono (adj.commaEquivalence.inverse.obj Y).hom] :
    Function.Bijective (adj.commaSourceReflection.map (X := X) (Y := Y)) := by
  rw [commaSourceReflection_eq]
  exact cokernelFunctor_map_bijective.comp
    (adj.commaEquivalence.fullyFaithfulInverse.map_bijective X Y)

end

namespace Adjunction

variable [Preadditive A] [Preadditive B] [F.Additive] [G.Additive] (adj : G ⊣ F)

/-- Transposing structure maps preserves addition of squares. -/
instance commaEquivalence_functor_additive : adj.commaEquivalence.functor.Additive where
  map_add := by intros; ext <;> simp

/-- Sink reflection across additive adjoints is additive. -/
instance commaSinkReflection_additive [HasKernels B] : adj.commaSinkReflection.Additive := by
  rw [commaSinkReflection_eq]
  infer_instance

/-- Source reflection across additive adjoints is additive. -/
instance commaSourceReflection_additive [HasCokernels B] : adj.commaSourceReflection.Additive := by
  rw [commaSourceReflection_eq]
  infer_instance

end Adjunction

end CategoryTheory

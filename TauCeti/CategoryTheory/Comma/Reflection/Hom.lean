/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Comma.Reflection.Adjunction

/-!
# Morphisms under reflection

If the incoming map of `X` is a normal epimorphism, sink reflection induces a
bijection on morphisms from `X` to **any** object. This needs only kernels.
The reflected square determines a map on the unchanged vertex and normality
allows its descent to the other vertex. The dual result for source reflection
only requires a condition on the target.

## Reference

P. Dowbor, C. M. Ringel and D. Simson, *Hereditary artinian rings of finite
representation type*, LNM 832 (1980), §1, pp. 233–234.
-/

public section

open CategoryTheory Limits Comma

namespace CategoryTheory

variable {A B : Type*} [Category* A] [Category* B] {G : B ⥤ A} {F : A ⥤ B}

variable [HasZeroMorphisms B] (adj : G ⊣ F)

/-- Sink reflection is bijective on morphisms out of an object whose structure map
is a normal epimorphism. -/
theorem Adjunction.commaSinkReflection_map_bijective [HasKernels B] {X Y : Comma F (𝟭 B)}
    [NormalEpi X.hom] :
    Function.Bijective (adj.commaSinkReflection.map (X := X) (Y := Y)) := by
  rw [commaSinkReflection_def]
  exact (adj.commaEquivalence.fullyFaithfulFunctor.map_bijective _ _).comp
    kernelFunctor_map_bijective

/-- Source reflection is bijective on morphisms into an object with normal monic transpose. -/
theorem Adjunction.commaSourceReflection_map_bijective [HasCokernels B] {X Y : Comma G (𝟭 A)}
    [NormalMono (adj.commaEquivalence.inverse.obj Y).hom] :
    Function.Bijective (adj.commaSourceReflection.map (X := X) (Y := Y)) := by
  rw [commaSourceReflection_def]
  exact cokernelFunctor_map_bijective.comp
    (adj.commaEquivalence.fullyFaithfulInverse.map_bijective X Y)

end CategoryTheory

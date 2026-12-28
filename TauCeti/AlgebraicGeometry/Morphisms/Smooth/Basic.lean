/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.RingTheory.RingHom.Smooth

/-!
# Basic results on smooth morphisms

Instance search does not derive `CategoryTheory.MorphismProperty.RespectsIso` for Mathlib's
`AlgebraicGeometry.Smooth` from its stability under base change, so it is registered here, as
`TauCeti.AlgebraicGeometry.etale_respectsIso` is for étale morphisms. Mathlib has stability of
smooth morphisms under composition as an instance, but not that they contain the identities.

On affine schemes, smoothness of a structure morphism is smoothness of the algebra.

## Main declarations

* `TauCeti.smooth_respectsIso`: being smooth is invariant under isomorphisms
  of source and target.
* `TauCeti.smooth_isMultiplicative`: smooth morphisms contain the identities and are stable under
  composition.
* `TauCeti.smooth_Spec_algebraMap_iff`: `Spec A ⟶ Spec R` is smooth if and only if `A` is a smooth
  `R`-algebra.
-/

public section

universe u

namespace TauCeti

/-- Being smooth is invariant under isomorphisms of source and target. -/
instance smooth_respectsIso :
    CategoryTheory.MorphismProperty.RespectsIso @AlgebraicGeometry.Smooth :=
  CategoryTheory.MorphismProperty.IsStableUnderBaseChange.respectsIso

/-- Identity morphisms are smooth, as are composites of smooth morphisms. -/
instance smooth_isMultiplicative :
    CategoryTheory.MorphismProperty.IsMultiplicative @AlgebraicGeometry.Smooth where
  id_mem _ := inferInstance

/-- For an `R`-algebra `A`, the morphism `Spec A ⟶ Spec R` is smooth if and only if `A` is smooth
over `R`. -/
theorem smooth_Spec_algebraMap_iff {R A : Type u} [CommRing R] [CommRing A] [Algebra R A] :
    AlgebraicGeometry.Smooth (AlgebraicGeometry.Spec.algebraMap R A) ↔ Algebra.Smooth R A := by
  rw [AlgebraicGeometry.HasRingHomProperty.Spec_iff (P := @AlgebraicGeometry.Smooth),
    CommRingCat.hom_ofHom, RingHom.smooth_algebraMap]

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.SymmetricAlgebra.DirectSum
import TauCeti.AlgebraicGeometry.Cone.Basic

/-!
# Closed immersions of relative spectra of symmetric algebras

An epimorphism `F ⟶ G` of quasi-coherent sheaves on a scheme `X` induces a closed immersion of
`Spec_X (Sym G)` into `Spec_X (Sym F)`.

## Main declarations

* `TauCeti.AlgebraicGeometry.isClosedImmersion_relativeSpec_map_symmetricAlgebra_left`: an
  epimorphism `F ⟶ G` embeds `Spec_X (Sym G)` in `Spec_X (Sym F)` as a closed subscheme.

## References

* A. Grothendieck, *Éléments de géométrie algébrique II*, Proposition 1.7.11(v).
-/

public section

open CategoryTheory Opposite AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry

variable {X : Scheme.{u}}

/-- An epimorphism `F ⟶ G` of quasi-coherent sheaves embeds `Spec_X (Sym G)` in `Spec_X (Sym F)`
as a closed subscheme. -/
theorem isClosedImmersion_relativeSpec_map_symmetricAlgebra_left {F G : QuasicoherentSheaf X}
    (η : F ⟶ G) [Epi η.hom] :
    IsClosedImmersion ((MorphismProperty.Over.forget _ _ _).map
      ((relativeSpec X).map ((symmetricAlgebra X).map η).op)).left := by
  -- The lemma writes the morphism as `ObjectProperty.homMk η.hom`, which is `η` by definition.
  have : Epi (((gradedSymmetricAlgebra X).map η).hom.hom.hom 1) :=
    F.epi_gradedSymmetricAlgebra_map_one (G := G) η.hom
  -- By definition, `((MorphismProperty.Over.forget _ _ _).map φ).left` is `φ.left`, and
  -- `symmetricAlgebra X` is `gradedSymmetricAlgebra X ⋙ toQuasicoherentAlgebra`, which acts on `η`
  -- one functor after the other (`Functor.comp_map`).
  exact GradedQuasicoherentAlgebra.isClosedImmersion_relativeSpec_map_toQuasicoherentAlgebra_map
    ((gradedSymmetricAlgebra X).map η)
    (CommMon.epi_hom_hom_of_epi_one _ (isGeneratedInDegreeOne_gradedSymmetricAlgebra _))

end TauCeti.AlgebraicGeometry

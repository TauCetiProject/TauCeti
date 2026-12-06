/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.RelativeSpec.ClosedImmersion
public import TauCeti.AlgebraicGeometry.RelativeSpec.SymmetricAlgebra.Basic
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.SymmetricAlgebra.Surjective
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.SymmetricAlgebra.Sections

/-!
# Closed immersions of linear spectra

A surjection of quasi-coherent module sheaves induces a surjection of their symmetric
algebras and hence a closed immersion of their linear spectra. Applied to the dual of a
subbundle inclusion, this identifies its total space as a closed subscheme of the ambient
vector bundle.

## References

* The Stacks Project, Section 27.6, Tag 01M1.
-/

public section

open CategoryTheory Opposite

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

variable {X : Scheme.{u}} {F G : QuasicoherentSheaf X}

/-- A surjection of quasi-coherent sheaves induces a surjection of their symmetric algebras,
as module sheaves. -/
theorem epi_symmetricAlgebra_map (q : F ⟶ G) [Epi q.hom] :
    Epi ((symmetricAlgebra X).map q).hom.hom.hom := by
  have : Epi (((gradedSymmetricAlgebra X).map q).hom.hom.hom 1) :=
    QuasicoherentSheaf.epi_gradedSymmetricAlgebra_map_one F q.hom
  exact GradedQuasicoherentAlgebra.epi_toQuasicoherentAlgebra_map
    ((gradedSymmetricAlgebra X).map q) fun n hn ↦
      CommMon.epi_hom_hom_of_epi_one ((gradedSymmetricAlgebra X).map q).hom
        (isGeneratedInDegreeOne_gradedSymmetricAlgebra G) n hn

/-- A surjection of quasi-coherent sheaves gives a closed immersion of their linear spectra. -/
theorem isClosedImmersion_relativeSpec_symmetricAlgebra_map (q : F ⟶ G) [Epi q.hom] :
    IsClosedImmersion ((relativeSpec X).map ((symmetricAlgebra X).map q).op).left := by
  have := epi_symmetricAlgebra_map q
  exact CommMon.isClosedImmersion_relativeSpecMap_of_epi ((symmetricAlgebra X).map q).hom

end TauCeti.AlgebraicGeometry

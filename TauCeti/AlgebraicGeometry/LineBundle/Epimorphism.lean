/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Basic
import TauCeti.AlgebraicGeometry.VectorBundle.Epimorphism

/-!
# Epimorphisms of line bundles

An invertible sheaf has no proper invertible quotient. This is the rank-one case of
`AlgebraicGeometry.Scheme.Modules.Hom.isIso_of_epi_of_rank_le`.
-/

public section

open CategoryTheory TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Modules

universe u

/-- An epimorphism between invertible sheaves is an isomorphism. -/
theorem Hom.isIso_of_epi_of_isInvertible {X : Scheme.{u}} {M N : X.Modules}
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M]
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X N] (φ : M ⟶ N) [Epi φ] : IsIso φ :=
  Hom.isIso_of_epi_of_rank_le
    (E := (InvertibleSheaf.toFiniteLocallyFree X).obj ⟨M, ‹_›⟩)
    (F := (InvertibleSheaf.toFiniteLocallyFree X).obj ⟨N, ‹_›⟩) φ fun x ↦ by simp

end AlgebraicGeometry.Scheme.Modules

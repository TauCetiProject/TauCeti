/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
public import TauCeti.RingTheory.PruferDomain.Dedekind
import TauCeti.RingTheory.PruferDomain.Projective
import TauCeti.Algebra.Module.Projective.Complement

/-!
# Splitting perpendiculars over Prüfer domains

The quotient by a right perpendicular is torsion-free, hence projective when finite.
-/

public section

namespace LinearMap.BilinForm

variable {R M : Type*} [CommRing R] [IsDomain R] [TauCeti.IsPruferDomain R]
  [AddCommGroup M] [Module R M]

/-- A perpendicular over a Prüfer domain splits if its quotient is finite. -/
theorem isComplemented_orthogonal (B : LinearMap.BilinForm R M) (L : Submodule R M)
    [Module.Finite R (M ⧸ B.orthogonal L)] : IsComplemented (B.orthogonal L) :=
  (B.orthogonal L).isComplemented_of_projective_quotient

end LinearMap.BilinForm

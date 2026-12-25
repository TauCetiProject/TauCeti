/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.ChangeOfRings
public import TauCeti.Algebra.Homology.ModuleCat.KFlat.Basic
import TauCeti.Algebra.Category.ModuleCat.Monoidal.ChangeOfRings
import TauCeti.Algebra.Homology.Monoidal.KFlat.ProjectionFormula

/-!
# Extension of scalars preserves K-flat complexes

For a homomorphism `f : R → S` of commutative rings, an `R`-module `X` and an `S`-module `N`, the
projection formula is the isomorphism `(S ⊗_R X) ⊗_S N ≅ X ⊗_R N` of `R`-modules
(`ModuleCat.extendScalarsTensorIso`), natural in both modules. Since restriction of scalars is
faithful and exact and preserves coproducts, it follows that degreewise extension of scalars
preserves K-flat complexes (`TauCeti.isKFlat_complexBaseChange_obj`).
-/

public section

noncomputable section

open CategoryTheory

universe u

variable {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)

namespace TauCeti

/-- Degreewise extension of scalars along a homomorphism of commutative rings preserves K-flat
complexes. -/
instance isKFlat_complexBaseChange_obj (K : CochainComplex (ModuleCat.{u} R) ℤ) [K.IsKFlat] :
    ((complexBaseChange f).obj K).IsKFlat :=
  (ModuleCat.extendScalars f).isKFlat_mapHomologicalComplex_obj_of_projectionFormula
    (ModuleCat.restrictScalars f) (ModuleCat.extendScalarsTensorIso f) K

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic
public import Mathlib.Algebra.Homology.QuasiIso
import TauCeti.AlgebraicTopology.SimplicialSet.Subcomplex

/-!
# Comparing chains on a subcomplex and on its preimage

Let `f : Y ⟶ X` be a monomorphism of simplicial sets and `K` a subcomplex of its image.
The inclusion of `K` into the image induces a quasi-isomorphism on chains exactly when the
inclusion of its preimage into `Y` does. This allows small-chain comparisons in a subspace
to be tested in the ambient space.
-/

public section

open CategoryTheory Limits

universe w v u

open _root_.SSet

namespace TauCeti.SSet

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] (R : C)

variable [Preadditive C] [CategoryWithHomology C]

/-- For a subcomplex `K` of `X` contained in the image of a monomorphism `f : Y ⟶ X`, the inclusion
of the preimage of `K` into `Y` is a quasi-isomorphism on chains exactly when the inclusion of `K`
into the image of `f` is one. -/
lemma quasiIso_chainComplexMap_preimage_ι_iff {X Y : SSet.{w}} (f : Y ⟶ X) [Mono f]
    {K : X.Subcomplex} (hK : K ≤ Subcomplex.range f) :
    QuasiIso (chainComplexMap (K.preimage f).ι R) ↔
      QuasiIso (chainComplexMap (Subcomplex.homOfLE hK) R) := by
  -- Membership in the inverse image unfolds to QuasiIso of the induced chain map.
  refine Subcomplex.morphismProperty_iff_homOfLE_of_range_eq
    ((HomologicalComplex.quasiIso C _).inverseImage ((chainComplexFunctor C).obj R))
    (K.preimage f).ι f hK ?_ rfl
  exact Subcomplex.range_preimage_ι_comp_of_le_range f hK

end TauCeti.SSet

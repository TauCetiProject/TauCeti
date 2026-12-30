/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Subdivision.Small.Equiv
import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Excisive

/-!
# Excisive families in a subspace

The comparison between a subcomplex and its preimage lets us test excision for a family of
subsets of a subspace using simplices in the ambient space.
-/

public section

open CategoryTheory Limits

universe w v u

namespace TopCat

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] (R : C)
  (X : TopCat.{w}) {ι : Type*} (U : ι → Set X)

variable [Preadditive C] [CategoryWithHomology C] in
/-- For a family `U` of subsets of a subspace `S` of `X`, the chains of the singular simplices of
`S` lying in a member of `U` include into the singular chains of `S` by a quasi-isomorphism exactly
when, among the singular simplices of `X`, those lying in a member of `U` include into those lying
in `S` by a quasi-isomorphism on chains. -/
lemma quasiIso_chainComplexMap_smallSingularSubcomplex_ι_iff_homOfLE {S : Set X}
    (h : X.smallSingularSubcomplex U ≤
      SSet.Subcomplex.range (toSSet.map (ofHom (ContinuousMap.subtypeVal S)))) :
    QuasiIso (SSet.chainComplexMap
        ((of S).smallSingularSubcomplex fun i ↦ Subtype.val ⁻¹' U i).ι R) ↔
      QuasiIso (SSet.chainComplexMap (SSet.Subcomplex.homOfLE h) R) := by
  rw [← TauCeti.SSet.quasiIso_chainComplexMap_preimage_ι_iff, preimage_smallSingularSubcomplex]
  -- The preimage along the subtype inclusion is definitionally the family pulled back by ↑.
  exact Iff.rfl

end TopCat

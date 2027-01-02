/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Preadditive.Mat

/-!
# Realizing a formal sum by an invertible row

An isomorphism in the matrix category from a one-term family to a formal sum exhibits
the single object as a biproduct in the original category. The two matrix identities give
orthogonality and the decomposition of the identity required by
`CategoryTheory.Limits.isBilimitOfTotal`.
-/

public section

namespace CategoryTheory.Mat_

open Limits

variable {C : Type*} [Category* C] [Preadditive C] (M : Mat_ C) {N : Mat_ C}

/-- The biproduct with projections the entries of the invertible row and inclusions
the entries of its inverse. The point and legs reduce to those entries so that the
bilimit can be used directly with the original objects and morphisms. -/
@[simps bicone_pt bicone_π bicone_ι]
noncomputable abbrev limitBiconeOfIso [Subsingleton M.ι] (i : M.ι) (e : M ≅ N) :
    LimitBicone N.X where
  bicone :=
    { pt := M.X i
      π := e.hom i
      ι := fun j ↦ e.inv j i
      ι_π := by
        intro j k
        rw [← Mat_.id_apply, ← e.inv_hom_id, Mat_.comp_apply, Fintype.sum_subsingleton _ i] }
  isBilimit := isBilimitOfTotal _ (by
    simpa only [Mat_.comp_apply, Mat_.id_apply_self] using
      congrArg (fun a : M ⟶ M ↦ a i i) e.hom_inv_id)

end CategoryTheory.Mat_

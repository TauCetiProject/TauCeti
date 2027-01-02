/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Tensor.Product

/-!
# The support of a tensor product of sheaves of modules

The stalk of `M ⊗ N` at a point is the tensor product of the stalks of `M` and `N` over the local
ring, so it vanishes wherever one of them does: the support of `M ⊗ N` is contained in the supports
of `M` and of `N`.

For a twist by a line bundle the support does not change
(`AlgebraicGeometry.Scheme.Modules.setOf_nontrivial_stalk_tensor`).
-/

public section

open CategoryTheory MonoidalCategory
open TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

/-- **The support of a tensor product.** The stalk of `M ⊗ N` can be nonzero only at the points at
which the stalks of both `M` and `N` are nonzero. -/
theorem setOf_nontrivial_stalk_tensor_subset {X : Scheme.{u}} (M N : X.Modules) :
    {x : X | Nontrivial ((M ⊗ N).presheaf.stalk x)} ⊆
      {x : X | Nontrivial (M.presheaf.stalk x)} ∩ {x : X | Nontrivial (N.presheaf.stalk x)} := by
  intro x hx
  -- `M.presheaf` is `M.val.presheaf` by definition; `tensorStalkEquivMonoidal` is stated with the
  -- latter.
  let e := TauCeti.SheafOfModules.tensorStalkEquivMonoidal X.sheaf M N x
  constructor <;> refine by_contra fun h ↦ not_nontrivial_iff_subsingleton.mpr ?_ hx
  · have : Subsingleton (TopCat.Presheaf.stalk (C := Ab.{u}) M.val.presheaf x) :=
      (not_nontrivial_iff_subsingleton (α := M.presheaf.stalk x)).mp h
    exact e.toEquiv.subsingleton
  · have : Subsingleton (TopCat.Presheaf.stalk (C := Ab.{u}) N.val.presheaf x) :=
      (not_nontrivial_iff_subsingleton (α := N.presheaf.stalk x)).mp h
    exact e.toEquiv.subsingleton

end AlgebraicGeometry.Scheme.Modules

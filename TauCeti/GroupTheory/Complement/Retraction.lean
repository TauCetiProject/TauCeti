/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Ker

import Mathlib.LinearAlgebra.Projection

/-!
# Complements from additive retractions

The kernel of an additive retraction onto a subgroup of an abelian group is a complement of
that subgroup.
-/

public section

namespace AddSubgroup

variable {A : Type*} [AddCommGroup A]

/-- The kernel of a retraction `r : A →+ D` onto a subgroup `D` of an abelian group
is a complement of `D`. -/
theorem isCompl_ker_of_retraction {D : AddSubgroup A} (r : A →+ D) (hr : ∀ x : D, r x = x) :
    IsCompl D r.ker :=
  -- `LinearMap.isCompl_of_proj` for the `ℤ`-linear map `r.toIntLinearMap`. The carrier of
  -- `D.toIntSubmodule` is that of `D`, so `↥D.toIntSubmodule` is `↥D` by definition. Thus `r` is
  -- a retraction onto `D.toIntSubmodule`; likewise `ker r.toIntLinearMap` is
  -- `r.ker.toIntSubmodule`.
  toIntSubmodule.isCompl_iff.2 <|
    LinearMap.isCompl_of_proj (p := D.toIntSubmodule) (f := r.toIntLinearMap) hr

end AddSubgroup

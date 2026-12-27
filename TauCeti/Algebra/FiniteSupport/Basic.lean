/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.FiniteSupport.Defs
public import Mathlib.Algebra.Group.Hom.Defs

/-!
# Families with finite support

A supplement to Mathlib's API for `Function.HasFiniteMulSupport` and `Function.HasFiniteSupport`.

## Main results

* `Function.HasFiniteMulSupport.map_apply` and `Function.HasFiniteSupport.map_apply`: applying to
  each member of a family with finite support a map preserving `1` (or `0`), which may depend on
  the index, gives a family with finite support. For a single map this is Mathlib's
  `Function.HasFiniteMulSupport.comp`.
-/

public section

namespace Function.HasFiniteMulSupport

/-- Applying maps that preserve `1` to the members of a family with finite multiplicative support
gives a family with finite multiplicative support. The maps may depend on the index. -/
@[to_additive /-- Applying maps that preserve `0` to the members of a family with finite support
gives a family with finite support. The maps may depend on the index. -/]
theorem map_apply {ι M N F : Type*} [One M] [One N] [FunLike F M N] [OneHomClass F M N] (f : ι → F)
    {v : ι → M} (hv : v.HasFiniteMulSupport) : (fun i ↦ f i (v i)).HasFiniteMulSupport :=
  Set.Finite.subset hv fun i hi h ↦ hi (by simp only [h, map_one])

end Function.HasFiniteMulSupport

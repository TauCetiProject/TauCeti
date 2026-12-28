/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Bundle
public import Mathlib.Logic.Equiv.PartialEquiv

/-!
# Partial equivalences from a total space to a product over the base

Let `V` be a family of fibres over `M`. A *fibrewise chart* is a partial equivalence `Φ` from the
total space of `V` to `M × N` over the identity of `M`, so of the form `Φ (x, v) = (x, φ_x v)`; the
main example, for `V = u^* TN`, is `(x, v) ↦ (x, exp_{u x} v)`. This file records that `Φ` and its
inverse preserve the point of `M`, in the forms used to pass between sections of `V` and maps
`M → N`. No topology or smooth structure is involved.

## Main results

* `PartialEquiv.prodMk_snd_apply_mk`: `Φ (x, v) = (x, (Φ (x, v)).2)`.
* `PartialEquiv.exists_mk_eq_symm`: `Φ⁻¹ (x, y)` lies in the fibre over `x`.
-/

public section

open Bundle Set

namespace PartialEquiv

variable {M N F : Type*} {V : M → Type*} (Φ : PartialEquiv (TotalSpace F V) (M × N))

/-- A fibrewise chart `Φ`, a partial equivalence from the total space of `V` to `M × N` over the
identity of `M`, sends a vector `v` over `x` in its source to a pair with first component `x`. -/
theorem prodMk_snd_apply_mk (hproj : ∀ z ∈ Φ.source, (Φ z).1 = z.proj) {x : M} {v : V x}
    (hv : TotalSpace.mk' F x v ∈ Φ.source) :
    (x, (Φ (TotalSpace.mk' F x v)).2) = Φ (TotalSpace.mk' F x v) :=
  Prod.ext (hproj _ hv).symm rfl

/-- The inverse of a fibrewise chart `Φ`, a partial equivalence from the total space of `V` to
`M × N` over the identity of `M`, sends `(x, y)` in its domain to a vector over `x`. -/
theorem exists_mk_eq_symm (hproj : ∀ z ∈ Φ.source, (Φ z).1 = z.proj) {x : M} {y : N}
    (h : (x, y) ∈ Φ.target) : ∃ v : V x, TotalSpace.mk' F x v = Φ.symm (x, y) := by
  rw [← mem_range, TotalSpace.range_mk, mem_preimage, mem_singleton_iff]
  exact (hproj _ (Φ.map_target h)).symm.trans (congrArg Prod.fst (Φ.right_inv h))

end PartialEquiv

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Algebra.Group.Pointwise.Set.Card
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.GroupTheory.Coset.Fiber

/-!
# The kernel and the fibres of a linear map between finite vector spaces

Let `f : V → U` be a linear map of finite-dimensional vector spaces over a division ring `K`. By
rank-nullity its kernel has dimension `finrank K V - finrank K (range f)`, so it has
`#K ^ (finrank K V - finrank K (range f))` elements (`LinearMap.natCard_ker`), and so does each
of its translates `v₀ + ker f` (`LinearMap.ncard_vadd_ker`). When `f` is surjective, every fibre
of `f` is such a translate, so every fibre has `#K ^ (finrank K V - finrank K U)` elements
(`LinearMap.natCard_fiber_of_surjective`). Likewise, a subspace `W` of `V` has additive index
`#K ^ (finrank K V - finrank K W)` (`Submodule.toAddSubgroup_index_eq_pow_finrank_sub`). No
finiteness of `K` is assumed: for infinite `K` both sides use the convention `Nat.card K = 0`.

This is the counting step for solution sets of affine linear conditions over a finite field:
`d` independent conditions on a vector of an `n`-dimensional space over `𝔽_q` have `q ^ (n - d)`
common solutions, and a consistent system of conditions of rank `r` has `q ^ (n - r)`.
-/

public section

open Module
open scoped Pointwise

namespace LinearMap

variable {K V U : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] [AddCommGroup U]
  [Module K U] [Module.Finite K V]

/-- **The kernel of a linear map** `f : V → U` over a division ring `K` has
`#K ^ (finrank K V - finrank K (range f))` elements. -/
theorem natCard_ker (f : V →ₗ[K] U) :
    Nat.card (ker f) = Nat.card K ^ (finrank K V - finrank K (range f)) := by
  have hker := f.finrank_range_add_finrank_ker
  rw [Module.natCard_eq_pow_finrank (K := K)]
  congr 1
  omega

/-- **A translate of the kernel** of a linear map `f : V → U` over a division ring `K` has
`#K ^ (finrank K V - finrank K (range f))` elements. -/
theorem ncard_vadd_ker (f : V →ₗ[K] U) (v₀ : V) :
    (v₀ +ᵥ (ker f : Set V)).ncard = Nat.card K ^ (finrank K V - finrank K (range f)) := by
  rw [Set.ncard_vadd_set, ← Nat.card_coe_set_eq, SetLike.coe_sort_coe, natCard_ker]

/-- **The fibres of a surjective linear map** `f : V → U` over a division ring `K` all have
`#K ^ (finrank K V - finrank K U)` elements: each is a translate of the kernel. -/
theorem natCard_fiber_of_surjective (f : V →ₗ[K] U) (hf : Function.Surjective f) (u : U) :
    Nat.card {x // f x = u} = Nat.card K ^ (finrank K V - finrank K U) := by
  obtain ⟨x₀, rfl⟩ := hf u
  rw [show Nat.card {x // f x = f x₀} = Nat.card (LinearMap.ker f) from
    f.toAddMonoidHom.card_fiber_eq_card_ker rfl, natCard_ker, LinearMap.range_eq_top.mpr hf,
    finrank_top]

end LinearMap

namespace Submodule

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] [Module.Finite K V]

/-- **The index of a subspace** `W` of a finite-dimensional space `V` over a division ring `K`, as
an additive subgroup, is `#K ^ (finrank K V - finrank K W)`. -/
theorem toAddSubgroup_index_eq_pow_finrank_sub (W : Submodule K V) :
    W.toAddSubgroup.index = Nat.card K ^ (finrank K V - finrank K W) := by
  rw [← Submodule.finrank_quotient, ← Module.natCard_eq_pow_finrank, AddSubgroup.index_eq_card]
  -- The module quotient `V ⧸ W` is by definition the group quotient `V ⧸ W.toAddSubgroup`.
  exact Nat.card_congr (Equiv.refl _)

end Submodule

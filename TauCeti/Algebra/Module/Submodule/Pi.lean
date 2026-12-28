/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Pi

/-!
# Product submodules

Passing from submodules to their underlying additive subgroups commutes with the product
that constrains a specified set of coordinates. The product of the coordinatewise joins of two
families of submodules is the join of their products, for any set of constrained coordinates
(`Submodule.pi_sup`, the module analogue of `Subgroup.pi_sup`). With Mathlib's
`Submodule.quotientPi`, this splits a quotient of a product by such a join into the product of the
coordinatewise quotients.
-/

public section

namespace TauCeti

/-- The underlying additive subgroup of a product submodule is the product of the underlying
additive subgroups, with the same set of constrained coordinates. -/
@[simp]
theorem submodule_pi_toAddSubgroup {R ι : Type*} [Ring R] {M : ι → Type*}
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] (s : Set ι) (p : ∀ i, Submodule R (M i)) :
    (Submodule.pi s p).toAddSubgroup = AddSubgroup.pi (f := M) s (fun i ↦ (p i).toAddSubgroup) := by
  ext x
  simp only [Submodule.mem_toAddSubgroup, Submodule.mem_pi, AddSubgroup.mem_pi]

end TauCeti

namespace Submodule

/-- The product of the joins of two families of submodules is the join of their products. -/
theorem pi_sup {R ι : Type*} [Semiring R] {M : ι → Type*} [∀ i, AddCommMonoid (M i)]
    [∀ i, Module R (M i)] (s : Set ι) (p q : ∀ i, Submodule R (M i)) :
    pi s (fun i ↦ p i ⊔ q i) = pi s p ⊔ pi s q := by
  classical
  refine le_antisymm (fun x hx ↦ ?_) (sup_le (pi_mono fun i _ ↦ le_sup_left)
    (pi_mono fun i _ ↦ le_sup_right))
  -- Split each constrained coordinate of `x` as a sum of an element of `p i` and one of `q i`,
  -- and put the unconstrained coordinates into the first summand.
  choose y hy z hz hyz using fun i (hi : i ∈ s) ↦ mem_sup.1 (hx i hi)
  have hx : (fun i ↦ if hi : i ∈ s then y i hi else x i) +
      (fun i ↦ if hi : i ∈ s then z i hi else 0) = x := by
    funext i
    by_cases hi : i ∈ s <;> simp [hi, hyz]
  exact hx ▸ add_mem_sup (fun i hi ↦ by simpa [hi] using hy i hi)
    fun i hi ↦ by simpa [hi] using hz i hi

end Submodule

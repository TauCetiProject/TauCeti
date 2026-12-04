/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.CyclicCategory.Duality

/-!
# Checks for Connes' self-duality of the cyclic category

Checks for `TauCeti.CyclicCategory.dualEquiv`:

* the self-duality is the identity on objects;
* it sends the cyclic operator `τ_n` to its inverse, in `Λ_∞` and in `Λ`;
* in `Λ_∞`, left and right adjoints of `τ_n` agree, while the left adjoint of the map
  `x ↦ 2 x` of `[0] ⟶ [1]` is `y ↦ ⌈y / 2⌉` and its right adjoint is `y ↦ ⌊y / 2⌋`.
-/

public section

open CategoryTheory Opposite

namespace TauCeti.Examples.CyclicCategoryDuality

open TauCeti.ParacyclicCategory in
/-- The self-duality of `Λ_∞` is the identity on objects. -/
example (n : ℕ) : dualEquiv.functor.obj (mk n) = op (mk n) :=
  rfl

/-- The self-duality of `Λ` is the identity on objects. -/
example (n : ℕ) :
    TauCeti.CyclicCategory.dualEquiv.functor.obj (TauCeti.CyclicCategory.mk n) =
      op (TauCeti.CyclicCategory.mk n) :=
  rfl

open TauCeti.ParacyclicCategory in
/-- In `Λ_∞`, the left adjoint of `τ_n = (x ↦ x - 1)` is `τ_n⁻¹ = (x ↦ x + 1)`. -/
example (n : ℕ) (y : ℤ) : leftAdjoint (τ n) y = y + 1 := by
  rw [leftAdjoint_τ, inv_τ_apply]

open TauCeti.ParacyclicCategory in
/-- In `Λ_∞`, the right adjoint of `τ_n` is also `τ_n⁻¹`, since `τ_n` is an isomorphism. -/
example (n : ℕ) : rightAdjoint (τ n) = leftAdjoint (τ n) := by
  rw [rightAdjoint_eq_of_gc (g := inv (τ n)) fun x y ↦ by
    rw [τ_apply, inv_τ_apply]
    exact sub_le_iff_le_add, leftAdjoint_τ]

/-- **Connes' self-duality sends `τ_n` to its inverse.** -/
example (n : ℕ) :
    TauCeti.CyclicCategory.dualEquiv.functor.map (TauCeti.CyclicCategory.τ n) =
      (inv (TauCeti.CyclicCategory.τ n)).op := by
  change (ParacyclicCategory.toCyclic.map
    (ParacyclicCategory.leftAdjoint (ParacyclicCategory.τ n))).op = _
  rw [ParacyclicCategory.leftAdjoint_τ, Functor.map_inv]
  rfl

open TauCeti.ParacyclicCategory in
/-- The map `x ↦ 2 x` of `[0] ⟶ [1]` in `Λ_∞`. -/
def double : mk 0 ⟶ mk 1 where
  toAddConstMap := ⟨fun x ↦ 2 * x, fun x ↦ by push_cast; ring⟩
  monotone _ _ h := by simpa using h

open TauCeti.ParacyclicCategory in
/-- The left adjoint of `x ↦ 2 x` is `y ↦ ⌈y / 2⌉ = -((-y) / 2)`, and its right adjoint is
`y ↦ ⌊y / 2⌋ = y / 2`: the two adjoints differ at odd `y`. -/
example : leftAdjoint double 1 = 1 ∧ rightAdjoint double 1 = 0 := by
  constructor
  · refine le_antisymm (((gc_leftAdjoint double) 1 1).2 (by decide)) ?_
    by_contra! h
    have := ((gc_leftAdjoint double) 1 0).1 (by omega)
    exact absurd this (by decide)
  · refine le_antisymm ?_ (((gc_rightAdjoint double) 0 1).1 (by decide))
    by_contra! h
    have := ((gc_rightAdjoint double) 1 1).2 (by omega)
    exact absurd this (by decide)

end TauCeti.Examples.CyclicCategoryDuality

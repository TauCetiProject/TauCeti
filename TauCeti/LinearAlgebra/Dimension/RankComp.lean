/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.LinearMap
public import Mathlib.LinearAlgebra.Dimension.RankNullity

/-!
# The Frobenius rank inequality

For composable linear maps `f`, `g`, `h` over a ring with rank–nullity (`HasRankNullity`), such as
a division ring or a commutative domain, the ranks of the composites satisfy
`rank (g ∘ f) + rank (h ∘ g) ≤ rank g + rank (h ∘ g ∘ f)`. The ranks are cardinals, and no
finiteness is assumed.

## Main results

* `LinearMap.lift_rank_comp_add_lift_rank_comp_le`: the inequality across universes.
* `LinearMap.rank_comp_add_rank_comp_le`: the inequality when the codomains of `g` and `h` lie in
  the same universe.
-/

public section

namespace LinearMap

universe v w

variable {R M M' : Type*} [Ring R] [AddCommMonoid M] [Module R M] [AddCommMonoid M'] [Module R M']
  {N : Type v} [HasRankNullity.{v} R] [AddCommGroup N] [Module R N]

/-- The **Frobenius rank inequality**, across universes: for composable linear maps `f`, `g`, `h`,
`rank (g ∘ f) + rank (h ∘ g) ≤ rank g + rank (h ∘ g ∘ f)`. -/
theorem lift_rank_comp_add_lift_rank_comp_le {P : Type w} [AddCommGroup P] [Module R P]
    (f : M →ₗ[R] M') (g : M' →ₗ[R] N) (h : N →ₗ[R] P) :
    Cardinal.lift.{w} (g ∘ₗ f).rank + Cardinal.lift.{v} (h ∘ₗ g).rank ≤
      Cardinal.lift.{w} g.rank + Cardinal.lift.{v} (h ∘ₗ g ∘ₗ f).rank := by
  -- `h` maps `range g` onto `range (h ∘ g)` and `range (g ∘ f)` onto `range (h ∘ g ∘ f)`, and its
  -- kernel on the smaller submodule `range (g ∘ f)` is contained in its kernel on `range g`
  have hker : Module.rank R ↥(range (g ∘ₗ f) ⊓ ker h) ≤ Module.rank R ↥(range g ⊓ ker h) :=
    Submodule.rank_mono (inf_le_inf_right _ (range_comp_le_range f g))
  rw [rank, rank, rank, rank, range_comp g h, range_comp (g ∘ₗ f) h,
    ← h.lift_rank_map_add_rank_inf_ker (range g),
    ← h.lift_rank_map_add_rank_inf_ker (range (g ∘ₗ f))]
  grw [hker]
  exact le_of_eq (by ac_rfl)

/-- The **Frobenius rank inequality**: for composable linear maps `f`, `g`, `h`,
`rank (g ∘ f) + rank (h ∘ g) ≤ rank g + rank (h ∘ g ∘ f)`. -/
theorem rank_comp_add_rank_comp_le {P : Type v} [AddCommGroup P] [Module R P]
    (f : M →ₗ[R] M') (g : M' →ₗ[R] N) (h : N →ₗ[R] P) :
    (g ∘ₗ f).rank + (h ∘ₗ g).rank ≤ g.rank + (h ∘ₗ g ∘ₗ f).rank := by
  simpa using lift_rank_comp_add_lift_rank_comp_le f g h

end LinearMap

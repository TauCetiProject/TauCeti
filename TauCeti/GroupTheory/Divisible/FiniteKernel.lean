/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.GroupTheory.Divisible
import TauCeti.GroupTheory.NormalSubgroup.FinitePower

/-!
# Commuting with a divisible group modulo a finite normal subgroup

Let `F : G → G'` be a homomorphism of groups with finite kernel, and let `A → G` be a homomorphism
from a divisible group. If the image of an element `g` of `G` commutes with the image of `A` in
`G'`, then `g` commutes with the image of `A` in `G`. So the centralizer of a divisible subgroup of
`G` is the inverse image of the centralizer of its image in `G'`. An example is an isogeny of
algebraic groups over an algebraically closed field, for the points of a torus.

## Main results

* `MonoidHom.commute_of_commute_map_of_isRootableBy`: commuting with the image of a rootable monoid
  can be checked modulo a finite kernel.
-/

public section

namespace MonoidHom

variable {G G' A : Type*} [Group G] [Monoid G'] [Monoid A] [IsRootableBy A ℕ]

/-- Let `F : G → G'` be a homomorphism of groups with finite kernel, and let `θ : A → G` be a
homomorphism from a rootable monoid. If the images of `g` and of every `θ a` in `G'` commute, then
`g` commutes with every `θ a`. -/
theorem commute_of_commute_map_of_isRootableBy {F : G →* G'} [Finite F.ker] (θ : A →* G) {g : G}
    (h : ∀ a, Commute (F g) (F (θ a))) (a : A) : Commute g (θ a) := by
  -- There is `m > 0` such that elements of `G` which agree modulo the kernel have the same `m`-th
  -- power. Write `θ a = (θ b) ^ m`, and compare `g * θ b * g⁻¹` and `θ b`.
  obtain ⟨b, rfl⟩ := IsRootableBy.exists_root a F.ker.quotientPowExponent_pos.ne'
  have hb : g * θ b * g⁻¹ / θ b ^ 1 ∈ F.ker := by
    rw [pow_one, div_mem_ker_iff, map_mul, map_mul, (h b).eq, mul_assoc, ← map_mul, mul_inv_cancel,
      map_one, mul_one]
  rw [map_pow]
  exact mul_inv_eq_iff_eq_mul.mp ((F.ker.conj_pow_quotientPowExponent hb).trans (pow_one _))

end MonoidHom

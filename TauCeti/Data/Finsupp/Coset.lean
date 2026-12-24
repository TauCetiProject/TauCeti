/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.GroupTheory.Coset.Defs

/-!
# Pushing a finitely supported function forward to the cosets of a subgroup

For a finitely supported function `f` on a group `G` and a subgroup `U`, the value of the
push-forward of `f` along `G → G ⧸ U` at the class of `g` is the sum of `f` over the coset `g U`
(`Finsupp.mapDomain_quotientGroupMk_apply`). The sum is finite, since `f` has finite support.
-/

public section

namespace Finsupp

/-- The push-forward of `f` to the left cosets of `U`, at the class of `g`, is the sum of the values
of `f` on the coset `g U`. -/
@[to_additive /-- The push-forward of `f` to the left cosets of `U`, at the class of `g`, is the sum
of the values of `f` on the coset `g + U`. -/]
theorem mapDomain_quotientGroupMk_apply {G A : Type*} [Group G] [AddCommMonoid A] (f : G →₀ A)
    (U : Subgroup G) (g : G) :
    mapDomain (QuotientGroup.mk : G → G ⧸ U) f (g : G ⧸ U) = ∑ᶠ u : U, f (g * u) := by
  classical
  have hinj : Function.Injective fun u : U ↦ g * u :=
    (mul_right_injective g).comp Subtype.val_injective
  rw [mapDomain_apply_eq_sum, ← finsum_mem_range (f := f) hinj]
  refine (finsum_mem_eq_sum_of_inter_support_eq f (Set.ext fun x ↦ ?_)).symm
  have hx : x ∈ Set.range (fun u : U ↦ g * u) ↔ (x : G ⧸ U) = g := by
    rw [eq_comm, QuotientGroup.eq]
    exact ⟨by rintro ⟨u, rfl⟩; simp, fun h ↦ ⟨⟨_, h⟩, mul_inv_cancel_left g x⟩⟩
  simp [-Set.mem_range, hx, and_comm]

end Finsupp

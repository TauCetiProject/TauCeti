/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.GroupTheory.Divisible
import Mathlib.Data.FunLike.Fintype
import Mathlib.GroupTheory.OrderOfElement

/-!
# Commuting with a divisible group modulo a finite normal subgroup

A divisible group acts trivially on every finite group. So if `A → G` is a homomorphism from a
divisible group, then the image of `A` centralizes every finite normal subgroup of `G`.

Let moreover `F : G → G'` be a homomorphism of groups with finite kernel. If the image of an element
`g` of `G` commutes with the image of `A` in `G'`, then `g` commutes with the image of `A` in `G`.
So the centralizer of a divisible subgroup of `G` is the inverse image of the centralizer of its
image in `G'`. An example is an isogeny of algebraic groups over an algebraically closed field, for
the points of a torus.

## Main results

* `MonoidHom.commute_of_mem_of_isRootableBy`: the image of a rootable monoid centralizes every
  finite normal subgroup.
* `MonoidHom.commute_of_commute_map_of_isRootableBy`: commuting with the image of a rootable monoid
  can be checked modulo a finite kernel.
-/

public section

namespace MonoidHom

variable {G G' A : Type*} [Group G] [Group G'] [Monoid A] [IsRootableBy A ℕ]

/-- The image of a homomorphism `θ : A → G` from a rootable monoid centralizes every finite normal
subgroup `N` of `G`. Indeed, `θ` induces a homomorphism from `A` to the finite group of
automorphisms of `N`, which is trivial. -/
theorem commute_of_mem_of_isRootableBy (θ : A →* G) (a : A) {N : Subgroup G} [N.Normal] [Finite N]
    {z : G} (hz : z ∈ N) : Commute (θ a) z := by
  have : Finite (MulAut N) := DFunLike.finite _
  obtain ⟨b, rfl⟩ := IsRootableBy.exists_root a (Nat.card_pos (α := MulAut N)).ne'
  have h : MulAut.conjNormal (θ b ^ Nat.card (MulAut N)) = (1 : MulAut N) := by
    rw [map_pow, pow_card_eq_one']
  have h' := congrArg Subtype.val (DFunLike.congr_fun h ⟨z, hz⟩)
  rw [MulAut.conjNormal_apply, MulAut.one_apply] at h'
  rw [map_pow]
  exact mul_inv_eq_iff_eq_mul.mp h'

/-- Let `F : G → G'` be a homomorphism of groups with finite kernel, and let `θ : A → G` be a
homomorphism from a rootable monoid. If the images of `g` and of every `θ a` in `G'` commute, then
`g` commutes with every `θ a`. Indeed, `a ↦ g (θ a) g⁻¹ (θ a)⁻¹` is a homomorphism from `A` to the
finite kernel. -/
theorem commute_of_commute_map_of_isRootableBy {F : G →* G'} [Finite F.ker] (θ : A →* G) {g : G}
    (h : ∀ a, Commute (F g) (F (θ a))) (a : A) : Commute g (θ a) := by
  obtain ⟨b, rfl⟩ := IsRootableBy.exists_root a (Nat.card_pos (α := F.ker)).ne'
  have hz : g * θ b * g⁻¹ * (θ b)⁻¹ ∈ F.ker := by
    rw [mem_ker, map_mul, map_mul, map_mul, map_inv, map_inv, (h b).eq, mul_inv_cancel_right,
      mul_inv_cancel]
  have hpow : (g * θ b * g⁻¹ * (θ b)⁻¹) ^ Nat.card F.ker = 1 :=
    congrArg Subtype.val (pow_card_eq_one' (x := (⟨_, hz⟩ : F.ker)))
  have key := (θ.commute_of_mem_of_isRootableBy b hz).symm.mul_pow (Nat.card F.ker)
  rw [hpow, one_mul, inv_mul_cancel_right, conj_pow, mul_inv_eq_iff_eq_mul] at key
  rwa [map_pow]

end MonoidHom

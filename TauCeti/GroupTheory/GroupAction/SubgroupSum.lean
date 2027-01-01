/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Perm.Finite

/-!
# Sums over subgroups acting on a finite set

Let a group `G` act on a finite set `X`, let `H` be a subgroup of `G` and `f : X → V` a function
with values in a commutative additive monoid. The group `H` may be infinite, but it acts through a
finite group of permutations of `X`. This file studies the sum of `f (σ x)` over the permutations
`σ` of `X` which come from `H` (`Subgroup.actionSum`), an unnormalized average of `f` over the orbit
`H x`.

The main result is a criterion to evaluate `∑ x, f x` when the action is transitive and the
multiplication by every nonzero natural number on `V` is injective (`HasUniqueDiv V`). Suppose that
`f` is constant on the orbit `H x₀`, and that the function `A : x ↦ H.actionSum f x` satisfies
`A (s x) = A x` for all `x` and all `s` in a set of generators of `G`. Then `A` is constant, and
`∑ x, f x = |X| f x₀`.

For a generator `s` outside `H` the condition `A (s x) = A x` can be checked in two steps, again
under `HasUniqueDiv V`. They concern a different invariance, in the function: that the translate
`y ↦ f (p y)` has the same sums over `H` as `f`.
* If there is a nonempty finite family of pairs `u i`, `v i` in `H` for which the sums over `i` of
  `f (s (u i) x)` and of `f ((v i) x)` agree for all `x`, then the translate of `f` by `s` has the
  same sums over `H` as `f`. This alone does not give `A (s x) = A x`.
* If the translates of `f` by all elements `p` of a subgroup `P` which contains `H` have the same
  sums over `H` as `f`, then `A (p x) = A x` for all `p` in `P`.

## Main definitions

* `Subgroup.actionSum`: the sum of `f (σ x)` over the permutations `σ` which come from `H`.

## Main results

* `Subgroup.actionSum_smul`, `Subgroup.actionSum_comp_smul`: invariance under `H`, in the point and
  in the function.
* `Subgroup.actionSum_smul_of_le`: if `H ≤ P` and the sums over `H` do not change when `f` is
  translated by `P`, then they are constant on the orbits of `P`.
* `Subgroup.actionSum_comp_smul_of_sum_eq`: a criterion for a translate of `f` to have the same sums
  over `H` as `f`.
* `Subgroup.sum_eq_card_nsmul_of_actionSum_smul`: the evaluation of `∑ x, f x`.
-/

public section

open MulAction Finset

namespace Subgroup

variable {G X V : Type*} [Group G] [MulAction G X] [Finite X] [AddCommMonoid V]

/-- The sum of `f (σ x)` over the permutations `σ` of the finite set `X` which come from the
subgroup `H` of the acting group. -/
noncomputable def actionSum (H : Subgroup G) (f : X → V) (x : X) : V :=
  have := Fintype.ofFinite (H.map (toPermHom G X))
  ∑ σ : H.map (toPermHom G X), f ((σ : Equiv.Perm X) x)

/-- The defining formula, for any `Fintype` instance on the group of permutations. -/
theorem actionSum_apply (H : Subgroup G) [Fintype (H.map (toPermHom G X))] (f : X → V) (x : X) :
    H.actionSum f x = ∑ σ : H.map (toPermHom G X), f ((σ : Equiv.Perm X) x) := by
  rw [actionSum]
  convert rfl

/-- The sums over `H` are constant on the orbits of `H`. -/
theorem actionSum_smul (H : Subgroup G) (f : X → V) {h : G} (hh : h ∈ H) (x : X) :
    H.actionSum f (h • x) = H.actionSum f x := by
  have := Fintype.ofFinite (H.map (toPermHom G X))
  simp only [actionSum_apply]
  exact Fintype.sum_equiv (Equiv.mulRight ⟨_, mem_map_of_mem (toPermHom G X) hh⟩) _ _ fun σ ↦ by simp

/-- The sums over `H` do not change when the function is translated by an element of `H`. -/
theorem actionSum_comp_smul (H : Subgroup G) (f : X → V) {h : G} (hh : h ∈ H) (x : X) :
    H.actionSum (fun y ↦ f (h • y)) x = H.actionSum f x := by
  have := Fintype.ofFinite (H.map (toPermHom G X))
  simp only [actionSum_apply]
  exact Fintype.sum_equiv (Equiv.mulLeft ⟨_, mem_map_of_mem (toPermHom G X) hh⟩) _ _ fun σ ↦ by simp

/-- The sums over `H` are additive in the function. -/
theorem actionSum_sum (H : Subgroup G) {ι : Type*} (s : Finset ι) (f : ι → X → V) (x : X) :
    H.actionSum (fun y ↦ ∑ i ∈ s, f i y) x = ∑ i ∈ s, H.actionSum (f i) x := by
  have := Fintype.ofFinite (H.map (toPermHom G X))
  simp only [actionSum_apply]
  exact sum_comm

/-- If `f` is constant on the orbit `H x`, then its sum over `H` at `x` is a multiple of `f x`. -/
theorem actionSum_of_forall_smul_eq (H : Subgroup G) {f : X → V} {x : X}
    (h : ∀ g ∈ H, f (g • x) = f x) :
    H.actionSum f x = Nat.card (H.map (toPermHom G X)) • f x := by
  have := Fintype.ofFinite (H.map (toPermHom G X))
  rw [actionSum_apply, Nat.card_eq_fintype_card, ← Finset.card_univ]
  refine sum_eq_card_nsmul fun σ _ ↦ ?_
  obtain ⟨_, g, hg, rfl⟩ := σ
  exact h g hg

/-- The sum over `X` of the sums over `H` is a multiple of the sum of `f`. -/
theorem sum_actionSum [Fintype X] (H : Subgroup G) (f : X → V) :
    ∑ x, H.actionSum f x = Nat.card (H.map (toPermHom G X)) • ∑ x, f x := by
  have := Fintype.ofFinite (H.map (toPermHom G X))
  simp only [actionSum_apply]
  rw [sum_comm, Nat.card_eq_fintype_card, ← Finset.card_univ]
  exact sum_eq_card_nsmul fun σ _ ↦ Equiv.sum_comp (σ : Equiv.Perm X) f

/-- If `H ≤ P` and the sums of `f` over `H` do not change when `f` is translated by `P`, then the
sums over `H` and over `P` are proportional. -/
theorem card_nsmul_actionSum_eq_of_le {H P : Subgroup G} (hHP : H ≤ P) {f : X → V}
    (hf : ∀ p ∈ P, ∀ x, H.actionSum (fun y ↦ f (p • y)) x = H.actionSum f x) (x : X) :
    Nat.card (H.map (toPermHom G X)) • P.actionSum f x =
      Nat.card (P.map (toPermHom G X)) • H.actionSum f x := by
  have := Fintype.ofFinite (H.map (toPermHom G X))
  have := Fintype.ofFinite (P.map (toPermHom G X))
  have h₁ : Nat.card (H.map (toPermHom G X)) • P.actionSum f x =
      ∑ σ : H.map (toPermHom G X), P.actionSum f ((σ : Equiv.Perm X) x) := by
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
    refine (sum_eq_card_nsmul fun σ _ ↦ ?_).symm
    obtain ⟨_, g, hg, rfl⟩ := σ
    exact P.actionSum_smul f (hHP hg) x
  have h₂ : Nat.card (P.map (toPermHom G X)) • H.actionSum f x =
      ∑ τ : P.map (toPermHom G X), H.actionSum (fun y ↦ f ((τ : Equiv.Perm X) y)) x := by
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
    refine (sum_eq_card_nsmul fun τ _ ↦ ?_).symm
    obtain ⟨_, g, hg, rfl⟩ := τ
    exact hf g hg x
  rw [h₁, h₂]
  simp only [actionSum_apply]
  exact sum_comm

/-- Suppose that multiplication by every nonzero natural number is injective on `V`. If `H ≤ P` and
the sums of `f` over `H` do not change when `f` is translated by `P`, then they are constant on the
orbits of `P`. -/
theorem actionSum_smul_of_le [HasUniqueDiv V] {H P : Subgroup G} (hHP : H ≤ P) {f : X → V}
    (hf : ∀ p ∈ P, ∀ x, H.actionSum (fun y ↦ f (p • y)) x = H.actionSum f x) {p : G} (hp : p ∈ P)
    (x : X) : H.actionSum f (p • x) = H.actionSum f x := by
  have := Nat.card_pos (α := P.map (toPermHom G X))
  refine nsmul_right_injective this.ne' ?_
  dsimp only
  rw [← card_nsmul_actionSum_eq_of_le hHP hf, ← card_nsmul_actionSum_eq_of_le hHP hf,
    P.actionSum_smul f hp]

/-- Suppose that multiplication by every nonzero natural number is injective on `V`. Let `s` be an
element of `G`, and let `u i` and `v i`, for `i` in a nonempty finite type, be elements of `H` such
that the sums of `f (s (u i) x)` and of `f ((v i) x)` over `i` agree for all `x`. Then the translate
of `f` by `s` has the same sums over `H` as `f`. -/
theorem actionSum_comp_smul_of_sum_eq [HasUniqueDiv V] (H : Subgroup G) {ι : Type*} [Fintype ι]
    [Nonempty ι] {f : X → V} {s : G} {u v : ι → G} (hu : ∀ i, u i ∈ H) (hv : ∀ i, v i ∈ H)
    (h : ∀ x, ∑ i, f (s • u i • x) = ∑ i, f (v i • x)) (x : X) :
    H.actionSum (fun y ↦ f (s • y)) x = H.actionSum f x := by
  refine nsmul_right_injective (Fintype.card_ne_zero (α := ι)) ?_
  dsimp only
  calc Fintype.card ι • H.actionSum (fun y ↦ f (s • y)) x
      = ∑ i, H.actionSum (fun y ↦ f (s • u i • y)) x := by
        rw [← card_univ]
        exact (sum_eq_card_nsmul fun i _ ↦
          H.actionSum_comp_smul (fun y ↦ f (s • y)) (hu i) x).symm
    _ = ∑ i, H.actionSum (fun y ↦ f (v i • y)) x := by
        rw [← actionSum_sum, ← actionSum_sum]
        simp only [h]
    _ = Fintype.card ι • H.actionSum f x := by
        rw [← card_univ]
        exact sum_eq_card_nsmul fun i _ ↦ H.actionSum_comp_smul f (hv i) x

/-- **Evaluation of a sum over a transitive finite set.** Suppose that multiplication by every
nonzero natural number is injective on `V`. If `f` is constant on the orbit `H x₀` and its sums over
`H`, as a function of the point, are invariant under a set of generators of `G`, then
`∑ x, f x = |X| f x₀`. -/
theorem sum_eq_card_nsmul_of_actionSum_smul [Fintype X] [IsPretransitive G X] [HasUniqueDiv V]
    (H : Subgroup G) {f : X → V} {S : Set G} (hS : Subgroup.closure S = ⊤)
    (h : ∀ g ∈ S, ∀ x, H.actionSum f (g • x) = H.actionSum f x) {x₀ : X}
    (h₀ : ∀ g ∈ H, f (g • x₀) = f x₀) :
    ∑ x, f x = Fintype.card X • f x₀ := by
  have hinv (g : G) : ∀ x, H.actionSum f (g • x) = H.actionSum f x := by
    induction (hS ▸ mem_top g : g ∈ Subgroup.closure S) using Subgroup.closure_induction with
    | mem g hg => exact h g hg
    | one => simp
    | mul a b _ _ ha hb => intro x; rw [mul_smul, ha, hb]
    | inv a _ ha => intro x; rw [← ha, smul_inv_smul]
  have hconst (x : X) : H.actionSum f x = Nat.card (H.map (toPermHom G X)) • f x₀ := by
    obtain ⟨g, rfl⟩ := exists_smul_eq G x₀ x
    rw [hinv, H.actionSum_of_forall_smul_eq h₀]
  have := Nat.card_pos (α := H.map (toPermHom G X))
  refine nsmul_right_injective this.ne' ?_
  dsimp only
  rw [← sum_actionSum, sum_congr rfl fun x _ ↦ hconst x, sum_const, card_univ, smul_comm]

end Subgroup

/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.Perm.Finite
import TauCeti.GroupTheory.Coset.Basic

/-!
# Sums over subgroups acting on a finite set

Let a group `G` act on a finite set `X`, let `H` be a subgroup of `G` and `f : X → V` a function
with values in a commutative additive monoid. The group `H` may be infinite, but it acts through a
finite group of permutations of `X`. This file studies the sum of `f (σ x)` over the permutations
`σ` of `X` which come from `H` (`Subgroup.actionSum`), an unnormalized average of `f` over the orbit
`H x`.

The main result is a criterion to evaluate `∑ x, f x`. If `f` is constant on the orbit `H x₀` and the
sums of `f` over `H` do not depend on the point, then `∑ x, f x = |X| f x₀`, provided that the order
of the group of permutations which come from `H` can be cancelled in `V`.

To see that the sums at `x` and at `s x` agree, for an element `s` of `G` outside `H`, one can
proceed in two steps.
* If there is a finite family of pairs `u i`, `v i` in `H` for which the sums over `i` of
  `f (s (u i) x)` and of `f ((v i) x)` agree for all `x`, then the translate `y ↦ f (s y)` has the
  same sums over `H` as `f`. Here the number of the indices `i` has to be cancelled. This is an
  invariance in the function, which alone does not give the one in the point.
* If `s` normalizes a subgroup `J` of `H`, and every element of `H` is a product `j u` with `j ∈ J`
  such that `u` fixes `x` and `f` is invariant under `u`, then the sum over `H` of the translate at
  `x` is the sum of `f` at `s x`. Here nothing has to be cancelled.

The numbers which have to be cancelled are explicit in the statements, in the form
`IsSMulRegular V n`, so that the results apply to a field `V` whose characteristic does not divide
them.

## Main definitions

* `Subgroup.actionSum`: the sum of `f (σ x)` over the permutations `σ` which come from `H`.

## Main results

* `Subgroup.actionSum_smul`, `Subgroup.actionSum_comp_smul`: invariance under `H`, in the point and
  in the function.
* `Subgroup.actionSum_smul_of_mem_normalizer`: the sum at `s x`, for `s` in the normalizer of `H`.
* `Subgroup.actionSum_eq_relIndex_nsmul_of_actionSum_smul`,
  `Subgroup.actionSum_eq_relIndex_nsmul_of_actionSum_comp_smul`: for `H ≤ P`, two criteria for the
  sum over `P` to be a multiple of the sum over `H`.
* `Subgroup.actionSum_comp_smul_of_sum_eq`: a criterion for a translate of `f` to have the same sums
  over `H` as `f`.
* `Subgroup.actionSum_smul_eq_of_forall_exists_eq_mul`: a criterion for the sums of `f` over `H` at
  `x` and at `s x` to agree.
* `Subgroup.sum_eq_card_nsmul_of_actionSum_eq`: the evaluation of `∑ x, f x`.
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
  exact Fintype.sum_equiv (Equiv.mulRight ⟨_, mem_map_of_mem (toPermHom G X) hh⟩) _ _ (by simp)

/-- The sums over `H` do not change when the function is translated by an element of `H`. -/
theorem actionSum_comp_smul (H : Subgroup G) (f : X → V) {h : G} (hh : h ∈ H) (x : X) :
    H.actionSum (fun y ↦ f (h • y)) x = H.actionSum f x := by
  have := Fintype.ofFinite (H.map (toPermHom G X))
  simp only [actionSum_apply]
  exact Fintype.sum_equiv (Equiv.mulLeft ⟨_, mem_map_of_mem (toPermHom G X) hh⟩) _ _ (by simp)

/-- The sums over `H` are additive in the function. -/
theorem actionSum_sum (H : Subgroup G) {ι : Type*} (s : Finset ι) (f : ι → X → V) (x : X) :
    H.actionSum (fun y ↦ ∑ i ∈ s, f i y) x = ∑ i ∈ s, H.actionSum (f i) x := by
  have := Fintype.ofFinite (H.map (toPermHom G X))
  simp only [actionSum_apply]
  exact sum_comm

/-- If `f` is constant on the orbit `H x`, then its sum over `H` at `x` is a multiple of `f x`. -/
theorem actionSum_eq_card_nsmul_of_forall_smul_eq (H : Subgroup G) {f : X → V} {x : X}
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

/-- If `s` normalizes `H`, then the sum of `f` over `H` at `s x` is the sum at `x` of the translate
of `f` by `s`. -/
theorem actionSum_smul_of_mem_normalizer {H : Subgroup G} {s : G} (hs : s ∈ normalizer (H : Set G))
    (f : X → V) (x : X) : H.actionSum f (s • x) = H.actionSum (fun y ↦ f (s • y)) x := by
  have := Fintype.ofFinite (H.map (toPermHom G X))
  simp only [actionSum_apply]
  have hs' := mem_normalizer_iff.1 (H.le_normalizer_map (toPermHom G X) (mem_map_of_mem _ hs))
  exact (Fintype.sum_equiv ((MulAut.conj (toPermHom G X s)).toEquiv.subtypeEquiv hs') _ _
    (by simp)).symm

omit [Finite X] in
/-- A sum over the permutations which come from `P`, by the left cosets of those which come from a
subgroup `H` of `P`. -/
private theorem sum_eq_sum_sum_out_mul {H P : Subgroup G} (hHP : H ≤ P)
    [Fintype (H.map (toPermHom G X))] [Fintype (P.map (toPermHom G X))]
    [Fintype (P.map (toPermHom G X) ⧸ (H.map (toPermHom G X)).subgroupOf (P.map (toPermHom G X)))]
    (F : Equiv.Perm X → V) :
    ∑ σ : P.map (toPermHom G X), F σ =
      ∑ q : P.map (toPermHom G X) ⧸ (H.map (toPermHom G X)).subgroupOf (P.map (toPermHom G X)),
        ∑ τ : H.map (toPermHom G X), F (q.out * τ) := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (groupEquivQuotientProdSubgroup.trans
    ((Equiv.refl _).prodCongr (subgroupOfEquivOfLe (map_mono hHP)).toEquiv)) _ _
    fun σ ↦ by simp [groupEquivQuotientProdSubgroup_apply]

/-- If `H ≤ P` and the sum of `f` over `H` at `x` does not change when `f` is translated by `P`,
then the sum of `f` over `P` at `x` is a multiple of the one over `H`. The factor is the index in the
groups of permutations. -/
theorem actionSum_eq_relIndex_nsmul_of_actionSum_comp_smul {H P : Subgroup G} (hHP : H ≤ P)
    {f : X → V} {x : X} (hf : ∀ p ∈ P, H.actionSum (fun y ↦ f (p • y)) x = H.actionSum f x) :
    P.actionSum f x =
      (H.map (toPermHom G X)).relIndex (P.map (toPermHom G X)) • H.actionSum f x := by
  have := Fintype.ofFinite (H.map (toPermHom G X))
  have := Fintype.ofFinite (P.map (toPermHom G X))
  have := Fintype.ofFinite
    (P.map (toPermHom G X) ⧸ (H.map (toPermHom G X)).subgroupOf (P.map (toPermHom G X)))
  rw [actionSum_apply, sum_eq_sum_sum_out_mul hHP fun σ ↦ f (σ x), relIndex, index,
    Nat.card_eq_fintype_card, ← Finset.card_univ]
  refine sum_eq_card_nsmul fun q _ ↦ ?_
  obtain ⟨p, hp, hq⟩ := q.out.property
  rw [← hf p hp, actionSum_apply, ← hq]
  simp

/-- If `H ≤ P` and the sums of `f` over `H` are constant on the orbit `P x`, then the sum of `f` over
`P` at `x` is a multiple of the one over `H`. The factor is the index in the groups of
permutations. -/
theorem actionSum_eq_relIndex_nsmul_of_actionSum_smul {H P : Subgroup G} (hHP : H ≤ P) {f : X → V}
    {x : X} (hf : ∀ p ∈ P, H.actionSum f (p • x) = H.actionSum f x) :
    P.actionSum f x =
      (H.map (toPermHom G X)).relIndex (P.map (toPermHom G X)) • H.actionSum f x := by
  have := Fintype.ofFinite (H.map (toPermHom G X))
  have := Fintype.ofFinite (P.map (toPermHom G X))
  have := Fintype.ofFinite
    (P.map (toPermHom G X) ⧸ (H.map (toPermHom G X)).subgroupOf (P.map (toPermHom G X)))
  -- pass to the inverses, which exchanges left and right cosets
  rw [actionSum_apply, ← Equiv.sum_comp (Equiv.inv _)]
  simp only [Equiv.inv_apply, InvMemClass.coe_inv]
  rw [sum_eq_sum_sum_out_mul hHP fun σ ↦ f (σ⁻¹ x), relIndex, index, Nat.card_eq_fintype_card,
    ← Finset.card_univ]
  refine sum_eq_card_nsmul fun q _ ↦ ?_
  obtain ⟨p, hp, hq⟩ := q.out.property
  rw [← hf p⁻¹ (inv_mem hp), actionSum_apply, ← Equiv.sum_comp (Equiv.inv _), ← hq]
  simp

/-- Let `u i` and `v i`, for `i` in a finite type `ι`, be elements of `H` such that the sums of
`f (s (u i) x)` and of `f ((v i) x)` over `i` agree for all `x`. If multiplication by the number of
elements of `ι` is injective on `V`, then the translate of `f` by `s` has the same sums over `H` as
`f`. -/
theorem actionSum_comp_smul_of_sum_eq (H : Subgroup G) {ι : Type*} [Fintype ι]
    (hι : IsSMulRegular V (Fintype.card ι)) {f : X → V} {s : G} {u v : ι → G} (hu : ∀ i, u i ∈ H)
    (hv : ∀ i, v i ∈ H) (h : ∀ x, ∑ i, f (s • u i • x) = ∑ i, f (v i • x)) (x : X) :
    H.actionSum (fun y ↦ f (s • y)) x = H.actionSum f x := by
  refine hι ?_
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

/-- Let `J ≤ H`, let `s` normalize `J`, and suppose that every element of `H` is a product `j u`
with `j ∈ J` such that `u` fixes `x` and `f` is invariant under `u`. If the translate of `f` by `s`
has the same sum over `H` at `x` as `f`, then the sums of `f` over `H` at `s x` and at `x` agree. -/
theorem actionSum_smul_eq_of_forall_exists_eq_mul {J H : Subgroup G} (hJH : J ≤ H) {s : G}
    (hs : s ∈ normalizer (J : Set G)) {f : X → V} {x : X}
    (hH : ∀ h ∈ H, ∃ j ∈ J, ∃ u, h = j * u ∧ u • x = x ∧ ∀ y, f (u • y) = f y)
    (hf : H.actionSum (fun y ↦ f (s • y)) x = H.actionSum f x) :
    H.actionSum f (s • x) = H.actionSum f x := by
  rw [← hf, actionSum_eq_relIndex_nsmul_of_actionSum_comp_smul hJH fun h hh ↦ ?_,
    actionSum_eq_relIndex_nsmul_of_actionSum_smul hJH fun h hh ↦ ?_, actionSum_smul_of_mem_normalizer hs]
  · obtain ⟨j, hj, u, rfl, hu, -⟩ := hH h hh
    rw [mul_smul, hu, J.actionSum_smul _ hj]
  · -- `h = u⁻¹ j⁻¹`, where `h⁻¹ = j u`
    obtain ⟨j, hj, u, hju, -, hu⟩ := hH h⁻¹ (inv_mem hh)
    have hfu (y : X) : f (h • y) = f (j⁻¹ • y) := by
      rw [← hu, ← mul_smul, eq_inv_of_mul_eq_one_right (a := j) (b := u * h)
        (by rw [← mul_assoc, ← hju, inv_mul_cancel])]
    simp only [hfu]
    exact J.actionSum_comp_smul f (inv_mem hj) _

/-- **Evaluation of a sum over a finite set.** Suppose that `f` is constant on the orbit `H x₀` and
that its sums over `H` do not depend on the point. If multiplication by the order of the group of
permutations which come from `H` is injective on `V`, then `∑ x, f x = |X| f x₀`. -/
theorem sum_eq_card_nsmul_of_actionSum_eq [Fintype X] (H : Subgroup G)
    (hH : IsSMulRegular V (Nat.card (H.map (toPermHom G X)))) {f : X → V} {x₀ : X}
    (h : ∀ x, H.actionSum f x = H.actionSum f x₀) (h₀ : ∀ g ∈ H, f (g • x₀) = f x₀) :
    ∑ x, f x = Fintype.card X • f x₀ := by
  refine hH ?_
  dsimp only
  rw [← sum_actionSum, sum_congr rfl fun x _ ↦ h x, sum_const, card_univ,
    H.actionSum_eq_card_nsmul_of_forall_smul_eq h₀, smul_comm]

end Subgroup

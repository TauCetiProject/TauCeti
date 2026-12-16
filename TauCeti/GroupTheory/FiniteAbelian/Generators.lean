/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.Data.ZMod.Basic

/-!
# A basis of a finite abelian group

By the structure theorem a finite abelian group is a product of cyclic groups. Read through the
generators of the factors, this says that a finite abelian group `G` has a finite family of
elements `σ i` that generates it and whose orders multiply to `|G|`
(`CommGroup.exists_closure_range_eq_top_and_prod_orderOf_eq_card`), each of order at least `2`.
The product formula is what distinguishes such a basis from an arbitrary finite generating family,
whose orders multiply to a multiple of `|G|`; it is the input to determinant arguments over the
group ring of `G`, where the order of each basis element appears as a diagonal entry.

Lifting a basis of `G ⧸ H` gives, for a subgroup `H` of finite index of a commutative group `G`,
finitely many elements `p i` and integers `n i ≥ 2` with `∏ n i = [G : H]`, `p i ^ n i ∈ H`, such
that `H` and the `p i` generate `G` (`Subgroup.exists_pow_mem_and_sup_closure_range_eq_top`). A
homomorphism that vanishes on `H` is then killed by `n i` at `p i`, and it is trivial as soon as it
vanishes at every `p i`
(`Subgroup.exists_pow_eq_one_and_eq_one_of_forall_apply_eq_one_of_le_ker`).
-/

public section

namespace CommGroup

/-- **A finite abelian group has a basis**: a finite generating family whose orders multiply to
the order of the group. None of its members is trivial: each has order at least `2`. -/
theorem exists_closure_range_eq_top_and_prod_orderOf_eq_card (G : Type*) [CommGroup G]
    [Finite G] : ∃ (ι : Type) (_ : Fintype ι) (σ : ι → G),
      Subgroup.closure (Set.range σ) = ⊤ ∧ ∏ i, orderOf (σ i) = Nat.card G ∧
        ∀ i, 1 < orderOf (σ i) := by
  classical
  obtain ⟨ι, _, n, hn, ⟨e⟩⟩ := equiv_prod_multiplicative_zmod_of_finite G
  have : ∀ i, NeZero (n i) := fun i ↦ ⟨by have := hn i; omega⟩
  let σ : ι → G := fun i ↦ e.symm (Pi.mulSingle i (.ofAdd 1))
  have hσ (i : ι) : orderOf (σ i) = n i := by
    simp [σ, orderOf_piMulSingle, ZMod.addOrderOf_one]
  refine ⟨ι, inferInstance, σ, eq_top_iff.2 fun x _ ↦ ?_, ?_, fun i ↦ hσ i ▸ hn i⟩
  · -- Every element is a product of powers of the generators of the cyclic factors.
    rw [← e.symm_apply_apply x, ← Finset.univ_prod_mulSingle (e x), map_prod]
    refine Subgroup.prod_mem _ fun i _ ↦ ?_
    obtain ⟨k, hk⟩ : ∃ k : ℕ, .ofAdd 1 ^ k = e x i := ⟨(e x i).toAdd.val, by simp [← ofAdd_nsmul]⟩
    rw [← hk, Pi.mulSingle_pow, map_pow]
    exact pow_mem (Subgroup.subset_closure (Set.mem_range_self i)) _
  · simp [hσ, Nat.card_congr e.toEquiv]

end CommGroup

namespace Subgroup

/-- **Finitely many points detecting a subgroup of finite index.** For a subgroup `H` of finite
index of a commutative group `G` there are finitely many elements `p i` and integers `n i ≥ 2`
with `∏ n i = [G : H]` and `p i ^ n i ∈ H`, such that `H` and the `p i` generate `G`: the `p i`
lift a basis of the finite abelian group `G ⧸ H`, and `n i` is the order of the class of `p i`. -/
theorem exists_pow_mem_and_sup_closure_range_eq_top {G : Type*} [CommGroup G] (H : Subgroup G)
    [H.FiniteIndex] : ∃ (ι : Type) (_ : Fintype ι) (p : ι → G) (n : ι → ℕ),
      (∀ i, 1 < n i) ∧ ∏ i, n i = H.index ∧ (∀ i, p i ^ n i ∈ H) ∧
        H ⊔ closure (Set.range p) = ⊤ := by
  obtain ⟨ι, _, σ, hσ, hprod, hord⟩ :=
    CommGroup.exists_closure_range_eq_top_and_prod_orderOf_eq_card (G ⧸ H)
  let p : ι → G := fun i ↦ (σ i).out
  have hp (i : ι) : (p i : G ⧸ H) = σ i := QuotientGroup.out_eq' (σ i)
  refine ⟨ι, inferInstance, p, fun i ↦ orderOf (σ i), hord, by rw [hprod, index], fun i ↦ ?_, ?_⟩
  · rw [← QuotientGroup.eq_one_iff]
    simp [hp]
  · -- The `p i` generate `G` modulo `H`, since their classes generate `G ⧸ H`.
    have hcomp : ⇑(QuotientGroup.mk' H) ∘ p = σ :=
      funext fun i ↦ by simp only [Function.comp_apply, QuotientGroup.mk'_apply, hp]
    have hmap : (closure (Set.range p)).map (QuotientGroup.mk' H) = ⊤ := by
      rw [MonoidHom.map_closure, ← Set.range_comp, hcomp, hσ]
    simpa [comap_map_eq, sup_comm] using congrArg (comap (QuotientGroup.mk' H)) hmap

/-- **Homomorphisms vanishing on a subgroup of finite index are detected at finitely many points.**
For a subgroup `H` of finite index of a commutative group `G` there are finitely many elements
`p i` and integers `n i ≥ 2` with `∏ n i = [G : H]` such that every homomorphism `f` from `G`
to a monoid with `H ≤ ker f` satisfies `f (p i) ^ n i = 1`, and is trivial if `f (p i) = 1` for
all `i`. -/
theorem exists_pow_eq_one_and_eq_one_of_forall_apply_eq_one_of_le_ker {G : Type*} [CommGroup G]
    (H : Subgroup G) [H.FiniteIndex] : ∃ (ι : Type) (_ : Fintype ι) (p : ι → G) (n : ι → ℕ),
      (∀ i, 1 < n i) ∧ ∏ i, n i = H.index ∧
        ∀ {M : Type*} [Monoid M] (f : G →* M), H ≤ f.ker →
          (∀ i, f (p i) ^ n i = 1) ∧ ((∀ i, f (p i) = 1) → f = 1) := by
  obtain ⟨ι, _, p, n, hn, hprod, hpow, hgen⟩ := H.exists_pow_mem_and_sup_closure_range_eq_top
  refine ⟨ι, inferInstance, p, n, hn, hprod, fun f hf ↦ ⟨fun i ↦ ?_, fun h ↦ ?_⟩⟩
  · rw [← map_pow]
    exact MonoidHom.mem_ker.1 (hf (hpow i))
  · -- `ker f` contains `H` and the `p i`, which together generate `G`.
    refine MonoidHom.ker_eq_top_iff.1 (top_le_iff.1 ?_)
    rw [← hgen]
    exact sup_le hf ((closure_le _).2 (Set.range_subset_iff.2 fun i ↦ MonoidHom.mem_ker.2 (h i)))

end Subgroup

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.UpperLower.CompleteLattice
public import Mathlib.SetTheory.Cardinal.Finite
import TauCeti.Data.Fin.Crossing
import TauCeti.Order.Fin.Basic

/-!
# Order-preserving maps to a finite chain and lower sets

An order-preserving map `f : P →o Fin m` from a preorder is determined by the lower sets
`{x | f x < i}` for `i = 0, 1, …, m`. They form a multichain `∅ = I₀ ⊆ I₁ ⊆ ⋯ ⊆ I_m = P`, and every
multichain of lower sets of `P` with these ends arises from exactly one `f`. The map `f` is
surjective exactly when all the inclusions are strict.

The order-preserving maps `P →o Fin (n + 1)` also correspond to the lower sets of `P × Fin n`: the
map `f` goes to `{(x, j) | f x + j < n}`. This reverses the pointwise order of maps.

No finiteness of `P` is needed.

## Main definitions

* `TauCeti.orderHomFinEquivMultichain`: the order-preserving maps `P →o Fin m` are the multichains
  of lower sets of `P` with `m` steps from `⊥` to `⊤`.
* `TauCeti.orderHomFinOrderIsoLowerSetProd`: the order-preserving maps `P →o Fin (n + 1)` are the
  lower sets of `P × Fin n`, in the reverse order.

## Main results

* `TauCeti.strictMono_orderHomFinEquivMultichain_iff`: surjective maps correspond to strictly
  increasing multichains.
* `TauCeti.natCard_orderHom_fin_eq_natCard_lowerSet`: the maps `P →o Fin (n + 1)` and the lower sets
  of `P × Fin n` are equinumerous.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, §3.5, Propositions 3.5.1 and
  3.5.2.
* The two correspondences and the treatment of surjective maps are adapted from
  `monotoneEquivMultichain`, `monotoneEquivLowerSetProd`,
  `numOrderPreservingMaps_eq_card_lowerSet_prod` and `numSurjOrderPreservingMaps_eq_chainCount` in
  [AxiomMath/EnumerativeCombinatorics](https://github.com/AxiomMath/EnumerativeCombinatorics),
  commit `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`, file
  `EnumerativeCombinatorics/Poset/LinearExtension.lean`, by Colin Defant (Apache-2.0).
-/

public section

open Function OrderDual

namespace TauCeti

variable {P : Type*} [Preorder P] {m n : ℕ}

section Multichain

/-- The multichain of the lower sets `{x | f x < i}` of an order-preserving map `f : P →o Fin m`. -/
private def toMultichain (f : P →o Fin m) :
    {t : Fin (m + 1) → LowerSet P // Monotone t ∧ t 0 = ⊥ ∧ t (Fin.last m) = ⊤} :=
  ⟨fun i => ⟨{x | (f x).castSucc < i}, (IsLowerSet.Iio i).preimage <|
      Fin.strictMono_castSucc.monotone.comp f.monotone⟩,
    fun _ _ hij _ hx => lt_of_lt_of_le hx hij,
    SetLike.ext fun _ => iff_of_false (Fin.not_lt_zero _) LowerSet.notMem_bot,
    SetLike.ext fun _ => iff_of_true (Fin.castSucc_lt_last _) LowerSet.mem_top⟩

private theorem mem_toMultichain {f : P →o Fin m} {i : Fin (m + 1)} {x : P} :
    x ∈ (toMultichain f).val i ↔ (f x).castSucc < i :=
  Iff.rfl

private theorem bijective_toMultichain : Bijective (toMultichain (P := P) (m := m)) := by
  refine ⟨fun f g hfg => OrderHom.ext _ _ <| funext fun x => ?_, fun ⟨t, ht, h0, hm⟩ => ?_⟩
  · refine Fin.castSucc_injective _ <| eq_of_forall_gt_iff fun i => ?_
    rw [← mem_toMultichain, ← mem_toMultichain, hfg]
  · -- `f x` is the step at which the multichain `t` reaches `x`
    choose f hf hf' using fun x => Fin.exists_not_castSucc_and_succ (x ∈ t ·)
      (h0 ▸ LowerSet.notMem_bot) (hm ▸ LowerSet.mem_top)
    have hmem (x : P) (i : Fin (m + 1)) : (f x).castSucc < i ↔ x ∈ t i :=
      ⟨fun h => ht (Fin.castSucc_lt_iff_succ_le.1 h) (hf' x),
        fun h => lt_of_not_ge fun hi => hf x (ht hi h)⟩
    refine ⟨⟨f, fun x y hxy => ?_⟩, Subtype.ext <| funext fun i => SetLike.ext fun x => hmem x i⟩
    exact Fin.castSucc_lt_succ_iff.1 ((hmem x _).2 ((t _).lower hxy (hf' y)))

variable (P m) in
/-- **Order-preserving maps to a chain are multichains of lower sets.** A map `f : P →o Fin m`
corresponds to the multichain `∅ = I₀ ⊆ I₁ ⊆ ⋯ ⊆ I_m = P` of the lower sets `Iᵢ = {x | f x < i}`. -/
noncomputable def orderHomFinEquivMultichain :
    (P →o Fin m) ≃
      {t : Fin (m + 1) → LowerSet P // Monotone t ∧ t 0 = ⊥ ∧ t (Fin.last m) = ⊤} :=
  Equiv.ofBijective toMultichain bijective_toMultichain

/-- The `i`-th lower set in the multichain of `f : P →o Fin m` is `{x | f x < i}`. -/
@[simp]
theorem mem_orderHomFinEquivMultichain {f : P →o Fin m} {i : Fin (m + 1)} {x : P} :
    x ∈ (orderHomFinEquivMultichain P m f).val i ↔ (f x).castSucc < i :=
  mem_toMultichain

/-- The map `f : P →o Fin m` of a multichain `t` of lower sets satisfies `f x < i` exactly when
`x ∈ t i`. -/
@[simp]
theorem castSucc_orderHomFinEquivMultichain_symm_lt
    {t : {t : Fin (m + 1) → LowerSet P // Monotone t ∧ t 0 = ⊥ ∧ t (Fin.last m) = ⊤}}
    {i : Fin (m + 1)} {x : P} :
    ((orderHomFinEquivMultichain P m).symm t x).castSucc < i ↔ x ∈ t.val i := by
  rw [← mem_orderHomFinEquivMultichain, Equiv.apply_symm_apply]

/-- The multichain of lower sets of `f : P →o Fin m` is strictly increasing exactly when `f` is
surjective. -/
@[simp]
theorem strictMono_orderHomFinEquivMultichain_iff {f : P →o Fin m} :
    StrictMono (orderHomFinEquivMultichain P m f).val ↔ Surjective f := by
  -- the `i`-th step adds the fiber of `f` over `i`
  have hstep (i : Fin m) : (orderHomFinEquivMultichain P m f).val i.castSucc <
      (orderHomFinEquivMultichain P m f).val i.succ ↔ ∃ x, f x = i := by
    rw [← LowerSet.coe_ssubset_coe, Set.ssubset_iff_of_subset <| LowerSet.coe_subset_coe.2 <|
      (orderHomFinEquivMultichain P m f).property.1 i.castSucc_le_succ]
    refine exists_congr fun x => ?_
    simp only [SetLike.mem_coe, mem_orderHomFinEquivMultichain, Fin.castSucc_lt_succ_iff,
      Fin.castSucc_lt_castSucc_iff, not_lt, le_antisymm_iff]
  exact Fin.strictMono_iff_lt_succ.trans (forall_congr' hstep)

end Multichain

section LowerSetProd

/-- The lower set `{(x, j) | f x + j < n}` of an order-preserving map `f : P →o Fin (n + 1)`. -/
private def toLowerSetProd (f : P →o Fin (n + 1)) : LowerSet (P × Fin n) where
  carrier := {p | f p.1 ≤ p.2.rev.castSucc}
  lower' _ _ hqp hp := (f.monotone hqp.1).trans <| le_trans hp <|
    Fin.castSucc_le_castSucc_iff.2 (Fin.rev_le_rev.2 hqp.2)

private theorem mem_toLowerSetProd {f : P →o Fin (n + 1)} {x : P} {j : Fin n} :
    (x, j) ∈ toLowerSetProd f ↔ f x ≤ j.rev.castSucc :=
  Iff.rfl

private theorem toLowerSetProd_le_iff {f g : P →o Fin (n + 1)} :
    toLowerSetProd g ≤ toLowerSetProd f ↔ f ≤ g := by
  refine ⟨fun h x => ?_, fun h p hp => (h p.1).trans hp⟩
  induction hx : g x using Fin.lastCases with
  | last => exact Fin.le_last _
  | cast j =>
    have hj : (x, j.rev) ∈ toLowerSetProd f :=
      h (mem_toLowerSetProd.2 (by rw [Fin.rev_rev, hx]))
    rwa [mem_toLowerSetProd, Fin.rev_rev] at hj

private theorem surjective_toLowerSetProd : Surjective (toLowerSetProd (P := P) (n := n)) := by
  intro L
  -- `k x` is the number of `j` with `(x, j) ∈ L`
  choose k hk using fun x => Fin.exists_forall_iff_val_lt (Q := fun j : Fin n => (x, j) ∈ L)
    fun i j hij hj => L.lower (Prod.mk_le_mk.2 ⟨le_rfl, hij⟩) hj
  have hanti : Antitone k := fun x y hxy => by
    by_contra! hlt
    have hy : (y, (⟨k x, by omega⟩ : Fin n)) ∈ L := (hk y _).2 hlt
    exact lt_irrefl _ ((hk x _).1 (L.lower (Prod.mk_le_mk.2 ⟨hxy, le_rfl⟩) hy))
  obtain ⟨f, hf⟩ : ∃ f : P →o Fin (n + 1), ∀ x, f x = (k x).rev :=
    ⟨⟨fun x => (k x).rev, fun x y hxy => Fin.rev_le_rev.2 (hanti hxy)⟩, fun _ => rfl⟩
  refine ⟨f, SetLike.ext fun ⟨x, j⟩ => ?_⟩
  rw [mem_toLowerSetProd, hk, hf, Fin.le_def]
  simp only [Fin.val_rev, Fin.val_castSucc]
  omega

variable (P n) in
/-- **Order-preserving maps to a chain are lower sets of a product.** A map `f : P →o Fin (n + 1)`
corresponds to the lower set `{(x, j) | f x + j < n}` of `P × Fin n`. Larger maps have smaller lower
sets. -/
noncomputable def orderHomFinOrderIsoLowerSetProd :
    (P →o Fin (n + 1)) ≃o (LowerSet (P × Fin n))ᵒᵈ :=
  OrderIso.ofSurjective (OrderEmbedding.ofMapLEIff (toDual ∘ toLowerSetProd) fun _ _ =>
    toDual_le_toDual.trans toLowerSetProd_le_iff) (toDual.surjective.comp surjective_toLowerSetProd)

/-- The lower set of `f : P →o Fin (n + 1)` consists of the pairs `(x, j)` with `f x + j < n`, that
is, with `f x ≤ n - 1 - j`. -/
@[simp]
theorem mem_ofDual_orderHomFinOrderIsoLowerSetProd {f : P →o Fin (n + 1)} {x : P} {j : Fin n} :
    (x, j) ∈ ofDual (orderHomFinOrderIsoLowerSetProd P n f) ↔ f x ≤ j.rev.castSucc :=
  mem_toLowerSetProd

/-- The map `f : P →o Fin (n + 1)` of a lower set `L` of `P × Fin n` satisfies `f x + j < n`, that
is, `f x ≤ n - 1 - j`, exactly when `(x, j) ∈ L`. -/
@[simp]
theorem orderHomFinOrderIsoLowerSetProd_symm_le {L : (LowerSet (P × Fin n))ᵒᵈ} {x : P} {j : Fin n} :
    (orderHomFinOrderIsoLowerSetProd P n).symm L x ≤ j.rev.castSucc ↔ (x, j) ∈ ofDual L := by
  rw [← mem_ofDual_orderHomFinOrderIsoLowerSetProd, OrderIso.apply_symm_apply]

variable (P n) in
/-- There are as many order-preserving maps from `P` to a chain with `n + 1` elements as lower sets
of `P × Fin n`. -/
theorem natCard_orderHom_fin_eq_natCard_lowerSet :
    Nat.card (P →o Fin (n + 1)) = Nat.card (LowerSet (P × Fin n)) :=
  Nat.card_congr ((orderHomFinOrderIsoLowerSetProd P n).toEquiv.trans ofDual)

end LowerSetProd

end TauCeti

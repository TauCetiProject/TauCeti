/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Fintype.Fiber.Basic
import TauCeti.Logic.Equiv.Basic
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Sort
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Pairwise
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Fin.VecNotation
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Logic.Equiv.Embedding
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Ring

/-! # Counting embeddings

The injective maps `α → β` between finite types correspond to the embeddings `α ↪ β`, so there
are `(card β).descFactorial (card α)` of them. We restate `Fintype.card_embedding_eq` for the
subtype of injective functions, the form in which counts over injective tuples `Fin n → V` are
taken, and as a count `Nat.card` that also holds when `β` is infinite. A map `α → β` fails to be
injective when it identifies two distinct points `i` and `j`, and there are `card β ^ (card α - 1)`
maps with `f i = f j`.

We also count embeddings into prescribed cells. Given a family `c : ι → Finset V` of cells, we
count the embeddings `f : ι ↪ V` with `f i ∈ c i` for every `i`. When the cells are taken from a
pairwise disjoint family, injectivity only constrains indices sharing a cell, so the count factors
over the cells: a cell `A` hosting `m` indices contributes the falling factorial
`(#A).descFactorial m`, and an unused cell contributes one. In particular, distinct cells
contribute just their sizes, and in general the count is at most the product of the sizes of the
cells. Taking as cells the labels whose point lies in each of a family of pairwise disjoint windows
counts the injective tuples of labels with their points in prescribed windows.

Summing over the injective `(n + 1)`-tuples, one can sum over the injective `n`-tuples and a last
entry outside their range. Summing a product `∏ₚ h (e p)` over the injective `k`-tuples `e`
counts each `k`-element subset `k!` times. For nonnegative weights, this sum is at most the sum
`(∑ᵢ h i) ^ k` over all `k`-tuples, and it falls short of it by at most
`(k.choose 2) (∑ᵢ h i ^ 2) (∑ᵢ h i) ^ (k - 2)`, the weight of the tuples with a collision, each
counted once for every pair of positions with equal entries.
Realizing counts `a j` by the labels `Σ j, Fin (a j)` turns weighted sums of products of falling
factorials of the counts over the assignments of `k` indices to cells into sums over injective
tuples of labels; with unit weights this is
Vandermonde's identity for falling factorials, `∑_c ∏ⱼ (a j)^{(nⱼ)} = (∑ⱼ a j)^{(k)}`. Dividing
the sums over the injective `k`-tuples by `k!` and summing over `k` gives the exponential
generating function `∏ᵢ (1 + h i)`, and so expands `∏ⱼ (1 + w j) ^ a j` in falling factorials of
the counts.

Finally, we bound the embeddings with prescribed values on part of the domain. An embedding
`f : β ↪ V` with `f ∘ e = x` along an embedding `e : α ↪ β` is determined by its values off the
range of `e`, so there are at most `card V ^ (card β - card α)` of them. When `β` is a linear
order, summing over the `(card β).choose m` increasing tuples `g : Fin m ↪o β` bounds the
embeddings sending some increasing `m`-tuple into a prescribed set `T` of `m`-tuples.

## Main results

* `Fintype.card_subtype_injective`: there are `(card β).descFactorial (card α)` injective maps
  `α → β`.
* `Fintype.card_eq_card_add_one_of_range_eq_compl_singleton`: if an injective map `α → β` misses
  exactly one point, then `card β = card α + 1`.
* `Nat.card_embedding_eq`: a finite type `ι` embeds into `V` in
  `(Nat.card V).descFactorial (Nat.card ι)` ways, also when `V` is infinite.
* `Fintype.card_subtype_apply_eq_apply`: there are `card β ^ (card α - 1)` maps `α → β`
  identifying two given distinct points.
* `Equiv.embeddingMemEquivPi`: over a pairwise disjoint family of cells, the embeddings into the
  cells are the families of embeddings, one for each cell, of the indices assigned to that cell.
* `Nat.card_embedding_mem_eq_prod_descFactorial`: the count over a pairwise disjoint family
  of cells is the product of falling factorials of the cell sizes at the occurrence counts.
* `Fintype.prod_embedding_snoc`, `Fintype.sum_embedding_snoc`: a product or sum over the
  injective `(n + 1)`-tuples is one over the injective `n`-tuples and a new last entry.
* `TauCeti.sum_embedding_map_univ_eq_factorial_nsmul_sum_powersetCard`: a sum over injective tuples
  of a function of the image is `k!` times the sum over `k`-element subsets;
  `TauCeti.sum_embedding_prod_eq_factorial_mul_sum_powersetCard` is the case of products, and
  `Finset.sum_embedding_prod_eq_factorial_mul_sum_powersetCard` is that case for the injective
  tuples of elements of a finset.
* `Fintype.sum_embedding_le_sum_of_nonneg`: a sum of nonnegative terms over the injective maps is at
  most the sum over all maps.
* `Fintype.sum_prod_mul_apply_eq`: summing `(∏ₚ f (t p)) * f (t q)` over all `r`-tuples `t` gives
  `(∑ᵢ f i ^ 2) (∑ᵢ f i) ^ (r - 1)`.
* `TauCeti.sum_embedding_prod_le_sum_pow`, `TauCeti.sum_pow_le_sum_embedding_prod_add`: for
  nonnegative weights, `∑ₑ ∏ₚ h (e p) ≤ (∑ᵢ h i) ^ k` over the injective `k`-tuples `e`, with
  error at most `(k.choose 2) (∑ᵢ h i ^ 2) (∑ᵢ h i) ^ (k - 2)`.
* `Finset.factorial_mul_sum_powersetCard_prod_le_sum_pow`,
  `Finset.sum_pow_le_factorial_mul_sum_powersetCard_prod_add`: the same two bounds for `k!` times
  the elementary symmetric sum of nonnegative weights on a finset.
* `TauCeti.sum_prod_mul_prod_descFactorial_eq_sum_embedding`,
  `TauCeti.sum_prod_descFactorial_eq_descFactorial_sum`: weighted sums of products of falling
  factorials over assignments, and Vandermonde's identity for falling factorials.
* `TauCeti.sum_range_inv_factorial_mul_sum_embedding_prod`,
  `TauCeti.sum_range_inv_factorial_mul_sum_prod_mul_prod_descFactorial`: in a semifield of
  characteristic zero, the exponential generating function of the sums over injective tuples, and
  the expansion of `∏ⱼ (1 + w j) ^ a j` in falling factorials of the counts `a j`.
* `Nat.card_embedding_mem_eq_prod_of_injective`: for distinct disjoint cells, the count is the
  product of the cell sizes.
* `Nat.card_embedding_mem_le_prod`: the count never exceeds the product of the cell sizes.
* `TauCeti.natCard_embedding_map_univ_eq_factorial`: an `n`-element type maps onto a prescribed
  `n`-element finset by exactly `n!` embeddings.
* `TauCeti.card_filter_embedding_forall_mem_eq_prod_descFactorial`: for pairwise disjoint windows
  `B j`, the injective `k`-tuples of labels whose `p`th point lies in `B (c p)` number
  `∏ⱼ Nⱼ (Nⱼ - 1) ⋯ (Nⱼ - kⱼ + 1)`. These are the factorial count moments of a finite point
  configuration.
* `Function.Embedding.natCard_embedding_comp_eq_le`: at most `card V ^ (card β - card α)`
  embeddings `f : β ↪ V` satisfy `f ∘ e = x`.
* `Finset.natCard_embedding_exists_comp_mem_le`: at most
  `(card β).choose m * #T * card V ^ (card β - m)` embeddings send some increasing `m`-tuple
  into `T`.
* `Finset.card_filter_injective_exists_mem_le`: at most `n * #B * card V ^ (n - 1)` injective
  `n`-tuples meet a prescribed set `B` of vertices.
* `TauCeti.card_filter_injective_mem_range_and_mem_range_eq`: the number of injective maps whose
  range contains two given distinct elements does not depend on which two.
* `TauCeti.descFactorial_two_mul_card_filter_injective_mem_range_and_mem_range`: for
  injective maps `ι → κ`, that number times `(card κ).descFactorial 2` is
  `(card κ).descFactorial (card ι) * (card ι).descFactorial 2`.
* `TauCeti.card_filter_injective` counts injections by filtering all functions.
* For maps between finite types of sizes `k` and `n`, `TauCeti.card_filter_injective_apply_eq`
  gives equal counts of injections for each value at a fixed coordinate. Hence
  `TauCeti.natCast_mul_sum_filter_injective_sum_apply` gives
  `n ∑_f ∑_j φ (f j) = k (n)ₖ ∑_i φ i`.
* `Finset.card_filter_apply_mem_and_apply_mem_eq` counts maps sending two given distinct
  coordinates into a set `R`.
* `TauCeti.card_filter_exists_ne_apply_mem_range_le` bounds the number of maps with two
  distinct coordinates taking values in the range of a fixed map.

The last four results are adapted from B. Braams, `lean-CKSD`
(<https://github.com/bjbraams/lean-CKSD>), file `CKSD/Asymptotics/UStatistics/Projection.lean`.
-/

public section

open Finset Function

namespace Fintype

/-- There are `(card β).descFactorial (card α)` injective maps `α → β`; for instance
`|V| (|V| - 1) (|V| - 2)` injective triples `Fin 3 → V`. This is `Fintype.card_embedding_eq` for
the subtype of injective functions. -/
theorem card_subtype_injective {α β : Type*} [Fintype α] [Fintype β]
    [Fintype {f : α → β // Function.Injective f}] :
    card {f : α → β // Function.Injective f} = (card β).descFactorial (card α) := by
  rw [card_congr (Equiv.subtypeInjectiveEquivEmbedding _ _), card_embedding_eq]

/-- There are `card β ^ (card α - 1)` maps `f : α → β` with `f i = f j` at two distinct points:
such a map is determined by its values away from `j`. -/
theorem card_subtype_apply_eq_apply {α β : Type*} [Fintype α] [Fintype β] {i j : α}
    (hij : i ≠ j) [Fintype {f : α → β // f i = f j}] :
    card {f : α → β // f i = f j} = card β ^ (card α - 1) := by
  classical
  rw [card_congr (Equiv.subtypeApplyEqApplyEquivFun hij), card_fun, card_subtype_compl]
  simp

/-- **Products over injective tuples by their last entry.** An injective `(n + 1)`-tuple is an
injective `n`-tuple `σ` with a last entry outside the range of `σ` appended by `Fin.snoc`. -/
@[to_additive /-- **Summing over injective tuples by their last entry.** An injective
`(n + 1)`-tuple is an injective `n`-tuple `σ` with a last entry outside the range of `σ` appended
by `Fin.snoc`. -/]
theorem prod_embedding_snoc {ι M : Type*} [Fintype ι] [DecidableEq ι] [CommMonoid M] (n : ℕ)
    (f : (Fin (n + 1) → ι) → M) :
    ∏ τ : Fin (n + 1) ↪ ι, f τ =
      ∏ σ : Fin n ↪ ι, ∏ i ∈ ({i | i ∉ Set.range σ} : Finset ι), f (Fin.snoc σ i) := by
  -- `τ` corresponds to its restriction along `Fin.castSucc` and its value at `Fin.last n`
  let e : (Fin (n + 1) ↪ ι) ≃ Σ σ : Fin n ↪ ι, {i // i ∉ Set.range σ} :=
    ((finSuccEquivLast (n := n)).embeddingCongr (Equiv.refl ι)).trans
      (Function.Embedding.optionEmbeddingEquiv (Fin n) ι)
  have he (p : Σ σ : Fin n ↪ ι, {i // i ∉ Set.range σ}) :
      (e.symm p : Fin (n + 1) → ι) = Fin.snoc p.1 p.2.val := by
    ext j
    induction j using Fin.lastCases <;> simp [e]
  rw [← e.symm.prod_comp, prod_sigma]
  refine Finset.prod_congr rfl fun σ _ ↦ ?_
  simp only [he]
  exact (Finset.prod_subtype _ (fun i ↦ by simp) fun i ↦ f (Fin.snoc σ i)).symm

/-- A sum of nonnegative terms over the injective maps `α → β`, the embeddings `α ↪ β`, is at
most the sum over all maps `α → β`. -/
theorem sum_embedding_le_sum_of_nonneg {α β M : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [AddCommMonoid M] [PartialOrder M] [IsOrderedAddMonoid M] {F : (α → β) → M}
    (hF : ∀ t, 0 ≤ F t) : ∑ σ : α ↪ β, F σ ≤ ∑ t, F t :=
  calc ∑ σ : α ↪ β, F σ = ∑ t ∈ univ.map ⟨_, DFunLike.coe_injective⟩, F t :=
        (sum_map univ ⟨_, DFunLike.coe_injective⟩ F).symm
    _ ≤ ∑ t, F t := sum_le_univ_sum_of_nonneg hF

/-- Summing `(∏ₚ f (t p)) * f (t q)` over all `r`-tuples `t` gives
`(∑ᵢ f i ^ 2) (∑ᵢ f i) ^ (r - 1)`: the entry at `q` carries the weight `f i ^ 2`, the others the
weight `f i`. -/
theorem sum_prod_mul_apply_eq {ι R : Type*} [Fintype ι] [CommSemiring R] (f : ι → R)
    {r : ℕ} (q : Fin r) :
    ∑ t : Fin r → ι, (∏ p, f (t p)) * f (t q) = (∑ i, f i ^ 2) * (∑ i, f i) ^ (r - 1) := by
  classical
  have h (t : Fin r → ι) :
      (∏ p, f (t p)) * f (t q) = ∏ p, f (t p) * if p = q then f (t p) else 1 := by
    rw [prod_mul_distrib, Fintype.prod_ite_eq']
  simp_rw [h]
  rw [← Fintype.prod_sum (fun p i ↦ f i * if p = q then f i else 1),
    ← mul_prod_erase univ _ (mem_univ q)]
  have hne (p : Fin r) (hp : p ∈ univ.erase q) :
      (∑ i, f i * if p = q then f i else 1) = ∑ i, f i := by simp [ne_of_mem_erase hp]
  rw [Finset.prod_congr rfl hne]
  simp [sq]

/-- If an injective map `f : α → β` between finite types misses exactly one point, then `β` has one
more element than `α`. -/
theorem card_eq_card_add_one_of_range_eq_compl_singleton {α β : Type*} [Fintype α] [Fintype β]
    {f : α → β} (hf : Function.Injective f) {b : β} (hb : Set.range f = {b}ᶜ) :
    card β = card α + 1 := by
  classical
  rw [← Set.card_range_of_injective hf]
  simp [hb, Finset.filter_ne', Nat.sub_add_cancel (card_pos_iff.2 ⟨b⟩)]

end Fintype

namespace Equiv

variable {ι V : Type*} {c : ι → Finset V} {s : Finset (Finset V)}

/-- For a fixed index `i`, the value at `i` of the embedding attached to the cell of `i` does not
depend on how this cell is written: `c i` can be replaced by any `A ∈ s` with `c i = A`. -/
private theorem embeddingMemEquivPi_aux (hs : ∀ i, c i ∈ s)
    (g : (A : s) → ({i // c i = A.val} ↪ A.val)) (A : s) (i : ι) (hi : c i = A.val) :
    (g ⟨c i, hs i⟩ ⟨i, rfl⟩ : V) = g A ⟨i, hi⟩ := by
  obtain ⟨A, hA⟩ := A
  obtain rfl : c i = A := hi
  rfl

/-- Gluing a family of cellwise embeddings into disjoint cells gives an injective map. -/
private theorem embeddingMemEquivPi_injective (hs : ∀ i, c i ∈ s)
    (hdisj : (s : Set (Finset V)).PairwiseDisjoint id) (g : (A : s) → ({i // c i = A.val} ↪ A.val))
        :
    Injective fun i ↦ (g ⟨c i, hs i⟩ ⟨i, rfl⟩ : V) := by
  intro i j hij
  beta_reduce at hij
  -- A common value forces a common cell, inside which `g` is injective.
  have hc : c j = c i :=
    hdisj.elim_finset (hs j) (hs i) _ (g ⟨c j, hs j⟩ ⟨j, rfl⟩).property (hij ▸ (g ⟨c i, hs i⟩ ⟨i,
        rfl⟩).property)
  have h := embeddingMemEquivPi_aux hs g ⟨c i, hs i⟩ j hc
  rw [← hij] at h
  exact congrArg Subtype.val (Subtype.ext_iff.2 h |> (g _).injective)

variable (c) in
/-- **Embeddings into disjoint cells, cell by cell.** If the cells `c i` lie in a pairwise
disjoint family `s`, an embedding `f : ι ↪ V` with `f i ∈ c i` for all `i` is the same as a
family, indexed by the cells `A ∈ s`, of embeddings of the indices assigned to `A` into `A`. -/
def embeddingMemEquivPi (hs : ∀ i, c i ∈ s) (hdisj : (s : Set (Finset V)).PairwiseDisjoint id) :
    {f : ι ↪ V // ∀ i, f i ∈ c i} ≃ ((A : s) → ({i // c i = A.val} ↪ A.val)) where
  toFun f _ := ⟨fun x ↦ ⟨f.val x.val, Eq.subst (motive := (f.val x.val ∈ ·)) x.property
      (f.property x.val)⟩,
    fun _ _ h ↦ Subtype.ext (f.val.injective (congrArg Subtype.val h))⟩
  invFun g := ⟨⟨fun i ↦ g ⟨c i, hs i⟩ ⟨i, rfl⟩, embeddingMemEquivPi_injective hs hdisj g⟩,
    fun i ↦ (g ⟨c i, hs i⟩ ⟨i, rfl⟩).property⟩
  left_inv _ := rfl
  right_inv g := funext fun A ↦ Embedding.ext fun x ↦
    Subtype.ext (embeddingMemEquivPi_aux hs g A x.val x.property)

@[simp]
theorem embeddingMemEquivPi_apply_apply_coe (hs : ∀ i, c i ∈ s)
    (hdisj : (s : Set (Finset V)).PairwiseDisjoint id) (f : {f : ι ↪ V // ∀ i, f i ∈ c i}) (A : s)
    (x : {i // c i = A.val}) : (embeddingMemEquivPi c hs hdisj f A x : V) = f.val x.val :=
  (rfl)

@[simp]
theorem embeddingMemEquivPi_symm_apply_coe_apply (hs : ∀ i, c i ∈ s)
    (hdisj : (s : Set (Finset V)).PairwiseDisjoint id) (g : (A : s) → ({i // c i = A.val} ↪ A.val))
    (i : ι) : ((embeddingMemEquivPi c hs hdisj).symm g).val i = g ⟨c i, hs i⟩ ⟨i, rfl⟩ :=
  (rfl)

end Equiv

namespace Nat

variable {ι V : Type*}

/-- A finite type `ι` embeds into `V` in `(Nat.card V).descFactorial (Nat.card ι)` ways. This is
`Fintype.card_embedding_eq` without finiteness of `V`: when `V` is infinite and `ι` is nonempty
there are infinitely many embeddings, and both sides vanish. -/
@[simp]
theorem card_embedding_eq [Finite ι] :
    Nat.card (ι ↪ V) = (Nat.card V).descFactorial (Nat.card ι) := by
  classical
  have := Fintype.ofFinite ι
  rcases finite_or_infinite V with hV | hV
  · have := Fintype.ofFinite V
    simp only [Nat.card_eq_fintype_card, Fintype.card_embedding_eq]
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  -- Evaluation at a point is onto `V`: compose one embedding with a swap.
  have : Infinite (ι ↪ V) := by
    let e : ι ↪ V :=
      (Fintype.equivFin ι).toEmbedding.trans (Fin.valEmbedding.trans (Infinite.natEmbedding V))
    refine Infinite.of_surjective (fun f : ι ↪ V ↦ f hι.some) fun v ↦ ?_
    exact ⟨e.trans (Equiv.swap (e hι.some) v).toEmbedding, by simp⟩
  rw [Nat.card_eq_zero_of_infinite, Nat.card_eq_zero_of_infinite,
    Nat.descFactorial_of_lt Nat.card_pos]

/-- **Embeddings into disjoint cells.** If the cells `c i` lie in a pairwise disjoint family `s`,
then the embeddings `f : ι ↪ V` with `f i ∈ c i` for all `i` are counted cell by cell: each cell
`A ∈ s` contributes the falling factorial of its size at the number of indices assigned to it. -/
theorem card_embedding_mem_eq_prod_descFactorial [Finite ι] (c : ι → Finset V)
    {s : Finset (Finset V)} (hs : ∀ i, c i ∈ s) (hdisj : (s : Set (Finset V)).PairwiseDisjoint id) :
    Nat.card {f : ι ↪ V // ∀ i, f i ∈ c i} = ∏ A ∈ s, (#A).descFactorial (occCount c A) := by
  classical
  have := Fintype.ofFinite ι
  rw [Nat.card_congr (Equiv.embeddingMemEquivPi c hs hdisj), Nat.card_eq_fintype_card,
    Fintype.card_pi, ← prod_coe_sort s]
  refine Finset.prod_congr rfl fun A _ ↦ ?_
  rw [Fintype.card_embedding_eq, Fintype.card_coe, occCount_def, Nat.card_eq_fintype_card]

/-- **Embeddings into distinct disjoint cells.** If the cells `c i` are pairwise distinct members
of a pairwise disjoint family, the embeddings `f : ι ↪ V` with `f i ∈ c i` for all `i` are counted
by the product of the cell sizes. -/
theorem card_embedding_mem_eq_prod_of_injective [Fintype ι] {c : ι → Finset V} (hc : Injective c)
    {s : Finset (Finset V)} (hs : ∀ i, c i ∈ s)
    (hdisj : (s : Set (Finset V)).PairwiseDisjoint id) :
    Nat.card {f : ι ↪ V // ∀ i, f i ∈ c i} = ∏ i, #(c i) := by
  classical
  have himage : univ.image c ⊆ s := fun A hA ↦ by
    obtain ⟨i, -, rfl⟩ := mem_image.1 hA
    exact hs i
  rw [card_embedding_mem_eq_prod_descFactorial c hs hdisj, ← Finset.prod_subset himage
    fun A _ hA ↦ ?_, prod_image fun i _ j _ h ↦ hc h]
  · simp [occCount_apply_of_injective c hc]
  · rw [occCount_of_notMem_range c A fun ⟨i, hi⟩ ↦ hA (mem_image.2 ⟨i, mem_univ _, hi⟩),
      Nat.descFactorial_zero]

/-- The embeddings `f : ι ↪ V` with `f i ∈ c i` for all `i` are at most as many as the product
of the cell sizes, the number of all maps with this property. -/
theorem card_embedding_mem_le_prod [Fintype ι] (c : ι → Finset V) :
    Nat.card {f : ι ↪ V // ∀ i, f i ∈ c i} ≤ ∏ i, #(c i) := by
  classical
  rw [← Fintype.card_piFinset, ← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_injective (fun f ↦ ⟨f.val, Fintype.mem_piFinset.2 f.property⟩) fun f g h
      ↦
    Subtype.ext (Embedding.ext (congrFun (congrArg Subtype.val h)))

end Nat

namespace TauCeti

/-- An `n`-element type maps onto a prescribed `n`-element finset by exactly `n!` embeddings. -/
theorem natCard_embedding_map_univ_eq_factorial {α β : Type*} [Fintype α] {t : Finset β}
    (ht : #t = Fintype.card α) :
    Nat.card {f : α ↪ β // univ.map f = t} = (Fintype.card α).factorial := by
  classical
  -- An embedding maps the elements of `α` onto `t` exactly when it maps them into `t`.
  have h (f : α ↪ β) : univ.map f = t ↔ ∀ a, f a ∈ t :=
    ⟨fun hf a ↦ hf ▸ mem_map_of_mem f (mem_univ a), fun hf ↦ eq_of_subset_of_card_le
      (fun x hx ↦ by obtain ⟨a, -, rfl⟩ := mem_map.1 hx; exact hf a)
      (by rw [card_map, card_univ, ht])⟩
  -- These are the embeddings of `α` into `t`.
  rw [Nat.card_congr ((Equiv.subtypeEquivRight h).trans (Equiv.codRestrict α (t : Set β))),
    Nat.card_eq_fintype_card, Fintype.card_embedding_eq]
  simp [ht, Nat.descFactorial_self]

/-- For pairwise disjoint windows `B j`, the injective `k`-tuples of labels `a` whose `p`th point
`x (a p)` lies in the window `B (c p)` number `∏ⱼ Nⱼ (Nⱼ - 1) ⋯ (Nⱼ - kⱼ + 1)`, where
`Nⱼ = #{i | x i ∈ B j}` and `kⱼ = #{p | c p = j}`. This is
`Nat.card_embedding_mem_eq_prod_descFactorial` for the cells of labels with their point in each
window, indexed by the windows. -/
theorem card_filter_embedding_forall_mem_eq_prod_descFactorial {ι S κ : Type*} [Fintype ι]
    [Fintype κ] [DecidableEq κ] {B : κ → Set S}
    [∀ j, DecidablePred (· ∈ B j)] (hB : Pairwise (Disjoint on B)) (x : ι → S) {k : ℕ}
    (c : Fin k → κ) :
    #{a : Fin k ↪ ι | ∀ p, x (a p) ∈ B (c p)} =
      ∏ j, Nat.descFactorial #{i | x i ∈ B j} #{p | c p = j} := by
  classical
  -- The labels with their point in the window `B j` form pairwise disjoint cells `C j`.
  let C : κ → Finset ι := fun j ↦ {i | x i ∈ B j}
  have hC : Pairwise (Disjoint on C) := fun j j' h ↦
    disjoint_filter.2 fun _ _ hi hi' ↦ Set.disjoint_left.1 (hB h) hi hi'
  have hdisj : ((univ.image C : Finset (Finset ι)) : Set (Finset ι)).PairwiseDisjoint id := by
    rw [coe_image, coe_univ, Set.image_univ]
    exact hC.range_pairwise
  have hcard : Nat.card {a : Fin k ↪ ι // ∀ p, x (a p) ∈ B (c p)} =
      Nat.card {a : Fin k ↪ ι // ∀ p, a p ∈ (C ∘ c) p} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun a ↦ by simp [C])
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, hcard,
    Nat.card_embedding_mem_eq_prod_descFactorial (C ∘ c) (fun p ↦ mem_image_of_mem C (mem_univ _))
      hdisj]
  -- Distinct windows give the same cell only when both cells are empty.
  refine prod_image' (fun j ↦ Nat.descFactorial #(C j) #{p | c p = j}) fun j _ ↦ ?_
  rcases (C j).eq_empty_or_nonempty with hj | hj
  · -- The indices assigned to the empty cell are those assigned to some window with no point.
    have hfib : occCount (C ∘ c) (C j) = ∑ j' ∈ univ with C j' = C j, #{p | c p = j'} := by
      rw [occCount_eq_card_filter, sum_card_fiberwise_eq_card_filter]
      simp only [comp_apply, mem_filter, mem_univ, true_and]
    rw [hfib, prod_congr rfl fun j' hj' ↦ by rw [(mem_filter.1 hj').2]]
    simp only [hj, card_empty]
    -- Both sides are `1` if no index is assigned to these windows and `0` otherwise.
    have h0 (m : ℕ) : (0 : ℕ).descFactorial m = if m = 0 then 1 else 0 := by
      cases m <;> simp
    simp only [h0, prod_boole]
    congr 1
    exact propext sum_eq_zero_iff
  · -- A nonempty cell determines its window.
    have hCj (j' : κ) : C j' = C j ↔ j' = j := by
      refine ⟨fun h ↦ by_contra fun hne ↦ hj.ne_empty ?_, fun h ↦ h ▸ rfl⟩
      have hd := hC hne
      rw [onFun, h] at hd
      exact disjoint_self.1 hd
    simp only [hCj, filter_eq', mem_univ, ↓reduceIte, prod_singleton, occCount_eq_card_filter,
      comp_apply]


/-- **Sums over injective tuples by their images.** Summing a function `F` of the image over the
injective `k`-tuples of `ι` counts each `k`-element subset of `ι` exactly `k!` times. -/
theorem sum_embedding_map_univ_eq_factorial_nsmul_sum_powersetCard {ι M : Type*} [Fintype ι]
    [AddCommMonoid M] (F : Finset ι → M) (k : ℕ) :
    ∑ e : Fin k ↪ ι, F (univ.map e) =
      k.factorial • ∑ T ∈ powersetCard k (univ : Finset ι), F T := by
  classical
  have hmaps : ∀ e ∈ (univ : Finset (Fin k ↪ ι)), univ.map e ∈ powersetCard k (univ : Finset ι) :=
    fun e _ ↦ mem_powersetCard.2 ⟨subset_univ _, by simp⟩
  rw [← sum_fiberwise_of_maps_to hmaps, ← sum_nsmul]
  refine sum_congr rfl fun T hT ↦ ?_
  have hc : #{e : Fin k ↪ ι | univ.map e = T} = k.factorial := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
      natCard_embedding_map_univ_eq_factorial (by simpa using (mem_powersetCard.1 hT).2),
      Fintype.card_fin]
  rw [sum_congr rfl fun e he ↦ congrArg F (mem_filter.1 he).2, sum_const, hc]

/-- Summing `∏ₚ h (e p)` over the injective `k`-tuples `e` of `ι` counts each `k`-element subset of
`ι` exactly `k!` times. -/
theorem sum_embedding_prod_eq_factorial_mul_sum_powersetCard {ι R : Type*} [Fintype ι]
    [CommSemiring R] (h : ι → R) (k : ℕ) :
    ∑ e : Fin k ↪ ι, ∏ p, h (e p) =
      k.factorial * ∑ T ∈ powersetCard k (univ : Finset ι), ∏ t ∈ T, h t := by
  simpa only [prod_map, nsmul_eq_mul] using
    sum_embedding_map_univ_eq_factorial_nsmul_sum_powersetCard (fun T ↦ ∏ t ∈ T, h t) k

/-- **Weighted sums of factorial count moments.** Realize counts `a j` by the labels
`Σ j, Fin (a j)`, the label `⟨j, r⟩` lying in the cell `j`. Summing the products of the falling
factorials `(a j)^{(nⱼ)}`, where `nⱼ` is the number of indices `p` with `c p = j`, weighted by
`∏ₚ w (c p)`, over the assignments `c` of `k` indices to cells gives the sum, over the injective
`k`-tuples of labels, of the products of the weights of their cells. -/
theorem sum_prod_mul_prod_descFactorial_eq_sum_embedding {κ R : Type*} [Fintype κ] [DecidableEq κ]
    [CommSemiring R] (a : κ → ℕ) (w : κ → R) (k : ℕ) :
    ∑ c : Fin k → κ, (∏ p, w (c p)) * ∏ j, ((a j).descFactorial #{p | c p = j} : R) =
      ∑ e : Fin k ↪ (Σ j, Fin (a j)), ∏ p, w (e p).1 := by
  classical
  -- Each product of falling factorials counts the injective tuples of labels in the cells `c p`.
  have hcard (c : Fin k → κ) : ∏ j, (a j).descFactorial #{p | c p = j} =
      #{e : Fin k ↪ (Σ j, Fin (a j)) | ∀ p, (e p).1 ∈ ({c p} : Set κ)} := by
    rw [card_filter_embedding_forall_mem_eq_prod_descFactorial (B := fun j : κ ↦ ({j} : Set κ))
      (fun i j hij ↦ Set.disjoint_singleton.2 hij) Sigma.fst c]
    refine prod_congr rfl fun j _ ↦ ?_
    congr 1
    simp only [Set.mem_singleton_iff]
    rw [card_filter, Fintype.sum_sigma, sum_eq_single j (fun b _ hb ↦ by simp [hb]) (by simp)]
    simp
  simp_rw [← Nat.cast_prod, hcard, natCast_card_filter, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun e _ ↦ ?_
  rw [sum_eq_single (fun p ↦ (e p).1) (fun c _ hc ↦ ?_) (by simp)]
  · simp
  · have : ¬∀ p, (e p).1 = c p := fun h ↦ hc (funext fun p ↦ (h p).symm)
    simp [this]

/-- **Vandermonde's identity for falling factorials.** Summing the products of the falling
factorials `(a j)^{(nⱼ)}` over the assignments `c` of `k` indices to cells, where `nⱼ` is the
number of indices with `c p = j`, gives the falling factorial `(∑ⱼ a j)^{(k)}`. -/
theorem sum_prod_descFactorial_eq_descFactorial_sum {κ : Type*} [Fintype κ] [DecidableEq κ]
    (a : κ → ℕ) (k : ℕ) :
    ∑ c : Fin k → κ, ∏ j, (a j).descFactorial #{p | c p = j} = (∑ j, a j).descFactorial k := by
  have := sum_prod_mul_prod_descFactorial_eq_sum_embedding a (fun _ ↦ (1 : ℕ)) k
  simp only [prod_const_one, one_mul, Nat.cast_id, sum_const, card_univ, nsmul_eq_mul,
    mul_one] at this
  rw [this, Fintype.card_embedding_eq, Fintype.card_sigma, Fintype.card_fin]
  simp

/-- **The exponential generating function of sums over injective tuples.** In a semifield of
characteristic zero, dividing the sum of `∏ₚ h (e p)` over the injective `k`-tuples `e` of `ι` by
`k!` and summing over `k ≤ card ι` gives `∏ᵢ (1 + h i)`. -/
theorem sum_range_inv_factorial_mul_sum_embedding_prod {ι R : Type*} [Fintype ι] [Semifield R]
    [CharZero R] (h : ι → R) :
    ∑ k ∈ range (Fintype.card ι + 1), (k.factorial : R)⁻¹ * ∑ e : Fin k ↪ ι, ∏ p, h (e p) =
      ∏ i, (1 + h i) := by
  classical
  rw [prod_one_add, sum_powerset, card_univ]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [sum_embedding_prod_eq_factorial_mul_sum_powersetCard, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 k.factorial_ne_zero), one_mul]

/-- **Expansion of a product of powers in falling factorials.** For counts `a j` and weights
`w j` in a semifield of characteristic zero,
`∏ⱼ (1 + w j) ^ a j = ∑ₖ (1 / k!) ∑_{c : Fin k → κ} (∏ₚ w (c p)) ∏ⱼ (a j)^{(nⱼ)}`, where
`nⱼ` is the number of indices `p` with `c p = j` and `k` runs up to `∑ⱼ a j`. -/
theorem sum_range_inv_factorial_mul_sum_prod_mul_prod_descFactorial {κ R : Type*} [Fintype κ]
    [DecidableEq κ] [Semifield R] [CharZero R] (a : κ → ℕ) (w : κ → R) :
    ∑ k ∈ range (∑ j, a j + 1), (k.factorial : R)⁻¹ * ∑ c : Fin k → κ,
      (∏ p, w (c p)) * ∏ j, ((a j).descFactorial #{p | c p = j} : R) = ∏ j, (1 + w j) ^ a j := by
  have := sum_range_inv_factorial_mul_sum_embedding_prod fun t : (Σ j, Fin (a j)) ↦ w t.1
  simp only [Fintype.card_sigma, Fintype.card_fin, Fintype.prod_sigma, prod_const, card_univ]
    at this
  simp_rw [sum_prod_mul_prod_descFactorial_eq_sum_embedding, this]

section Collision

variable {ι R : Type*} [Fintype ι] [CommSemiring R] [PartialOrder R] [IsOrderedRing R]
  {f : ι → R}

/-- For nonnegative weights, the sum of `∏ₚ f (σ p)` over the injective `r`-tuples `σ` is at most
`(∑ᵢ f i) ^ r`, the same sum over all `r`-tuples. -/
theorem sum_embedding_prod_le_sum_pow (hf : ∀ i, 0 ≤ f i) (r : ℕ) :
    ∑ σ : Fin r ↪ ι, ∏ p, f (σ p) ≤ (∑ i, f i) ^ r := by
  rw [Fintype.sum_pow]
  exact Fintype.sum_embedding_le_sum_of_nonneg fun t : Fin r → ι ↦ prod_nonneg fun p _ ↦ hf (t p)

/-- **Collision bound for injective tuples.** For nonnegative weights, the `r`-tuples that are not
injective contribute at most `(r.choose 2) (∑ᵢ f i ^ 2) (∑ᵢ f i) ^ (r - 2)` to
`(∑ᵢ f i) ^ r = ∑ₜ ∏ₚ f (t p)`: each of them has two equal entries, and for each of the
`r.choose 2` pairs of positions the tuples with equal entries there contribute
`(∑ᵢ f i ^ 2) (∑ᵢ f i) ^ (r - 2)`. -/
theorem sum_pow_le_sum_embedding_prod_add (hf : ∀ i, 0 ≤ f i) (r : ℕ) :
    (∑ i, f i) ^ r ≤
      ∑ σ : Fin r ↪ ι, ∏ p, f (σ p) + r.choose 2 * (∑ i, f i ^ 2) * (∑ i, f i) ^ (r - 2) := by
  classical
  induction r with
  | zero => simp
  | succ r ih =>
    set S := ∑ i, f i
    set Q := ∑ i, f i ^ 2
    have hS : 0 ≤ S := sum_nonneg fun i _ ↦ hf i
    -- An injective `(r + 1)`-tuple is an injective `r`-tuple `σ` with a last entry outside the
    -- range of `σ`; the entries inside the range of `σ` give the correction term.
    have hsnoc : ∑ τ : Fin (r + 1) ↪ ι, ∏ p, f (τ p) +
        ∑ σ : Fin r ↪ ι, ∑ q, (∏ p, f (σ p)) * f (σ q) = S * ∑ σ : Fin r ↪ ι, ∏ p, f (σ p) := by
      rw [Fintype.sum_embedding_snoc r fun t ↦ ∏ p, f (t p), mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun σ _ ↦ ?_
      simp only [Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
      rw [← mul_sum, ← mul_sum, ← mul_add, mul_comm]
      congr 1
      have hmap : univ.map σ = univ.filter (· ∈ Set.range σ) := by ext; simp
      rw [← sum_map univ σ f, hmap, add_comm, sum_filter_add_sum_filter_not]
    -- The last entry repeats the entry at a given position `q` with weight at most
    -- `Q * S ^ (r - 1)`.
    have hq (q : Fin r) : ∑ σ : Fin r ↪ ι, (∏ p, f (σ p)) * f (σ q) ≤ Q * S ^ (r - 1) := by
      rw [← Fintype.sum_prod_mul_apply_eq f q]
      exact Fintype.sum_embedding_le_sum_of_nonneg fun t : Fin r → ι ↦
        mul_nonneg (prod_nonneg fun p _ ↦ hf (t p)) (hf (t q))
    have hX : ∑ σ : Fin r ↪ ι, ∑ q, (∏ p, f (σ p)) * f (σ q) ≤ r * (Q * S ^ (r - 1)) := by
      rw [sum_comm]
      simpa using sum_le_sum fun q (_ : q ∈ univ) ↦ hq q
    have hshift : S * (r.choose 2 * Q * S ^ (r - 2)) = r.choose 2 * Q * S ^ (r - 1) := by
      rcases r with _ | _ | r
      · simp
      · simp
      · simp only [show r + 1 + 1 - 2 = r by omega, show r + 1 + 1 - 1 = r + 1 by omega, pow_succ]
        ring
    calc S ^ (r + 1) = S * S ^ r := pow_succ' S r
      _ ≤ S * (∑ σ : Fin r ↪ ι, ∏ p, f (σ p) + r.choose 2 * Q * S ^ (r - 2)) :=
        mul_le_mul_of_nonneg_left ih hS
      _ = ∑ τ : Fin (r + 1) ↪ ι, ∏ p, f (τ p) +
          ∑ σ : Fin r ↪ ι, ∑ q, (∏ p, f (σ p)) * f (σ q) + r.choose 2 * Q * S ^ (r - 1) := by
        rw [mul_add, hshift, hsnoc]
      _ ≤ ∑ τ : Fin (r + 1) ↪ ι, ∏ p, f (τ p) + r * (Q * S ^ (r - 1)) +
          r.choose 2 * Q * S ^ (r - 1) := by gcongr
      _ = _ := by
        rw [Nat.choose_succ_succ', Nat.choose_one_right, show r + 1 - 2 = r - 1 by omega]
        push_cast
        ring

end Collision

end TauCeti

namespace Finset

variable {ι R : Type*} [CommSemiring R]

/-- **Sums over injective tuples in a finset by their images.** Summing `∏ₚ f (σ p)` over the
injective `r`-tuples `σ` of elements of `s` counts each `r`-element subset of `s` exactly `r!`
times. This is `TauCeti.sum_embedding_prod_eq_factorial_mul_sum_powersetCard` for the subtype
of `s`. -/
theorem sum_embedding_prod_eq_factorial_mul_sum_powersetCard (s : Finset ι) (f : ι → R)
    (r : ℕ) :
    ∑ σ : Fin r ↪ s, ∏ p, f (σ p) = r.factorial * ∑ T ∈ s.powersetCard r, ∏ i ∈ T, f i := by
  classical
  rw [TauCeti.sum_embedding_prod_eq_factorial_mul_sum_powersetCard (fun i : s ↦ f i)]
  conv_rhs => rw [← s.attach_map_val, powersetCard_map, sum_map]
  simp [prod_map, univ_eq_attach]

variable [PartialOrder R] [IsOrderedRing R] {f : ι → R}

/-- For weights nonnegative on `s`, `r!` times the elementary symmetric sum
`∑_{T ⊆ s, #T = r} ∏_{i ∈ T} f i` is at most `(∑_{i ∈ s} f i) ^ r`. -/
theorem factorial_mul_sum_powersetCard_prod_le_sum_pow (s : Finset ι) (hf : ∀ i ∈ s, 0 ≤ f i)
    (r : ℕ) : r.factorial * ∑ T ∈ s.powersetCard r, ∏ i ∈ T, f i ≤ (∑ i ∈ s, f i) ^ r := by
  rw [← sum_embedding_prod_eq_factorial_mul_sum_powersetCard, ← sum_coe_sort s f]
  exact TauCeti.sum_embedding_prod_le_sum_pow (fun i : s ↦ hf i i.property) r

/-- **Collision bound for the elementary symmetric sums.** For weights nonnegative on `s`, the
power `(∑_{i ∈ s} f i) ^ r` exceeds `r!` times the elementary symmetric sum
`∑_{T ⊆ s, #T = r} ∏_{i ∈ T} f i` by at most
`(r.choose 2) (∑_{i ∈ s} f i ^ 2) (∑_{i ∈ s} f i) ^ (r - 2)`. -/
theorem sum_pow_le_factorial_mul_sum_powersetCard_prod_add (s : Finset ι)
    (hf : ∀ i ∈ s, 0 ≤ f i) (r : ℕ) :
    (∑ i ∈ s, f i) ^ r ≤ r.factorial * ∑ T ∈ s.powersetCard r, ∏ i ∈ T, f i +
      r.choose 2 * (∑ i ∈ s, f i ^ 2) * (∑ i ∈ s, f i) ^ (r - 2) := by
  rw [← sum_embedding_prod_eq_factorial_mul_sum_powersetCard, ← sum_coe_sort s f,
    ← sum_coe_sort s (f · ^ 2)]
  exact TauCeti.sum_pow_le_sum_embedding_prod_add (fun i : s ↦ hf i i.property) r

end Finset

namespace Function.Embedding

variable {V : Type*}

/-- An embedding `f : β ↪ V` with prescribed values `f ∘ e = x` along an embedding `e : α ↪ β` is
determined by its values off the range of `e`, so there are at most
`card V ^ (card β - card α)` of them. -/
theorem natCard_embedding_comp_eq_le {α β : Type*} [Fintype α] [Fintype β] [Fintype V]
    (e : α ↪ β) (x : α → V) :
    Nat.card {f : β ↪ V // ⇑f ∘ e = x} ≤ Fintype.card V ^ (Fintype.card β - Fintype.card α) := by
  classical
  let s : Finset β := univ.map e
  have hcode : Injective fun (f : {f : β ↪ V // ⇑f ∘ e = x}) (b : ↥sᶜ) ↦ f.val b := by
    intro f g h
    refine Subtype.ext (Embedding.ext fun b ↦ ?_)
    by_cases hb : b ∈ s
    · obtain ⟨a, -, rfl⟩ := mem_map.1 hb
      exact (congrFun f.property a).trans (congrFun g.property a).symm
    · exact congrFun h ⟨b, mem_compl.2 hb⟩
  refine (Nat.card_le_card_of_injective _ hcode).trans_eq ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_coe, card_compl, card_map,
    Finset.card_univ]

end Function.Embedding

namespace Finset

variable {V : Type*}

/-- At most `(card β).choose m * #T * card V ^ (card β - m)` embeddings `f : β ↪ V` of a finite
linear order send some increasing `m`-tuple of `β` into a prescribed set `T` of `m`-tuples: there
are `(card β).choose m` increasing tuples `g`, and for each of them and each `x ∈ T` at most
`card V ^ (card β - m)` embeddings satisfy `f ∘ g = x`. -/
theorem natCard_embedding_exists_comp_mem_le {β : Type*} [Fintype β] [LinearOrder β]
    [Fintype V] {m : ℕ} (T : Finset (Fin m → V)) :
    Nat.card {f : β ↪ V // ∃ g : Fin m ↪o β, ⇑f ∘ g ∈ T} ≤
      (Fintype.card β).choose m * #T * Fintype.card V ^ (Fintype.card β - m) := by
  classical
  -- Every increasing `m`-tuple is the increasing enumeration of its range, an `m`-subset.
  let U : Finset (β ↪ V) := (univ.powersetCard m).attach.biUnion fun s ↦ T.biUnion fun x ↦
    {f | ⇑f ∘ s.val.orderEmbOfFin (mem_powersetCard.1 s.property).2 = x}
  have hU (f : β ↪ V) (hf : ∃ g : Fin m ↪o β, ⇑f ∘ g ∈ T) : f ∈ U := by
    obtain ⟨g, hg⟩ := hf
    have hcard : #(univ.map g.toEmbedding) = m := by simp
    simp only [U, mem_biUnion, mem_attach, mem_filter, mem_univ, true_and]
    refine ⟨⟨_, mem_powersetCard.2 ⟨subset_univ _, hcard⟩⟩, _, hg, ?_⟩
    rw [← orderEmbOfFin_unique' hcard fun i ↦ mem_map_of_mem _ (mem_univ i)]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  calc #{f : β ↪ V | ∃ g : Fin m ↪o β, ⇑f ∘ g ∈ T}
      ≤ #U := card_le_card fun f hf ↦ hU f (mem_filter.1 hf).2
    _ ≤ ∑ _s ∈ (univ.powersetCard m).attach, ∑ _x ∈ T,
          Fintype.card V ^ (Fintype.card β - m) := by
      refine card_biUnion_le.trans <| sum_le_sum fun s _ ↦ card_biUnion_le.trans <|
        sum_le_sum fun x _ ↦ ?_
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
      simpa using
        (s.val.orderEmbOfFin
            (mem_powersetCard.1 s.property).2).toEmbedding.natCard_embedding_comp_eq_le x
    _ = (Fintype.card β).choose m * #T * Fintype.card V ^ (Fintype.card β - m) := by
      simp [card_powersetCard, mul_assoc]

/-- Among injective `n`-tuples, at most `n * #B * card V ^ (n - 1)` meet `B` in some
coordinate. This is the singleton-tuple case of `natCard_embedding_exists_comp_mem_le`, in
the subtype form used for ordered injective tuples. -/
theorem card_filter_injective_exists_mem_le [Fintype V] [DecidableEq V] {n : ℕ}
    (B : Finset V) :
    #{x : {x : Fin n → V // Injective x} | ∃ i, x.val i ∈ B} ≤
      n * #B * Fintype.card V ^ (n - 1) := by
  classical
  let T : Finset (Fin 1 → V) := B.image fun v _ ↦ v
  have hT : #T = #B := card_image_of_injective _ fun a b h ↦ congrFun h 0
  have hhit (f : Fin n ↪ V) :
      (∃ g : Fin 1 ↪o Fin n, ⇑f ∘ g ∈ T) ↔ ∃ i, f i ∈ B := by
    constructor
    · rintro ⟨g, hg⟩
      obtain ⟨v, hv, heq⟩ := mem_image.1 hg
      have hv' : v = f (g 0) := congrFun heq 0
      exact ⟨g 0, hv' ▸ hv⟩
    · rintro ⟨i, hi⟩
      let g : Fin 1 ↪o Fin n := OrderEmbedding.ofStrictMono (fun _ ↦ i) (by
        intro a b hab
        exact (lt_irrefl a (Subsingleton.elim b a ▸ hab)).elim)
      exact ⟨g, mem_image.2 ⟨f i, hi, rfl⟩⟩
  let e : {x : {x : Fin n → V // Injective x} // ∃ i, x.val i ∈ B} ≃
      {f : Fin n ↪ V // ∃ g : Fin 1 ↪o Fin n, ⇑f ∘ g ∈ T} :=
    (Equiv.subtypeInjectiveEquivEmbedding (Fin n) V).subtypeEquiv fun x ↦
      (hhit ((Equiv.subtypeInjectiveEquivEmbedding (Fin n) V) x)).symm
  have h := natCard_embedding_exists_comp_mem_le (β := Fin n) T
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype] at h
  simpa only [Fintype.card_fin, Nat.choose_one_right, hT] using h

end Finset

namespace TauCeti

/-- The number of injective functions in the finset of all functions. -/
theorem card_filter_injective {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidablePred fun f : α → β ↦ Injective f] :
    #{f : α → β | Injective f} = (Fintype.card β).descFactorial (Fintype.card α) := by
  rw [← Fintype.card_subtype, Fintype.card_subtype_injective]

section TwoInRange

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {a b : κ}

/-- For `a ≠ b` and `c ≠ d`, there are as many injective maps `ι → κ` whose range contains `c`
and `d` as injective maps whose range contains `a` and `b`. -/
theorem card_filter_injective_mem_range_and_mem_range_eq {c d : κ} (hab : a ≠ b)
    (hcd : c ≠ d) [DecidablePred fun k : ι → κ => Injective k] :
    #{k : ι → κ | Injective k ∧ (c ∈ Set.range k ∧ d ∈ Set.range k)} =
      #{k : ι → κ | Injective k ∧ (a ∈ Set.range k ∧ b ∈ Set.range k)} := by
  classical
  -- A permutation sending `a` to `c` and `b` to `d`.
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair ![a, b] ![c, d]
    (Matrix.injective_pair_iff_ne.2 hab) (Matrix.injective_pair_iff_ne.2 hcd)
  have hσa : σ a = c := by simpa using hσ 0
  have hσb : σ b = d := by simpa using hσ 1
  -- Postcomposition with `σ` carries the maps hitting `a` and `b` to those hitting `c` and `d`.
  refine card_nbij' (σ.symm ∘ ·) (σ ∘ ·) (fun k hk => ?_) (fun k hk => ?_)
    (fun k _ => by ext; simp) (fun k _ => by ext; simp)
  · simp only [coe_filter, mem_univ, true_and] at hk ⊢
    refine ⟨σ.symm.injective.comp hk.1, ?_⟩
    simpa [Set.mem_range, Equiv.symm_apply_eq, hσa, hσb] using hk.2
  · simp only [coe_filter, mem_univ, true_and] at hk ⊢
    refine ⟨σ.injective.comp hk.1, ?_⟩
    simpa [Set.mem_range, ← hσa, ← hσb] using hk.2

/-- For distinct `a b : κ`, `|κ| (|κ| - 1)` times the number of injective maps `k : ι → κ` with
`a` and `b` in the range of `k` equals the number of injective maps `ι → κ` times
`|ι| (|ι| - 1)`. -/
theorem descFactorial_two_mul_card_filter_injective_mem_range_and_mem_range
    (hab : a ≠ b) [DecidablePred fun k : ι → κ => Injective k] :
    (Fintype.card κ).descFactorial 2 *
        #{k : ι → κ | Injective k ∧ (a ∈ Set.range k ∧ b ∈ Set.range k)} =
      (Fintype.card κ).descFactorial (Fintype.card ι) * (Fintype.card ι).descFactorial 2 := by
  classical
  -- Double count the triples `(k, c, d)` with `k` injective and `c ≠ d` both in the range of `k`:
  -- each injective `k` contributes `|ι| (|ι| - 1)` pairs, and each of the `|κ| (|κ| - 1)` pairs
  -- is hit by the same number of injective maps.
  let I : Finset (ι → κ) := {k | Injective k}
  have hI : #I = (Fintype.card κ).descFactorial (Fintype.card ι) :=
    card_filter_injective
  have hd (x : ℕ) : x.descFactorial 2 = x * x - x := by
    rw [Nat.descFactorial_succ, Nat.descFactorial_one, mul_comm, Nat.mul_sub_one]
  -- Count the pairs `(p, k)` with `p` off the diagonal and both coordinates in the range of `k`.
  have hdouble : ∑ p ∈ (univ : Finset κ).offDiag,
        #{k ∈ I | p.1 ∈ Set.range k ∧ p.2 ∈ Set.range k} =
      ∑ k ∈ I, #{p ∈ (univ : Finset κ).offDiag | p.1 ∈ Set.range k ∧ p.2 ∈ Set.range k} := by
    exact sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (r := fun (p : κ × κ) (k : ι → κ) => p.1 ∈ Set.range k ∧ p.2 ∈ Set.range k)
  have hleft : ∑ p ∈ (univ : Finset κ).offDiag,
        #{k ∈ I | p.1 ∈ Set.range k ∧ p.2 ∈ Set.range k} =
      (Fintype.card κ).descFactorial 2 *
        #{k : ι → κ | Injective k ∧ (a ∈ Set.range k ∧ b ∈ Set.range k)} := by
    rw [sum_congr rfl fun p hp => ?_, sum_const, nsmul_eq_mul, Nat.cast_id, offDiag_card,
      card_univ, hd]
    rw [filter_filter]
    exact card_filter_injective_mem_range_and_mem_range_eq hab (mem_offDiag.1 hp).2.2
  have hright (k : ι → κ) (hk : k ∈ I) :
      #{p ∈ (univ : Finset κ).offDiag | p.1 ∈ Set.range k ∧ p.2 ∈ Set.range k} =
        (Fintype.card ι).descFactorial 2 := by
    have hk : Injective k := by simpa [I] using hk
    have hfilt : {p ∈ (univ : Finset κ).offDiag | p.1 ∈ Set.range k ∧ p.2 ∈ Set.range k} =
        (univ.image k).offDiag := by
      ext p
      simp only [mem_filter, mem_offDiag, mem_univ, true_and, mem_image, Set.mem_range]
      tauto
    rw [hfilt, offDiag_card, card_image_of_injective _ hk, card_univ, hd]
  rw [← hleft, hdouble, sum_congr rfl hright, sum_const, nsmul_eq_mul, Nat.cast_id, hI]

end TwoInRange

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]

section Injections

variable [DecidablePred fun f : α → β ↦ Injective f]

/-- Every value `i` is the `j`-th value of equally many injections `α → β`. -/
theorem card_filter_injective_apply_eq [DecidableEq β] (j : α) (i i' : β) :
    #{f : α → β | Injective f ∧ f j = i} =
      #{f : α → β | Injective f ∧ f j = i'} := by
  refine card_bij (fun f _ ↦ Equiv.swap i i' ∘ f) (fun f hf ↦ ?_)
    (fun f _ f' _ hff' ↦ ?_) (fun f hf ↦ ?_)
  · simp only [mem_filter, mem_univ, true_and] at hf ⊢
    exact ⟨(Equiv.injective _).comp hf.1, by simp [hf.2]⟩
  · funext x
    exact (Equiv.injective _) (congrFun hff' x)
  · simp only [mem_filter, mem_univ, true_and] at hf ⊢
    refine ⟨Equiv.swap i i' ∘ f, ⟨(Equiv.injective _).comp hf.1, by simp [hf.2]⟩, ?_⟩
    funext x
    simp

/-- Summing a function of one value over all coordinates of all injections `f : α → β`
with `k = |α|` and `n = |β|` gives `n ∑_f ∑_j φ (f j) = k (n)ₖ ∑_i φ i`, since every value
is taken at every coordinate by `(n)ₖ / n` injections. -/
theorem natCast_mul_sum_filter_injective_sum_apply {R : Type*} [CommSemiring R]
    (φ : β → R) :
    (Fintype.card β : R) * ∑ f with Injective f, ∑ j : α, φ (f j) =
      (Fintype.card α : R) * (Fintype.card β).descFactorial (Fintype.card α) * ∑ i, φ i := by
  classical
  set c : α → β → ℕ := fun j i ↦ #{f : α → β | Injective f ∧ f j = i}
  have hsum (j : α) : ∑ f with Injective f, φ (f j) = ∑ i, (c j i : R) * φ i := by
    rw [← sum_fiberwise_of_maps_to (g := fun f ↦ f j) (t := univ) fun _ _ ↦ mem_univ _]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [sum_congr rfl fun f hf ↦ by rw [(mem_filter.1 hf).2], sum_const, nsmul_eq_mul,
      filter_filter]
  have hc (j : α) (i : β) :
      (Fintype.card β : R) * c j i = (Fintype.card β).descFactorial (Fintype.card α) := by
    have htot : ∑ i', c j i' = (Fintype.card β).descFactorial (Fintype.card α) := by
      rw [← card_filter_injective (α := α) (β := β)]
      simp only [c, ← filter_filter]
      exact (card_eq_sum_card_fiberwise fun _ _ ↦ mem_univ _).symm
    have : ∑ i', c j i' = Fintype.card β * c j i := by
      rw [sum_congr rfl fun i' _ ↦ card_filter_injective_apply_eq j i' i, sum_const,
        card_univ, nsmul_eq_mul, Nat.cast_id]
    have := congrArg (Nat.cast : ℕ → R) (this.symm.trans htot)
    push_cast at this
    exact this
  rw [sum_comm, mul_sum]
  simp_rw [hsum, mul_sum, ← mul_assoc, hc]
  simp [sum_const, mul_sum, mul_assoc]

end Injections

variable [DecidableEq β]

/-- Exactly `(#R)² n^(k - 2)` maps `α → β` (where `k = |α|`, `n = |β|`) send two given
distinct coordinates into a set `R`. -/
theorem _root_.Finset.card_filter_apply_mem_and_apply_mem_eq (R : Finset β) {a b : α}
    (hab : a ≠ b) :
    #{f : α → β | f a ∈ R ∧ f b ∈ R} = #R ^ 2 * Fintype.card β ^ (Fintype.card α - 2) := by
  classical
  set t : α → Finset β := fun j ↦ if j = a ∨ j = b then R else univ
  have heq : ({f : α → β | f a ∈ R ∧ f b ∈ R} : Finset _) = Fintype.piFinset t := by
    ext f
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, t]
    constructor
    · rintro ⟨ha, hb⟩ j
      split_ifs with h
      · rcases h with rfl | rfl <;> assumption
      · exact mem_univ _
    · intro h
      exact ⟨by simpa using h a, by simpa using h b⟩
  rw [heq, Fintype.card_piFinset]
  simp only [t, apply_ite Finset.card, card_univ]
  rw [prod_ite, prod_const, prod_const]
  have hpair : ({j : α | j = a ∨ j = b} : Finset _) = {a, b} := by
    ext
    simp
  have h2 : #{j : α | j = a ∨ j = b} = 2 := by rw [hpair, card_pair hab]
  have h3 : #{j : α | ¬(j = a ∨ j = b)} = Fintype.card α - 2 := by
    rw [filter_not, card_sdiff_of_subset (filter_subset _ _), h2, card_univ]
  rw [h2, h3]

/-- For a fixed map `f : α → β` with `k = |α|` and `n = |β|`, at most `k³ (k - 1) n^(k - 2)` maps
`f'` have two distinct coordinates with values in the range of `f`. -/
theorem card_filter_exists_ne_apply_mem_range_le (f : α → β) :
    #{f' : α → β | ∃ a b, a ≠ b ∧ f' a ∈ Set.range f ∧ f' b ∈ Set.range f} ≤
      Fintype.card α ^ 3 * (Fintype.card α - 1) * Fintype.card β ^ (Fintype.card α - 2) := by
  classical
  set R := univ.image f
  have hR : #R ≤ Fintype.card α := card_image_le.trans (by simp)
  have hsub : ({f' : α → β | ∃ a b, a ≠ b ∧ f' a ∈ Set.range f ∧
      f' b ∈ Set.range f} : Finset _) ⊆
      ({p : α × α | p.1 ≠ p.2} : Finset _).biUnion
        fun p ↦ ({f' : α → β | f' p.1 ∈ R ∧ f' p.2 ∈ R} : Finset _) := by
    intro f' hf'
    simp only [mem_filter, mem_univ, true_and] at hf'
    obtain ⟨a, b, hab, ⟨j, hj⟩, ⟨j', hj'⟩⟩ := hf'
    simp only [mem_biUnion, mem_filter, mem_univ, true_and, Prod.exists]
    exact ⟨a, b, hab, mem_image.2 ⟨j, mem_univ _, hj⟩, mem_image.2 ⟨j', mem_univ _, hj'⟩⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  refine (sum_le_sum fun p hp ↦ (card_filter_apply_mem_and_apply_mem_eq R
    (mem_filter.1 hp).2).trans_le
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hR 2))).trans ?_
  rw [sum_const, nsmul_eq_mul, Nat.cast_id]
  have hoff : ({p : α × α | p.1 ≠ p.2} : Finset _) = (univ : Finset α).offDiag := by
    ext
    simp
  have : #{p : α × α | p.1 ≠ p.2} = Fintype.card α * (Fintype.card α - 1) := by
    rw [hoff, offDiag_card, card_univ, Nat.mul_sub_one]
  rw [this]
  exact le_of_eq (by ring)

end TauCeti

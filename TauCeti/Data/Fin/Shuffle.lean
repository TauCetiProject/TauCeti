/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Sort
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.GroupTheory.Perm.Finite
import Mathlib.Order.Fin.Basic
import TauCeti.Data.Finset.Card
import TauCeti.Data.Fintype.Sort
import TauCeti.Logic.Equiv.Sum

/-!
# Shuffles

An `(m, n)`-shuffle is a bijection `e : Fin m ⊕ Fin n ≃ Fin (m + n)` that is strictly increasing on
each summand: it interleaves the two blocks `Fin m` and `Fin n` into `m + n` positions keeping the
order within each block. The shuffles form the finset `TauCeti.finShuffles m n`. A shuffle is
determined by the set of positions of its left block, and every `m`-element subset of the
positions arises (as Mathlib's `finSumEquivOfFinset`), so there are `(m + n).choose m` shuffles.

These are the index sets of the shuffle product of tensors. The lemmas here are the combinatorial
identities behind its algebraic laws, stated for sums of arbitrary functions over shuffles:

* exchanging the two blocks matches the `(n, m)`-shuffles with the `(m, n)`-shuffles
  (`TauCeti.sum_finShuffles_comm`);
* shuffling three blocks as `(m + n, p)` after `(m, n)`, or as `(m, n + p)` after `(n, p)`, both
  run once over the bijections increasing on each of the three blocks
  (`TauCeti.sum_finShuffles_assoc`);
* every bijection `Fin m ⊕ Fin n ≃ Fin (m + n)` is a permutation of each block followed by a
  shuffle (`Equiv.exists_sumCongr_trans_finSumEquivOfFinset`), so a sum over shuffles of a function
  insensitive to permuting the blocks is invariant under permuting the positions
  (`TauCeti.sum_finShuffles_trans`);
* every word in `ι ⊕ ι'` is the shuffle of a word in `ι` and a word in `ι'`
  (`TauCeti.exists_mem_finShuffles_sumMap_comp_symm_eq`), and the words with letter counts
  `l.sumElim l'` correspond one-to-one to the triples of a shuffle, a word with letter counts `l`
  and a word with letter counts `l'` (`TauCeti.sum_sumElim_eq_sum_finShuffles`).

## Main declarations

* `TauCeti.finShuffles m n`: the `(m, n)`-shuffles.
* `TauCeti.finSumEquivOfFinset_mem_finShuffles`: `finSumEquivOfFinset`, placing the left block
  in order at the positions in `s` and the right block in order at the others, is a shuffle.
* `TauCeti.eq_of_range_inl_eq`: a shuffle is determined by the positions of its left block.
* `TauCeti.card_finShuffles`: there are `(m + n).choose m` shuffles.
-/

public section

noncomputable section

open Finset Function Equiv

namespace TauCeti

variable {m n p : ℕ}

/-- The left block of a bijection `Fin m ⊕ Fin n ≃ Fin (m + n)` occupies `m` positions. -/
private theorem card_image_comp_inl_fin (e : Fin m ⊕ Fin n ≃ Fin (m + n)) :
    #(univ.image (e ∘ Sum.inl)) = m :=
  e.card_image_comp_inl.trans (Fintype.card_fin m)

open scoped Classical in
/-- The `(m, n)`-shuffles: the bijections `Fin m ⊕ Fin n ≃ Fin (m + n)` that are strictly
increasing on each of the two summands. -/
def finShuffles (m n : ℕ) : Finset (Fin m ⊕ Fin n ≃ Fin (m + n)) :=
  {e | StrictMono (e ∘ Sum.inl) ∧ StrictMono (e ∘ Sum.inr)}

/-- A bijection is a shuffle exactly when it is strictly increasing on each summand. -/
@[simp]
theorem mem_finShuffles {e : Fin m ⊕ Fin n ≃ Fin (m + n)} :
    e ∈ finShuffles m n ↔ StrictMono (e ∘ Sum.inl) ∧ StrictMono (e ∘ Sum.inr) := by
  classical
  simp [finShuffles]

/-- A shuffle is determined by the positions of its left block. -/
theorem eq_of_range_inl_eq {e e' : Fin m ⊕ Fin n ≃ Fin (m + n)} (he : e ∈ finShuffles m n)
    (he' : e' ∈ finShuffles m n) (h : Set.range (e ∘ Sum.inl) = Set.range (e' ∘ Sum.inl)) :
    e = e' := by
  rw [mem_finShuffles] at he he'
  have h₁ := (he.1.range_inj_of_wellFoundedLT he'.1).1 h
  have h₂ := (he.2.range_inj_of_wellFoundedLT he'.2).1 (by rw [range_comp_inr, h, range_comp_inr])
  ext (i | j)
  · exact congrArg Fin.val (congrFun h₁ i)
  · exact congrArg Fin.val (congrFun h₂ j)

/-- A shuffle is determined by the positions of its right block. -/
theorem eq_of_range_inr_eq {e e' : Fin m ⊕ Fin n ≃ Fin (m + n)} (he : e ∈ finShuffles m n)
    (he' : e' ∈ finShuffles m n) (h : Set.range (e ∘ Sum.inr) = Set.range (e' ∘ Sum.inr)) :
    e = e' :=
  eq_of_range_inl_eq he he' (by rw [range_comp_inr, range_comp_inr, compl_inj_iff] at h; exact h)

end TauCeti

namespace TauCeti

variable {m n : ℕ}

/-- Placing the left block in order at the positions in `s` and the right block in order at the
remaining positions is a shuffle. -/
theorem finSumEquivOfFinset_mem_finShuffles {s : Finset (Fin (m + n))} (hm : #s = m)
    (hn : #sᶜ = n) : finSumEquivOfFinset hm hn ∈ finShuffles m n :=
  mem_finShuffles.mpr ⟨(s.orderEmbOfFin hm).strictMono, (sᶜ.orderEmbOfFin hn).strictMono⟩

/-- The left block of `finSumEquivOfFinset hm hn` occupies exactly the positions in `s`. -/
@[simp]
theorem range_finSumEquivOfFinset_comp_inl {s : Finset (Fin (m + n))} (hm : #s = m)
    (hn : #sᶜ = n) : Set.range (finSumEquivOfFinset hm hn ∘ Sum.inl) = s :=
  range_orderEmbOfFin s hm

/-- The left block of `finSumEquivOfFinset hm hn` occupies exactly the positions in `s`, as a
finset. -/
theorem image_finSumEquivOfFinset_comp_inl {s : Finset (Fin (m + n))} (hm : #s = m)
    (hn : #sᶜ = n) : univ.image (finSumEquivOfFinset hm hn ∘ Sum.inl) = s :=
  coe_injective (by simp)

end TauCeti

namespace TauCeti

variable {m n p : ℕ} {β : Type*} [AddCommMonoid β]

/-- Every shuffle is the shuffle of the positions of its left block. -/
theorem finSumEquivOfFinset_image_comp_inl {e : Fin m ⊕ Fin n ≃ Fin (m + n)}
    (he : e ∈ finShuffles m n) (hm : #(univ.image (e ∘ Sum.inl)) = m)
    (hn : #(univ.image (e ∘ Sum.inl))ᶜ = n) : finSumEquivOfFinset hm hn = e :=
  eq_of_range_inl_eq (finSumEquivOfFinset_mem_finShuffles _ _) he
    (by rw [range_finSumEquivOfFinset_comp_inl, coe_image, coe_univ, Set.image_univ])

/-- A sum over shuffles of a function of the positions of the left block is the sum over the
`m`-element subsets of the positions. -/
theorem sum_finShuffles_image_comp_inl (F : Finset (Fin (m + n)) → β) :
    ∑ e ∈ finShuffles m n, F (univ.image (e ∘ Sum.inl)) =
      ∑ s ∈ powersetCard m (univ : Finset (Fin (m + n))), F s :=
  sum_nbij' (fun e : Fin m ⊕ Fin n ≃ Fin (m + n) ↦ univ.image (e ∘ Sum.inl))
    (fun s ↦ (if h : #s = m then
        finSumEquivOfFinset h (card_compl_of_card_eq (Fintype.card_fin _) h)
      else finSumFinEquiv : Fin m ⊕ Fin n ≃ Fin (m + n)))
    (fun e _ ↦ mem_powersetCard.mpr ⟨subset_univ _, card_image_comp_inl_fin e⟩)
    (fun s hs ↦ by
      rw [dite_eq_left (mem_powersetCard.mp hs).2]
      exact finSumEquivOfFinset_mem_finShuffles _ _)
    (fun e he ↦ by
      rw [dite_eq_left (card_image_comp_inl_fin e), finSumEquivOfFinset_image_comp_inl he])
    (fun s hs ↦ by
      simp only [dite_eq_left (mem_powersetCard.mp hs).2, image_finSumEquivOfFinset_comp_inl])
    fun _ _ ↦ rfl

/-- There are `(m + n).choose m` shuffles of `m` and `n` letters. -/
@[simp]
theorem card_finShuffles : #(finShuffles m n) = (m + n).choose m := by
  have h := sum_finShuffles_image_comp_inl (m := m) (n := n) (fun _ ↦ (1 : ℕ))
  simp only [sum_const, smul_eq_mul, mul_one] at h
  rw [h, card_powersetCard, card_univ, Fintype.card_fin]

/-- Every bijection `Fin m ⊕ Fin n ≃ Fin (m + n)` is a permutation of each block followed by a
shuffle: sorting each block gives the permutations. -/
private theorem exists_finShuffles_sumCongr (ρ : Fin m ⊕ Fin n ≃ Fin (m + n)) :
    ∃ e ∈ finShuffles m n, ∃ (α : Perm (Fin m)) (γ : Perm (Fin n)),
      ∀ x, ρ x = e (sumCongr α γ x) := by
  obtain ⟨α, hα, -⟩ := Perm.existsUnique_strictMono_comp (ρ.injective.comp Sum.inl_injective)
  obtain ⟨γ, hγ, -⟩ := Perm.existsUnique_strictMono_comp (ρ.injective.comp Sum.inr_injective)
  refine ⟨(sumCongr α γ).trans ρ, mem_finShuffles.mpr
    ⟨fun i j hij ↦ by simpa using hα hij, fun i j hij ↦ by simpa using hγ hij⟩,
    α.symm, γ.symm, fun x ↦ ?_⟩
  rcases x with i | j <;> simp

end TauCeti

namespace Equiv

open TauCeti

variable {m n : ℕ}

/-- Every bijection `Fin m ⊕ Fin n ≃ Fin (m + n)` is a permutation of each block followed by the
shuffle of the positions of its left block. -/
theorem exists_sumCongr_trans_finSumEquivOfFinset (ρ : Fin m ⊕ Fin n ≃ Fin (m + n))
    (hm : #(univ.image (ρ ∘ Sum.inl)) = m) (hn : #(univ.image (ρ ∘ Sum.inl))ᶜ = n) :
    ∃ (α : Perm (Fin m)) (γ : Perm (Fin n)),
      ρ = (sumCongr α γ).trans (finSumEquivOfFinset hm hn) := by
  obtain ⟨e, he, α, γ, hρ⟩ := exists_finShuffles_sumCongr ρ
  have hinl : ρ ∘ Sum.inl = (e ∘ Sum.inl) ∘ α := funext fun i ↦ by simp [hρ]
  obtain rfl : finSumEquivOfFinset hm hn = e :=
    eq_of_range_inl_eq (finSumEquivOfFinset_mem_finShuffles _ _) he <| by
      rw [range_finSumEquivOfFinset_comp_inl, coe_image, coe_univ, Set.image_univ, hinl,
        Set.range_comp, α.range_eq_univ, Set.image_univ]
  exact ⟨α, γ, Equiv.ext hρ⟩

end Equiv

namespace TauCeti

variable {m n p : ℕ} {β : Type*} [AddCommMonoid β]

/-- Permuting the positions permutes the shuffles, up to permutations of the two blocks: a sum over
shuffles of a function that is unchanged by permuting the blocks is unchanged by permuting the
positions. -/
theorem sum_finShuffles_trans (G : (Fin m ⊕ Fin n ≃ Fin (m + n)) → β)
    (hG : ∀ (α : Perm (Fin m)) (γ : Perm (Fin n)) ρ, G ((sumCongr α γ).trans ρ) = G ρ)
    (τ : Perm (Fin (m + n))) :
    ∑ e ∈ finShuffles m n, G (e.trans τ) = ∑ e ∈ finShuffles m n, G e := by
  classical
  let F : Finset (Fin (m + n)) → β := fun s ↦
    if h : #s = m then G (finSumEquivOfFinset h (card_compl_of_card_eq (Fintype.card_fin _) h))
    else 0
  have hF : ∀ ρ, G ρ = F (univ.image (ρ ∘ Sum.inl)) := fun ρ ↦ by
    obtain ⟨α, γ, hρ⟩ :=
      ρ.exists_sumCongr_trans_finSumEquivOfFinset (card_image_comp_inl_fin ρ)
        (card_compl_of_card_eq (Fintype.card_fin _) (card_image_comp_inl_fin ρ))
    simp only [F, dite_eq_left (card_image_comp_inl_fin ρ)]
    exact (congrArg G hρ).trans (hG α γ _)
  have hτ : ∀ e : Fin m ⊕ Fin n ≃ Fin (m + n),
      univ.image ((e.trans τ) ∘ Sum.inl) = (univ.image (e ∘ Sum.inl)).map τ.toEmbedding := by
    intro e
    rw [map_eq_image, image_image, Equiv.coe_toEmbedding, Equiv.coe_trans, Function.comp_assoc]
  simp only [hF, hτ]
  rw [sum_finShuffles_image_comp_inl (fun s ↦ F (s.map τ.toEmbedding)),
    sum_finShuffles_image_comp_inl F]
  conv_rhs => rw [← map_univ_equiv τ, powersetCard_map, sum_map]
  simp

/-- Exchanging the two blocks matches the `(n, m)`-shuffles with the `(m, n)`-shuffles. -/
theorem sum_finShuffles_comm (F : (Fin n ⊕ Fin m ≃ Fin (n + m)) → β) :
    ∑ e ∈ finShuffles n m, F e =
      ∑ e ∈ finShuffles m n, F ((sumComm _ _).trans (e.trans (finCongr (add_comm m n)))) := by
  refine sum_nbij' (fun e ↦ (sumComm _ _).trans (e.trans (finCongr (add_comm n m))))
    (fun e ↦ (sumComm _ _).trans (e.trans (finCongr (add_comm m n)))) ?_ ?_ ?_ ?_ ?_
  · intro e he
    rw [mem_finShuffles] at he ⊢
    exact ⟨(Fin.cast_strictMono (add_comm n m)).comp he.2,
      (Fin.cast_strictMono (add_comm n m)).comp he.1⟩
  · intro e he
    rw [mem_finShuffles] at he ⊢
    exact ⟨(Fin.cast_strictMono (add_comm m n)).comp he.2,
      (Fin.cast_strictMono (add_comm m n)).comp he.1⟩
  · intro e _
    ext x
    cases x <;> simp
  · intro e _
    ext x
    cases x <;> simp
  · intro e _
    congr 1
    ext x
    cases x <;> simp

/-- With an empty left block, the right block of a shuffle is the identity, up to the cast
`Fin n = Fin (0 + n)`. -/
theorem apply_inr_eq_cast_of_mem_finShuffles_zero {e : Fin 0 ⊕ Fin n ≃ Fin (0 + n)}
    (he : e ∈ finShuffles 0 n) (j : Fin n) : e (Sum.inr j) = Fin.cast (zero_add n).symm j := by
  refine congrFun ((((mem_finShuffles.mp he).2).range_inj_of_wellFoundedLT
    (Fin.cast_strictMono _)).1 ?_) j
  rw [range_comp_inr, Set.range_eq_empty, Set.compl_empty, eq_comm, Set.range_eq_univ]
  exact (finCongr (zero_add n).symm).surjective

open scoped Classical in
/-- The bijections `Fin m ⊕ (Fin n ⊕ Fin p) ≃ Fin (m + (n + p))` strictly increasing on each of the
three blocks. -/
private def finShuffles₃ (m n p : ℕ) : Finset (Fin m ⊕ (Fin n ⊕ Fin p) ≃ Fin (m + (n + p))) :=
  {ρ | StrictMono (ρ ∘ Sum.inl) ∧ StrictMono (ρ ∘ Sum.inr ∘ Sum.inl) ∧
    StrictMono (ρ ∘ Sum.inr ∘ Sum.inr)}

private theorem mem_finShuffles₃ {ρ : Fin m ⊕ (Fin n ⊕ Fin p) ≃ Fin (m + (n + p))} :
    ρ ∈ finShuffles₃ m n p ↔ StrictMono (ρ ∘ Sum.inl) ∧ StrictMono (ρ ∘ Sum.inr ∘ Sum.inl) ∧
      StrictMono (ρ ∘ Sum.inr ∘ Sum.inr) := by
  classical
  simp [finShuffles₃]

/-- A bijection increasing on each of three blocks is an `(n, p)`-shuffle of the last two blocks
followed by an `(m, n + p)`-shuffle. -/
private theorem exists_finShuffles_sumCongr_refl_trans
    {ρ : Fin m ⊕ (Fin n ⊕ Fin p) ≃ Fin (m + (n + p))} (hρ : ρ ∈ finShuffles₃ m n p) :
    ∃ e ∈ finShuffles m (n + p), ∃ f ∈ finShuffles n p,
      (sumCongr (Equiv.refl _) f).trans e = ρ := by
  obtain ⟨h₁, h₂, h₃⟩ := mem_finShuffles₃.mp hρ
  set ρ' := (sumCongr (Equiv.refl _) finSumFinEquiv.symm).trans ρ
  obtain ⟨e, he, α, γ, hfac'⟩ := exists_finShuffles_sumCongr ρ'
  have k₁ : ∀ i, ρ (Sum.inl i) = e (Sum.inl (α i)) := fun i ↦ by
    simpa [ρ'] using hfac' (Sum.inl i)
  have k₂ : ∀ j, ρ (Sum.inr j) = e (Sum.inr (γ (finSumFinEquiv j))) := fun j ↦ by
    simpa [ρ'] using hfac' (Sum.inr (finSumFinEquiv j))
  have hr : StrictMono (e ∘ Sum.inr) := (mem_finShuffles.mp he).2
  obtain rfl : α = Equiv.refl _ :=
    (Perm.existsUnique_strictMono_comp (e.injective.comp Sum.inl_injective)).unique
      (fun i j hij ↦ by simpa [k₁] using h₁ hij) (by simpa using (mem_finShuffles.mp he).1)
  refine ⟨e, he, finSumFinEquiv.trans γ, mem_finShuffles.mpr
    ⟨fun i j hij ↦ hr.lt_iff_lt.mp ?_, fun i j hij ↦ hr.lt_iff_lt.mp ?_⟩, ?_⟩
  · simpa [k₂] using h₂ hij
  · simpa [k₂] using h₃ hij
  · ext x
    rcases x with i | j
    · simp [k₁]
    · simp [k₂]

/-- Shuffling `m` letters with the `(n, p)`-shuffles runs once over the bijections increasing on
each of three blocks. -/
private theorem sum_finShuffles_finShuffles_eq_sum_finShuffles₃
    (F : (Fin m ⊕ (Fin n ⊕ Fin p) ≃ Fin (m + (n + p))) → β) :
    ∑ e ∈ finShuffles m (n + p), ∑ f ∈ finShuffles n p, F ((sumCongr (Equiv.refl _) f).trans e) =
      ∑ ρ ∈ finShuffles₃ m n p, F ρ := by
  rw [← sum_product']
  refine sum_bij (fun x _ ↦ (sumCongr (Equiv.refl _) x.2).trans x.1) ?_ ?_ ?_ fun _ _ ↦ rfl
  · rintro ⟨e, f⟩ hx
    obtain ⟨he, hf⟩ := mem_product.mp hx
    rw [mem_finShuffles] at he hf
    exact mem_finShuffles₃.mpr ⟨he.1, he.2.comp hf.1, he.2.comp hf.2⟩
  · rintro ⟨e, f⟩ hx ⟨e', f'⟩ hx' h
    obtain ⟨he, -⟩ := mem_product.mp hx
    obtain ⟨he', -⟩ := mem_product.mp hx'
    have hinl : e ∘ Sum.inl = e' ∘ Sum.inl := funext fun i ↦ by
      simpa using DFunLike.congr_fun h (Sum.inl i)
    obtain rfl : e = e' := eq_of_range_inl_eq he he' (by rw [hinl])
    refine Prod.ext rfl (Equiv.ext fun j ↦ ?_)
    simpa using DFunLike.congr_fun h (Sum.inr j)
  · intro ρ hρ
    obtain ⟨e, he, f, hf, rfl⟩ := exists_finShuffles_sumCongr_refl_trans hρ
    exact ⟨(e, f), mem_product.mpr ⟨he, hf⟩, rfl⟩

/-- A bijection increasing on each of three blocks is an `(m, n)`-shuffle of the first two blocks
followed by an `(m + n, p)`-shuffle. -/
private theorem exists_finShuffles_sumAssoc_symm_trans
    {ρ : Fin m ⊕ (Fin n ⊕ Fin p) ≃ Fin (m + (n + p))} (hρ : ρ ∈ finShuffles₃ m n p) :
    ∃ e ∈ finShuffles (m + n) p, ∃ f ∈ finShuffles m n,
      (sumAssoc _ _ _).symm.trans
        ((sumCongr f (Equiv.refl _)).trans (e.trans (finCongr (add_assoc m n p)))) = ρ := by
  obtain ⟨h₁, h₂, h₃⟩ := mem_finShuffles₃.mp hρ
  set ρ' := (sumCongr finSumFinEquiv.symm (Equiv.refl _)).trans
    ((sumAssoc _ _ _).trans (ρ.trans (finCongr (add_assoc m n p).symm)))
  obtain ⟨e, he, α, γ, hfac'⟩ := exists_finShuffles_sumCongr ρ'
  have k₁ : ∀ x, ρ (sumAssoc _ _ _ (Sum.inl x)) =
      Fin.cast (add_assoc m n p) (e (Sum.inl (α (finSumFinEquiv x)))) := fun x ↦ by
    have h := hfac' (Sum.inl (finSumFinEquiv x))
    simp only [ρ', Equiv.trans_apply, sumCongr_apply, Sum.map_inl, symm_apply_apply,
      finCongr_apply] at h
    rw [← h]
    simp
  have k₃ : ∀ k, ρ (Sum.inr (Sum.inr k)) = Fin.cast (add_assoc m n p) (e (Sum.inr (γ k))) :=
    fun k ↦ by
      have h := hfac' (Sum.inr k)
      simp only [ρ', Equiv.trans_apply, sumCongr_apply, Sum.map_inr, refl_apply,
        finCongr_apply, sumAssoc_apply_inr] at h
      rw [← h]
      simp
  have hl : StrictMono (e ∘ Sum.inl) := (mem_finShuffles.mp he).1
  obtain rfl : γ = Equiv.refl _ :=
    (Perm.existsUnique_strictMono_comp (e.injective.comp Sum.inr_injective)).unique
      (fun i j hij ↦ by simpa [k₃] using h₃ hij) (by simpa using (mem_finShuffles.mp he).2)
  refine ⟨e, he, finSumFinEquiv.trans α, mem_finShuffles.mpr
    ⟨fun i j hij ↦ hl.lt_iff_lt.mp ?_, fun i j hij ↦ hl.lt_iff_lt.mp ?_⟩, ?_⟩
  · simpa using (k₁ (Sum.inl i)).symm.trans_lt ((h₁ hij).trans_eq (k₁ (Sum.inl j)))
  · simpa using (k₁ (Sum.inr i)).symm.trans_lt ((h₂ hij).trans_eq (k₁ (Sum.inr j)))
  · ext x
    rcases x with i | j | k
    · simpa using congrArg Fin.val (k₁ (Sum.inl i)).symm
    · simpa using congrArg Fin.val (k₁ (Sum.inr j)).symm
    · simpa using congrArg Fin.val (k₃ k).symm

/-- Shuffling the `(m, n)`-shuffles with `p` letters runs once over the bijections increasing on
each of three blocks. -/
private theorem sum_finShuffles_finShuffles_eq_sum_finShuffles₃'
    (F : (Fin m ⊕ (Fin n ⊕ Fin p) ≃ Fin (m + (n + p))) → β) :
    ∑ e ∈ finShuffles (m + n) p, ∑ f ∈ finShuffles m n,
        F ((sumAssoc _ _ _).symm.trans
          ((sumCongr f (Equiv.refl _)).trans (e.trans (finCongr (add_assoc m n p))))) =
      ∑ ρ ∈ finShuffles₃ m n p, F ρ := by
  have hcast : StrictMono (finCongr (add_assoc m n p)) := Fin.cast_strictMono (add_assoc m n p)
  rw [← sum_product']
  refine sum_bij (fun x _ ↦ (sumAssoc _ _ _).symm.trans
    ((sumCongr x.2 (Equiv.refl _)).trans (x.1.trans (finCongr (add_assoc m n p))))) ?_ ?_ ?_
    fun _ _ ↦ rfl
  · rintro ⟨e, f⟩ hx
    obtain ⟨he, hf⟩ := mem_product.mp hx
    rw [mem_finShuffles] at he hf
    exact mem_finShuffles₃.mpr ⟨hcast.comp (he.1.comp hf.1), hcast.comp (he.1.comp hf.2),
      hcast.comp he.2⟩
  · rintro ⟨e, f⟩ hx ⟨e', f'⟩ hx' h
    obtain ⟨he, -⟩ := mem_product.mp hx
    obtain ⟨he', -⟩ := mem_product.mp hx'
    have hinr : e ∘ Sum.inr = e' ∘ Sum.inr := funext fun k ↦ by
      simpa using DFunLike.congr_fun h (Sum.inr (Sum.inr k))
    obtain rfl : e = e' := eq_of_range_inr_eq he he' (by rw [hinr])
    refine Prod.ext rfl (Equiv.ext fun x ↦ ?_)
    rcases x with i | j
    · simpa using DFunLike.congr_fun h (Sum.inl i)
    · simpa using DFunLike.congr_fun h (Sum.inr (Sum.inl j))
  · intro ρ hρ
    obtain ⟨e, he, f, hf, rfl⟩ := exists_finShuffles_sumAssoc_symm_trans hρ
    exact ⟨(e, f), mem_product.mpr ⟨he, hf⟩, rfl⟩

/-- Shuffling three blocks as `(m + n, p)` after `(m, n)`, or as `(m, n + p)` after `(n, p)`, runs
over the same bijections: those increasing on each of the three blocks. -/
theorem sum_finShuffles_assoc (F : (Fin m ⊕ (Fin n ⊕ Fin p) ≃ Fin (m + (n + p))) → β) :
    ∑ e ∈ finShuffles (m + n) p, ∑ f ∈ finShuffles m n,
        F ((sumAssoc _ _ _).symm.trans
          ((sumCongr f (Equiv.refl _)).trans (e.trans (finCongr (add_assoc m n p))))) =
      ∑ e ∈ finShuffles m (n + p), ∑ f ∈ finShuffles n p,
        F ((sumCongr (Equiv.refl _) f).trans e) := by
  rw [sum_finShuffles_finShuffles_eq_sum_finShuffles₃',
    sum_finShuffles_finShuffles_eq_sum_finShuffles₃]

/-! ### Words with prescribed letter counts -/

section Words

variable {ι ι' : Type*}

/-- The letter counts of the word obtained by placing a word `u` in `ι` and a word `v` in `ι'`
along a bijection `e`: the counts of `u` on the left letters and those of `v` on the right ones. -/
theorem sum_single_sumMap_comp_symm (u : Fin m → ι) (v : Fin n → ι')
    (e : Fin m ⊕ Fin n ≃ Fin (m + n)) :
    ∑ t, Finsupp.single ((Sum.map u v ∘ e.symm) t) 1 =
      (∑ t, Finsupp.single (u t) 1 : ι →₀ ℕ).sumElim (∑ t, Finsupp.single (v t) 1) := by
  classical
  simp only [comp_apply]
  rw [e.symm.sum_comp fun z ↦ Finsupp.single (Sum.map u v z) 1, Fintype.sum_sum_type]
  ext (j | j) <;> simp [Finsupp.single_apply]

/-- The positions of the left block of a bijection `e` are the positions carrying a left letter
in any word placed along `e`. -/
private theorem range_comp_inl_eq_setOf_isLeft (u : Fin m → ι) (v : Fin n → ι')
    (e : Fin m ⊕ Fin n ≃ Fin (m + n)) :
    Set.range (e ∘ Sum.inl) = {t | ((Sum.map u v ∘ e.symm) t).isLeft} := by
  ext t
  obtain ⟨z, rfl⟩ := e.surjective t
  rcases z with i | j <;> simp

/-- A word in `ι ⊕ ι'` with `m` left letters is the word obtained by placing a word in `ι` and a
word in `ι'` along a shuffle. -/
theorem exists_mem_finShuffles_sumMap_comp_symm_eq (w : Fin (m + n) → ι ⊕ ι')
    (hw : #{t | (w t).isLeft} = m) :
    ∃ e ∈ finShuffles m n, ∃ (u : Fin m → ι) (v : Fin n → ι'), Sum.map u v ∘ e.symm = w := by
  set s : Finset (Fin (m + n)) := {t | (w t).isLeft}
  have hn : #sᶜ = n := card_compl_of_card_eq (Fintype.card_fin _) hw
  -- the shuffle placing the left block at the positions of the left letters
  set e := finSumEquivOfFinset hw hn
  have hl : ∀ i, (w (e (Sum.inl i))).isLeft := fun i ↦ by
    have h := s.orderEmbOfFin_mem hw i
    rw [← finSumEquivOfFinset_inl hw hn, mem_filter] at h
    exact h.2
  have hr : ∀ j, (w (e (Sum.inr j))).isRight := fun j ↦ by
    have h := sᶜ.orderEmbOfFin_mem hn j
    rw [← finSumEquivOfFinset_inr hw hn, mem_compl, mem_filter] at h
    simpa only [mem_univ, true_and, Sum.not_isLeft] using h
  refine ⟨e, finSumEquivOfFinset_mem_finShuffles hw hn,
    fun i ↦ (w (e (Sum.inl i))).getLeft (hl i), fun j ↦ (w (e (Sum.inr j))).getRight (hr j),
    funext fun t ↦ ?_⟩
  obtain ⟨z, rfl⟩ := e.surjective t
  rcases z with i | j <;> simp

variable [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι']

/-- A word in `ι ⊕ ι'` with letter counts `l.sumElim l'` is obtained in exactly one way by
shuffling a word in `ι` with letter counts `l` and a word in `ι'` with letter counts `l'`. So a sum
over such words is a sum over the triples of a shuffle and the two words. -/
theorem sum_sumElim_eq_sum_finShuffles {β : Type*} [AddCommMonoid β] (l : ι →₀ ℕ) (l' : ι' →₀ ℕ)
    (hl : ∑ j, l j = m) (F : (Fin (m + n) → ι ⊕ ι') → β) :
    ∑ w : Fin (m + n) → ι ⊕ ι' with ∑ t, Finsupp.single (w t) 1 = l.sumElim l', F w =
      ∑ u : Fin m → ι with ∑ t, Finsupp.single (u t) 1 = l,
        ∑ v : Fin n → ι' with ∑ t, Finsupp.single (v t) 1 = l',
          ∑ e ∈ finShuffles m n, F (Sum.map u v ∘ e.symm) := by
  rw [← sum_product', ← sum_product']
  symm
  refine sum_bij (fun q _ ↦ Sum.map q.1.1 q.1.2 ∘ q.2.symm) (fun q hq ↦ ?_)
    (fun q hq q' hq' h ↦ ?_) (fun w hw ↦ ?_) fun _ _ ↦ rfl
  · simp only [mem_product, mem_filter, mem_univ, true_and] at hq ⊢
    rw [sum_single_sumMap_comp_symm, hq.1.1, hq.1.2]
  · obtain ⟨⟨u, v⟩, e⟩ := q
    obtain ⟨⟨u', v'⟩, e'⟩ := q'
    simp only [mem_product] at hq hq'
    -- the shuffle is recovered from the positions of the left letters, then the two words
    obtain rfl : e = e' := eq_of_range_inl_eq hq.2 hq'.2 (by
      rw [range_comp_inl_eq_setOf_isLeft u v, range_comp_inl_eq_setOf_isLeft u' v', h])
    have hu : u = u' := funext fun i ↦ by simpa using congrFun h (e (Sum.inl i))
    have hv : v = v' := funext fun j ↦ by simpa using congrFun h (e (Sum.inr j))
    rw [hu, hv]
  · rw [mem_filter] at hw
    -- the left letters of `w` occur `m` times in total
    have hs : #{t | (w t).isLeft} = m := by
      have h := congrArg (fun f : ι ⊕ ι' →₀ ℕ ↦ ∑ j, f (Sum.inl j)) hw.2
      simp only [_root_.sum_apply, Finsupp.sumElim_inl] at h
      rw [sum_comm] at h
      refine Eq.trans ?_ (h.trans hl)
      rw [card_filter]
      refine sum_congr rfl fun t _ ↦ ?_
      rcases w t with x | y <;> simp [Finsupp.single_apply]
    obtain ⟨e, he, u, v, rfl⟩ := exists_mem_finShuffles_sumMap_comp_symm_eq w hs
    have hcount := hw.2
    rw [sum_single_sumMap_comp_symm] at hcount
    refine ⟨((u, v), e), ?_, rfl⟩
    simp only [mem_product, mem_filter, mem_univ, true_and]
    exact ⟨⟨Finsupp.ext fun j ↦ by simpa using DFunLike.congr_fun hcount (Sum.inl j),
      Finsupp.ext fun j ↦ by simpa using DFunLike.congr_fun hcount (Sum.inr j)⟩, he⟩

end Words

end TauCeti

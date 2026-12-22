/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.SetTheory.Rank
import TauCeti.SetTheory.ZFC.Ordinal

/-!
# Ordinals of uncountable cofinality in a transitive model of ZF

Let `M` be a transitive set satisfying ZF, with the inherited membership, and let `κ ∈ M` be an
ordinal such that every function in `M` from `ω` to `κ` has its values bounded below `κ`: an
ordinal of uncountable cofinality in `M`, such as a regular uncountable cardinal of `M`. This file
proves the pigeonhole principle for such `κ`, computed in `M`: if every `ξ ∈ κ` is related to some
natural number by a relation definable over `M`, then a single natural number is related to
unboundedly many `ξ ∈ κ`
(`ZFSet.IsTransitive.exists_forall_mem_exists_mem_of_forall_mem_exists_mem`).

The hypothesis concerns only the functions that belong to `M`. If `M` is externally countable,
then its `ℵ₁` is externally countable and has externally countable cofinality, but `M` contains
no function from `ω` onto a cofinal subset of it. The pigeonhole principle is accordingly proved
inside `M`: `M` contains the function sending each natural number `m` to the supremum of the
`ξ ∈ κ` related to `m` (`ZFSet.IsTransitive.range_pair_sUnion_sep_mem`). If each of these suprema
were below `κ`, a bound `γ < κ` of all of them would be related to some `m` and so would lie
below the supremum for `m`, which is itself below `γ`.

This is the step of the chain condition of finite partial functions, computed in a ground model,
that sorts the conditions of an antichain by their number of elements.

## Main declarations

* `ZFSet.IsTransitive.range_pair_sUnion_sep_mem`: a transitive model of ZF contains the function
  sending `m` to the union of the elements related to `m` by a relation in the model.
* `ZFSet.IsTransitive.exists_forall_mem_exists_mem_of_forall_mem_exists_mem`: the pigeonhole
  principle for an ordinal of uncountable cofinality in a transitive model of ZF.

## References

* Kenneth Kunen, *Set Theory: An Introduction to Independence Proofs*, North-Holland (1980),
  Chapter I, §10 (cofinality, and the regularity of successor cardinals) and Chapter IV
  (relativization to transitive models of ZF).
-/

public section

universe u

open FirstOrder Language

open scoped Ordinal

namespace ZFSet

variable {M : ZFSet.{u}} (hM : M.IsTransitive) [M ⊨ Theory.zf]
include hM

/-- **Suprema of sections in a transitive model of ZF.** For elements `X`, `Y` and `R` of a
transitive model `M` of ZF, `M` contains the graph of the function on `X` sending `m` to the union
of the elements `ξ ∈ Y` with `⟨m, ξ⟩ ∈ R`. -/
theorem IsTransitive.range_pair_sUnion_sep_mem {X Y R : ZFSet.{u}} (hX : X ∈ M) (hY : Y ∈ M)
    (hR : R ∈ M) : (range fun m : X ↦ pair m.val (⋃₀ Y.sep fun ξ ↦ pair m.val ξ ∈ R)) ∈ M := by
  have hsM {m : ZFSet.{u}} (hm : m ∈ M) : ⋃₀ (Y.sep fun ξ ↦ pair m ξ ∈ R) ∈ M :=
    hM.sUnion_mem <| hM.sep_mem_of_definable (Set.Definable.ofPred_const (L := Language.set)
      (p := fun (v : Fin 1 → M) (m : M) ↦ pair (m : ZFSet.{u}) (v 0 : ZFSet.{u}) ∈ R)
      (hM.definable_pair_mem_const hR (Sum.inr ()) (Sum.inl 0)) (Set.mem_univ ⟨m, hm⟩)) hY
  -- The graph of `m ↦ ⟨m, ⋃₀ {ξ ∈ Y | ⟨m, ξ⟩ ∈ R}⟩` is definable over `M`.
  have hdef : (Set.univ : Set M).Definable Language.set {v : Fin 2 → M | ∃ β : M,
      (v 1 : ZFSet.{u}) = pair (v 0) β ∧ ∀ t : M, (t : ZFSet.{u}) ∈ (β : ZFSet.{u}) ↔
        ∃ ξ ∈ Y, pair (v 0 : ZFSet.{u}) ξ ∈ R ∧ (t : ZFSet.{u}) ∈ ξ} :=
    Set.Definable.ofPred_exists <|
      (hM.definable_eq_pair _ (Sum.inl (0 : Fin 2)) (Sum.inr ()) (Sum.inl 1)).inter <|
      Set.Definable.ofPred_forall <|
      (definable_mem _ (Sum.inr ()) (Sum.inl (Sum.inr ()))).ofPred_iff <|
      hM.definable_exists_mem hY <|
      (hM.definable_pair_mem_const hR (Sum.inl (Sum.inl (Sum.inl 0))) (Sum.inr ())).inter
        (definable_mem _ (Sum.inl (Sum.inr ())) (Sum.inr ()))
  refine hM.range_mem_of_definable ?_ hX fun m hm ↦
    hM.pair_mem (hM.mem_trans hm hX) (hsM (hM.mem_trans hm hX))
  convert hdef using 2
  ext v
  have hsub : ⋃₀ (Y.sep fun ξ ↦ pair (v 0 : ZFSet.{u}) ξ ∈ R) ⊆ M := fun t ht ↦ by
    obtain ⟨ξ, hξ, htξ⟩ := mem_sUnion.1 ht
    exact hM.mem_trans htξ (hM.mem_trans (mem_sep.1 hξ).1 hY)
  have key (β : M) : (β : ZFSet.{u}) = ⋃₀ (Y.sep fun ξ ↦ pair (v 0 : ZFSet.{u}) ξ ∈ R) ↔
      ∀ t : M, (t : ZFSet.{u}) ∈ (β : ZFSet.{u}) ↔
        ∃ ξ ∈ Y, pair (v 0 : ZFSet.{u}) ξ ∈ R ∧ (t : ZFSet.{u}) ∈ ξ := by
    simp only [hM.coe_eq_iff_forall_mem β hsub, mem_sUnion, mem_sep, and_assoc]
  exact ⟨fun h ↦ ⟨⟨_, hsM (v 0).prop⟩, h, (key _).1 rfl⟩,
    fun ⟨β, h, hβ⟩ ↦ h.trans (congrArg _ ((key β).2 hβ))⟩

/-- **The pigeonhole principle for uncountable cofinality in a transitive model of ZF.** Let `M`
be a transitive model of ZF and `κ ∈ M` an ordinal such that every function in `M` from `ω` to
`κ` has its values bounded below `κ`. If a relation `p` between natural numbers and elements of
`κ` is definable over `M`, and every `ξ ∈ κ` is related to some natural number, then some natural
number `m` is related to unboundedly many `ξ ∈ κ`: above each `β ∈ κ` lies some `ξ ∈ κ` with
`p m ξ`. -/
theorem IsTransitive.exists_forall_mem_exists_mem_of_forall_mem_exists_mem {κ : ZFSet.{u}}
    {p : ZFSet.{u} → ZFSet.{u} → Prop} (hκ : κ.IsOrdinal) (hκM : κ ∈ M)
    (hcf : ∀ g ∈ M, IsFunc (ω : Ordinal.{u}).toZFSet κ g →
      ∃ γ ∈ κ, ∀ ξ η, pair ξ η ∈ g → η ∈ γ)
    (hp : (Set.univ : Set M).Definable Language.set {v : Fin 2 → M | p (v 0) (v 1)})
    (h : ∀ ξ ∈ κ, ∃ m ∈ (ω : Ordinal.{u}).toZFSet, p m ξ) :
    ∃ m ∈ (ω : Ordinal.{u}).toZFSet, ∀ β ∈ κ, ∃ ξ ∈ κ, β ∈ ξ ∧ p m ξ := by
  have hωM := hM.toZFSet_omega0_mem
  -- The relation `p`, as a set of pairs, belongs to `M`.
  set R := (prod (ω : Ordinal.{u}).toZFSet κ).sep fun z ↦
    ∃ m ∈ (ω : Ordinal.{u}).toZFSet, ∃ ξ ∈ κ, z = pair m ξ ∧ p m ξ with hR
  have hRM : R ∈ M := by
    refine hM.sep_mem_of_definable ?_ (hM.prod_mem hωM hκM)
    exact hM.definable_exists_mem hωM <| hM.definable_exists_mem hκM <|
      (hM.definable_eq_pair _ (Sum.inl (Sum.inr ())) (Sum.inr ())
        (Sum.inl (Sum.inl (0 : Fin 1)))).inter
      (hp.preimage_comp ![Sum.inl (Sum.inr ()), Sum.inr ()])
  have hmemR {m ξ : ZFSet.{u}} (hm : m ∈ (ω : Ordinal.{u}).toZFSet) (hξ : ξ ∈ κ) :
      pair m ξ ∈ R ↔ p m ξ := by
    rw [hR, mem_sep, pair_mem_prod]
    refine ⟨fun ⟨_, m', _, ξ', _, he, hp⟩ ↦ ?_, fun hp ↦ ⟨⟨hm, hξ⟩, m, hm, ξ, hξ, rfl, hp⟩⟩
    obtain ⟨rfl, rfl⟩ := pair_inj.1 he
    exact hp
  by_contra hcon
  push Not at hcon
  -- Otherwise the supremum of the `ξ` related to each `m` lies below `κ`.
  have hs (m : ZFSet.{u}) (hm : m ∈ (ω : Ordinal.{u}).toZFSet) :
      ⋃₀ (κ.sep fun ξ ↦ pair m ξ ∈ R) ∈ κ := by
    obtain ⟨β, hβ, hβm⟩ := hcon m hm
    refine (isOrdinal_sUnion fun ξ hξ ↦ hκ.mem (mem_sep.1 hξ).1).mem_of_subset_of_mem hκ
      (fun t ht ↦ ?_) hβ
    obtain ⟨ξ, hξ, htξ⟩ := mem_sUnion.1 ht
    obtain ⟨hξκ, hξR⟩ := mem_sep.1 hξ
    refine ((hκ.mem hβ).notMem_iff_subset (hκ.mem hξκ)).1 (fun hβξ ↦ ?_) htξ
    exact hβm ξ hξκ hβξ ((hmemR hm hξκ).1 hξR)
  -- The function of these suprema belongs to `M`, so they have a common bound `γ < κ`; but `γ`
  -- is related to some `m`, and lies below the supremum for `m`.
  obtain ⟨γ, hγ, hγs⟩ := hcf _ (hM.range_pair_sUnion_sep_mem hωM hκM hRM)
    ⟨fun z hz ↦ by
      obtain ⟨⟨m, hm⟩, rfl⟩ := mem_range.1 hz
      exact pair_mem_prod.2 ⟨hm, hs m hm⟩,
     fun m hm ↦ ⟨_, mem_range.2 ⟨⟨m, hm⟩, rfl⟩, fun w hw ↦ by
      obtain ⟨⟨m', hm'⟩, he⟩ := mem_range.1 hw
      obtain ⟨rfl, rfl⟩ := pair_inj.1 he
      rfl⟩⟩
  obtain ⟨m, hm, hmγ⟩ := h γ hγ
  exact mem_irrefl _ (mem_sUnion_of_mem (hγs _ _ (mem_range.2 ⟨⟨m, hm⟩, rfl⟩))
    (mem_sep.2 ⟨hγ, (hmemR hm hγ).2 hmγ⟩))

end ZFSet

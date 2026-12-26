/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.SetTheory.Function
public import TauCeti.ModelTheory.SetTheory.Rank
public import TauCeti.SetTheory.ZFC.Collapse

/-!
# Order types of sets of ordinals in a transitive model of ZF

Let `M` be a transitive set satisfying ZF and `A ∈ M` a set of ordinals. The Mostowski collapse
`ZFSet.mostowskiCollapse` of `A` is the order isomorphism of `A` onto its order type
`mostowskiCollapse A A`. This file shows that `M` computes it: `M` contains the order type of `A`
(`ZFSet.IsTransitive.mostowskiCollapse_self_mem`) and the increasing enumeration of `A` by its
order type, the inverse of the collapse
(`ZFSet.IsTransitive.exists_mem_isFunc_mostowskiCollapse`).

Consequently a size bound on `A` that `M` expresses by the absence of injections becomes a bound
on its order type: if `M` contains no injection of an ordinal `κ` into `A`, then the order type of
`A` is smaller than `κ` (`ZFSet.IsTransitive.mostowskiCollapse_self_mem_of_forall_not_isInjFunc`),
for otherwise the enumeration of `A`, restricted to `κ`, is such an injection in `M`. This is the
form in which a bound on the possible values of a name for an ordinal, computed in a ground model
from a chain condition there, becomes a bound below a regular cardinal of the ground.

The collapse is defined by the `∈`-recursion
`mostowskiCollapse A x = {mostowskiCollapse A z | z ∈ x ∩ A}`. Its graph is not obtained from the
internal recursion theorem `ZFSet.IsTransitive.definable_eq_apply_of_recursion`, whose step only
sees the set of earlier values and not which arguments belong to `A`. Instead, the set of pairs
`⟨mostowskiCollapse A a, a⟩` with `a ∈ A` is a predicate defined by recursion on rank
(`ZFSet.IsTransitive.definable_of_rank_recursion`): such a pair is determined by the pairs
`⟨mostowskiCollapse A b, b⟩` with `b ∈ a ∩ A`, which have smaller rank because the collapse does
not raise rank. The values of the collapse of a set of ordinals are ordinals no larger than their
arguments, so `M` contains them, and the enumeration is the separation of a product of elements of
`M` by this definable predicate.

## Main declarations

* `ZFSet.IsTransitive.mostowskiCollapse_mem_of_isOrdinal`,
  `ZFSet.IsTransitive.mostowskiCollapse_self_mem`: a transitive model of ZF contains the values of
  the collapse at its ordinals, and the order type of each of its sets of ordinals.
* `ZFSet.IsTransitive.exists_mem_isFunc_mostowskiCollapse`: it contains the increasing enumeration
  of each of its sets of ordinals.
* `ZFSet.IsTransitive.mostowskiCollapse_self_mem_of_forall_not_isInjFunc`: a set of ordinals of
  the model into which the model has no injection of an ordinal `κ` has order type smaller than
  `κ`.

## References

* Kenneth Kunen, *Set Theory*, Studies in Logic 34, College Publications (2011), Chapter II.4
  (absoluteness of functions defined by recursion, such as order types, for transitive models).
* Thomas Jech, *Set Theory*, third millennium edition, Springer (2003), Theorem 6.15 (the
  Mostowski collapse).
-/

public section

universe u

open FirstOrder Language

namespace ZFSet

variable {M A x : ZFSet.{u}} (hM : M.IsTransitive) [M ⊨ Theory.zf]
include hM

/-- **The collapse at an ordinal of a transitive model of ZF.** For every set `A`, a transitive
model `M` of ZF contains the value of the Mostowski collapse of `A` at each of its ordinals. -/
theorem IsTransitive.mostowskiCollapse_mem_of_isOrdinal (hx : x.IsOrdinal) (hxM : x ∈ M) :
    mostowskiCollapse A x ∈ M :=
  (hM.mem_iff_rank_lt (hx.mostowskiCollapse A)).2
    ((rank_mostowskiCollapse_le A x).trans_lt (rank_lt_of_mem hxM))

/-- **Order types in a transitive model of ZF.** A transitive model `M` of ZF contains the order
type `mostowskiCollapse A A` of each set `A ∈ M` of ordinals. -/
theorem IsTransitive.mostowskiCollapse_self_mem (hAM : A ∈ M) (hA : ∀ a ∈ A, a.IsOrdinal) :
    mostowskiCollapse A A ∈ M :=
  (hM.mem_iff_rank_lt (isOrdinal_mostowskiCollapse_self hA)).2
    ((rank_mostowskiCollapse_le A A).trans_lt (rank_lt_of_mem hAM))

omit hM [M ⊨ Theory.zf] in
/-- For `b ∈ a`, the pair `⟨mostowskiCollapse A b, b⟩` has rank smaller than every pair whose
second entry is `a`. -/
private theorem rank_pair_mostowskiCollapse_lt {o a b : ZFSet.{u}} (hba : b ∈ a) :
    rank (pair (mostowskiCollapse A b) b) < rank (pair o a) := by
  rw [rank_pair_eq_succ_succ_max, rank_pair_eq_succ_succ_max, Order.succ_lt_succ_iff,
    Order.succ_lt_succ_iff]
  exact max_lt ((rank_mostowskiCollapse_le A b).trans_lt (lt_max_of_lt_right (rank_lt_of_mem hba)))
    (lt_max_of_lt_right (rank_lt_of_mem hba))

/-- In a transitive model `M` of ZF, for a set `A ∈ M` of ordinals, the pairs
`⟨mostowskiCollapse A a, a⟩` with `a ∈ A` form a predicate definable over `M`. -/
private theorem definable_eq_pair_mostowskiCollapse (hAM : A ∈ M) (hA : ∀ a ∈ A, a.IsOrdinal) :
    (Set.univ : Set M).Definable Language.set
      {v : Fin 1 → M | ∃ a ∈ A, (v 0 : ZFSet.{u}) = pair (mostowskiCollapse A a) a} := by
  -- The elements of `M` of rank smaller than that of a pair `⟨o, a⟩` satisfying the predicate
  -- include the pairs `⟨mostowskiCollapse A b, b⟩` with `b ∈ a ∩ A`, all in `M`.
  have hS {o a : ZFSet.{u}} (haM : a ∈ M) (t : M) :
      (∃ b : M, (b : ZFSet.{u}) ∈ a ∧ pair (t : ZFSet.{u}) b ∈ (M ∩ V_ (rank (pair o a))).sep
        fun p ↦ ∃ b ∈ A, p = pair (mostowskiCollapse A b) b) ↔
        ∃ b ∈ a, b ∈ A ∧ mostowskiCollapse A b = t := by
    constructor
    · rintro ⟨b, hba, hp⟩
      obtain ⟨-, b', hb'A, he⟩ := mem_sep.1 hp
      obtain ⟨ht, rfl⟩ := pair_inj.1 he
      exact ⟨b, hba, hb'A, ht.symm⟩
    · rintro ⟨b, hba, hbA, hbt⟩
      have hbM := hM.mem_trans hba haM
      have hrank := rank_pair_mostowskiCollapse_lt (A := A) (o := o) hba
      rw [hbt] at hrank
      exact ⟨⟨b, hbM⟩, hba, mem_sep.2 ⟨mem_inter.2 ⟨hM.pair_mem t.prop hbM,
        mem_vonNeumann.2 hrank⟩, b, hbA, by rw [hbt]⟩⟩
  refine hM.definable_of_rank_recursion
    (Φ := fun p ↦ ∃ a ∈ A, p = pair (mostowskiCollapse A a) a) (R := fun p S ↦ ∃ o a : M,
      p = pair (o : ZFSet.{u}) a ∧ (a : ZFSet.{u}) ∈ A ∧
        ∀ t : M, (t : ZFSet.{u}) ∈ (o : ZFSet.{u}) ↔
          ∃ b : M, (b : ZFSet.{u}) ∈ (a : ZFSet.{u}) ∧ pair (t : ZFSet.{u}) b ∈ S)
    (fun p hp ↦ ⟨?_, ?_⟩) ?_
  · rintro ⟨a, haA, rfl⟩
    have haM := hM.mem_of_pair_mem_right hp
    refine ⟨⟨_, hM.mem_of_pair_mem_left hp⟩, ⟨a, haM⟩, rfl, haA, fun t ↦ ?_⟩
    rw [hS haM, mem_mostowskiCollapse]
  · rintro ⟨o, a, rfl, haA, ho⟩
    refine ⟨a, haA, congrArg (pair · a) ?_⟩
    -- The values of the collapse at the elements of `a ∩ A` are ordinals of `M`.
    have hsub : mostowskiCollapse A a ⊆ M := fun t ht ↦ by
      obtain ⟨b, hba, hbA, rfl⟩ := mem_mostowskiCollapse.1 ht
      exact hM.mostowskiCollapse_mem_of_isOrdinal (hA b hbA) (hM.mem_trans hba a.prop)
    refine (hM.coe_eq_iff_forall_mem o hsub).2 fun t ↦ ?_
    rw [ho t, hS a.prop, mem_mostowskiCollapse]
  · exact Set.Definable.ofPred_exists <| Set.Definable.ofPred_exists <|
      (hM.definable_eq_pair _ _ _ _).inter <| (definable_mem_const hAM _).inter <|
      Set.Definable.ofPred_forall <| (definable_mem _ _ _).ofPred_iff <|
      Set.Definable.ofPred_exists <| (definable_mem _ _ _).inter (hM.definable_pair_mem _ _ _ _)

/-- **Increasing enumerations in a transitive model of ZF.** A transitive model `M` of ZF contains,
for each set `A ∈ M` of ordinals, the graph of a function from the order type
`mostowskiCollapse A A` of `A` to `A` sending `mostowskiCollapse A a` to `a` for every `a ∈ A`:
the inverse of the Mostowski collapse of `A`, which enumerates `A` increasingly. -/
theorem IsTransitive.exists_mem_isFunc_mostowskiCollapse (hAM : A ∈ M)
    (hA : ∀ a ∈ A, a.IsOrdinal) :
    ∃ f ∈ M, IsFunc (mostowskiCollapse A A) A f ∧ ∀ a ∈ A, pair (mostowskiCollapse A a) a ∈ f := by
  refine ⟨(prod (mostowskiCollapse A A) A).sep fun p ↦ ∃ a ∈ A, p = pair (mostowskiCollapse A a) a,
    hM.sep_mem_of_definable (definable_eq_pair_mostowskiCollapse hM hAM hA)
      (hM.prod_mem (hM.mostowskiCollapse_self_mem hAM hA) hAM),
    ⟨sep_subset, fun ξ hξ ↦ ?_⟩, fun a ha ↦ mem_sep.2 ⟨pair_mem_prod.2
      ⟨mostowskiCollapse_mem_mostowskiCollapse ha ha, ha⟩, a, ha, rfl⟩⟩
  obtain ⟨a, haA, -, rfl⟩ := mem_mostowskiCollapse.1 hξ
  refine ⟨a, mem_sep.2 ⟨pair_mem_prod.2 ⟨hξ, haA⟩, a, haA, rfl⟩, fun b hb ↦ ?_⟩
  obtain ⟨-, b', hb'A, he⟩ := mem_sep.1 hb
  obtain ⟨hc, rfl⟩ := pair_inj.1 he
  exact ((mostowskiCollapse_inj hA haA hb'A).1 hc).symm

/-- **Order types bounded by the absence of injections in a transitive model of ZF.** Let `M` be a
transitive model of ZF, `A ∈ M` a set of ordinals, and `κ` an ordinal. If `M` contains no graph of
an injective function from `κ` to `A`, then the order type `mostowskiCollapse A A` of `A` is
smaller than `κ`. -/
theorem IsTransitive.mostowskiCollapse_self_mem_of_forall_not_isInjFunc (hAM : A ∈ M)
    (hA : ∀ a ∈ A, a.IsOrdinal) {κ : ZFSet.{u}} (hκ : κ.IsOrdinal)
    (h : ∀ g ∈ M, ¬IsInjFunc κ A g) : mostowskiCollapse A A ∈ κ := by
  have hc := isOrdinal_mostowskiCollapse_self hA
  by_contra hcκ
  -- Otherwise `κ` is at most the order type of `A`, and the enumeration of `A` restricted to `κ` is
  -- an injection in `M`.
  have hκc : κ ⊆ mostowskiCollapse A A := (hc.notMem_iff_subset hκ).1 hcκ
  have hκM : κ ∈ M := by
    rcases (hκ.subset_iff_eq_or_mem hc).1 hκc with rfl | hκc
    exacts [hM.mostowskiCollapse_self_mem hAM hA, hM.mem_trans hκc
      (hM.mostowskiCollapse_self_mem hAM hA)]
  obtain ⟨f, hfM, hf, hfA⟩ := hM.exists_mem_isFunc_mostowskiCollapse hAM hA
  -- The enumeration takes the value `a` only at `mostowskiCollapse A a`.
  have hinv (ξ a : ZFSet.{u}) (hξ : pair ξ a ∈ f) : ξ = mostowskiCollapse A a := by
    obtain ⟨a', ha', -, rfl⟩ := mem_mostowskiCollapse.1 (pair_mem_prod.1 (hf.1 hξ)).1
    rw [hf.eq_of_pair_mem (hfA a' ha') hξ]
  refine h (f ∩ prod κ A) (hM.inter_mem hfM (hM.prod_mem hκM hAM))
    (isInjFunc_iff.2 ⟨⟨fun w hw ↦ (mem_inter.1 hw).2, fun ξ hξ ↦ ?_⟩, fun ξ η a hξ hη ↦
      (hinv _ _ (mem_inter.1 hξ).1).trans (hinv _ _ (mem_inter.1 hη).1).symm⟩)
  obtain ⟨a, ha, ha'⟩ := hf.2 ξ (hκc hξ)
  exact ⟨a, mem_inter.2 ⟨ha, pair_mem_prod.2 ⟨hξ, (pair_mem_prod.1 (hf.1 ha)).2⟩⟩,
    fun b hb ↦ ha' b (mem_inter.1 hb).1⟩

end ZFSet

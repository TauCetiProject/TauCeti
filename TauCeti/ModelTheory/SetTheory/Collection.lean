/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.SetTheory.Rank

/-!
# Collection in a transitive model of ZF

Let `M` be a transitive set satisfying ZF, with the inherited membership. This file proves the
Collection principle for relations definable over `M`
(`ZFSet.IsTransitive.exists_mem_forall_exists_mem_of_definable`): for a relation `R` definable
over `M` and an element `x` of `M`, some element `S` of `M` contains, for each `a ∈ x` having a
witness `b ∈ M` with `R a b`, such a witness. Unlike Replacement, Collection does not ask the
witnesses to be unique.

The proof is Scott's trick. For `a ∈ x`, the witnesses `b ∈ M` of least rank form a set: they all
have the same rank, so they lie in the rank slice `M ∩ V_(rank b₀ + 1)` of any one of them, which
belongs to `M` (`ZFSet.IsTransitive.inter_vonNeumann_rank_mem`), and they are separated from it by
a formula, since comparison of ranks is definable over `M`
(`ZFSet.IsTransitive.definable_rank_le`). The map sending `a` to this set has a definable graph,
so by Replacement its values on `x` form an element of `M`, whose union is the required `S`.

Collection is how the generic extension of `M` is shown to satisfy Replacement: a ground set of
names collecting witnesses for a formula forced to hold is found by Collection in `M`.

## Main declarations

* `ZFSet.IsTransitive.exists_mem_forall_exists_mem_of_definable`: Collection for relations
  definable over a transitive model of ZF.

## References

* Dana Scott, *Definitions by abstraction in axiomatic set theory*, Bull. Amer. Math. Soc. 61
  (1955), 442 (replacing a class by its members of least rank).
* Kenneth Kunen, *Set Theory*, Studies in Logic 34, College Publications (2011), Chapter I (the
  Collection principle, derived from Replacement through the cumulative hierarchy).
-/

public section

universe u

open FirstOrder Language

namespace ZFSet

variable {M : ZFSet.{u}} {R : ZFSet.{u} → ZFSet.{u} → Prop} {a : ZFSet.{u}}

variable (M R) in
/-- The witnesses `b ∈ M` of `R a b` of least rank among them. -/
private noncomputable def minRankWitnesses (a : ZFSet.{u}) : ZFSet.{u} :=
  M.sep fun b ↦ R a b ∧ ∀ b' ∈ M, R a b' → rank b ≤ rank b'

/-- Some witness `b ∈ M` of `R a b` has least rank among them. -/
private theorem exists_mem_minRankWitnesses (h : ∃ b ∈ M, R a b) :
    ∃ b ∈ minRankWitnesses M R a, R a b := by
  obtain ⟨b, ⟨hbM, hb⟩, hmin⟩ :=
    (InvImage.wf rank wellFounded_lt).has_min {b | b ∈ M ∧ R a b} h
  exact ⟨b, mem_sep.2 ⟨hbM, hb, fun b' hb'M hb' ↦ not_lt.1 (hmin b' ⟨hb'M, hb'⟩)⟩, hb⟩

variable (hM : M.IsTransitive) [M ⊨ Theory.zf]
  (hR : (Set.univ : Set M).Definable Language.set {v : Fin 2 → M | R (v 0) (v 1)})
include hM hR

/-- Being a witness of least rank is definable over `M`. -/
private theorem definable_minRankWitnesses :
    (Set.univ : Set M).Definable Language.set {v : Fin 2 → M |
      R (v 0) (v 1) ∧ ∀ b : M, R (v 0) b → rank (v 1 : ZFSet.{u}) ≤ rank (b : ZFSet.{u})} := by
  have hR' : (Set.univ : Set M).Definable Language.set
      {w : Fin 2 ⊕ Unit → M | R (w (Sum.inl 0)) (w (Sum.inr ()))} := by
    simpa using hR.preimage_comp ![Sum.inl 0, Sum.inr ()]
  have hle : (Set.univ : Set M).Definable Language.set {w : Fin 2 ⊕ Unit → M |
      rank (w (Sum.inl 1) : ZFSet.{u}) ≤ rank (w (Sum.inr ()) : ZFSet.{u})} := by
    simpa using hM.definable_rank_le.preimage_comp ![Sum.inl 1, Sum.inr ()]
  exact hR.inter (Set.Definable.ofPred_forall (L := Language.set) (hR'.ofPred_imp hle))

/-- The graph of the map sending `a` to its witnesses of least rank is definable over `M`. -/
private theorem definable_eq_minRankWitnesses :
    (Set.univ : Set M).Definable Language.set
      {v : Fin 2 → M | (v 1 : ZFSet.{u}) = minRankWitnesses M R (v 0)} := by
  have h : (Set.univ : Set M).Definable Language.set {w : Fin 2 ⊕ Unit → M |
      R (w (Sum.inl 0)) (w (Sum.inr ())) ∧ ∀ b : M,
        R (w (Sum.inl 0)) b → rank (w (Sum.inr ()) : ZFSet.{u}) ≤ rank (b : ZFSet.{u})} := by
    simpa using (definable_minRankWitnesses hM hR).preimage_comp ![Sum.inl 0, Sum.inr ()]
  convert Set.Definable.ofPred_forall (L := Language.set) (p := fun (v : Fin 2 → M) (t : M) ↦
    (t : ZFSet.{u}) ∈ (v 1 : ZFSet.{u}) ↔ R (v 0) t ∧ ∀ b : M,
      R (v 0) b → rank (t : ZFSet.{u}) ≤ rank (b : ZFSet.{u}))
    ((definable_mem Set.univ (Sum.inr ()) (Sum.inl 1)).ofPred_iff h) using 1
  ext v
  simp only [Set.mem_ofPred_eq, hM.coe_eq_iff_forall_mem (v 1) sep_subset, minRankWitnesses,
    mem_sep, SetLike.coe_mem, true_and, Subtype.forall]

/-- The witnesses of least rank of an element of `M` form an element of `M`. -/
private theorem minRankWitnesses_mem (ha : a ∈ M) : minRankWitnesses M R a ∈ M := by
  by_cases h : ∃ b ∈ M, R a b
  · -- The witnesses of least rank all have the rank of one of them, `b₀`, so they lie in the rank
    -- slice `M ∩ V_(rank {b₀})`.
    obtain ⟨b₀, hb₀, -⟩ := exists_mem_minRankWitnesses h
    obtain ⟨hb₀M, -⟩ := mem_sep.1 hb₀
    have heq : minRankWitnesses M R a = (M ∩ V_ (rank {b₀})).sep fun b ↦
        R a b ∧ ∀ b' : M, R a b' → rank b ≤ rank (b' : ZFSet.{u}) := by
      ext b
      simp only [minRankWitnesses, mem_sep, mem_inter, mem_vonNeumann, rank_singleton,
        Order.lt_succ_iff, Subtype.forall]
      constructor
      · rintro ⟨hbM, hb, hmin⟩
        exact ⟨⟨hbM, hmin b₀ hb₀M (mem_sep.1 hb₀).2.1⟩, hb, hmin⟩
      · rintro ⟨⟨hbM, -⟩, hb, hmin⟩
        exact ⟨hbM, hb, hmin⟩
    have hp : (Set.univ : Set M).Definable Language.set {w : Fin 1 ⊕ Unit → M |
        R (w (Sum.inr ())) (w (Sum.inl 0)) ∧ ∀ b : M,
          R (w (Sum.inr ())) b → rank (w (Sum.inl 0) : ZFSet.{u}) ≤ rank (b : ZFSet.{u})} := by
      simpa using (definable_minRankWitnesses hM hR).preimage_comp ![Sum.inr (), Sum.inl 0]
    rw [heq]
    exact hM.sep_mem_of_definable (Set.Definable.ofPred_const (L := Language.set)
      (p := fun (v : Fin 1 → M) (A : M) ↦ R A (v 0) ∧ ∀ b : M,
        R A b → rank (v 0 : ZFSet.{u}) ≤ rank (b : ZFSet.{u})) hp (Set.mem_univ ⟨a, ha⟩))
      (hM.inter_vonNeumann_rank_mem (hM.singleton_mem hb₀M))
  · -- Without witnesses, the set of witnesses of least rank is empty.
    convert hM.empty_mem
    exact (eq_empty _).2 fun b hb ↦ h ⟨b, (mem_sep.1 hb).1, (mem_sep.1 hb).2.1⟩

/-- **Collection in a transitive model of ZF.** Let `M` be a transitive model of ZF, `R` a relation
definable over `M`, and `x` an element of `M`. Some element `S` of `M` contains, for each `a ∈ x`
with `R a b` for some `b ∈ M`, some `b` with `R a b`. -/
theorem IsTransitive.exists_mem_forall_exists_mem_of_definable {x : ZFSet.{u}} (hx : x ∈ M) :
    ∃ S ∈ M, ∀ a ∈ x, (∃ b ∈ M, R a b) → ∃ b ∈ S, R a b := by
  refine ⟨⋃₀ range fun a : x ↦ minRankWitnesses M R a, hM.sUnion_mem
    (hM.range_mem_of_definable (definable_eq_minRankWitnesses hM hR) hx
      fun a ha ↦ minRankWitnesses_mem hM hR (hM.mem_trans ha hx)), fun a ha h ↦ ?_⟩
  obtain ⟨b, hb, hab⟩ := exists_mem_minRankWitnesses h
  exact ⟨b, mem_sUnion_of_mem hb (mem_range.2 ⟨⟨a, ha⟩, rfl⟩), hab⟩

end ZFSet

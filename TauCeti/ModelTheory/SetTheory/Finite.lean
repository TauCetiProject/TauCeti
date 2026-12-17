/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.SetTheory.Function
public import TauCeti.ModelTheory.SetTheory.Rank

/-!
# Finite sets in a transitive model of ZF

Let `M` be a transitive set satisfying ZF, with the inherited membership. This file shows that
`M` computes finiteness correctly, and that it contains the finite subsets of its elements.

* **Finite subsets.** Every finite set of elements of `M` belongs to `M`
  (`ZFSet.IsTransitive.mem_of_subset_of_finite`): it is obtained from the empty set by adding its
  elements one at a time, and `M` is closed under `insert`.
* **The natural numbers.** The von Neumann ordinal `ω` belongs to `M`
  (`ZFSet.IsTransitive.toZFSet_omega0_mem`): by Infinity, `M` contains a set containing `∅` and
  closed under `y ↦ y ∪ {y}`, which contains every natural number, so its rank is at least `ω`.
* **Finiteness is definable.** A set is finite exactly when it injects into a natural number
  (`ZFSet.finite_coe_iff_exists_isInjFunc`). For an element `s` of `M`, the graph of such an
  injection is a finite set of elements of `M`, so it belongs to `M`; hence `s` is finite exactly
  when `M` contains an injection of `s` into an element of `ω`, and finiteness is definable over
  `M` with `ω` as a parameter (`ZFSet.IsTransitive.definable_finite`).
* **The set of finite subsets.** For `x ∈ M`, the finite subsets of `x` form an element of `M`
  (`ZFSet.IsTransitive.sep_finite_mem`): they all belong to `M`, so they are separated, by the
  definable predicate of finiteness, from the subsets of `x` lying in `M`.

The set of finite subsets is what a ground model uses to code forcing notions with finite
conditions, such as the finite partial functions of Cohen forcing.

## Main declarations

* `ZFSet.finite_coe_prod`: the product of two finite sets is finite.
* `ZFSet.finite_coe_iff_exists_isInjFunc`: a set is finite exactly when it injects into a natural
  number.
* `ZFSet.IsTransitive.mem_of_subset_of_finite`: a transitive model of ZF contains its finite
  subsets.
* `ZFSet.IsTransitive.toZFSet_omega0_mem`: a transitive model of ZF contains `ω`.
* `ZFSet.IsTransitive.finite_coe_iff_exists_mem_isInjFunc`: an element of a transitive model of
  ZF is finite exactly when the model contains an injection of it into a natural number.
* `ZFSet.IsTransitive.definable_finite`: finiteness is definable over a transitive model of ZF.
* `ZFSet.IsTransitive.sep_finite_mem`: the finite subsets of an element of a transitive model of
  ZF form an element of the model.

## References

* Kenneth Kunen, *Set Theory: An Introduction to Independence Proofs*, North-Holland (1980),
  Chapter IV (absoluteness of `ω` and of finiteness for transitive models of ZF).
-/

public section

universe u

open FirstOrder Language Cardinal

open scoped Ordinal

namespace ZFSet

variable {M x y : ZFSet.{u}}

/-- The set of ordered pairs of elements of two finite sets is finite. -/
theorem finite_coe_prod (hx : (x : Set ZFSet.{u}).Finite) (hy : (y : Set ZFSet.{u}).Finite) :
    (prod x y : Set ZFSet.{u}).Finite :=
  ((hx.prod hy).image fun p ↦ pair p.1 p.2).subset fun z hz ↦ by
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod.1 hz
    exact ⟨(a, b), ⟨ha, hb⟩, rfl⟩

/-- A set is finite exactly when it injects into a natural number, written as a von Neumann
ordinal. -/
theorem finite_coe_iff_exists_isInjFunc :
    (x : Set ZFSet.{u}).Finite ↔ ∃ n : ℕ, ∃ f, IsInjFunc x (n : Ordinal.{u}).toZFSet f := by
  simp only [exists_isInjFunc_iff_card_le, Ordinal.card_toZFSet, Ordinal.card_nat]
  rw [← Set.finite_coe_iff, ← mk_lt_aleph0_iff, SetLike.coe_sort_coe, cardinalMk_coe_sort,
    lift_lt_aleph0]
  refine ⟨fun h ↦ ?_, fun ⟨n, hn⟩ ↦ hn.trans_lt natCast_lt_aleph0⟩
  obtain ⟨n, hn⟩ := lt_aleph0.1 h
  exact ⟨n, hn.le⟩

variable (hM : M.IsTransitive) [M ⊨ Theory.zf]
include hM

/-- **Finite subsets of a transitive model of ZF.** A finite set of elements of a transitive model
`M` of ZF is an element of `M`. -/
theorem IsTransitive.mem_of_subset_of_finite {s : ZFSet.{u}} (hsM : s ⊆ M)
    (hs : (s : Set ZFSet.{u}).Finite) : s ∈ M := by
  -- Induction on the finite set of elements of `s`, adding one element at a time.
  suffices h : ∀ S : Set ZFSet.{u}, S.Finite → ∀ s : ZFSet.{u}, (s : Set ZFSet.{u}) = S →
      s ⊆ M → s ∈ M from h _ hs s rfl hsM
  intro S hS
  induction S, hS using Set.Finite.induction_on with
  | empty =>
    intro s hs _
    rw [← coe_empty, SetLike.coe_set_eq] at hs
    exact hs ▸ hM.empty_mem
  | @insert a T ha _ ih =>
    intro s hs hsM
    have has : a ∈ s := by simp [← SetLike.mem_coe, hs]
    have hmem (z : ZFSet.{u}) : z ∈ s ↔ z = a ∨ z ∈ T := by
      rw [← SetLike.mem_coe, hs, Set.mem_insert_iff]
    -- Removing `a` from `s` leaves a set with elements `T`, which belongs to `M`.
    have htM : s.sep (· ≠ a) ∈ M := by
      refine ih _ (Set.ext fun z ↦ ?_) fun z hz ↦ hsM (mem_sep.1 hz).1
      simp only [SetLike.mem_coe, mem_sep, hmem]
      exact ⟨fun ⟨h, hne⟩ ↦ h.resolve_left hne, fun h ↦ ⟨.inr h, ne_of_mem_of_not_mem h ha⟩⟩
    convert hM.insert_mem (hsM has) htM using 1
    ext z
    simp only [mem_insert_iff, mem_sep]
    by_cases hz : z = a
    · simp [hz, has]
    · simp [hz]

/-- **`ω` belongs to a transitive model of ZF.** The set given by Infinity contains every natural
number, so its rank, and hence the rank of the model, is larger than every natural number. -/
theorem IsTransitive.toZFSet_omega0_mem : (ω : Ordinal.{u}).toZFSet ∈ M := by
  obtain ⟨x, ⟨e, he, he0⟩, hx⟩ :=
    set.realize_infinity.1 (Theory.realize_sentence_of_mem (M := M) Theory.zf (by simp))
  simp only [relMap_mem_coe, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    at he he0 hx
  have he' : (e : ZFSet.{u}) = ∅ :=
    (eq_empty _).2 fun z hz ↦ he0 ⟨z, hM.mem_trans hz e.prop⟩ hz
  have hnat (n : ℕ) : (n : Ordinal.{u}).toZFSet ∈ (x : ZFSet.{u}) := by
    induction n with
    | zero => simpa [he'] using he
    | succ n ih =>
      obtain ⟨s, hs, hsy⟩ := hx ⟨_, hM.mem_trans ih x.prop⟩ ih
      have hins : insert (n : Ordinal.{u}).toZFSet (n : Ordinal.{u}).toZFSet ⊆ M := fun z hz ↦ by
        rcases mem_insert_iff.1 hz with rfl | hz
        exacts [hM.mem_trans ih x.prop, hM.mem_trans hz (hM.mem_trans ih x.prop)]
      rw [Nat.cast_succ, Ordinal.toZFSet_add_one,
        ← (hM.coe_eq_iff_forall_mem s hins).2 fun t ↦ (by simp [hsy, Subtype.ext_iff, or_comm])]
      exact hs
  refine (hM.toZFSet_mem_iff _).2 (lt_of_le_of_lt (Ordinal.omega0_le.2 fun n ↦ ?_)
    (rank_lt_of_mem x.prop))
  simpa only [Ordinal.rank_toZFSet] using (rank_lt_of_mem (hnat n)).le

/-- **Finiteness is absolute.** An element `s` of a transitive model `M` of ZF is finite exactly
when `M` contains the graph of an injection of `s` into a natural number. -/
theorem IsTransitive.finite_coe_iff_exists_mem_isInjFunc {s : ZFSet.{u}} (hs : s ∈ M) :
    (s : Set ZFSet.{u}).Finite ↔
      ∃ n ∈ (ω : Ordinal.{u}).toZFSet, ∃ f ∈ M, IsInjFunc s n f := by
  rw [finite_coe_iff_exists_isInjFunc]
  constructor
  · rintro ⟨n, f, hf⟩
    have hnM := hM.mem_trans (Ordinal.toZFSet_mem_toZFSet_iff.2 (Ordinal.natCast_lt_omega0 n))
      (hM.toZFSet_omega0_mem)
    -- The graph `f` is a finite subset of `s × n`, which belongs to `M`.
    have hfin : (s : Set ZFSet.{u}).Finite := finite_coe_iff_exists_isInjFunc.2 ⟨n, f, hf⟩
    have hnfin : ((n : Ordinal.{u}).toZFSet : Set ZFSet.{u}).Finite :=
      finite_coe_iff_exists_isInjFunc.2 ⟨n, exists_isInjFunc_iff_card_le.2 le_rfl⟩
    have hsub : f ⊆ prod s (n : Ordinal.{u}).toZFSet := hf.isFunc.1
    refine ⟨_, Ordinal.toZFSet_mem_toZFSet_iff.2 (Ordinal.natCast_lt_omega0 n), f,
      hM.mem_of_subset_of_finite (fun z hz ↦ hM.mem_trans (hsub hz) (hM.prod_mem hs hnM))
        ((finite_coe_prod hfin hnfin).subset fun z hz ↦ hsub hz), hf⟩
  · rintro ⟨m, hm, f, -, hf⟩
    obtain ⟨o, ho, rfl⟩ := Ordinal.mem_toZFSet_iff.1 hm
    obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 ho
    exact ⟨n, f, hf⟩

/-- **Finiteness is definable over a transitive model of ZF.** For a transitive model `M` of ZF,
the finiteness of an entry of a tuple of elements of `M` is definable over `M`, with `ω` as a
parameter. -/
theorem IsTransitive.definable_finite {α : Type*} (i : α) :
    (Set.univ : Set M).Definable Language.set
      {v : α → M | ((v i : ZFSet.{u}) : Set ZFSet.{u}).Finite} := by
  have hdef : (Set.univ : Set M).Definable Language.set {v : α → M |
      ∃ n ∈ (ω : Ordinal.{u}).toZFSet, ∃ f : M, IsInjFunc (v i : ZFSet.{u}) n f} :=
    hM.definable_exists_mem hM.toZFSet_omega0_mem <|
      Set.Definable.ofPred_exists (L := Language.set) (p := fun (w : α ⊕ Unit → M) (f : M) ↦
        IsInjFunc (w (Sum.inl i) : ZFSet.{u}) (w (Sum.inr ())) f)
        (hM.definable_isInjFunc _ (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inr ())) (Sum.inr ()))
  convert hdef using 1
  ext v
  simp only [Set.mem_ofPred_eq, hM.finite_coe_iff_exists_mem_isInjFunc (v i).prop]
  exact exists_congr fun n ↦ and_congr_right fun _ ↦
    ⟨fun ⟨f, hf, h⟩ ↦ ⟨⟨f, hf⟩, h⟩, fun ⟨f, h⟩ ↦ ⟨f, f.prop, h⟩⟩

/-- **The finite subsets in a transitive model of ZF.** For an element `x` of a transitive model
`M` of ZF, the set of finite subsets of `x` is an element of `M`. -/
theorem IsTransitive.sep_finite_mem (hx : x ∈ M) :
    (powerset x).sep (fun s ↦ (s : Set ZFSet.{u}).Finite) ∈ M := by
  -- The finite subsets of `x` belong to `M`, so they are separated from the subsets in `M`.
  have hsep : (powerset x).sep (fun s ↦ (s : Set ZFSet.{u}).Finite) =
      (M ∩ powerset x).sep fun s ↦ (s : Set ZFSet.{u}).Finite := by
    ext s
    simp only [mem_sep, mem_inter, mem_powerset]
    exact ⟨fun ⟨hsx, hs⟩ ↦ ⟨⟨hM.mem_of_subset_of_finite (fun z hz ↦ hM.mem_trans (hsx hz) hx)
      hs, hsx⟩, hs⟩, fun ⟨⟨_, hsx⟩, hs⟩ ↦ ⟨hsx, hs⟩⟩
  rw [hsep]
  exact hM.sep_mem_of_definable (hM.definable_finite 0) (hM.inter_powerset_mem hx)

end ZFSet

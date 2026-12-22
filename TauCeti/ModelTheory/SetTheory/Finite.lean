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
`M` computes finiteness correctly, and that the finite subsets of an element of `M` form an
element of `M`. It builds on two facts proved earlier: a set is finite exactly when it injects into
a natural number (`ZFSet.finite_coe_iff_exists_isInjFunc`), and every finite set of elements of `M`
belongs to `M` (`ZFSet.IsTransitive.mem_of_subset_of_finite`).

* **Finiteness is definable.** For an element `s` of `M`, the graph of an injection of `s` into
  a natural number is a finite set of elements of `M`, so it belongs to `M`; hence `s` is finite
  exactly when `M` contains an injection of `s` into an element of `ω`, and finiteness is
  definable over `M` with `ω`, which belongs to `M` (`ZFSet.IsTransitive.toZFSet_omega0_mem`), as
  a parameter (`ZFSet.IsTransitive.definable_finite`).
* **The set of finite subsets.** For `x ∈ M`, the finite subsets of `x` form an element of `M`
  (`ZFSet.IsTransitive.sep_finite_mem`): they all belong to `M`, so they are separated, by the
  definable predicate of finiteness, from the subsets of `x` lying in `M`.

The set of finite subsets is what a ground model uses to code forcing notions with finite
conditions, such as the finite partial functions of Cohen forcing.

## Main declarations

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

variable {M x : ZFSet.{u}}

variable (hM : M.IsTransitive) [M ⊨ Theory.zf]
include hM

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

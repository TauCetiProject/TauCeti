/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Coxeter.Length
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import TauCeti.GroupTheory.Coxeter.DiagramAutomorphism
public import TauCeti.GroupTheory.Perm.OrbitCount.Basic
import Mathlib.Data.List.NodupEquivFin
import Mathlib.SetTheory.Cardinal.Finite
import TauCeti.GroupTheory.Coxeter.Restriction
import TauCeti.GroupTheory.Perm.Cycle.SameCycle

/-!
# Twisted Coxeter elements

Let `(W, S)` be a Coxeter system and let `e` be a permutation of the index type of `S`, for instance
an automorphism of the Coxeter diagram. An *`e`-twisted Coxeter element* of `W` is a product of
simple reflections, one from each orbit of `e`, in some order. For `e = 1` these are the usual
Coxeter elements.

Springer introduced twisted Coxeter elements in his study of regular elements of finite reflection
groups. For the Frobenius `σ` of a quasi-split reductive group, He uses them to construct points of
affine Deligne–Lusztig varieties for basic `σ`-conjugacy classes.

## Main definitions

* `CoxeterSystem.IsTwistedCoxeterElement`: `w` is an `e`-twisted Coxeter element.

## Main results

* `CoxeterSystem.isTwistedCoxeterElement_one_iff`: for `e = 1` these are the Coxeter elements.
* `CoxeterSystem.exists_isTwistedCoxeterElement`: they exist if `S` is finite.
* `CoxeterSystem.IsTwistedCoxeterElement.length_eq`: the length of a twisted Coxeter element is the
  number of orbits.
* `CoxeterSystem.isTwistedCoxeterElement_diagramAut_iff`: the automorphism of `W` induced by `e`
  preserves the `e`-twisted Coxeter elements.
* `CoxeterSystem.isTwistedCoxeterElement_inv_iff`: inversion preserves the twisted Coxeter elements.

## References

* T. A. Springer, *Regular elements of finite reflection groups*, Invent. Math. 25 (1974), §7.
* X. He, *Geometric and homological properties of affine Deligne–Lusztig varieties*, Ann. of Math.
  179 (2014), 367–404, §11.
-/

public section

open Equiv.Perm

namespace CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (e : Equiv.Perm B)

/-- The element `w` is an **`e`-twisted Coxeter element**: it is the product of a word whose letters
lie in pairwise distinct orbits of the permutation `e` and meet every orbit. -/
def IsTwistedCoxeterElement (w : W) : Prop :=
  ∃ l : List B, l.Pairwise (fun i j ↦ ¬ e.SameCycle i j) ∧ (∀ i, ∃ j ∈ l, e.SameCycle i j) ∧
    cs.wordProd l = w

variable {cs e} {w : W}

/-- An element is an `e`-twisted Coxeter element exactly when it is the product of a word whose
letters lie in pairwise distinct orbits of `e` and meet every orbit. -/
theorem isTwistedCoxeterElement_iff : cs.IsTwistedCoxeterElement e w ↔
    ∃ l : List B, l.Pairwise (fun i j ↦ ¬ e.SameCycle i j) ∧ (∀ i, ∃ j ∈ l, e.SameCycle i j) ∧
      cs.wordProd l = w :=
  Iff.rfl

/-- **The twisted Coxeter elements for the trivial permutation are the Coxeter elements**, the
products of all simple reflections, each taken once. -/
theorem isTwistedCoxeterElement_one_iff : cs.IsTwistedCoxeterElement 1 w ↔
    ∃ l : List B, l.Nodup ∧ (∀ i, i ∈ l) ∧ cs.wordProd l = w := by
  simp [isTwistedCoxeterElement_iff, List.Nodup]

variable (cs e) in
/-- Twisted Coxeter elements exist if there are finitely many simple reflections. -/
theorem exists_isTwistedCoxeterElement [Finite B] : ∃ w, cs.IsTwistedCoxeterElement e w := by
  classical
  have := Fintype.ofFinite (Quotient (SameCycle.setoid e))
  refine ⟨_, (Finset.univ : Finset (Quotient (SameCycle.setoid e))).toList.map Quotient.out, ?_, ?_,
    rfl⟩
  · refine List.pairwise_map.mpr ((Finset.nodup_toList _).imp fun hne h ↦ hne ?_)
    exact Quotient.out_equiv_out.mp h
  · refine fun i ↦ ⟨(Quotient.mk (SameCycle.setoid e) i).out, List.mem_map_of_mem (by simp), ?_⟩
    exact (Quotient.mk_out (s := SameCycle.setoid e) i).symm

namespace IsTwistedCoxeterElement

/-- **The length of a twisted Coxeter element is the number of orbits.** -/
theorem length_eq (h : cs.IsTwistedCoxeterElement e w) :
    cs.length w = TauCeti.orbitCount e := by
  rw [TauCeti.orbitCount_def]
  obtain ⟨l, hl, hmem, rfl⟩ := h
  have hnd : (l.map (Quotient.mk (SameCycle.setoid e))).Nodup :=
    List.pairwise_map.mpr (hl.imp fun hij h ↦ hij (Quotient.exact h))
  have hcover (q : Quotient (SameCycle.setoid e)) : q ∈ l.map (Quotient.mk (SameCycle.setoid e)) :=
    q.inductionOn fun i ↦
      have ⟨j, hj, hij⟩ := hmem i
      List.mem_map.mpr ⟨j, hj, Quotient.sound hij.symm⟩
  rw [(cs.isReduced_of_nodup hl.nodup).eq,
    ← Nat.card_congr (Equiv.ofBijective _ (hnd.getBijectionOfForallMemList _ hcover).property)]
  simp

/-- The inverse of a twisted Coxeter element is a twisted Coxeter element. -/
theorem inv (h : cs.IsTwistedCoxeterElement e w) : cs.IsTwistedCoxeterElement e w⁻¹ := by
  obtain ⟨l, hl, hmem, rfl⟩ := h
  refine ⟨l.reverse, List.pairwise_reverse.mpr (hl.imp fun h h' ↦ h h'.symm), by simpa using hmem,
    cs.wordProd_reverse l⟩

end IsTwistedCoxeterElement

/-- An element is a twisted Coxeter element exactly when its inverse is one. -/
@[simp]
theorem isTwistedCoxeterElement_inv_iff :
    cs.IsTwistedCoxeterElement e w⁻¹ ↔ cs.IsTwistedCoxeterElement e w :=
  ⟨fun h ↦ inv_inv w ▸ h.inv, .inv⟩

/-- The automorphism of `W` induced by a diagram automorphism `e` preserves the `e`-twisted Coxeter
elements. -/
@[simp]
theorem isTwistedCoxeterElement_diagramAut_iff (he : ∀ i i', M (e i) (e i') = M i i') :
    cs.IsTwistedCoxeterElement e (cs.diagramAut e he w) ↔ cs.IsTwistedCoxeterElement e w := by
  constructor
  · rintro ⟨l, hl, hmem, h⟩
    refine ⟨l.map e.symm, List.pairwise_map.mpr (by simpa using hl), by simpa using hmem, ?_⟩
    rw [← cs.diagramAut_symm_wordProd e he, h, MulEquiv.symm_apply_apply]
  · rintro ⟨l, hl, hmem, rfl⟩
    exact ⟨l.map e, List.pairwise_map.mpr (by simpa using hl), by simpa using hmem,
      (cs.diagramAut_wordProd e he l).symm⟩

end CoxeterSystem

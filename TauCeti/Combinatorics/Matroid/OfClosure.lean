/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Matroid.Closure
public import Mathlib.Combinatorics.Matroid.IndepAxioms

/-!
# The matroid of a closure operator with the exchange property

Let `c` be a closure operator on the subsets of a type `α` with the Mac Lane–Steinitz exchange
property: if `a` lies in `c (insert b S)` but not in `c S`, then `b` lies in `c (insert a S)`. If
`c` is finitary, meaning that every element of `c S` lies in `c T` for a finite `T ⊆ S`, then `c` is
the closure operator of a matroid on `α` with ground set `Set.univ`, which is unique by Mathlib's
`Matroid.ext_closure`. Its independent sets are the sets `I` none of whose elements `a` lies in
`c (I \ {a})`, and its flats are the closed sets of `c`. On a finite type every closure operator is
finitary.

Conversely, the closure operator of a matroid has the exchange property (Mathlib's
`Matroid.closure_exchange`), and it is finitary when the matroid is (Mathlib's
`Matroid.exists_mem_finite_closure_of_mem_closure`). So the finitary matroids with ground set
`Set.univ` correspond to the finitary closure operators with the exchange property. This is the tool
for constructing a matroid whose dependence is given by generation, such as the matroid on the atoms
of a geometric lattice.

## Main definitions

* `ClosureOperator.matroid`: the matroid of a finitary closure operator with the exchange property.

## Main results

* `ClosureOperator.matroid_indep_iff`: the independent sets of `c.matroid`.
* `ClosureOperator.matroid_closure`: the closure operator of `c.matroid` is `c`.
* `ClosureOperator.matroid_isFlat_iff`: the flats of `c.matroid` are the closed sets of `c`.

## References

* J. G. Oxley, *Matroid Theory*, 2nd ed., Oxford University Press, 2011, §1.4, Theorem 1.4.5,
  p. 27, for finite ground sets.
-/

public section

open Set

namespace ClosureOperator

variable {α : Type*} (c : ClosureOperator (Set α)) {I S : Set α} {a : α}

/-- The independence predicate of a closure operator: no element of `I` lies in the closure of the
others. -/
private def Independent (I : Set α) : Prop := ∀ a ∈ I, a ∉ c (I \ {a})

variable {c}

private theorem Independent.subset {J : Set α} (hJ : c.Independent J) (hIJ : I ⊆ J) :
    c.Independent I := fun a ha haI ↦
  hJ a (hIJ ha) (c.monotone (sdiff_subset_sdiff_left hIJ) haI)

/-- By the exchange property, an independent set stays independent when an element outside its
closure is added. -/
private theorem Independent.insert (hI : c.Independent I)
    (exchange : ∀ ⦃S : Set α⦄ ⦃a b : α⦄, a ∈ c (insert b S) → a ∉ c S → b ∈ c (insert a S))
    (ha : a ∉ c I) : c.Independent (insert a I) := by
  have haI : a ∉ I := fun h ↦ ha (c.le_closure I h)
  rintro b (rfl | hb) hbI
  · rw [insert_sdiff_self_of_notMem haI] at hbI
    exact ha hbI
  · rw [← insert_sdiff_singleton_comm (ne_of_mem_of_not_mem hb haI).symm] at hbI
    have := exchange hbI (hI b hb)
    rw [insert_sdiff_singleton, insert_eq_of_mem hb] at this
    exact ha this

/-- The matroid of a finitary closure operator `c` on the subsets of `α` with the exchange property.
Its ground set is `Set.univ`, and a set `I` is independent when no `a ∈ I` lies in
`c (I \ {a})`. -/
def matroid (c : ClosureOperator (Set α))
    (exchange : ∀ ⦃S : Set α⦄ ⦃a b : α⦄, a ∈ c (insert b S) → a ∉ c S → b ∈ c (insert a S))
    (finitary : ∀ ⦃S : Set α⦄ ⦃a : α⦄, a ∈ c S → ∃ T ⊆ S, T.Finite ∧ a ∈ c T) : Matroid α :=
  IndepMatroid.matroid <| IndepMatroid.ofFinitary univ c.Independent
    (fun _ ha ↦ ha.elim) (fun _ _ ↦ Independent.subset)
    (by
      intro I B hI hImax hB
      by_contra! h
      -- an element of `B` outside `c I` could be added to `I`, so `B` lies in `c I`
      have hBI : B ⊆ c I := fun x hxB ↦ by_contra fun hx ↦
        h x ⟨hxB, fun hxI ↦ hx (c.le_closure I hxI)⟩ (hI.insert exchange hx)
      -- by maximality everything lies in `c B`, hence in `c I`, and `I` is maximal
      refine hImax ⟨hI, fun J hJ hIJ x hxJ ↦ by_contra fun hxI ↦ ?_⟩
      have hxB : x ∈ c B := by_contra fun hx ↦ hx <| c.le_closure B <|
        hB.2 (hB.prop.insert exchange hx) (subset_insert x B) (mem_insert x B)
      exact hJ x hxJ (c.monotone (subset_sdiff_singleton hIJ hxI)
        (c.le_closure_iff.1 hBI hxB)))
    (by
      intro I h a ha haI
      obtain ⟨T, hT, hTfin, haT⟩ := finitary haI
      refine h (Insert.insert a T) (insert_subset ha (hT.trans sdiff_subset)) (hTfin.insert a) a
        (mem_insert a T) ?_
      rwa [insert_sdiff_self_of_notMem fun h ↦ (hT h).2 rfl])
    (fun I _ ↦ subset_univ I)

variable
  {exchange : ∀ ⦃S : Set α⦄ ⦃a b : α⦄, a ∈ c (insert b S) → a ∉ c S → b ∈ c (insert a S)}
  {finitary : ∀ ⦃S : Set α⦄ ⦃a : α⦄, a ∈ c S → ∃ T ⊆ S, T.Finite ∧ a ∈ c T}

/-- The ground set of the matroid of a closure operator is the whole type. -/
@[simp]
theorem matroid_ground : (c.matroid exchange finitary).E = univ := (rfl)

/-- The matroid of a finitary closure operator is finitary. -/
instance matroid_finitary : (c.matroid exchange finitary).Finitary :=
  IndepMatroid.ofFinitary_finitary ..

/-- A set `I` is independent in the matroid of `c` when no `a ∈ I` lies in the closure of
`I \ {a}`. -/
@[simp]
theorem matroid_indep_iff :
    (c.matroid exchange finitary).Indep I ↔ ∀ a ∈ I, a ∉ c (I \ {a}) := (Iff.rfl)

/-- The closure operator of the matroid of `c` is `c`. -/
@[simp]
theorem matroid_closure (S : Set α) : (c.matroid exchange finitary).closure S = c S := by
  obtain ⟨I, hI⟩ := (c.matroid exchange finitary).exists_isBasis S
  have hind : c.Independent I := matroid_indep_iff.1 hI.indep
  -- an element outside `c I` can be added to the basis `I`
  have hins {x : α} (hx : x ∉ c I) : (c.matroid exchange finitary).Indep (Insert.insert x I) :=
    matroid_indep_iff.2 (hind.insert exchange hx)
  have hSI : c S = c I := le_antisymm
    (c.le_closure_iff.1 fun x hxS ↦ by_contra fun hx ↦
      hx (c.le_closure I (hI.mem_of_insert_indep hxS (hins hx))))
    (c.monotone hI.subset)
  ext x
  rw [← hI.closure_eq_closure, hSI, ← not_iff_not, hI.indep.notMem_closure_iff (mem_univ x)]
  refine ⟨fun h hx ↦ ?_, fun hx ↦ ⟨hins hx, fun h ↦ hx (c.le_closure I h)⟩⟩
  have := matroid_indep_iff.1 h.1 x (mem_insert x I)
  rw [insert_sdiff_self_of_notMem h.2] at this
  exact this hx

/-- The flats of the matroid of `c` are the closed sets of `c`. -/
@[simp]
theorem matroid_isFlat_iff : (c.matroid exchange finitary).IsFlat S ↔ c.IsClosed S := by
  rw [Matroid.isFlat_iff_closure_eq, matroid_closure]
  exact c.isClosed_iff.symm

end ClosureOperator

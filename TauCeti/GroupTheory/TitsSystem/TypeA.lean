/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Perm.AdjacentSwap.Commute
public import TauCeti.GroupTheory.TitsSystem.Coxeter

/-!
# Tits systems of type `A` are irreducible

A Tits system has *type `A_n`* when its Weyl group is the symmetric group on `n + 1` letters and
its simple reflections are the adjacent transpositions `(i i+1)`. The Coxeter graph of such a
system is the path on `n` vertices: the transpositions `(i i+1)` and `(i+1 i+2)` do not commute.
A path is connected, so the Weyl group is irreducible in the sense of
`TauCeti.TitsSystem.IsIrreducible`.

The combinatorial input is `TauCeti.eq_empty_or_eq_univ_of_swap_castSucc_succ_mul_comm`: a set
`J` of indices whose adjacent transpositions commute with those of the complement of `J` is empty
or everything. The standard Tits systems of the general and special linear groups have type `A`.

## Main results

* `TauCeti.TitsSystem.isIrreducible_of_simple_eq_preimage_range_swap`: a Tits system whose Weyl
  group is a symmetric group, with the adjacent transpositions as simple reflections, is
  irreducible.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4–6*, Chapter IV, §1.9 and §2.2.
* J. E. Humphreys, *Reflection Groups and Coxeter Groups* (1990), Chapter 2.
-/

public section

namespace TauCeti.TitsSystem

variable {G : Type*} [Group G] (T : TitsSystem G)

/-- **A Tits system of type `A` is irreducible.** If the Weyl group is identified with the
symmetric group on `n + 1` letters in such a way that the simple reflections are the adjacent
transpositions `(i i+1)`, then the Weyl group is irreducible: its Coxeter graph is a path. -/
theorem isIrreducible_of_simple_eq_preimage_range_swap {n : ℕ}
    (e : T.WeylGroup ≃* Equiv.Perm (Fin (n + 1)))
    (he : T.simple = e ⁻¹' Set.range fun i : Fin n ↦ Equiv.swap i.castSucc i.succ) :
    T.IsIrreducible := by
  refine T.isIrreducible_iff.mpr fun J hJ ↦ ?_
  have hmem : ∀ w, w ∈ T.simple ↔ ∃ i : Fin n, Equiv.swap i.castSucc i.succ = e w :=
    fun w ↦ by rw [he, Set.mem_preimage, Set.mem_range]
  -- The indices of the simple reflections in `J`.
  let I : Set (Fin n) := {i | ∃ s ∈ J, e s = Equiv.swap i.castSucc i.succ}
  have hI : ∀ i ∈ I, ∀ j ∉ I, Equiv.swap i.castSucc i.succ * Equiv.swap j.castSucc j.succ =
      Equiv.swap j.castSucc j.succ * Equiv.swap i.castSucc i.succ := by
    rintro i ⟨s, hs, hsi⟩ j hj
    have ht : e.symm (Equiv.swap j.castSucc j.succ) ∈ T.simple := (hmem _).mpr ⟨j, by simp⟩
    have htJ : (⟨_, ht⟩ : T.simple) ∉ J := fun h ↦ hj ⟨_, h, by simp⟩
    simpa [hsi] using congrArg e (hJ s hs _ htJ)
  rcases eq_empty_or_eq_univ_of_swap_castSucc_succ_mul_comm I hI with h | h
  · refine Or.inl (Set.eq_empty_of_forall_notMem fun s hs ↦ ?_)
    obtain ⟨i, hi⟩ := (hmem s).mp s.property
    have hiI : i ∈ I := ⟨s, hs, hi.symm⟩
    rw [h] at hiI
    exact hiI
  · refine Or.inr (Set.eq_univ_of_forall fun s ↦ ?_)
    obtain ⟨i, hi⟩ := (hmem s).mp s.property
    obtain ⟨t, ht, hti⟩ : i ∈ I := h ▸ Set.mem_univ i
    rwa [← Subtype.ext (e.injective (hti.trans hi))]

end TauCeti.TitsSystem

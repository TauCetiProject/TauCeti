/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Group.Ends.Basic
import TauCeti.Combinatorics.SimpleGraph.Cayley.FreeGroup
import TauCeti.GroupTheory.FreeGroup.Reduce

/-!
# Ends of free groups

A group with a free basis of at least two elements has infinitely many ends for that basis. If `x`
and `y` are different elements of the basis, the rays `xⁱ, xⁱy, xⁱy², …` for `i = 0, 1, 2, …` define
different ends, since for `i < j` the vertex `xⁱ` separates the `i`-th ray from the `j`-th.

## Main results

* `FreeGroup.card_end_mulCayley_range_of_eq_top`: the Cayley graph of a free group for at least two
  free generators has infinitely many ends.
* `Group.Generators.numberOfEnds_eq_top_of_lift_injective`: a free basis with at least two elements
  gives infinitely many ends.

## References

* C. Drutu and M. Kapovich, *Geometric Group Theory*, §9.1.
-/

public section

open Filter Set SimpleGraph

/-- **The Cayley graph of a free group for at least two free generators has infinitely many ends.**
The set of generators may be infinite. -/
theorem FreeGroup.card_end_mulCayley_range_of_eq_top (ι : Type*) [Nontrivial ι] :
    ENat.card (mulCayley (range (of : ι → FreeGroup ι))).end = ⊤ := by
  classical
  obtain ⟨x, y, hxy⟩ := exists_pair_ne ι
  -- The `i`-th ray is `p i 0, p i 1, …`, where `p i k` has the reduced word `u i k = xⁱyᵏ`.
  let u (i k : ℕ) : List (ι × Bool) := List.replicate i (x, true) ++ List.replicate k (y, true)
  let p (i k : ℕ) : FreeGroup ι := mk (u i k)
  have hu (i k : ℕ) : u i (k + 1) = u i k ++ [(y, true)] := by simp [u, List.replicate_succ']
  have hp (i k : ℕ) : (p i k).toWord = u i k := by
    rw [toWord_mk]
    refine (isReduced_of_forall_snd_eq (e := true) fun s hs ↦ ?_).reduce_eq
    grind
  have hadj (i k : ℕ) : (mulCayley (range (of : ι → FreeGroup ι))).Adj (p i k) (p i (k + 1)) :=
    mulCayley_range_of_adj_iff.2 ⟨_, .inl (by rw [hp, hp, hu])⟩
  have hinj (i : ℕ) : Function.Injective (p i) := fun k l h ↦ by
    simpa [hp, u] using congrArg (fun g ↦ g.toWord.length) h
  choose E hE _ using fun i ↦ existsUnique_end_forall_eventually_mem
    (Nat.cofinite_eq_atTop ▸ (hinj i).tendsto_cofinite) (hadj i)
  -- The words of the `i`-th ray outside `xⁱ` begin with `xⁱy`, those of the `j`-th ray do not.
  refine ENat.card_eq_top.2 (.of_injective E (.of_lt_imp_ne fun i j hij h ↦ ?_))
  obtain ⟨n, hi, hj, hn⟩ := ((hE i {p i 0}).and <|
    (hE j {p i 0}).and <| eventually_ge_atTop 1).exists
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hpre := (append_prefix_toWord_iff_of_mem_componentCompl (w := p i 0) (by simp) (y, true)
    hi (h ▸ hj)).1 <| by simp [hp, u, List.replicate_succ]
  rw [hp, hp, ← hu] at hpre
  exact hxy (by simpa [u, hij] using (hpre.getElem (i := i) (by simp [u])).symm)

/-- **A free basis with at least two elements gives infinitely many ends.** The basis may be
infinite. -/
theorem Group.Generators.numberOfEnds_eq_top_of_lift_injective {G ι : Type*} [Group G]
    [Nontrivial ι] (P : Generators G ι) (hP : Function.Injective P.lift) : P.numberOfEnds = ⊤ := by
  let e : FreeGroup ι ≃* G := .ofBijective P.lift ⟨hP, P.lift_surjective⟩
  have he : P.val = e ∘ FreeGroup.of := funext fun _ ↦
    ((MulEquiv.ofBijective_apply _ _ _).trans FreeGroup.lift_apply_of).symm
  rw [numberOfEnds_eq_card_end, he, range_comp, ← (e.mulCayleyIso _).card_end_eq,
    FreeGroup.card_end_mulCayley_range_of_eq_top]

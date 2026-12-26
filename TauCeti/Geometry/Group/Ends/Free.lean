/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Group.Ends.Basic
import TauCeti.GroupTheory.FreeGroup.Reduce

/-!
# Ends of free groups

A group with a free basis of at least two elements has infinitely many ends for that basis. If `x`
and `y` are different elements of the basis, the rays `xⁱ, xⁱy, xⁱy², …` for `i = 0, 1, 2, …` define
different ends, since for `i < j` the vertex `xⁱ` separates the `i`-th ray from the `j`-th.

## Main results

* `Group.Generators.numberOfEnds_eq_top_of_lift_injective`: a free basis with at least two elements
  gives infinitely many ends.

## References

* C. Drutu and M. Kapovich, *Geometric Group Theory*, §9.1.
-/

public section

open Filter Set SimpleGraph

namespace Group.Generators

variable {G ι : Type*} [Group G] (P : Generators G ι)

/-- Along an edge of the Cayley graph of a free basis, one reduced word is obtained from the other
by appending a letter. -/
private theorem exists_toWord_eq_append_of_adj [DecidableEq ι] (e : FreeGroup ι ≃* G)
    (he : ∀ i, e (FreeGroup.of i) = P.val i) {g h : G}
    (hadj : (mulCayley (range P.val)).Adj g h) : ∃ s, (e.symm h).toWord = (e.symm g).toWord ++ [s] ∨
      (e.symm g).toWord = (e.symm h).toWord ++ [s] := by
  have key (g : G) (i : ι) : ∃ s, (e.symm (g * P.val i)).toWord = (e.symm g).toWord ++ [s] ∨
      (e.symm g).toWord = (e.symm (g * P.val i)).toWord ++ [s] := by
    have h := FreeGroup.toWord_mul_mk_eq i true (e.symm g)
    rw [← FreeGroup.of, ← e.symm_apply_apply (FreeGroup.of i), he, ← map_mul] at h
    rw [h]
    split_ifs with hl
    · exact ⟨_, .inr (List.dropLast_append_getLast? _ hl).symm⟩
    · exact ⟨_, .inl List.concat_eq_append⟩
  rw [mulCayley_adj'] at hadj
  obtain ⟨-, _, ⟨i, rfl⟩, rfl | rfl⟩ := hadj
  · exact key g i
  · exact (key h i).imp fun _ ↦ Or.symm

/-- Let `w` be the reduced word of `g₀` and `s` a letter. For a vertex of the Cayley graph of a free
basis, beginning with `ws` depends only on the component of the vertex outside `g₀`. -/
private theorem append_prefix_toWord_iff_of_mem [DecidableEq ι] (e : FreeGroup ι ≃* G)
    (he : ∀ i, e (FreeGroup.of i) = P.val i) (g₀ : G) (s : ι × Bool)
    {C : (mulCayley (range P.val)).ComponentCompl ({g₀} : Finset G)} {g h : G} (hg : g ∈ C)
    (hh : h ∈ C) : (e.symm g₀).toWord ++ [s] <+: (e.symm g).toWord ↔
      (e.symm g₀).toWord ++ [s] <+: (e.symm h).toWord := by
  let f : (mulCayley (range P.val)).ComponentCompl ({g₀} : Finset G) → Prop :=
    ComponentCompl.lift (fun g _ ↦ (e.symm g₀).toWord ++ [s] <+: (e.symm g).toWord)
      fun g h hg hh hgh ↦ by
        have hword {g : G} (hg : g ∉ (({g₀} : Finset G) : Set G)) (t : ι × Bool) :
            (e.symm g₀).toWord ++ [s] ≠ (e.symm g).toWord ++ [t] := fun ht ↦ by
          have := FreeGroup.toWord_injective (List.append_inj_left' ht rfl)
          exact hg (by simpa using (e.symm.injective this).symm)
        obtain ⟨t, ht | ht⟩ := P.exists_toWord_eq_append_of_adj e he hgh
        · rw [ht, List.prefix_concat_iff, or_iff_right (hword hg t)]
        · rw [ht, List.prefix_concat_iff, or_iff_right (hword hh t)]
  obtain ⟨hg, rfl⟩ := hg
  obtain ⟨hh, h⟩ := hh
  -- The values of `f` at the components of `g` and `h` compute to the two sides.
  exact iff_of_eq (congrArg f h.symm)

/-- **A free basis with at least two elements gives infinitely many ends.** The basis may be
infinite. -/
theorem numberOfEnds_eq_top_of_lift_injective [Nontrivial ι] (hP : Function.Injective P.lift) :
    P.numberOfEnds = ⊤ := by
  classical
  obtain ⟨x, y, hxy⟩ := exists_pair_ne ι
  let e : FreeGroup ι ≃* G := MulEquiv.ofBijective P.lift ⟨hP, P.lift_surjective⟩
  have he (i : ι) : e (FreeGroup.of i) = P.val i :=
    (MulEquiv.ofBijective_apply _ _ _).trans FreeGroup.lift_apply_of
  -- The `i`-th ray is `p i 0, p i 1, …`, where `p i k` has the reduced word `u i k = xⁱyᵏ`.
  let u (i k : ℕ) : List (ι × Bool) := List.replicate i (x, true) ++ List.replicate k (y, true)
  let p (i k : ℕ) : G := e (.mk (u i k))
  have hu (i k : ℕ) : u i (k + 1) = u i k ++ [(y, true)] := by simp [u, List.replicate_succ']
  have hp (i k : ℕ) : (e.symm (p i k)).toWord = u i k := by
    rw [e.symm_apply_apply, FreeGroup.toWord_mk]
    refine (FreeGroup.isReduced_of_forall_snd_eq (e := true) fun s hs ↦ ?_).reduce_eq
    grind
  have hadj (i k : ℕ) : (mulCayley (range P.val)).Adj (p i k) (p i (k + 1)) := by
    refine (mulCayley_adj' _ _ _).2 ⟨fun h ↦ ?_, P.val y, mem_range_self y, .inl ?_⟩
    · simpa [hp, hu] using congrArg (fun g ↦ (e.symm g).toWord) h
    · simp only [p, hu, ← he, ← map_mul, FreeGroup.of, FreeGroup.mul_mk]
  have hinj (i : ℕ) : Function.Injective (p i) := fun k l h ↦ by
    simpa [hp, u] using congrArg (fun g ↦ (e.symm g).toWord.length) h
  choose E hE _ using fun i ↦ existsUnique_end_forall_eventually_mem
    (Nat.cofinite_eq_atTop ▸ (hinj i).tendsto_cofinite) (hadj i)
  -- The words of the `i`-th ray outside `xⁱ` begin with `xⁱy`, those of the `j`-th ray do not.
  have hE_inj : Function.Injective E := .of_lt_imp_ne fun i j hij h ↦ by
    obtain ⟨n, hi, hj, hn⟩ := ((hE i {p i 0}).and <|
      (hE j {p i 0}).and <| eventually_ge_atTop 1).exists
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have hpre := (P.append_prefix_toWord_iff_of_mem e he (p i 0) (y, true) hi (h ▸ hj)).1 <| by
      simp [hp, u, List.replicate_succ]
    rw [hp, hp, ← hu] at hpre
    exact hxy (by simpa [u, hij] using (hpre.getElem (i := i) (by simp [u])).symm)
  rw [numberOfEnds_eq_card_end, ENat.card_eq_top]
  exact .of_injective E hE_inj

end Group.Generators

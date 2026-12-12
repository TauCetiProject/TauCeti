/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Network.WeightedDistance.Basic

/-!
# Shortest-path trees

For a weight `w : TauCeti.Assignment Q R` on the arrows of an arrow family `Q` and a source `s`, a
shortest-path tree is a set `T` of arrows such that every vertex `v` reachable from `s` is the end
of exactly one walk from `s` along arrows of `T`, and that walk is a shortest walk from `s` to `v`.

The uniqueness half is `TauCeti.ArrowWalk.eq_of_forall_mem_arrows_mem`: if no arrow of `T` ends at
`s` and no two arrows of `T` end at the same vertex, then a walk from `s` along `T` is determined
by its end.

For the existence, choose for every reachable vertex `v ≠ s` a shortest walk from `s` to `v` with
the fewest arrows, and put its last arrow into `T`. Its initial segment is a shortest walk with
fewer arrows, so induction on the number of arrows of a shortest walk gives a walk along `T` of
the least weight.

## Main statements

* `TauCeti.exists_shortestPathTree`: on finitely many arrows, with linearly ordered weights, if
  every closed walk at a vertex reachable from `s` has nonnegative weight, then a shortest-path
  tree from `s` exists.

## References

* [Schrijver2017] A. Schrijver, *A Course in Combinatorial Optimization*, lecture notes,
  CWI/UvA, version of March 23, 2017, Section 1.1, p. 7.
-/

public section

namespace TauCeti

variable {V : Type*} {Q : V → V → Type*} {R : Type*}

/-- If some shortest walk from `s` to `v ≠ s` exists, then a shortest walk from `s` to `v` has the
form `p.cons e`, where `p` is a shortest walk with fewer arrows than every shortest walk from `s`
to `v`. -/
private theorem exists_isShortest_cons_forall_length_lt [AddMonoid R] [LE R]
    [AddRightReflectLE R] {w : Assignment Q R} {s v : V} (hvs : v ≠ s)
    (h : ∃ p : ArrowWalk Q s v, IsShortest w p) :
    ∃ (u : V) (e : Q u v) (p : ArrowWalk Q s u), IsShortest w p ∧ IsShortest w (p.cons e) ∧
      ∀ q : ArrowWalk Q s v, IsShortest w q → p.length < q.length := by
  obtain ⟨p₀, hp₀⟩ := h
  obtain ⟨p, hp, hmin⟩ := (InvImage.wf (fun p : ArrowWalk Q s v ↦ p.length)
    wellFounded_lt).has_min {p | IsShortest w p} ⟨p₀, hp₀⟩
  cases p with
  | nil => exact absurd rfl hvs
  | cons p e =>
    refine ⟨_, e, p, ?_, hp, fun q hq ↦ Nat.lt_of_succ_le (not_lt.1 (hmin q hq))⟩
    refine IsShortest.of_comp_left (q := (ArrowWalk.nil _).cons e) ?_
    rwa [ArrowWalk.comp, @Quiver.Path.comp_cons V ⟨Q⟩, @Quiver.Path.comp_nil V ⟨Q⟩]

section LinearOrder

variable [AddMonoid R] [LinearOrder R] [AddLeftMono R] [AddRightReflectLE R]

/-- **Shortest-path trees.** On finitely many arrows, with linearly ordered weights, if every
closed walk at a vertex reachable from `s` has nonnegative weight, then there is a set `T` of
arrows such that every vertex `v` reachable from `s` is the end of exactly one walk from `s` along
arrows of `T`, and this walk is a shortest walk from `s` to `v`.

This is the shortest-path tree of [Schrijver2017, Section 1.1], there for nonnegative rational
lengths. -/
theorem exists_shortestPathTree [Finite (Σ x y, Q x y)] (w : Assignment Q R) (s : V)
    (hw : ∀ ⦃v : V⦄ (c : ArrowWalk Q v v), Nonempty (ArrowWalk Q s v) → 0 ≤ walkWeight w c) :
    ∃ T : Set (Σ x y, Q x y), ∀ v : V, Nonempty (ArrowWalk Q s v) →
      ∃ p : ArrowWalk Q s v, (∀ a ∈ p.arrows, a ∈ T) ∧ IsShortest w p ∧
        ∀ q : ArrowWalk Q s v, (∀ a ∈ q.arrows, a ∈ T) → q = p := by
  have : AddRightMono R := addRightMono_of_addRightStrictMono R
  have hlast (v : {v : V // Nonempty (ArrowWalk Q s v) ∧ v ≠ s}) :=
    exists_isShortest_cons_forall_length_lt v.property.2
      ((exists_isPath_isShortest w v.property.1 fun _ c hsv _ ↦ hw c hsv).imp fun _ h ↦ h.2)
  choose U E P hPs hP hPmin using hlast
  set T : Set (Σ x y, Q x y) := Set.range fun v ↦ ⟨U v, v.val, E v⟩
  have hs : ∀ a ∈ T, a.2.1 ≠ s := by
    rintro _ ⟨v, rfl⟩
    exact v.property.2
  have hT : ∀ a ∈ T, ∀ b ∈ T, a.2.1 = b.2.1 → a = b := by
    rintro _ ⟨v, rfl⟩ _ ⟨v', rfl⟩ h
    obtain rfl : v = v' := Subtype.ext h
    rfl
  -- Every shortest walk from `s` has the weight of some walk along `T`.
  have key (n : ℕ) : ∀ (v : V) (p : ArrowWalk Q s v), IsShortest w p → p.length = n →
      ∃ q : ArrowWalk Q s v, (∀ a ∈ q.arrows, a ∈ T) ∧ walkWeight w q = walkWeight w p := by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro v p hp hn
    by_cases hvs : v = s
    · subst hvs
      have hp0 : walkWeight w p ≤ 0 := by
        simpa only [walkWeight_nil] using isShortest_def.1 hp (ArrowWalk.nil v)
      exact ⟨ArrowWalk.nil v, by simp,
        (walkWeight_nil w v).trans (le_antisymm (hw p ⟨ArrowWalk.nil v⟩) hp0)⟩
    · set v' : {v : V // Nonempty (ArrowWalk Q s v) ∧ v ≠ s} := ⟨v, ⟨p⟩, hvs⟩
      obtain ⟨q, hqT, hqw⟩ := ih _ ((hPmin v' p hp).trans_eq hn) (U v') (P v') (hPs v') rfl
      refine ⟨q.cons (E v'), ?_, ?_⟩
      · simp only [ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton]
        rintro a (ha | rfl)
        exacts [hqT a ha, ⟨v', rfl⟩]
      · rw [walkWeight_cons, hqw, ← walkWeight_cons]
        exact le_antisymm (isShortest_def.1 (hP v') p) (isShortest_def.1 hp _)
  refine ⟨T, fun v hv ↦ ?_⟩
  obtain ⟨p, -, hp⟩ := exists_isPath_isShortest w hv fun _ c hsv _ ↦ hw c hsv
  obtain ⟨q, hqT, hqw⟩ := key _ v p hp rfl
  refine ⟨q, hqT, isShortest_def.2 fun r ↦ hqw.le.trans (isShortest_def.1 hp r), fun r hr ↦ ?_⟩
  exact ArrowWalk.eq_of_forall_mem_arrows_mem hs hT hr hqT

end LinearOrder

end TauCeti

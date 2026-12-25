/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# The automorphisms of a cycle graph

An automorphism of the cycle graph `C_n = SimpleGraph.cycleGraph n` is determined by its values at
two consecutive vertices, because no vertex has more than two neighbours. So the rotations
`v ↦ v + k` and the reflections `v ↦ k - v` are all the automorphisms of `C_n`, and for `n ≥ 3`
there are `2 * n` of them.

## Main results

* `SimpleGraph.cycleGraph_iso_ext`: two automorphisms of `C_n` that agree at `v` and `v + 1` are
  equal.
* `SimpleGraph.Iso.eq_cycleGraphAddRightIso_or_eq_cycleGraphSubLeftIso`: every automorphism of `C_n`
  is a rotation or a reflection.
* `SimpleGraph.natCard_cycleGraph_iso_self`: `C_n` has `2 * n` automorphisms for `n ≥ 3`.
-/

public section

namespace SimpleGraph

open TauCeti

variable {n : ℕ} [NeZero n]

open scoped Fin.CommRing in
/-- Two automorphisms of a cycle graph that agree at two consecutive vertices are equal. -/
theorem cycleGraph_iso_ext {f g : cycleGraph n ≃g cycleGraph n} (v : Fin n) (h₀ : f v = g v)
    (h₁ : f (v + 1) = g (v + 1)) : f = g := by
  -- agreement at `w` and `w + 1` gives agreement at `w + 2`
  have step (w : Fin n) (h₀ : f w = g w) (h₁ : f (w + 1) = g (w + 1)) :
      f (w + 1 + 1) = g (w + 1 + 1) := by
    by_cases hw : w + 1 + 1 = w
    · rw [hw, h₀]
    have hn : 3 ≤ n := by
      by_contra! hn
      have := NeZero.pos n
      have := w.isLt
      obtain rfl | rfl : n = 1 ∨ n = 2 := by omega
      · exact hw (Subsingleton.elim _ _)
      · exact hw (Fin.ext <| by simp only [Fin.val_add, Fin.val_one']; omega)
    have hadj (e : cycleGraph n ≃g cycleGraph n) (u : Fin n) :
        (cycleGraph n).Adj (e u) (e (u + 1)) :=
      e.map_adj_iff.2 (cycleGraph_adj_add_one hn u)
    -- `f (w + 2)`, `g (w + 2)` and `f w = g w` are neighbours of `f (w + 1) = g (w + 1)`
    rcases eq_or_eq_or_eq_of_cycleGraph_adj (hadj f (w + 1)) (h₁ ▸ hadj g (w + 1))
      (hadj f w).symm with h | h | h
    · exact h
    · exact absurd (g.injective (h.trans h₀)) hw
    · exact absurd (f.injective h.symm) hw
  have key (k : ℕ) : f (v + k) = g (v + k) ∧ f (v + k + 1) = g (v + k + 1) := by
    induction k with
    | zero => simpa using ⟨h₀, h₁⟩
    | succ k ih =>
      rw [Nat.cast_add_one, ← add_assoc]
      exact ⟨ih.2, step _ ih.1 ih.2⟩
  ext1 u
  simpa using (key (u - v : Fin n)).1

/-- **Every automorphism of a cycle graph is a rotation or a reflection**: `f` is either the
rotation `v ↦ v + f 0` or the reflection `v ↦ f 0 - v`. -/
theorem Iso.eq_cycleGraphAddRightIso_or_eq_cycleGraphSubLeftIso
    (f : cycleGraph n ≃g cycleGraph n) :
    f = cycleGraphAddRightIso (f 0) ∨ f = cycleGraphSubLeftIso (f 0) := by
  obtain hn | hn := Nat.lt_or_ge n 2
  · have : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.2 (by omega)
    exact Or.inl (RelIso.ext fun _ ↦ Subsingleton.elim _ _)
  have hadj : (cycleGraph n).Adj 0 1 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simp [cycleGraph_adj]
  rcases eq_add_one_or_eq_add_one_of_cycleGraph_adj (f.map_adj_iff.2 hadj) with h | h
  · exact Or.inl (cycleGraph_iso_ext 0 (by simp) (by simp [h, add_comm]))
  · exact Or.inr (cycleGraph_iso_ext 0 (by simp) (by simp [h]))

omit [NeZero n] in
/-- **The cycle graph on `n ≥ 3` vertices has `2 * n` automorphisms**: `n` rotations and `n`
reflections. -/
theorem natCard_cycleGraph_iso_self (hn : 3 ≤ n) :
    Nat.card (cycleGraph n ≃g cycleGraph n) = 2 * n := by
  have : NeZero n := ⟨by omega⟩
  have hbij : Function.Bijective
      (Sum.elim cycleGraphAddRightIso cycleGraphSubLeftIso :
        Fin n ⊕ Fin n → (cycleGraph n ≃g cycleGraph n)) := by
    constructor
    · -- a rotation is not a reflection, because `1 + k ≠ k - 1`
      have hne (k l : Fin n) : cycleGraphAddRightIso k ≠ cycleGraphSubLeftIso l := by
        intro h
        have h0 : k = l := by simpa using DFunLike.congr_fun h 0
        have h1 : 1 + k = l - 1 := by simpa using DFunLike.congr_fun h 1
        have h2 : (1 + 1 : Fin n) = 0 := by
          rwa [h0, eq_sub_iff_add_eq, add_right_comm, add_eq_right] at h1
        have h3 : (1 : Fin n).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
        have h4 := Fin.val_add_eq_of_add_lt (a := (1 : Fin n)) (b := 1) (by omega)
        rw [h2, Fin.val_zero, h3] at h4
        omega
      refine Function.Injective.sumElim (fun k l h ↦ ?_) (fun k l h ↦ ?_) hne
      · simpa using DFunLike.congr_fun h 0
      · simpa using DFunLike.congr_fun h 0
    · intro f
      rcases f.eq_cycleGraphAddRightIso_or_eq_cycleGraphSubLeftIso with h | h
      · exact ⟨.inl (f 0), h.symm⟩
      · exact ⟨.inr (f 0), h.symm⟩
  rw [← Nat.card_congr (Equiv.ofBijective _ hbij), Nat.card_sum, Nat.card_fin, two_mul]

end SimpleGraph

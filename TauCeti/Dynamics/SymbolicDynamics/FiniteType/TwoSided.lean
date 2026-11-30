/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.SymbolicDynamics.Basic
public import TauCeti.Dynamics.SymbolicDynamics.FiniteType

/-!
# Two-sided one-step subshifts of finite type

For a relation `A : α → α → Bool` on an alphabet `α`, the two-sided one-step subshift of finite
type `TauCeti.sftTwoSided A ⊆ ℤ → α` consists of the configurations `x` with `A (x k) (x (k + 1))`
for every `k : ℤ`; every shift maps it into itself. Reading a configuration from a coordinate `c`
on (`TauCeti.restrictNat c`) maps it into the one-sided subshift `TauCeti.sftOneSided A`, and if
every symbol has a predecessor this map is onto: a point of `sftOneSided A` extends to the left by
choosing predecessors.

Without that hypothesis, a point of `sftOneSided A` and a point of the one-sided subshift of the
reversed relation `flip A` that start with the same symbol glue to a point of `sftTwoSided A`.
For a finite alphabet, two of the first `card α + 1` symbols of an admissible word coincide, and so
do two of its last `card α + 1`; closing these cycles to the left and to the right, the middle of
an admissible word of length `n + 2 card α + 1` is read from the coordinate `0` on in a point of
`sftTwoSided A` (two-sided pruning). Hence the admissible words and the words of
`restrictNat 0 '' sftTwoSided A` differ by at most the factor `card α ^ (2 card α)` after a shift
of `2 card α`.

## Main definitions

* `TauCeti.sftTwoSided A`: the two-sided one-step subshift of finite type of `A`.

## Main results

* `TauCeti.mapsTo_shift_sftTwoSided`: every shift maps `sftTwoSided A` into itself.
* `TauCeti.image_restrictNat_sftTwoSided`: if every symbol has a predecessor, reading from any
  coordinate on maps `sftTwoSided A` onto `sftOneSided A`.
* `TauCeti.exists_mem_sftTwoSided_restrictNat_zero_eq_of_flip`: gluing a point of
  `sftOneSided A` to a point of `sftOneSided (flip A)`.
* `TauCeti.mem_wordsOf_image_restrictNat_sftTwoSided_of_admissible`: two-sided pruning.
* `TauCeti.card_sftAdmissibleWords_le_mul_languageCount_sftTwoSided`: the admissible words of
  length `n + 2 card α + 1` are at most `card α ^ (2 card α)` times the words of length `n + 1`
  of `restrictNat 0 '' sftTwoSided A`, for every relation `A`.

## References

* D. Lind and B. Marcus, *An Introduction to Symbolic Dynamics and Coding*, Cambridge University
  Press, 1995, §2.2 (essential graphs and the pruning of stranded vertices).
-/

public section

open Set SymbolicDynamics.FullShift

namespace TauCeti

variable {α : Type*}

/-- The two-sided one-step subshift of finite type of a relation `A`: the configurations `x` with
`A (x k) (x (k + 1))` for every `k : ℤ`. -/
def sftTwoSided (A : α → α → Bool) : Set (ℤ → α) :=
  {x | ∀ k, A (x k) (x (k + 1))}

@[simp]
theorem mem_sftTwoSided {A : α → α → Bool} {x : ℤ → α} :
    x ∈ sftTwoSided A ↔ ∀ k, A (x k) (x (k + 1)) :=
  Iff.rfl

/-- The relation that is always true defines the two-sided full shift. -/
@[simp]
theorem sftTwoSided_true : sftTwoSided (fun _ _ ↦ true : α → α → Bool) = univ := by
  ext x
  simp

/-- Every shift of the two-sided full shift maps a subshift of finite type into itself. -/
theorem mapsTo_shift_sftTwoSided (A : α → α → Bool) (n : ℤ) :
    MapsTo (shift n) (sftTwoSided A) (sftTwoSided A) := by
  intro x hx
  rw [mem_sftTwoSided] at hx ⊢
  intro k
  simpa [shift_apply, add_assoc] using hx (n + k)

/-- Reading a point of `sftTwoSided A` from any coordinate on gives a point of `sftOneSided A`. -/
theorem restrictNat_mem_sftOneSided {A : α → α → Bool} {x : ℤ → α} (hx : x ∈ sftTwoSided A)
    (c : ℤ) : restrictNat c x ∈ sftOneSided A :=
  mem_sftOneSided.2 fun k ↦ by simpa [add_assoc] using hx (c + k)

/-- If every symbol has a predecessor, every point of `sftOneSided A` is read from the coordinate
`c` on in some point of `sftTwoSided A`. -/
theorem exists_mem_sftTwoSided_restrictNat_eq {A : α → α → Bool} (hcol : ∀ j, ∃ i, A i j)
    (c : ℤ) {y : ℕ → α} (hy : y ∈ sftOneSided A) :
    ∃ x ∈ sftTwoSided A, restrictNat c x = y := by
  choose g hg using hcol
  -- Extend `y` to the left by iterated predecessors of `y 0`.
  let x : ℤ → α := fun m ↦ if 0 ≤ m then y m.toNat else g^[(-m).toNat] (y 0)
  have hneg (m : ℤ) (hm : m ≤ 0) : x m = g^[(-m).toNat] (y 0) := by
    rcases hm.lt_or_eq with hm | rfl
    · simp [x, hm.not_ge]
    · simp [x]
  have hx : x ∈ sftTwoSided A := by
    refine mem_sftTwoSided.2 fun m ↦ ?_
    rcases lt_or_ge m 0 with hm | hm
    · rw [hneg m hm.le, hneg (m + 1) (by omega),
        show (-m).toNat = (-(m + 1)).toNat + 1 by omega, Function.iterate_succ_apply']
      exact hg _
    · have hm1 : 0 ≤ m + 1 := by omega
      simp only [x, hm, hm1, ↓reduceIte, show (m + 1).toNat = m.toNat + 1 by omega]
      exact mem_sftOneSided.1 hy _
  -- Shift the extension so that it is read from the coordinate `c`.
  refine ⟨shift (-c) x, mapsTo_shift_sftTwoSided A (-c) hx, funext fun n ↦ ?_⟩
  simp [x]

/-- If every symbol has a predecessor, reading from any coordinate on maps `sftTwoSided A` onto
`sftOneSided A`. -/
theorem image_restrictNat_sftTwoSided {A : α → α → Bool} (hcol : ∀ j, ∃ i, A i j) (c : ℤ) :
    restrictNat c '' sftTwoSided A = sftOneSided A := by
  refine Subset.antisymm ?_ fun y hy ↦ exists_mem_sftTwoSided_restrictNat_eq hcol c hy
  rintro _ ⟨x, hx, rfl⟩
  exact restrictNat_mem_sftOneSided hx c

/-- **Gluing.** A point `y` of `sftOneSided A` and a point `z` of the one-sided subshift of the
reversed relation `flip A` with `y 0 = z 0` are the right and the left half of a point of
`sftTwoSided A`: the point reads `y` from the coordinate `0` on and `z` from `0` down. -/
theorem exists_mem_sftTwoSided_restrictNat_zero_eq_of_flip {A : α → α → Bool} {y z : ℕ → α}
    (hy : y ∈ sftOneSided A) (hz : z ∈ sftOneSided (flip A)) (hyz : y 0 = z 0) :
    ∃ x ∈ sftTwoSided A, restrictNat 0 x = y ∧ ∀ n : ℕ, x (-n) = z n := by
  let x : ℤ → α := fun m ↦ if 0 ≤ m then y m.toNat else z (-m).toNat
  have hneg (m : ℤ) (hm : m ≤ 0) : x m = z (-m).toNat := by
    rcases hm.lt_or_eq with hm | rfl
    · simp [x, hm.not_ge]
    · simp [x, hyz]
  refine ⟨x, mem_sftTwoSided.2 fun m ↦ ?_, funext fun n ↦ by simp [x],
    fun n ↦ by simpa using hneg (-n) (by omega)⟩
  rcases lt_or_ge m 0 with hm | hm
  · rw [hneg m hm.le, hneg (m + 1) (by omega), show (-m).toNat = (-(m + 1)).toNat + 1 by omega]
    exact mem_sftOneSided.1 hz _
  · have hm1 : 0 ≤ m + 1 := by omega
    simp only [x, hm, hm1, ↓reduceIte, show (m + 1).toNat = m.toNat + 1 by omega]
    exact mem_sftOneSided.1 hy _

section Finite

variable [Fintype α]

/-- **Two-sided pruning.** For a finite alphabet, any relation `A` and `c ≥ card α`, the middle
`n + 1` symbols of an admissible word of length `n + 2 c + 1`, in the positions `c, …, c + n`, are
read from the coordinate `0` on in a point of `sftTwoSided A`: two of the last `c + 1` symbols
coincide, closing a cycle to the right, and two of the first `c + 1` coincide, closing a cycle to
the left. No symbol needs a predecessor or a successor. -/
theorem mem_wordsOf_image_restrictNat_sftTwoSided_of_admissible {A : α → α → Bool} {n c : ℕ}
    (hc : Fintype.card α ≤ c) {w : Fin (n + 2 * c + 1) → α}
    (hw : ∀ k : Fin (n + 2 * c), A (w k.castSucc) (w k.succ)) :
    (fun i : Fin (n + 1) ↦ w ⟨c + i, by omega⟩) ∈
      wordsOf (restrictNat 0 '' sftTwoSided A) (n + 1) := by
  -- The right half, read from the position `c` on.
  obtain ⟨y, hy, hyw⟩ := mem_wordsOf.1 (comp_castLE_mem_wordsOf_sftOneSided_of_admissible
    (A := A) (n := n) (m := n + c) (by omega)
    (w := fun i : Fin (n + c + 1) ↦ w ⟨c + i, by omega⟩) fun k ↦ by
      have := hw ⟨c + k, by omega⟩
      rw [Fin.castSucc_mk, Fin.succ_mk] at this
      simpa [add_assoc] using this)
  -- The left half, read from the position `c` down, for the reversed relation.
  obtain ⟨z, hz, hzw⟩ := mem_wordsOf.1 (comp_castLE_mem_wordsOf_sftOneSided_of_admissible
    (A := flip A) (n := 0) (m := c) (by omega) (w := fun i : Fin (c + 1) ↦ w ⟨c - i, by omega⟩)
    fun k ↦ by
      have h1 : c - (k + 1) + 1 = c - k := by omega
      have := hw ⟨c - (k + 1), by omega⟩
      rw [Fin.castSucc_mk, Fin.succ_mk] at this
      simpa [flip, h1] using this)
  have hy0 := hyw 0
  have hz0 := hzw 0
  simp only [Function.comp_apply, Fin.val_zero, Fin.castLE_zero, add_zero, tsub_zero] at hy0 hz0
  obtain ⟨x, hx, hxy, -⟩ := exists_mem_sftTwoSided_restrictNat_zero_eq_of_flip hy hz
    (hy0.trans hz0.symm)
  refine mem_wordsOf.2 ⟨y, ⟨x, hx, hxy⟩, fun i ↦ ?_⟩
  simpa using hyw i

/-- **Two-sided pruning, counting form.** For any relation `A`, the admissible words of length
`n + 2 card α + 1` are at most `card α ^ (2 card α)` times the words of length `n + 1` read off
`restrictNat 0 '' sftTwoSided A`: such a word is its first and last `card α` symbols together with
its middle `n + 1` symbols. -/
theorem card_sftAdmissibleWords_le_mul_languageCount_sftTwoSided (A : α → α → Bool) (n : ℕ) :
    (sftAdmissibleWords A (n + 2 * Fintype.card α)).card ≤
      Fintype.card α ^ (2 * Fintype.card α) *
        languageCount (restrictNat 0 '' sftTwoSided A) (n + 1) := by
  set c := Fintype.card α
  let f : (Fin (n + 2 * c + 1) → α) → (Fin (2 * c) → α) × (Fin (n + 1) → α) := fun w ↦
    (fun j ↦ if h : (j : ℕ) < c then w ⟨j, h.trans_le (by omega)⟩ else w ⟨n + 1 + j, by omega⟩,
      fun i ↦ w ⟨c + i, by omega⟩)
  have hf : Function.Injective f := fun w w' h ↦ by
    simp only [f, Prod.mk.injEq, funext_iff] at h
    funext i
    rcases lt_or_ge (i : ℕ) c with hi | hi
    · simpa [hi] using h.1 ⟨i, by omega⟩
    rcases lt_or_ge (i : ℕ) (c + n + 1) with hi' | hi'
    · simpa [show c + (i - c) = i by omega] using h.2 ⟨i - c, by omega⟩
    · have := h.1 ⟨i - (n + 1), by omega⟩
      simpa [show ¬ (i : ℕ) - (n + 1) < c by omega, show n + 1 + (i - (n + 1)) = i by omega]
        using this
  rw [← ncard_coe_finset, languageCount_def,
    show c ^ (2 * c) = (univ : Set (Fin (2 * c) → α)).ncard by simp [c], ← ncard_prod]
  refine ncard_le_ncard_of_injOn f (fun w hw ↦ ⟨mem_univ _, ?_⟩) hf.injOn
    ((toFinite _).prod (toFinite _))
  exact mem_wordsOf_image_restrictNat_sftTwoSided_of_admissible le_rfl (by simpa using hw)

end Finite

end TauCeti

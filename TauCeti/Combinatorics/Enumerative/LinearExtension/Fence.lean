/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.Descent.Alternating
public import TauCeti.Combinatorics.Enumerative.LinearExtension.Basic
public import TauCeti.Combinatorics.Enumerative.Zigzag
import TauCeti.Combinatorics.Enumerative.Descent.Andre

/-!
# The fence and its linear extensions

The *fence* `F_n` is the partial order on `n` elements `0, 1, …, n - 1` whose only strict
relations are between neighbours, alternately up and down: `0 < 1 > 2 < 3 > ⋯`. It is
`TauCeti.Fence n`, a copy of `Fin n` with this order; the elements at odd positions are the
maximal ones.

A linear extension of `F_n` lists its elements so that the position increases from each even
element to the next and decreases from each odd one: read along `0, 1, …, n - 1`, the positions
form a reverse alternating permutation `σ 0 < σ 1 > σ 2 < ⋯`
(`TauCeti.Fence.monotone_iff_isReverseAlternating`). By André's theorem there are `E_n` of them,
the Euler zigzag number (`TauCeti.natCard_linExt_fence`). Through Stanley's volume formula this
gives the volumes of the order and chain polytopes of the fence, in
`TauCeti.Combinatorics.PosetPolytope.Fence`.

## Main definitions

* `TauCeti.Fence n`: the fence on `n` elements, with `TauCeti.toFence : Fin n ≃ Fence n`.
* `TauCeti.Fence.linExtEquiv`: the bijection from the linear extensions of the fence to the reverse
  alternating permutations, sending a linear extension to its inverse.

## Main results

* `TauCeti.toFence_lt_toFence_iff`: the strict relations of the fence are `i < j` for neighbours
  `i` and `j` with `j` odd.
* `TauCeti.Fence.monotone_iff`: a function on the fence is monotone exactly when it increases from
  each even element to the next and decreases from each odd one.
* `TauCeti.Fence.monotone_iff_isReverseAlternating`: for an injective function with values in a
  linear order, this says that it is reverse alternating along `0, 1, …, n - 1`.
* `TauCeti.natCard_linExt_fence`, `TauCeti.card_linExt_fence`: the fence `F_n` has `E_n` linear
  extensions.

## References

* R. P. Stanley, *Two poset polytopes*, Discrete Comput. Geom. 1 (1986), 9–23, Section 4,
  Example 4.3.
-/

public section

namespace TauCeti

/-- The *fence* `F_n` on `n` elements `0, 1, …, n - 1`, ordered by `0 < 1 > 2 < 3 > ⋯`: the only
strict relations are `i < j` for neighbours `i` and `j` with `j` odd
(`TauCeti.toFence_lt_toFence_iff`). Its elements are written `toFence i` for `i : Fin n`. -/
@[expose] def Fence (n : ℕ) : Type := Fin n

variable {n : ℕ}

/-- The identification of `Fin n` with the elements of the fence `Fence n`. -/
@[expose] def toFence : Fin n ≃ Fence n := Equiv.refl _

namespace Fence

instance : Fintype (Fence n) := inferInstanceAs (Fintype (Fin n))

instance : DecidableEq (Fence n) := inferInstanceAs (DecidableEq (Fin n))

instance : PartialOrder (Fence n) :=
  let r (x y : Fence n) : Prop := Odd (toFence.symm y : ℕ) ∧
    ((toFence.symm x : ℕ) + 1 = toFence.symm y ∨ (toFence.symm y : ℕ) + 1 = toFence.symm x)
  haveI : IsStrictOrder (Fence n) r :=
    { irrefl := fun _ ⟨_, h⟩ ↦ by omega
      trans := fun _ _ _ ⟨hy, _⟩ ⟨hz, _⟩ ↦ by
        rw [Nat.odd_iff] at hy hz
        omega }
  partialOrderOfSO r

end Fence

@[simp]
theorem card_fence (n : ℕ) : Fintype.card (Fence n) = n :=
  Fintype.card_fin n

/-- The relations of the fence: `i ≤ j` exactly when `i = j`, or `i` and `j` are neighbours and `j`
is odd. -/
@[simp]
theorem toFence_le_toFence_iff {i j : Fin n} :
    toFence i ≤ toFence j ↔ i = j ∨ Odd (j : ℕ) ∧ ((i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) := by
  rw [← toFence.injective.eq_iff]
  rfl

/-- The strict relations of the fence: `i < j` exactly when `i` and `j` are neighbours and `j` is
odd. -/
@[simp]
theorem toFence_lt_toFence_iff {i j : Fin n} :
    toFence i < toFence j ↔ Odd (j : ℕ) ∧ ((i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :=
  .rfl

namespace Fence

instance : DecidableLE (Fence n) := fun x y ↦
  decidable_of_iff _ (toFence_le_toFence_iff (i := toFence.symm x) (j := toFence.symm y)).symm

instance : DecidableLT (Fence n) := fun x y ↦
  decidable_of_iff _ (toFence_lt_toFence_iff (i := toFence.symm x) (j := toFence.symm y)).symm

/-- A function on the fence is monotone exactly when it increases from each even position to the
next and decreases from each odd position to the next. -/
theorem monotone_iff {α : Type*} [Preorder α] {f : Fence n → α} :
    Monotone f ↔ ∀ i (h : i + 1 < n),
      (Even i → f (toFence ⟨i, by omega⟩) ≤ f (toFence ⟨i + 1, h⟩)) ∧
        (Odd i → f (toFence ⟨i + 1, h⟩) ≤ f (toFence ⟨i, by omega⟩)) := by
  refine ⟨fun hf i h ↦ ⟨fun hi ↦ hf ?_, fun hi ↦ hf ?_⟩, fun hf x y hxy ↦ ?_⟩
  · exact toFence_le_toFence_iff.2 (.inr ⟨hi.add_one, .inl rfl⟩)
  · exact toFence_le_toFence_iff.2 (.inr ⟨hi, .inr rfl⟩)
  obtain ⟨⟨i, hi⟩, rfl⟩ := toFence.surjective x
  obtain ⟨⟨j, hj⟩, rfl⟩ := toFence.surjective y
  obtain h | ⟨hjo, hij | hji⟩ := toFence_le_toFence_iff.1 hxy
  · rw [h]
  · subst hij
    exact (hf i hj).1 (by simpa [Nat.odd_add_one] using hjo)
  · subst hji
    exact (hf j hi).2 hjo

/-- An injective function on the fence with values in a linear order is monotone exactly when, read
along `0, 1, …, n - 1`, it is reverse alternating: `f 0 < f 1 > f 2 < ⋯`. In particular the inverses
of the linear extensions of the fence, which give the position of each element, are the reverse
alternating permutations (`TauCeti.Fence.linExtEquiv`). -/
theorem monotone_iff_isReverseAlternating {α : Type*} [LinearOrder α] {f : Fence n → α}
    (hf : f.Injective) : Monotone f ↔ IsReverseAlternating (f ∘ toFence) := by
  rw [monotone_iff, isReverseAlternating_iff]
  refine forall₂_congr fun i h ↦ ?_
  have hne : f (toFence ⟨i + 1, h⟩) ≠ f (toFence ⟨i, by omega⟩) :=
    (hf.comp toFence.injective).ne (by simp [Fin.ext_iff])
  rcases Nat.even_or_odd i with hi | hi
  · simp [hi, Nat.not_odd_iff_even.2 hi]
  · simp [hi, Nat.not_even_iff_odd.2 hi, hne.le_iff_lt]

/-- The linear extensions of the fence `F_n` correspond to the reverse alternating permutations of
`Fin n`: a linear extension `w : Fin n ≃ Fence n` goes to its inverse, which sends `i` to the
position of the element `toFence i` in `w`. -/
def linExtEquiv (n : ℕ) :
    LinExt (Fence n) n ≃ {σ : Equiv.Perm (Fin n) // IsReverseAlternating σ} :=
  LinExt.equivSubtypeMonotone.trans <|
    (toFence.symm.equivCongr (.refl _)).subtypeEquiv fun e ↦
      monotone_iff_isReverseAlternating e.injective

@[simp]
theorem linExtEquiv_apply (w : LinExt (Fence n) n) (i : Fin n) :
    (linExtEquiv n w).val i = w.val.symm (toFence i) := by
  rw [← LinExt.coe_equivSubtypeMonotone_apply]
  rfl

@[simp]
theorem linExtEquiv_symm_symm_apply (σ : {σ : Equiv.Perm (Fin n) // IsReverseAlternating σ})
    (i : Fin n) : ((linExtEquiv n).symm σ).val.symm (toFence i) = σ.val i := by
  rw [← linExtEquiv_apply, Equiv.apply_symm_apply]

end Fence

/-- **The linear extensions of the fence** `F_n` are counted by the Euler zigzag number `E_n`: their
inverses, giving the position of each element, are the reverse alternating permutations of `Fin n`
(`TauCeti.Fence.linExtEquiv`), which André's theorem counts. -/
theorem natCard_linExt_fence (n : ℕ) : Nat.card (LinExt (Fence n) n) = zigzag n := by
  rw [← card_filter_isReverseAlternating_eq_zigzag, ← Fintype.card_subtype,
    ← Nat.card_eq_fintype_card, Nat.card_congr (Fence.linExtEquiv n)]

/-- The fence `F_n` has `E_n` linear extensions, stated with `Fintype.card`, the form to which
`simp` rewrites `Nat.card` here because the order of the fence is decidable. -/
@[simp]
theorem card_linExt_fence (n : ℕ) : Fintype.card (LinExt (Fence n) n) = zigzag n := by
  rw [← Nat.card_eq_fintype_card, natCard_linExt_fence]

end TauCeti

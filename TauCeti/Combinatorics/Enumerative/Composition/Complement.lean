/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.Composition

/-!
# The complement and the conjugate of a composition

A composition `α` of `n` is determined by its set of interior boundaries, a subset of
`{1, …, n - 1}` (`Composition.boundaries_injective`). The **complement** `αᶜ`
(`Composition.complement`) is the composition whose interior boundaries are the complementary
subset of `{1, …, n - 1}`, and the **conjugate** `αᵗ = (αᶜ)ʳ` (`Composition.conjugate`) is the
reverse of the complement. For instance `(2, 1)ᶜ = (1, 2)` and `(2, 1)ᵗ = (2, 1)`, while
`(n)ᶜ = (n)ᵗ = (1, …, 1)` for `n > 0`. The name comes from ribbon diagrams: the ribbon of `αᵗ`
is the transpose of the ribbon of `α`.

Complement, reversal and conjugation are commuting involutions, and together with the identity
they form a group in which each is the product of the other two (`Composition.complement_reverse`,
`Composition.complement_conjugate`, `Composition.reverse_conjugate`). Complement and conjugation
reverse refinement (`Composition.boundaries_complement_subset_boundaries_complement_iff`), and for
`n > 0` a composition and its complement, or its conjugate, have `n + 1` parts together
(`Composition.length_add_length_complement`).
The complement exchanges concatenation and near-concatenation:
`(α · β)ᶜ = αᶜ ⊙ βᶜ` and `(α ⊙ β)ᶜ = αᶜ · βᶜ` (`Composition.complement_append`,
`Composition.complement_nearAppend`). The proof compares boundaries, using the boundaries of `α · β`
read off the value of a point (`Composition.mem_boundaries_append_iff_val`) and those of `α ⊙ β`
for possibly empty `α` and `β` (`Composition.mem_boundaries_nearAppend`).

A concrete descent composition is recognized by its interior boundaries
(`Composition.ofDescentSet_eq_iff`): no descents give `(n)`, and all of them give `(1, …, 1)`.
On descent compositions, the complement replaces the descent set by its complement in the
positions `{0, …, n - 2}` (`Composition.complement_ofDescentSet`), and the reversal replaces each
descent `i` by `n - 2 - i` (`Composition.reverse_ofDescentSet`). So reading a word backwards, with
the order of the letters reversed, reverses its descent composition
(`Composition.ofDescentSet_descentSet_toDual_comp_rev`). Hence, for an injective word
`w`, such as a permutation, reversing the order of the letters complements its descent composition
(`Composition.ofDescentSet_descentSet_toDual_comp`), and reading `w` backwards conjugates it
(`Composition.ofDescentSet_descentSet_comp_rev`). These are the combinatorics behind the
involution `F_α ↦ F_(αᶜ)` of quasisymmetric functions, which restricts to `ω` on symmetric
functions, behind the antipode formula `S(F_α) = (-1)ⁿ F_(αᵗ)`, and behind the identity
`ω r_α = r_(αᵗ)` for ribbon Schur functions.

The sum of `(-1)^ℓ(β)` over the common refinements `β` of two compositions `α` and `γ` of `n` is
`(-1)ⁿ` if `γ` refines `αᶜ` and `0` otherwise
(`Composition.sum_neg_one_pow_length_common_refinement`). Applied to `α` and `γʳ`, this is the
inclusion–exclusion step in the antipode formula `S(F_α) = (-1)ⁿ F_(αᵗ)`.

## References

* D. Grinberg and V. Reiner, *Hopf algebras in combinatorics*, the paragraph before
  Theorem 5.1.11 (the reverse `rev(α)`), Definition 5.2.14 (the conjugate, written `ω(α)` there,
  whose ribbon is the transpose of the ribbon of `α`) and Proposition 5.2.15 (the antipode formula
  (5.2.7)).
-/

public section

namespace Composition

variable {n : ℕ}

/-! ### Boundaries of concatenations -/

/-- A point `j` of `Fin (m + n + 1)` is a boundary of `α.append β` exactly when `j ≤ m` and `j`
is a boundary of `α`, or `m ≤ j` and `j - m` is a boundary of `β`. -/
theorem mem_boundaries_append_iff_val {m : ℕ} (α : Composition m) (β : Composition n)
    {j : Fin (m + n + 1)} :
    j ∈ (α.append β).boundaries ↔
      (∃ h : (j : ℕ) ≤ m, ⟨j, Nat.lt_succ_of_le h⟩ ∈ α.boundaries) ∨
        ∃ h : m ≤ (j : ℕ), ⟨j - m, by omega⟩ ∈ β.boundaries := by
  rw [mem_boundaries_append_iff]
  refine or_congr ⟨?_, ?_⟩ ⟨?_, ?_⟩
  · rintro ⟨i, hi, h⟩
    exact ⟨by omega, by simpa [← h] using hi⟩
  · rintro ⟨_, h⟩
    exact ⟨_, h, rfl⟩
  · rintro ⟨i, hi, h⟩
    exact ⟨by omega, by simpa [← h] using hi⟩
  · rintro ⟨_, h⟩
    exact ⟨_, h, Nat.add_sub_cancel' ‹_›⟩

/-- A point is a boundary of `α.nearAppend β` exactly when it is `0`, `m + n`, or a boundary of
`α.append β` other than `m`. Unlike `Composition.mem_boundaries_nearAppend_iff_of_ne_zero`, this
needs no nonemptiness hypotheses. -/
theorem mem_boundaries_nearAppend {m : ℕ} (α : Composition m) (β : Composition n)
    {j : Fin (m + n + 1)} :
    j ∈ (α.nearAppend β).boundaries ↔
      j = 0 ∨ j = Fin.last (m + n) ∨ (j ∈ (α.append β).boundaries ∧ (j : ℕ) ≠ m) := by
  have h0 := (α.append β).zero_mem_boundaries
  have hlast := (α.append β).last_mem_boundaries
  -- If `α` or `β` is empty, then `α ⊙ β = α · β`, which has the boundaries `0` and `m + n`.
  rcases eq_or_ne m 0 with rfl | hm
  · rw [nearAppend_of_left_zero]
    grind [Fin.ext_iff, Fin.val_zero]
  rcases eq_or_ne n 0 with rfl | hn
  · rw [nearAppend_of_right_zero]
    grind [Fin.ext_iff]
  rw [mem_boundaries_nearAppend_iff_of_ne_zero _ _ hm hn]
  grind [Fin.ext_iff, Fin.val_zero]

/-! ### The complement -/

/-- The **complement** `αᶜ` of a composition `α` of `n`: its interior boundaries, the points of
`{1, …, n - 1}` at which it cuts `n`, are the interior points that are not boundaries of `α`. It is
built from Mathlib's `CompositionAsSet` with the boundaries `0`, `n` and the non-boundaries of
`α`. -/
def complement (c : Composition n) : Composition n :=
  CompositionAsSet.toComposition
    { boundaries := insert 0 (insert (Fin.last n) c.boundariesᶜ)
      zero_mem := Finset.mem_insert_self _ _
      getLast_mem := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _) }

/-- The boundaries of `αᶜ` are `0`, `n` and the points that are not boundaries of `α`. -/
theorem boundaries_complement (c : Composition n) :
    c.complement.boundaries = insert 0 (insert (Fin.last n) c.boundariesᶜ) :=
  CompositionAsSet.toComposition_boundaries _

/-- A point is a boundary of `αᶜ` exactly when it is `0`, `n` or not a boundary of `α`. -/
@[simp]
theorem mem_boundaries_complement (c : Composition n) {j : Fin (n + 1)} :
    j ∈ c.complement.boundaries ↔ j = 0 ∨ j = Fin.last n ∨ j ∉ c.boundaries := by
  rw [boundaries_complement, Finset.mem_insert, Finset.mem_insert, Finset.mem_compl]

/-- An interior point `k = i + 1` is a boundary of `αᶜ` exactly when it is not a boundary of
`α`. -/
theorem castSucc_mem_boundaries_complement (c : Composition n) {i k : Fin n}
    (hik : (k : ℕ) = i + 1) : k.castSucc ∈ c.complement.boundaries ↔ k.castSucc ∉ c.boundaries := by
  have h₀ : k.castSucc ≠ 0 := Fin.ne_of_val_ne (by simp only [Fin.val_castSucc]; simp [hik])
  simp [h₀, Fin.castSucc_ne_last]

@[simp]
theorem complement_complement (c : Composition n) : c.complement.complement = c :=
  eq_of_forall_castSucc_mem_boundaries_iff fun _ _ hik => by
    rw [castSucc_mem_boundaries_complement _ hik, castSucc_mem_boundaries_complement _ hik,
      not_not]

theorem complement_involutive : Function.Involutive (@complement n) := complement_complement

theorem complement_bijective : Function.Bijective (@complement n) :=
  complement_involutive.bijective

theorem complement_injective : Function.Injective (@complement n) :=
  complement_involutive.injective

theorem complement_surjective : Function.Surjective (@complement n) :=
  complement_involutive.surjective

@[simp]
theorem complement_inj {c d : Composition n} : c.complement = d.complement ↔ c = d :=
  complement_injective.eq_iff

/-- **The complement reverses refinement**: `αᶜ` refines `βᶜ` exactly when `β` refines `α`. -/
@[simp]
theorem boundaries_complement_subset_boundaries_complement_iff {c d : Composition n} :
    c.complement.boundaries ⊆ d.complement.boundaries ↔ d.boundaries ⊆ c.boundaries := by
  rw [boundaries_subset_boundaries_iff, boundaries_subset_boundaries_iff]
  refine forall₂_congr fun i k => forall_congr' fun hik => ?_
  rw [castSucc_mem_boundaries_complement _ hik, castSucc_mem_boundaries_complement _ hik]
  exact not_imp_not

/-- The complement of `(1, …, 1)` is the composition `(n)` with a single block. -/
@[simp]
theorem complement_ones (hn : 0 < n) : (ones n).complement = single n hn :=
  boundaries_injective <| Finset.ext fun j => by simp

/-- The complement of the composition `(n)` with a single block is `(1, …, 1)`. -/
@[simp]
theorem complement_single (hn : 0 < n) : (single n hn).complement = ones n := by
  rw [← complement_ones hn, complement_complement]

/-- **A composition of `n > 0` and its complement have `n + 1` parts together**: between them they
have each of the `n - 1` interior points as a boundary exactly once, and both have the boundaries
`0` and `n`. -/
theorem length_add_length_complement (c : Composition n) (hn : n ≠ 0) :
    c.length + c.complement.length = n + 1 := by
  have h := Finset.card_union_add_card_inter c.boundaries c.complement.boundaries
  have hunion : c.boundaries ∪ c.complement.boundaries = Finset.univ :=
    Finset.eq_univ_of_forall fun j => by
      rw [Finset.mem_union, mem_boundaries_complement]
      tauto
  have hinter : c.boundaries ∩ c.complement.boundaries = {0, Fin.last n} := by
    ext j
    rw [Finset.mem_inter, mem_boundaries_complement, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hj, h | h | h⟩
      exacts [Or.inl h, Or.inr h, absurd hj h]
    · rintro (rfl | rfl)
      · exact ⟨c.zero_mem_boundaries, Or.inl rfl⟩
      · exact ⟨c.last_mem_boundaries, Or.inr (Or.inl rfl)⟩
  have h0 : (0 : Fin (n + 1)) ≠ Fin.last n := Fin.ne_of_val_ne (by simpa using hn.symm)
  rw [hunion, hinter, Finset.card_univ, Fintype.card_fin, Finset.card_pair h0,
    card_boundaries_eq_succ_length, card_boundaries_eq_succ_length] at h
  omega

/-- **The complement of a concatenation** is the near-concatenation of the complements:
`(α · β)ᶜ = αᶜ ⊙ βᶜ`. -/
theorem complement_append {m : ℕ} (α : Composition m) (β : Composition n) :
    (α.append β).complement = α.complement.nearAppend β.complement := by
  -- Compare the boundaries below `m`, at `m` (a boundary of `α · β` only) and above `m`.
  refine boundaries_injective (Finset.ext fun j => ?_)
  rw [mem_boundaries_complement, mem_boundaries_nearAppend, mem_boundaries_append_iff_val,
    mem_boundaries_append_iff_val]
  simp only [mem_boundaries_complement, Fin.ext_iff, Fin.val_zero, Fin.val_last]
  obtain ⟨v, hv⟩ := j
  rcases lt_trichotomy v m with h | rfl | h
  · simp [h.le, show ¬m ≤ v by omega, h.ne, show v ≠ m + n by omega]
  · simp [α.last_mem_boundaries,
      show (⟨v, by omega⟩ : Fin (v + 1)) = Fin.last v from Fin.ext (Fin.val_last v).symm]
  · simp [show ¬v ≤ m by omega, h.le, show v ≠ 0 by omega, show v - m ≠ 0 by omega,
      show v - m = n ↔ v = m + n by omega, h.ne']

/-- **The complement of a near-concatenation** is the concatenation of the complements:
`(α ⊙ β)ᶜ = αᶜ · βᶜ`. -/
theorem complement_nearAppend {m : ℕ} (α : Composition m) (β : Composition n) :
    (α.nearAppend β).complement = α.complement.append β.complement := by
  rw [← complement_complement (α.complement.append β.complement), complement_append,
    complement_complement, complement_complement]

/-! ### The conjugate -/

/-- The **conjugate** `αᵗ = (αᶜ)ʳ` of a composition `α`: the reverse of its complement. -/
def conjugate (c : Composition n) : Composition n :=
  c.complement.reverse

/-- The conjugate is the reverse of the complement. -/
@[simp]
theorem reverse_complement (c : Composition n) : c.complement.reverse = c.conjugate :=
  (rfl)

/-- **The complement commutes with reversal**, so the conjugate is also the complement of the
reverse. -/
@[simp]
theorem complement_reverse (c : Composition n) : c.reverse.complement = c.conjugate :=
  boundaries_injective <| Finset.ext fun j => by
    rw [← reverse_complement]
    simp only [mem_boundaries_reverse, mem_boundaries_complement, Fin.rev_eq_iff, Fin.rev_zero,
      Fin.rev_last]
    exact or_left_comm

/-- A point `j` is a boundary of `αᵗ` exactly when it is `0`, `n`, or `n - j` is not a boundary
of `α`. -/
@[simp]
theorem mem_boundaries_conjugate (c : Composition n) {j : Fin (n + 1)} :
    j ∈ c.conjugate.boundaries ↔ j = 0 ∨ j = Fin.last n ∨ j.rev ∉ c.boundaries := by
  rw [← complement_reverse, mem_boundaries_complement, mem_boundaries_reverse]

@[simp]
theorem reverse_conjugate (c : Composition n) : c.conjugate.reverse = c.complement := by
  rw [← reverse_complement, reverse_reverse]

@[simp]
theorem complement_conjugate (c : Composition n) : c.conjugate.complement = c.reverse := by
  rw [← complement_reverse, complement_complement]

@[simp]
theorem conjugate_reverse (c : Composition n) : c.reverse.conjugate = c.complement := by
  rw [← reverse_complement, complement_reverse, reverse_conjugate]

@[simp]
theorem conjugate_complement (c : Composition n) : c.complement.conjugate = c.reverse := by
  rw [← reverse_complement, complement_complement]

@[simp]
theorem conjugate_conjugate (c : Composition n) : c.conjugate.conjugate = c := by
  rw [← reverse_complement, complement_conjugate, reverse_reverse]

theorem conjugate_involutive : Function.Involutive (@conjugate n) := conjugate_conjugate

theorem conjugate_bijective : Function.Bijective (@conjugate n) :=
  conjugate_involutive.bijective

theorem conjugate_injective : Function.Injective (@conjugate n) :=
  conjugate_involutive.injective

theorem conjugate_surjective : Function.Surjective (@conjugate n) :=
  conjugate_involutive.surjective

@[simp]
theorem conjugate_inj {c d : Composition n} : c.conjugate = d.conjugate ↔ c = d :=
  conjugate_injective.eq_iff

/-- **The conjugate reverses refinement**: `αᵗ` refines `βᵗ` exactly when `β` refines `α`. -/
@[simp]
theorem boundaries_conjugate_subset_boundaries_conjugate_iff {c d : Composition n} :
    c.conjugate.boundaries ⊆ d.conjugate.boundaries ↔ d.boundaries ⊆ c.boundaries := by
  rw [← reverse_complement, ← reverse_complement,
    boundaries_reverse_subset_boundaries_reverse_iff,
    boundaries_complement_subset_boundaries_complement_iff]

/-- The conjugate of `(1, …, 1)` is the composition `(n)` with a single block. -/
@[simp]
theorem conjugate_ones (hn : 0 < n) : (ones n).conjugate = single n hn := by
  rw [← reverse_complement, complement_ones hn, reverse_single]

/-- The conjugate of the composition `(n)` with a single block is `(1, …, 1)`. -/
@[simp]
theorem conjugate_single (hn : 0 < n) : (single n hn).conjugate = ones n := by
  rw [← reverse_complement, complement_single hn, reverse_ones]

/-- **A composition of `n > 0` and its conjugate have `n + 1` parts together.** -/
theorem length_add_length_conjugate (c : Composition n) (hn : n ≠ 0) :
    c.length + c.conjugate.length = n + 1 := by
  rw [← reverse_complement, length_reverse, c.length_add_length_complement hn]

/-! ### Common refinements -/

/-- **The signed count of the common refinements of two compositions**: the sum of `(-1)^ℓ(β)`
over the compositions `β` refining both `α` and `γ` is `(-1)ⁿ` if `γ` refines `αᶜ`, that is, if
every interior point is a boundary of `α` or of `γ`, and `0` otherwise. The common refinements of
`α` and `γ` are the refinements of the composition whose boundaries are those of `α` and those of
`γ`, so this is the Möbius function of refinement
(`Composition.sum_neg_one_pow_length_sub_length_right`) from that composition to `(1, …, 1)`. -/
theorem sum_neg_one_pow_length_common_refinement {R : Type*} [Ring R] (α γ : Composition n) :
    ∑ β : Composition n with α.boundaries ⊆ β.boundaries ∧ γ.boundaries ⊆ β.boundaries,
        (-1 : R) ^ β.length =
      if α.complement.boundaries ⊆ γ.boundaries then (-1) ^ n else 0 := by
  -- The composition `δ` whose boundaries are those of `α` and those of `γ`.
  let δ : Composition n := CompositionAsSet.toComposition
    ⟨α.boundaries ∪ γ.boundaries, Finset.mem_union_left _ α.zero_mem_boundaries,
      Finset.mem_union_left _ α.last_mem_boundaries⟩
  have hδ : δ.boundaries = α.boundaries ∪ γ.boundaries :=
    CompositionAsSet.toComposition_boundaries _
  -- `γ` refines `αᶜ` exactly when every point is a boundary of `α` or of `γ`.
  have hcond : α.complement.boundaries ⊆ γ.boundaries ↔ δ = ones n := by
    rw [← boundaries_injective.eq_iff, hδ, boundaries_ones, Finset.eq_univ_iff_forall]
    simp only [Finset.subset_iff, mem_boundaries_complement, Finset.mem_union]
    refine ⟨fun h j => (em _).imp_right fun hj => h (Or.inr (Or.inr hj)), ?_⟩
    rintro h j (rfl | rfl | hj)
    · exact γ.zero_mem_boundaries
    · exact γ.last_mem_boundaries
    · exact (h j).resolve_left hj
  calc ∑ β : Composition n with α.boundaries ⊆ β.boundaries ∧ γ.boundaries ⊆ β.boundaries,
        (-1 : R) ^ β.length
      = ∑ β : Composition n with
          δ.boundaries ⊆ β.boundaries ∧ β.boundaries ⊆ (ones n).boundaries,
          (-1) ^ n * (-1 : R) ^ ((ones n).length - β.length) := by
        refine Finset.sum_congr (Finset.filter_congr fun β _ => ?_) fun β _ => ?_
        · simp [hδ, Finset.union_subset_iff]
        · rw [ones_length, ← pow_add]
          exact neg_one_pow_congr (by grind [β.length_le])
    _ = if α.complement.boundaries ⊆ γ.boundaries then (-1) ^ n else 0 := by
        rw [← Finset.mul_sum, sum_neg_one_pow_length_sub_length_right, if_congr hcond rfl rfl,
          mul_ite, mul_one, mul_zero]

/-! ### Descent compositions -/

/-- **Recognizing a descent composition**: `ofDescentSet n D` is `c` exactly when the interior
boundaries `k = i + 1` of `c` are those with `i ∈ D`. For a concrete composition this is a finite
check. -/
theorem ofDescentSet_eq_iff {D : Finset ℕ} {c : Composition n} :
    ofDescentSet n D = c ↔
      ∀ i k : Fin n, (k : ℕ) = i + 1 → ((i : ℕ) ∈ D ↔ k.castSucc ∈ c.boundaries) := by
  refine ⟨?_, fun h => eq_of_forall_castSucc_mem_boundaries_iff fun i k hik => ?_⟩
  · rintro rfl i k hik
    exact (castSucc_mem_boundaries_ofDescentSet hik).symm
  · rw [castSucc_mem_boundaries_ofDescentSet hik, h i k hik]

/-- The composition of a positive `n` with no descents is `(n)`. -/
@[simp]
theorem ofDescentSet_empty (h : 0 < n) : ofDescentSet n ∅ = single n h :=
  ofDescentSet_eq_iff.mpr fun i k hik => by
    have := k.isLt
    simp only [boundaries_single, Finset.notMem_empty, Finset.mem_insert, Finset.mem_singleton,
      Fin.ext_iff, Fin.val_castSucc, Fin.val_zero, Fin.val_last, false_iff]
    omega

/-- The composition of `n` with all the descents `0, …, n - 2` is `(1, …, 1)`. -/
@[simp]
theorem ofDescentSet_range (n : ℕ) : ofDescentSet n (Finset.range (n - 1)) = ones n :=
  ofDescentSet_eq_iff.mpr fun i k hik => by
    simp only [boundaries_ones, Finset.mem_range, Finset.mem_univ, iff_true]
    omega

/-- **The complement of a descent composition** is the descent composition of the complementary
set of positions in `{0, …, n - 2}`. -/
theorem complement_ofDescentSet (n : ℕ) (D : Finset ℕ) :
    (ofDescentSet n D).complement = ofDescentSet n (Finset.range (n - 1) \ D) :=
  eq_of_forall_castSucc_mem_boundaries_iff fun i k hik => by
    rw [castSucc_mem_boundaries_complement _ hik, castSucc_mem_boundaries_ofDescentSet hik,
      castSucc_mem_boundaries_ofDescentSet hik, Finset.mem_sdiff, Finset.mem_range,
      and_iff_right (by omega)]

/-- **The reverse of a descent composition** is the descent composition of the mirrored set of
positions: for `D ⊆ {0, …, n - 2}`, reversing the composition of `n` cut after the positions in `D`
gives the one cut after the positions `n - 2 - i` with `i ∈ D`. -/
theorem reverse_ofDescentSet {D : Finset ℕ} (hD : D ⊆ Finset.range (n - 1)) :
    (ofDescentSet n D).reverse = ofDescentSet n (D.image (n - 2 - ·)) := by
  refine eq_of_forall_castSucc_mem_boundaries_iff fun i k hik => ?_
  -- The interior point `k = i + 1` is sent by `Fin.rev` to the interior point `n - 1 - i`.
  have hrev : k.castSucc.rev = (⟨n - 1 - i, by omega⟩ : Fin n).castSucc :=
    Fin.ext (by simp only [Fin.val_rev, Fin.val_castSucc]; omega)
  rw [castSucc_mem_boundaries_ofDescentSet hik, mem_boundaries_reverse, hrev,
    castSucc_mem_boundaries_ofDescentSet (i := ⟨n - 2 - i, by omega⟩) (by simp only; omega),
    Finset.mem_image]
  refine ⟨fun h => ⟨_, h, by simp only; omega⟩, fun ⟨j, hj, hji⟩ => ?_⟩
  have := Finset.mem_range.mp (hD hj)
  convert hj using 1
  simp only
  omega

/-- Two sets of positions in `{0, …, n - 2}` have the same descent composition exactly when they are
equal. -/
theorem ofDescentSet_inj {D E : Finset ℕ} (hD : D ⊆ Finset.range (n - 1))
    (hE : E ⊆ Finset.range (n - 1)) : ofDescentSet n D = ofDescentSet n E ↔ D = E := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  have key (i : ℕ) (hi : i < n - 1) : i ∈ D ↔ i ∈ E := by
    have hin : i + 1 < n := by omega
    have hmem (F : Finset ℕ) := castSucc_mem_boundaries_ofDescentSet (D := F)
      (i := ⟨i, i.lt_succ_self.trans hin⟩) (k := ⟨i + 1, hin⟩) rfl
    rw [← hmem D, h, hmem E]
  ext i
  exact ⟨fun hi => (key i (Finset.mem_range.mp (hD hi))).mp hi,
    fun hi => (key i (Finset.mem_range.mp (hE hi))).mpr hi⟩

variable {τ : Type*} [LinearOrder τ]

/-- **Reading a word backwards, with the order of the letters reversed, reverses its descent
composition.** -/
theorem ofDescentSet_descentSet_toDual_comp_rev (w : Fin n → τ) :
    ofDescentSet n (TauCeti.descentSet (OrderDual.toDual ∘ w ∘ Fin.rev)) =
      (ofDescentSet n (TauCeti.descentSet w)).reverse := by
  rw [reverse_ofDescentSet (TauCeti.descentSet_subset_range w),
    TauCeti.descentSet_toDual_comp_rev]

/-- **Reversing the order of the letters of an injective word complements its descent
composition.** -/
theorem ofDescentSet_descentSet_toDual_comp {w : Fin n → τ} (hw : Function.Injective w) :
    ofDescentSet n (TauCeti.descentSet (OrderDual.toDual ∘ w)) =
      (ofDescentSet n (TauCeti.descentSet w)).complement := by
  rw [TauCeti.descentSet_toDual_comp hw, complement_ofDescentSet]

/-- **Reading an injective word backwards conjugates its descent composition.** -/
theorem ofDescentSet_descentSet_comp_rev {w : Fin n → τ} (hw : Function.Injective w) :
    ofDescentSet n (TauCeti.descentSet (w ∘ Fin.rev)) =
      (ofDescentSet n (TauCeti.descentSet w)).conjugate := by
  rw [← complement_reverse, ← ofDescentSet_descentSet_toDual_comp_rev,
    ofDescentSet_descentSet_toDual_comp (hw.comp Fin.rev_injective), complement_complement]

end Composition

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.Fin
public import Mathlib.Order.Fin.Basic
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Interlacing of finite sequences

A sequence `η₀, …, ηₘ₋₁` *interlaces* a sequence `θ₀, …, θₙ₋₁` when `m ≤ n` and
`θᵢ ≥ ηᵢ ≥ θ_{n-m+i}` for every `i < m`. This is the conclusion of Cauchy's interlacing theorem
for the sorted eigenvalues of a compression `SᴴAS` of a Hermitian matrix `A` along a matrix with
orthonormal columns, in particular of a principal submatrix. The interlacing is *tight* when the
first `k` terms of `η` sit at the top of their intervals and the others at the bottom: `ηᵢ = θᵢ`
for `i < k` and `ηᵢ = θ_{n-m+i}` for `i ≥ k`. Tight interlacing of a compression forces the
compressed subspace to be invariant.

Indices are zero-based, and both sequences are meant to be nonincreasing, as the sorted
eigenvalues `Matrix.IsHermitian.eigenvalues₀` are; the predicates themselves do not require it.
The index `n - m + i` is written `i + (n - m)` and matched against the values of elements of
`Fin n`, so that no proof of `m ≤ n` enters the statements. When `θ` has exactly one more term
than `η`, interlacing is the betweenness condition `θᵢ ≥ ηᵢ ≥ θᵢ₊₁`
(`TauCeti.interlaces_succ_iff`), which relates consecutive rows of a Gelfand-Tsetlin pattern.

For nonincreasing sequences, interlacing is a condition on counts
(`TauCeti.interlaces_iff_card_le`): for every level `a`, the number of terms of `θ` that are at
least `a` lies between the number of such terms of `η` and that number plus `n - m`. The counts
see only the multisets of values, so interlacing of sorted lists is unchanged when one multiset
of values is added to both lists; this is how interlacing of the roots of real polynomials
passes to and from products with a common factor.

## Main definitions

* `TauCeti.Interlaces η θ`: `η` interlaces `θ`.
* `TauCeti.IsTightInterlacing η θ`: `η` interlaces `θ` tightly.
* `TauCeti.strictInterlacingPairs α n`: the pairs `(η, θ)` with `θᵢ₊₁ < ηᵢ < θᵢ` for every `i < n`.

## Main results

* `TauCeti.interlaces_succ_iff`: interlacing a sequence with one more term, index by index.
* `TauCeti.Interlaces.antitone`: a sequence interlacing a sequence with one more term is weakly
  decreasing.
* `TauCeti.strictAnti_right_of_strictInterlacing`, `TauCeti.strictAnti_left_of_strictInterlacing`
  and `TauCeti.ne_of_strictInterlacing`: if `θᵢ₊₁ < ηᵢ < θᵢ` for every `i`, then `θ` and `η` are
  strictly decreasing and no `ηᵢ` is one of the `θⱼ`.
* `TauCeti.strictMono_right_of_strictInterlacing`, `TauCeti.strictMono_left_of_strictInterlacing`
  and `TauCeti.ne_of_strictInterlacing'`: the same for increasing sequences, when
  `θᵢ < ηᵢ < θᵢ₊₁` for every `i`.
* `TauCeti.interlaces_iff_card_le`: interlacing of nonincreasing sequences through counts.

## References

* A. E. Brouwer, W. H. Haemers, *Spectra of Graphs*, Universitext, Springer, 2012, §2.5, p. 26.
-/

public section

namespace TauCeti

variable {α : Type*} [Preorder α] {m n : ℕ} {η : Fin m → α} {θ : Fin n → α}

/-- The sequence `η₀, …, ηₘ₋₁` *interlaces* `θ₀, …, θₙ₋₁`: `m ≤ n` and
`θᵢ ≥ ηᵢ ≥ θ_{n-m+i}` for every `i < m`, with zero-based indices. -/
def Interlaces (η : Fin m → α) (θ : Fin n → α) : Prop :=
  m ≤ n ∧ (∀ (i : Fin m) (j : Fin n), (j : ℕ) = i → η i ≤ θ j) ∧
    ∀ (i : Fin m) (j : Fin n), (j : ℕ) = i + (n - m) → θ j ≤ η i

theorem interlaces_iff : Interlaces η θ ↔ m ≤ n ∧
    (∀ (i : Fin m) (j : Fin n), (j : ℕ) = i → η i ≤ θ j) ∧
    ∀ (i : Fin m) (j : Fin n), (j : ℕ) = i + (n - m) → θ j ≤ η i :=
  Iff.rfl

/-- `η` interlaces `θ` *tightly*: it interlaces `θ`, and for some `k ≤ m` its first `k` terms are
the first `k` terms of `θ`, `ηᵢ = θᵢ` for `i < k`, while the others are the last terms of `θ`,
`ηᵢ = θ_{n-m+i}` for `i ≥ k`. -/
def IsTightInterlacing (η : Fin m → α) (θ : Fin n → α) : Prop :=
  Interlaces η θ ∧ ∃ k ≤ m,
    (∀ (i : Fin m) (j : Fin n), (i : ℕ) < k → (j : ℕ) = i → η i = θ j) ∧
    ∀ (i : Fin m) (j : Fin n), k ≤ (i : ℕ) → (j : ℕ) = i + (n - m) → η i = θ j

theorem isTightInterlacing_iff : IsTightInterlacing η θ ↔ Interlaces η θ ∧ ∃ k ≤ m,
    (∀ (i : Fin m) (j : Fin n), (i : ℕ) < k → (j : ℕ) = i → η i = θ j) ∧
    ∀ (i : Fin m) (j : Fin n), k ≤ (i : ℕ) → (j : ℕ) = i + (n - m) → η i = θ j :=
  Iff.rfl

theorem IsTightInterlacing.interlaces (h : IsTightInterlacing η θ) : Interlaces η θ :=
  h.1

section Succ

variable {η : Fin n → α} {θ : Fin (n + 1) → α}

/-- Interlacing a sequence with one more term, index by index: `θᵢ ≥ ηᵢ ≥ θᵢ₊₁` for every `i`.
This is the introduction and elimination rule in that case. -/
@[simp]
theorem interlaces_succ_iff :
    Interlaces η θ ↔ ∀ i : Fin n, η i ≤ θ i.castSucc ∧ θ i.succ ≤ η i := by
  refine ⟨fun h i ↦ ⟨h.2.1 i _ rfl, h.2.2 i _ (by simp)⟩, fun h ↦ ⟨n.le_succ, fun i j hj ↦ ?_,
    fun i j hj ↦ ?_⟩⟩
  · obtain rfl : j = i.castSucc := Fin.ext hj
    exact (h i).1
  · obtain rfl : j = i.succ := Fin.ext (by simpa using hj)
    exact (h i).2

/-- Half of the interlacing condition: `ηᵢ ≤ θᵢ`. -/
theorem Interlaces.le_castSucc (h : Interlaces η θ) (i : Fin n) : η i ≤ θ i.castSucc :=
  (interlaces_succ_iff.mp h i).1

/-- The other half of the interlacing condition: `θᵢ₊₁ ≤ ηᵢ`. -/
theorem Interlaces.succ_le (h : Interlaces η θ) (i : Fin n) : θ i.succ ≤ η i :=
  (interlaces_succ_iff.mp h i).2

/-- **A sequence interlacing a sequence with one more term is weakly decreasing.** The two
interlacing inequalities at adjacent indices meet at the same term of `θ`, giving
`ηᵢ₊₁ ≤ θᵢ₊₁ ≤ ηᵢ`; no assumption on `θ` is needed. -/
theorem Interlaces.antitone (h : Interlaces η θ) : Antitone η := by
  cases n with
  | zero => exact fun i => i.elim0
  | succ _ =>
    exact Fin.antitone_iff_succ_le.mpr fun i =>
      (h.le_castSucc i.succ).trans (by simpa using h.succ_le i.castSucc)

/-- The pairs `(η, θ)` such that `η₀, …, ηₙ₋₁` strictly interlaces `θ₀, …, θₙ`: `θᵢ₊₁ < ηᵢ < θᵢ` for
every `i`. For the order dual of `α` this is `θᵢ < ηᵢ < θᵢ₊₁`, strict interlacing in increasing
order. -/
def strictInterlacingPairs (α : Type*) [Preorder α] (n : ℕ) :
    Set ((Fin n → α) × (Fin (n + 1) → α)) :=
  {z | ∀ i, z.2 i.succ < z.1 i ∧ z.1 i < z.2 i.castSucc}

@[simp]
theorem mem_strictInterlacingPairs_iff {z : (Fin n → α) × (Fin (n + 1) → α)} :
    z ∈ strictInterlacingPairs α n ↔ ∀ i, z.2 i.succ < z.1 i ∧ z.1 i < z.2 i.castSucc :=
  Iff.rfl

/-- If `η` strictly interlaces `θ`, `θᵢ₊₁ < ηᵢ < θᵢ` for every `i`, then `θ` is strictly
decreasing. -/
theorem strictAnti_right_of_strictInterlacing
    (h : ∀ i : Fin n, θ i.succ < η i ∧ η i < θ i.castSucc) : StrictAnti θ :=
  Fin.strictAnti_iff_succ_lt.2 fun i ↦ (h i).1.trans (h i).2

/-- If `η` strictly interlaces `θ`, `θᵢ₊₁ < ηᵢ < θᵢ` for every `i`, then `η` is strictly
decreasing. -/
theorem strictAnti_left_of_strictInterlacing
    (h : ∀ i : Fin n, θ i.succ < η i ∧ η i < θ i.castSucc) : StrictAnti η := fun i l hil ↦
  ((h l).2.trans_le ((strictAnti_right_of_strictInterlacing h).antitone
    (Fin.succ_le_castSucc_iff.2 hil))).trans (h i).1

/-- If `η` strictly interlaces `θ`, `θᵢ₊₁ < ηᵢ < θᵢ` for every `i`, then no `ηᵢ` is one of the
`θⱼ`. -/
theorem ne_of_strictInterlacing (h : ∀ i : Fin n, θ i.succ < η i ∧ η i < θ i.castSucc)
    (i : Fin n) (j : Fin (n + 1)) : θ j ≠ η i := by
  have hθ := (strictAnti_right_of_strictInterlacing h).antitone
  rcases le_or_gt j i.castSucc with hj | hj
  · exact ((h i).2.trans_le (hθ hj)).ne'
  · exact ((hθ (Fin.castSucc_lt_iff_succ_le.1 hj)).trans_lt (h i).1).ne

/-- If `η` strictly interlaces `θ` in increasing order, `θᵢ < ηᵢ < θᵢ₊₁` for every `i`, then `θ` is
strictly increasing. -/
theorem strictMono_right_of_strictInterlacing
    (h : ∀ i : Fin n, θ i.castSucc < η i ∧ η i < θ i.succ) : StrictMono θ :=
  strictAnti_toDual_comp_iff.1 <|
    strictAnti_right_of_strictInterlacing fun i ↦ ⟨(h i).2.dual, (h i).1.dual⟩

/-- If `η` strictly interlaces `θ` in increasing order, `θᵢ < ηᵢ < θᵢ₊₁` for every `i`, then `η` is
strictly increasing. -/
theorem strictMono_left_of_strictInterlacing
    (h : ∀ i : Fin n, θ i.castSucc < η i ∧ η i < θ i.succ) : StrictMono η :=
  strictAnti_toDual_comp_iff.1 <|
    strictAnti_left_of_strictInterlacing fun i ↦ ⟨(h i).2.dual, (h i).1.dual⟩

/-- If `η` strictly interlaces `θ` in increasing order, `θᵢ < ηᵢ < θᵢ₊₁` for every `i`, then no `ηᵢ`
is one of the `θⱼ`. This is `ne_of_strictInterlacing` for the dual order. -/
theorem ne_of_strictInterlacing' (h : ∀ i : Fin n, θ i.castSucc < η i ∧ η i < θ i.succ)
    (i : Fin n) (j : Fin (n + 1)) : θ j ≠ η i :=
  ne_of_apply_ne OrderDual.toDual <|
    ne_of_strictInterlacing (fun i ↦ ⟨(h i).2.dual, (h i).1.dual⟩) i j

end Succ

section Count

open Finset

variable {α : Type*} [Preorder α] [DecidableLE α] {m n : ℕ} {η : Fin m → α} {θ : Fin n → α}

/-- **Interlacing through counts.** Nonincreasing sequences `η₀ ≥ ⋯ ≥ ηₘ₋₁` and
`θ₀ ≥ ⋯ ≥ θₙ₋₁` interlace exactly when `m ≤ n` and, for every `a`, the number of terms of `θ` at
least `a` is at least the number of terms of `η` at least `a`, and exceeds it by at most
`n - m`. -/
theorem interlaces_iff_card_le (hη : Antitone η) (hθ : Antitone θ) :
    Interlaces η θ ↔ m ≤ n ∧ ∀ a, #{i | a ≤ η i} ≤ #{j | a ≤ θ j} ∧
      #{j | a ≤ θ j} ≤ #{i | a ≤ η i} + (n - m) := by
  -- In a nonincreasing sequence, the term of index `i` is at least `a` exactly when more than `i`
  -- terms are at least `a`.
  have hη' {a i} := Tuple.lt_card_ge_iff_apply_ge_of_antitone (j := i) (a := a) hη
  have hθ' {a j} := Tuple.lt_card_ge_iff_apply_ge_of_antitone (j := j) (a := a) hθ
  have hcη (a : α) : #{i | a ≤ η i} ≤ m := (card_filter_le _ _).trans_eq (card_fin m)
  have hcθ (a : α) : #{j | a ≤ θ j} ≤ n := (card_filter_le _ _).trans_eq (card_fin n)
  refine ⟨fun ⟨hmn, hup, hlow⟩ ↦ ⟨hmn, fun a ↦ ⟨?_, ?_⟩⟩, fun ⟨hmn, h⟩ ↦ ⟨hmn, ?_, ?_⟩⟩
  · -- The last term of `η` at least `a` sits below a term of `θ` of the same index.
    by_contra! hlt
    have hk := hcη a
    have hi : a ≤ η ⟨#{j | a ≤ θ j}, by omega⟩ := hη'.1 hlt
    have := hθ'.2 (hi.trans (hup ⟨#{j | a ≤ θ j}, by omega⟩ ⟨#{j | a ≤ θ j}, by omega⟩ rfl))
    exact lt_irrefl _ this
  · -- The last term of `θ` at least `a` sits above a term of `η` of index `n - m` lower.
    by_contra! hlt
    have hk := hcθ a
    have hj : a ≤ θ ⟨#{i | a ≤ η i} + (n - m), by omega⟩ := hθ'.1 (by omega)
    have := hη'.2 (hj.trans (hlow ⟨#{i | a ≤ η i}, by omega⟩ _ rfl))
    exact lt_irrefl _ this
  · intro i j hj
    exact hθ'.1 (by rw [hj]; exact (hη'.2 le_rfl).trans_le (h (η i)).1)
  · intro i j hj
    have := (h (θ j)).2
    have := hθ'.2 (le_refl (θ j))
    exact hη'.1 (by omega)

end Count

end TauCeti

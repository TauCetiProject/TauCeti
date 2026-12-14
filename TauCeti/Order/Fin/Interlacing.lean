/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Fin.Basic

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

## Main definitions

* `TauCeti.Interlaces η θ`: `η` interlaces `θ`.
* `TauCeti.IsTightInterlacing η θ`: `η` interlaces `θ` tightly.

## Main results

* `TauCeti.interlaces_succ_iff`: interlacing a sequence with one more term, index by index.
* `TauCeti.Interlaces.antitone`: a sequence interlacing a sequence with one more term is weakly
  decreasing.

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

end Succ

end TauCeti

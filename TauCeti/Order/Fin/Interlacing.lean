/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Basic
public import Mathlib.Data.Fin.Basic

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
`Fin n`, so that no proof of `m ≤ n` enters the statements.

## Main definitions

* `TauCeti.Interlaces η θ`: `η` interlaces `θ`.
* `TauCeti.IsTightInterlacing η θ`: `η` interlaces `θ` tightly.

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

end TauCeti

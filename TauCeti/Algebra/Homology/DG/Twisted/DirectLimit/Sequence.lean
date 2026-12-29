/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.DirectLimit.Basic

/-!
# Continuation systems of sequences of twisting cocycles

A sequence of twisting cocycles `m 0, m 1, …` on finite sets of generators, with a continuation
cocycle `ν n : m n → m (n + 1)` for every `n`, extends to a continuation system over `ℕ`
(`TauCeti.ContinuationSystem.ofSequence`): the continuation cocycle from `m i` to `m j`, `i ≤ j`, is
the composite of `ν i, …, ν (j - 1)`. No condition on the `ν n` is needed. The direct limit of the
cohomology of the twisted complexes along the maps induced by the `ν n` is then the direct limit of
this system.

This is the form in which the twisted complexes of the finite-dimensional approximations of a space,
one for each natural number, are assembled: the direct limit of their cohomologies defines the
homology of the space itself.

## Main definitions

* `TauCeti.ContinuationCocycle.compSequence`: the composites of a sequence of continuation cocycles.
* `TauCeti.ContinuationSystem.ofSequence`: the continuation system of a sequence.

## Main results

* `TauCeti.ContinuationCocycle.compSequence_self`,
  `TauCeti.ContinuationCocycle.compSequence_le_succ`,
  `TauCeti.ContinuationCocycle.compSequence_comp`: the composites with no factor and with one
  factor, and the composite of two composites.
-/

public section

namespace TauCeti

universe uR uA uP

variable {R : Type uR} {A : Type uA} [CommRing R] [Ring A] [Algebra R A]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} (h : IsDGAlgebra 𝒜 d)
  {P : ℕ → Type uP} [∀ n, Fintype (P n)] [∀ n, DecidableEq (P n)] {ind : ∀ n, P n → ℤ}
  {m : ∀ n, TwistingCocycle 𝒜 d (P n) (ind n)} (ν : ∀ n, ContinuationCocycle (m n) (m (n + 1)))

/-! ### Composites of a sequence of continuation cocycles -/

namespace ContinuationCocycle

/-- **The composite `ν i, …, ν (j - 1)`** of a sequence of continuation cocycles
`ν n : m n → m (n + 1)`, from `m i` to `m j` for `i ≤ j`. -/
def compSequence {i j : ℕ} (hij : i ≤ j) : ContinuationCocycle (m i) (m j) :=
  Nat.leRec (motive := fun j _ ↦ ContinuationCocycle (m i) (m j))
    (refl h.map_one_eq_zero (m i)) (fun k _ c ↦ c.comp h (ν k)) hij

/-- The empty composite is the Kronecker cocycle. -/
@[simp]
theorem compSequence_self (i : ℕ) :
    compSequence h ν (le_refl i) = refl h.map_one_eq_zero (m i) :=
  Nat.leRec_self ..

/-- The composite up to `j + 1` is the composite up to `j`, followed by `ν j`. -/
theorem compSequence_succ {i j : ℕ} (hij : i ≤ j) :
    compSequence h ν (hij.trans j.le_succ) = (compSequence h ν hij).comp h (ν j) :=
  Nat.leRec_succ ..

/-- The composite with the single factor `ν n` is `ν n`. -/
@[simp]
theorem compSequence_le_succ (n : ℕ) : compSequence h ν n.le_succ = ν n := by
  rw [compSequence_succ h ν (le_refl n), compSequence_self, refl_comp]

/-- The composites of a sequence of continuation cocycles compose. -/
theorem compSequence_comp {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) :
    (compSequence h ν hij).comp h (compSequence h ν hjk) = compSequence h ν (hij.trans hjk) := by
  induction k, hjk using Nat.le_induction with
  | base => rw [compSequence_self, comp_refl]
  | succ k hjk ih =>
    rw [compSequence_succ h ν hjk, ← comp_assoc, ih, ← compSequence_succ]

end ContinuationCocycle

/-! ### The continuation system -/

namespace ContinuationSystem

/-- **The continuation system of a sequence** of twisting cocycles `m n` and continuation cocycles
`ν n : m n → m (n + 1)`: the continuation cocycle from `m i` to `m j` is the composite of
`ν i, …, ν (j - 1)`. The body is exposed: its continuation cocycles are typed by its cocycles, which
are definitionally those of the sequence. -/
@[expose]
def ofSequence : ContinuationSystem.{0, uR, uA, uP} 𝒜 d h ℕ where
  P := P
  ind := ind
  m := m
  ν _ _ hij := ContinuationCocycle.compSequence h ν hij
  nonempty_refl i := ⟨.ofEq (ContinuationCocycle.compSequence_self h ν i).symm⟩
  nonempty_comp _ _ _ hij hjk := ⟨.ofEq (ContinuationCocycle.compSequence_comp h ν hij hjk)⟩

@[simp]
theorem ofSequence_P (n : ℕ) : (ofSequence h ν).P n = P n :=
  (rfl)

@[simp]
theorem ofSequence_ind (n : ℕ) : (ofSequence h ν).ind n = ind n :=
  (rfl)

@[simp]
theorem ofSequence_m (n : ℕ) : (ofSequence h ν).m n = m n :=
  (rfl)

@[simp]
theorem ofSequence_ν {i j : ℕ} (hij : i ≤ j) :
    (ofSequence h ν).ν hij = ContinuationCocycle.compSequence h ν hij :=
  (rfl)

end ContinuationSystem

end TauCeti

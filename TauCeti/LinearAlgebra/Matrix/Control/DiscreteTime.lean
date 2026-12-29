/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Control.Reachable

/-!
# Reachability for the discrete-time linear system

The discrete-time linear time-invariant system with state matrix `A : Matrix n n R` and input
matrix `B : Matrix n m R` evolves by `x(k+1) = A x(k) + B u(k)`. Its state at time `k`, started at
`x₀` and driven by the input sequence `u : ℕ → m → R`, is
`A ^ k x₀ + ∑_{j < k} A ^ j B u(k - 1 - j)`.

The states reached from the origin in exactly `k` steps are the span of the columns of `A ^ j * B`
for `j < k`. Combined with the Cayley–Hamilton reduction of the reachable subspace, this shows
that `(A, B)` is controllable exactly when every state can be steered to every other state in
`Fintype.card n` steps.

The file also defines the state of the time-varying system `x(k+1) = A k x(k) + B k u(k)`, which
reduces to `Matrix.discreteState` for constant coefficients. At each step, a left eigenvector
of the state matrix that annihilates the input matrix measures a component of the next state
that is independent of the current input.

## Main definitions

* `Matrix.discreteState A B x₀ u k`: the state at time `k` of the discrete-time system.
* `TauCeti.ltvState A B x₀ u k`: the state at time `k` of the time-varying system
  `x(k+1) = A k x(k) + B k u(k)`.

## Main results

* `Matrix.discreteState_eq`: the variation-of-constants formula for the state.
* `Matrix.setOf_discreteState_zero`: the states reached from `0` in `k` steps are the span of the
  columns of `A ^ j * B` for `j < k`.
* `Matrix.isControllable_iff_forall_exists_discreteState`: `(A, B)` is controllable if and only if
  every state can be steered to every state in `Fintype.card n` steps.
* `TauCeti.ltvState_const`: for constant coefficients the time-varying state is
  `Matrix.discreteState`.
* `RingHom.dotProduct_comp_ltvState_succ_of_vecMul_eq_smul`: after mapping scalars, pairing
  with a left eigenvector that annihilates the input matrix gives a scalar recurrence.
* `TauCeti.exists_forall_eq_mulVec_ltvState`: every sequence of feedback gains is realized by an
  input sequence.
* `TauCeti.ltvState_eq_pow_mulVec_of_feedback`: constant feedback gives the state
  `(A + B * F) ^ k *ᵥ x₀`.

## References

* Eduardo D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*,
  second edition, Springer, 1998: Corollary 3.2.10 (a) and Theorem 2 (p. 88).
-/

public section

open Finset

namespace Matrix

variable {R : Type*} {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]

section CommSemiring

variable [CommSemiring R] (A : Matrix n n R) (B : Matrix n m R) (x₀ : n → R) (u : ℕ → m → R)

/-- The state at time `k` of the discrete-time system `x(k+1) = A x(k) + B u(k)` with initial
state `x₀` and input sequence `u`. -/
def discreteState : ℕ → n → R
  | 0 => x₀
  | k + 1 => A *ᵥ discreteState k + B *ᵥ u k

omit [DecidableEq n] in
@[simp]
theorem discreteState_zero : discreteState A B x₀ u 0 = x₀ := by
  simp [discreteState]

omit [DecidableEq n] in
@[simp]
theorem discreteState_succ (k : ℕ) :
    discreteState A B x₀ u (k + 1) = A *ᵥ discreteState A B x₀ u k + B *ᵥ u k := by
  simp [discreteState]

/-- The variation-of-constants formula for the discrete-time system: the state at time `k` is
`A ^ k x₀ + ∑_{j < k} A ^ j B u(k - 1 - j)`. -/
theorem discreteState_eq (k : ℕ) :
    discreteState A B x₀ u k = A ^ k *ᵥ x₀ + ∑ j ∈ range k, (A ^ j * B) *ᵥ u (k - 1 - j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [discreteState_succ, ih, sum_range_succ']
    simp [mulVec_add, mulVec_sum, mulVec_mulVec, ← Matrix.mul_assoc, ← pow_succ', Nat.sub_sub,
      add_assoc, Nat.add_comm 1]

/-- The state started at `0` is the input response `∑_{j < k} A ^ j B u(k - 1 - j)`. -/
theorem discreteState_zero_initial (k : ℕ) :
    discreteState A B 0 u k = ∑ j ∈ range k, (A ^ j * B) *ᵥ u (k - 1 - j) := by
  rw [discreteState_eq, mulVec_zero, zero_add]

/-- The state started at `x₀` is the free motion `A ^ k x₀` plus the state started at `0` with
the same input. -/
theorem discreteState_eq_pow_mulVec_add (k : ℕ) :
    discreteState A B x₀ u k = A ^ k *ᵥ x₀ + discreteState A B 0 u k := by
  rw [discreteState_eq, discreteState_zero_initial]

/-- The states reached from `0` in exactly `k` steps are the span of the columns of `A ^ j * B`
for `j < k`. -/
theorem setOf_discreteState_zero (k : ℕ) :
    {x | ∃ u : ℕ → m → R, discreteState A B 0 u k = x} =
      ((⨆ j : Fin k, LinearMap.range (A ^ (j : ℕ) * B).mulVecLin : Submodule R (n → R)) :
        Set (n → R)) := by
  ext x
  simp only [Set.mem_ofPred_eq, SetLike.mem_coe]
  constructor
  · rintro ⟨u, rfl⟩
    rw [discreteState_zero_initial]
    exact Submodule.sum_mem _ fun j hj =>
      Submodule.mem_iSup_of_mem ⟨j, mem_range.1 hj⟩ ⟨u (k - 1 - j), rfl⟩
  · intro hx
    refine Submodule.iSup_induction (fun j : Fin k => LinearMap.range (A ^ (j : ℕ) * B).mulVecLin)
      (motive := fun x => ∃ u : ℕ → m → R, discreteState A B 0 u k = x) hx ?_
      ⟨0, by simp [discreteState_zero_initial]⟩ ?_
    · -- the input `v` applied at the single time `k - 1 - j` produces the column `A ^ j B v`
      rintro j _ ⟨v, rfl⟩
      refine ⟨Pi.single (k - 1 - j) v, ?_⟩
      rw [discreteState_zero_initial, sum_eq_single (j : ℕ)]
      · simp [-Matrix.mulVecLin_pow, Matrix.mulVec_mulVec]
      · intro i hi hij
        rw [Pi.single_eq_of_ne (by have := mem_range.1 hi; omega), mulVec_zero]
      · exact fun h => absurd (mem_range.2 j.isLt) h
    · rintro _ _ ⟨u, rfl⟩ ⟨u', rfl⟩
      refine ⟨u + u', ?_⟩
      simp only [discreteState_zero_initial, Pi.add_apply, mulVec_add, sum_add_distrib]

end CommSemiring

section CommRing

variable [CommRing R] (A : Matrix n n R) (B : Matrix n m R)

/-- The pair `(A, B)` is controllable if and only if the discrete-time system can be steered from
every state to every state in `Fintype.card n` steps. -/
theorem isControllable_iff_forall_exists_discreteState :
    IsControllable A B ↔
      ∀ x₀ x₁ : n → R, ∃ u : ℕ → m → R, discreteState A B x₀ u (Fintype.card n) = x₁ := by
  have hset := setOf_discreteState_zero A B (Fintype.card n)
  rw [← reachableSubspace_eq_iSup_fin_card, Set.ext_iff] at hset
  simp only [Set.mem_ofPred_eq, SetLike.mem_coe] at hset
  rw [isControllable_iff, Submodule.eq_top_iff']
  refine ⟨fun h x₀ x₁ => ?_, fun h x => ?_⟩
  · obtain ⟨u, hu⟩ := (hset _).2 (h (x₁ - A ^ Fintype.card n *ᵥ x₀))
    exact ⟨u, by rw [discreteState_eq_pow_mulVec_add, hu, add_sub_cancel]⟩
  · obtain ⟨u, hu⟩ := h 0 x
    exact (hset x).1 ⟨u, hu⟩

end CommRing

end Matrix

/-! ### The time-varying system -/

namespace TauCeti

open Matrix

variable {R : Type*} {n m : Type*} [Fintype n] [Fintype m] [CommSemiring R]

/-- The state at time `k` of the time-varying discrete-time system
`x (k + 1) = A k x k + B k u k` with initial state `x₀` and input sequence `u`. -/
def ltvState (A : ℕ → Matrix n n R) (B : ℕ → Matrix n m R) (x₀ : n → R) (u : ℕ → m → R) :
    ℕ → n → R
  | 0 => x₀
  | k + 1 => A k *ᵥ ltvState A B x₀ u k + B k *ᵥ u k

section State

variable {A : ℕ → Matrix n n R} {B : ℕ → Matrix n m R} {x₀ : n → R} {u : ℕ → m → R}

@[simp]
theorem ltvState_zero : ltvState A B x₀ u 0 = x₀ := by
  simp [ltvState]

@[simp]
theorem ltvState_succ (k : ℕ) :
    ltvState A B x₀ u (k + 1) = A k *ᵥ ltvState A B x₀ u k + B k *ᵥ u k := by
  simp [ltvState]

/-- After mapping scalars by `f`, a row `w` with `w A(k) = μ w` and `w B(k) = 0` pairs with
the state at time `k + 1` as `μ` times its pairing at time `k`, regardless of the input. -/
theorem _root_.RingHom.dotProduct_comp_ltvState_succ_of_vecMul_eq_smul {S : Type*} [Semiring S]
    (f : R →+* S) {w : n → S} {μ : S} {k : ℕ}
    (hA : w ᵥ* (A k).map f = μ • w) (hB : w ᵥ* (B k).map f = 0) :
    w ⬝ᵥ (f ∘ ltvState A B x₀ u (k + 1)) = μ * (w ⬝ᵥ (f ∘ ltvState A B x₀ u k)) := by
  rw [ltvState_succ, map_comp_add, dotProduct_add]
  simp only [Function.comp_def, RingHom.map_mulVec, dotProduct_mulVec, hA, hB,
    zero_dotProduct, add_zero, smul_dotProduct, smul_eq_mul]

/-- The state at time `j + k` is the state at time `k` of the system shifted by `j`, started at
the state at time `j` and driven by the shifted input. -/
theorem ltvState_add (j k : ℕ) :
    ltvState A B x₀ u (j + k) = ltvState (fun i => A (j + i)) (fun i => B (j + i))
      (ltvState A B x₀ u j) (fun i => u (j + i)) k := by
  induction k with
  | zero => simp
  | succ k ih => rw [← add_assoc, ltvState_succ, ltvState_succ, ih]

/-- For constant coefficients the state is that of the time-invariant system. -/
theorem ltvState_const (A : Matrix n n R) (B : Matrix n m R) (x₀ : n → R)
    (u : ℕ → m → R) : ltvState (fun _ => A) (fun _ => B) x₀ u = discreteState A B x₀ u := by
  funext k
  induction k with
  | zero => simp
  | succ k ih => simp [ih]

/-- Every sequence of feedback gains is realized by an input sequence: for gains
`K : ℕ → Matrix m n R` some input `u` satisfies `u k = K k x k` at every time `k`, where `x` is
the state driven by `u`. -/
theorem exists_forall_eq_mulVec_ltvState (A : ℕ → Matrix n n R) (B : ℕ → Matrix n m R)
    (K : ℕ → Matrix m n R) (x₀ : n → R) :
    ∃ u : ℕ → m → R, ∀ k, u k = K k *ᵥ ltvState A B x₀ u k := by
  -- The input is the feedback along the closed-loop state, the free motion of `A k + B k K k`.
  set xc := fun k => ltvState (fun k => A k + B k * K k) B x₀ 0 k
  have hx : ∀ k, xc k = ltvState A B x₀ (fun k => K k *ᵥ xc k) k := by
    intro k
    induction k with
    | zero => simp [xc]
    | succ k ih =>
      rw [ltvState_succ (u := fun k => K k *ᵥ xc k), ← ih]
      simp [xc, add_mulVec, mulVec_mulVec]
  exact ⟨fun k => K k *ᵥ xc k, fun k => congrArg (K k *ᵥ ·) (hx k)⟩

/-- For a time-invariant system, feedback `u i = F x i` during the first `k` steps gives
`x k = (A + B * F) ^ k *ᵥ x₀`. Inputs from time `k` onward are unrestricted. -/
theorem ltvState_eq_pow_mulVec_of_feedback [DecidableEq n] {A : Matrix n n R} {B : Matrix n m R}
    {F : Matrix m n R} {k : ℕ}
    (hu : ∀ i < k, u i = F *ᵥ ltvState (fun _ => A) (fun _ => B) x₀ u i) :
    ltvState (fun _ => A) (fun _ => B) x₀ u k = (A + B * F) ^ k *ᵥ x₀ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ltvState_succ, hu k (Nat.lt_succ_self k), mulVec_mulVec, ← add_mulVec]
    rw [ih (fun i hi => hu i (Nat.lt_succ_of_lt hi)), mulVec_mulVec, pow_succ']

end State

end TauCeti

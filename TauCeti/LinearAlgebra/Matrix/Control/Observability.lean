/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import TauCeti.LinearAlgebra.Matrix.Control.Reachable
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Pi
import TauCeti.LinearAlgebra.Matrix.Charpoly.CayleyHamilton
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# The unobservable subspace, observability and duality

For a state matrix `A : Matrix n n R` and an output matrix `C : Matrix p n R`, describing the free
linear time-invariant system `x(k+1) = A x(k)`, `y(k) = C x(k)` (or `x' = A x`, `y = C x`), the
*unobservable subspace* is the intersection of the kernels of `C, C A, C A², …`: the initial
states whose free output vanishes at every time. It is the largest `A`-invariant submodule of
`n → R` contained in `ker C`, and the pair `(A, C)` is *observable* when it is `⊥`.

By `Matrix.exists_pow_card_add_sum_eq_sum`, the Cayley–Hamilton theorem (transferred via universal
multivariate polynomials to any commutative semiring) shows that powers `A ^ k` with
`k ≥ Fintype.card n` add no further constraints, so the unobservable subspace is already the kernel
of `(ctrbMatrix Aᵀ Cᵀ).vecMulLinear`. Over a commutative
ring this identifies observability with injectivity of the finite-horizon output map
`x ↦ (k ↦ (C * A ^ k) *ᵥ x)` for `k < Fintype.card n`. Over a field, full column rank and
`Matrix.rank_transpose` yield Kalman duality: `(A, C)` is observable if and only if `(Aᵀ, Cᵀ)`
is controllable.

## Main definitions

* `Matrix.unobservableSubspace A C`: the infimum over `k : ℕ` of the kernels of `C * A ^ k`.
* `Matrix.IsObservable A C`: the unobservable subspace is `⊥`.

## Main results

* `Matrix.le_unobservableSubspace`: the unobservable subspace contains every `A`-invariant
  submodule lying in `ker C`.
* `Matrix.unobservableSubspace_eq_iInf_fin_card`: the powers `A ^ k` with `k < Fintype.card n`
  already determine the unobservable subspace.
* `Matrix.ker_vecMulLinear_transpose_ctrbMatrix`: the kernel of
  `(ctrbMatrix Aᵀ Cᵀ).vecMulLinear` is the unobservable subspace of `(A, C)`.
* `Matrix.isObservable_iff_free_outputs_eq_zero`: observability is equivalent to the only state
  whose free output vanishes at every time being zero.
* `Matrix.isObservable_iff_injective`: over a commutative ring, `(A, C)` is observable if and only
  if the first `Fintype.card n` free outputs determine the initial state.
* `Matrix.isObservable_iff_isControllable_transpose`: over a field, `(A, C)` is observable if and
  only if `(Aᵀ, Cᵀ)` is controllable.
* `Matrix.isControllable_iff_forall_vecMul_pow_mul_eq_zero`: over a field, `(A, B)` is
  controllable if and only if no nonzero row vector annihilates every `A ^ k * B`.
* `Matrix.IsControllable.isUnit_of_lyapunov`: over a linearly ordered field, a symmetric
  solution of the controllability Lyapunov equation is invertible for a controllable pair.

## References

* Eduardo D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*,
  second edition, Springer, 1998: Theorems 23 and 24 and Corollary 6.2.4 (p. 271).
* Karl Johan Åström and Richard M. Murray, *Feedback Systems: An Introduction for Scientists and
  Engineers*, second edition, Princeton University Press, 2021: Theorem 8.1 (p. 8-3).
-/

public section

namespace Matrix

variable {R K : Type*} {n p : Type*} [Fintype n] [DecidableEq n]

section CommSemiring

variable [CommSemiring R] (A : Matrix n n R) (C : Matrix p n R)

/-- The unobservable subspace of the pair `(A, C)`: the initial states `x` with
`(C * A ^ k) *ᵥ x = 0` for all `k : ℕ`. -/
noncomputable def unobservableSubspace : Submodule R (n → R) :=
  ⨅ k : ℕ, LinearMap.ker (C * A ^ k).mulVecLin

theorem unobservableSubspace_def :
    unobservableSubspace A C = ⨅ k : ℕ, LinearMap.ker (C * A ^ k).mulVecLin :=
  (rfl)

/-- The pair `(A, C)` is observable when its unobservable subspace is zero. -/
def IsObservable : Prop :=
  unobservableSubspace A C = ⊥

theorem isObservable_iff : IsObservable A C ↔ unobservableSubspace A C = ⊥ :=
  Iff.rfl

variable {A C}

/-- A state lies in the unobservable subspace if and only if every free output `(C * A ^ k) *ᵥ x`
vanishes. -/
@[simp]
theorem mem_unobservableSubspace {x : n → R} :
    x ∈ unobservableSubspace A C ↔ ∀ k : ℕ, (C * A ^ k) *ᵥ x = 0 := by
  simp [unobservableSubspace, Submodule.mem_iInf, -Matrix.mulVecLin_pow, Matrix.mulVec_mulVec]

/-- `(A, C)` is observable if and only if the only state whose free output vanishes at every time
is zero. -/
theorem isObservable_iff_free_outputs_eq_zero :
    IsObservable A C ↔ ∀ x : n → R, (∀ k : ℕ, (C * A ^ k) *ᵥ x = 0) → x = 0 := by
  simp only [isObservable_iff, Submodule.eq_bot_iff, mem_unobservableSubspace]

/-- The unobservable subspace is contained in the kernel of each `C * A ^ k`. -/
theorem unobservableSubspace_le_ker_mulVecLin_mul_pow (k : ℕ) :
    unobservableSubspace A C ≤ LinearMap.ker (C * A ^ k).mulVecLin :=
  fun _ hx => (mem_unobservableSubspace.1 hx) k

/-- Every unobservable state lies in the kernel of `C`. -/
theorem mulVec_eq_zero_of_mem_unobservableSubspace {x : n → R}
    (hx : x ∈ unobservableSubspace A C) : C *ᵥ x = 0 := by
  simpa using (mem_unobservableSubspace.1 hx) 0

/-- The unobservable subspace is `A`-invariant. -/
theorem mulVec_mem_unobservableSubspace_of_mem {x : n → R} (hx : x ∈ unobservableSubspace A C) :
    A *ᵥ x ∈ unobservableSubspace A C :=
  mem_unobservableSubspace.2 fun k => by
    rw [mulVec_mulVec, Matrix.mul_assoc, ← pow_succ]
    exact (mem_unobservableSubspace.1 hx) (k + 1)

/-- The unobservable subspace contains every `A`-invariant submodule in the kernel of `C`; together
with `mulVec_eq_zero_of_mem_unobservableSubspace` and `mulVec_mem_unobservableSubspace_of_mem`, it
is the largest such submodule. -/
theorem le_unobservableSubspace {W : Submodule R (n → R)} (hC : ∀ x ∈ W, C *ᵥ x = 0)
    (hA : ∀ x ∈ W, A *ᵥ x ∈ W) : W ≤ unobservableSubspace A C := by
  intro x hx
  refine mem_unobservableSubspace.2 fun k => ?_
  induction k generalizing x with
  | zero => simpa using hC x hx
  | succ k ih =>
    rw [pow_succ, ← Matrix.mul_assoc, ← mulVec_mulVec]
    exact ih (hA x hx)

/-- With no outputs, the unobservable subspace is the whole state space. -/
@[simp]
theorem unobservableSubspace_eq_top_of_isEmpty [IsEmpty p] : unobservableSubspace A C = ⊤ :=
  eq_top_iff.2 <| le_unobservableSubspace (fun _ _ => Subsingleton.elim _ _) fun _ _ => trivial

/-- With no states, every pair is observable. -/
@[simp]
theorem isObservable_of_isEmpty [IsEmpty n] : IsObservable A C :=
  (isObservable_iff A C).2 (Subsingleton.elim _ _)

/-- The powers `A ^ k` with `k < Fintype.card n` already determine the unobservable subspace.
The semiring recurrence is the one following Example 3.9 of Akian, Gaubert and Guterman,
[*Linear independence over tropical semirings and beyond*](https://arxiv.org/abs/0812.3496),
applied to the free output sequence. -/
theorem unobservableSubspace_eq_iInf_fin_card (A : Matrix n n R) (C : Matrix p n R) :
    unobservableSubspace A C =
      ⨅ k : Fin (Fintype.card n), LinearMap.ker (C * A ^ (k : ℕ)).mulVecLin := by
  refine le_antisymm (le_iInf fun k => unobservableSubspace_le_ker_mulVecLin_mul_pow (k : ℕ)) ?_
  intro x hx
  simp only [Submodule.mem_iInf, LinearMap.mem_ker, mulVecLin_apply] at hx
  obtain ⟨c₁, c₂, hCH⟩ := exists_pow_card_add_sum_eq_sum A
  refine mem_unobservableSubspace.2 fun k => ?_
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hk : k < Fintype.card n
    · exact hx ⟨k, hk⟩
    · set d := k - Fintype.card n
      have hkd : Fintype.card n + d = k := Nat.add_sub_cancel' (Nat.le_of_not_lt hk)
      have hmul := congrArg (fun M => (C * M * A ^ d) *ᵥ x) hCH
      have hlt : ∀ j : Fin (Fintype.card n), (C * A ^ ((j : ℕ) + d)) *ᵥ x = 0 := fun j =>
        ih ((j : ℕ) + d) (by omega)
      simp only [Matrix.mul_add, Matrix.add_mul, add_mulVec, Matrix.mul_sum, Matrix.sum_mul,
        sum_mulVec, Matrix.mul_smul, Matrix.smul_mul, smul_mulVec, Matrix.mul_assoc, ← pow_add,
        hkd, hlt, smul_zero, Finset.sum_const_zero, add_zero] at hmul
      exact hmul

/-- The kernel of `(ctrbMatrix Aᵀ Cᵀ).vecMulLinear` is the unobservable subspace of `(A, C)`. -/
@[simp]
theorem ker_vecMulLinear_transpose_ctrbMatrix (A : Matrix n n R) (C : Matrix p n R) :
    LinearMap.ker (ctrbMatrix Aᵀ Cᵀ).vecMulLinear = unobservableSubspace A C := by
  rw [← mulVecLin_transpose]
  rw [unobservableSubspace_eq_iInf_fin_card]
  ext x
  simp only [LinearMap.mem_ker, mulVecLin_apply, Submodule.mem_iInf, funext_iff, Prod.forall,
    Pi.zero_apply, transpose_ctrbMatrix_mulVec]

end CommSemiring

section CommRing

variable [CommRing R] (A : Matrix n n R) (C : Matrix p n R)

/-- `(A, C)` is observable if and only if the first `Fintype.card n` outputs
`C * A ^ k * x` of the free discrete-time system determine the initial state `x`. -/
theorem isObservable_iff_injective :
    IsObservable A C ↔
      Function.Injective fun x : n → R => fun k : Fin (Fintype.card n) =>
        (C * A ^ (k : ℕ)) *ᵥ x := by
  rw [isObservable_iff, unobservableSubspace_eq_iInf_fin_card, ← LinearMap.ker_pi,
    LinearMap.ker_eq_bot]
  rfl

end CommRing

section Field

variable [Field K] [Fintype p] (A : Matrix n n K) (C : Matrix p n K)

/-- Duality: `(A, C)` is observable if and only if `(Aᵀ, Cᵀ)` is controllable. -/
theorem isObservable_iff_isControllable_transpose :
    IsObservable A C ↔ IsControllable Aᵀ Cᵀ := by
  rw [isObservable_iff, ← ker_vecMulLinear_transpose_ctrbMatrix, ← mulVecLin_transpose,
    LinearMap.ker_eq_bot, isControllable_iff_rank_ctrbMatrix, ← rank_transpose (ctrbMatrix Aᵀ Cᵀ),
    rank_eq_card_iff_mulVec_injective]
  rfl

/-- `(A, B)` is controllable if and only if the only row vector annihilating every `A ^ k * B` is
zero; this is observability of the dual pair `(Aᵀ, Bᵀ)`. -/
theorem isControllable_iff_forall_vecMul_pow_mul_eq_zero {m : Type*} [Fintype m]
    (B : Matrix n m K) :
    IsControllable A B ↔ ∀ w : n → K, (∀ k : ℕ, w ᵥ* (A ^ k * B) = 0) → w = 0 := by
  rw [← transpose_transpose A, ← transpose_transpose B,
    ← isObservable_iff_isControllable_transpose, isObservable_iff_free_outputs_eq_zero]
  simp only [← transpose_pow, ← transpose_mul, mulVec_transpose, transpose_transpose]

/-- Every symmetric solution of the controllability Lyapunov equation of a controllable
pair is invertible. No definiteness or stability assumption is needed. -/
theorem IsControllable.isUnit_of_lyapunov [LinearOrder K] [IsStrictOrderedRing K]
    {m : Type*} [Fintype m] {A : Matrix n n K} {B : Matrix n m K}
    (hc : IsControllable A B) {P : Matrix n n K}
    (hs : P.IsSymm) (hP : A * P + P * Aᵀ + B * Bᵀ = 0) : IsUnit P := by
  rw [← mulVec_injective_iff_isUnit, ← coe_mulVecLin, ← LinearMap.ker_eq_bot,
    ker_mulVecLin_eq_bot_iff]
  have step (z : n → K) (hz : P *ᵥ z = 0) :
      Bᵀ *ᵥ z = 0 ∧ P *ᵥ (Aᵀ *ᵥ z) = 0 := by
    have eq := congrArg (fun M => M *ᵥ z) hP
    simp only [add_mulVec, ← mulVec_mulVec, hz, mulVec_zero, zero_add, zero_mulVec] at eq
    have hrow : z ᵥ* P = 0 := by rw [← mulVec_transpose, hs.eq, hz]
    have hsq : (Bᵀ *ᵥ z) ⬝ᵥ (Bᵀ *ᵥ z) = 0 := by
      calc
        _ = z ⬝ᵥ (P *ᵥ (Aᵀ *ᵥ z) + B *ᵥ (Bᵀ *ᵥ z)) := by
          simp only [dotProduct_add, dotProduct_mulVec, hrow, zero_dotProduct, zero_add,
            mulVec_transpose]
        _ = 0 := by rw [eq, dotProduct_zero]
    have hB := dotProduct_self_eq_zero.mp hsq
    exact ⟨hB, by simpa only [hB, mulVec_zero, add_zero] using eq⟩
  intro x hx
  apply (isControllable_iff_forall_vecMul_pow_mul_eq_zero A B).mp hc x
  intro k
  rw [← vecMul_vecMul, ← mulVec_transpose, ← mulVec_transpose, transpose_pow]
  refine (step _ ?_).1
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    rw [pow_succ', ← mulVec_mulVec]
    exact (step _ ih).2

end Field

end Matrix

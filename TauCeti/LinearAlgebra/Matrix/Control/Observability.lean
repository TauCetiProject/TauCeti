/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Control.Reachable
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Pi
import TauCeti.Data.Matrix.Mul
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
* `Matrix.mul_pow_mul_eq_of_forall_lt_add`: over a commutative ring, two realizations have
  the same Markov parameters `C * A ^ k * B` for every `k` if they agree for
  `k < Fintype.card σ₁ + Fintype.card σ₂`, where `σ₁` and `σ₂` index the states.
  The input and output types may be infinite.
* `Matrix.ker_vecMulLinear_transpose_ctrbMatrix`: the kernel of
  `(ctrbMatrix Aᵀ Cᵀ).vecMulLinear` is the unobservable subspace of `(A, C)`.
* `Matrix.isObservable_iff_free_outputs_eq_zero`: observability is equivalent to the only state
  whose free output vanishes at every time being zero.
* `RingHom.isObservable_map_iff`: extending scalars from a field to a nontrivial commutative
  algebra preserves and reflects observability, even for infinite output families.
* `Matrix.isObservable_iff_injective`: over a commutative ring, `(A, C)` is observable if and only
  if the first `Fintype.card n` free outputs determine the initial state.
* `Matrix.isObservable_iff_isControllable_transpose`: over a field, `(A, C)` is observable if and
  only if `(Aᵀ, Cᵀ)` is controllable.
* `RingHom.isControllable_map_iff`: extending scalars from a field to a nontrivial commutative
  algebra preserves and reflects controllability.
* `Matrix.isControllable_iff_forall_vecMul_pow_mul_eq_zero`: over a field, `(A, B)` is
  controllable if and only if no nonzero row vector annihilates every `A ^ k * B`.
* `Matrix.IsControllable.isObservable_transpose`: controllability implies observability of the
  transposed pair over any commutative semiring.
* `Matrix.IsObservable.det_ne_zero_of_lyapunov` and `Matrix.IsControllable.det_ne_zero_of_lyapunov`:
  over a linearly ordered commutative ring, a symmetric solution of either Lyapunov equation
  has nonzero determinant if the corresponding pair is observable or controllable, respectively.
* `Matrix.IsObservable.isUnit_of_lyapunov` and `Matrix.IsControllable.isUnit_of_lyapunov`:
  over a linearly ordered field, these solutions and their controllability counterparts are
  invertible under the respective observability and controllability assumptions.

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

/-- Over a commutative ring, two realizations of dimensions `d₁` and `d₂` have identical
Markov parameters if the first `d₁ + d₂` agree. The input and output index types need
not be finite. -/
theorem mul_pow_mul_eq_of_forall_lt_add [CommRing K] {m : Type*} {σ₁ : Type*} {σ₂ : Type*}
    [Fintype σ₁] [DecidableEq σ₁] [Fintype σ₂] [DecidableEq σ₂]
    (A₁ : Matrix σ₁ σ₁ K) (B₁ : Matrix σ₁ m K) (C₁ : Matrix p σ₁ K)
    (A₂ : Matrix σ₂ σ₂ K) (B₂ : Matrix σ₂ m K) (C₂ : Matrix p σ₂ K)
    (h : ∀ k < Fintype.card σ₁ + Fintype.card σ₂, C₁ * A₁ ^ k * B₁ = C₂ * A₂ ^ k * B₂) :
    ∀ k : ℕ, C₁ * A₁ ^ k * B₁ = C₂ * A₂ ^ k * B₂ := by
  set A := fromBlocks A₁ 0 0 A₂
  set B := fromRows B₁ B₂
  set C := fromCols C₁ (-C₂)
  have hk (k : ℕ) : C * A ^ k * B = C₁ * A₁ ^ k * B₁ - C₂ * A₂ ^ k * B₂ := by
    simp [A, B, C, fromBlocks_diagonal_pow, fromCols_mul_fromBlocks, fromCols_mul_fromRows,
      sub_eq_add_neg]
  have hmem (j : m) : B.col j ∈ unobservableSubspace A C := by
    rw [unobservableSubspace_eq_iInf_fin_card, Submodule.mem_iInf]
    intro k
    rw [LinearMap.mem_ker, mulVecLin_apply, ← col_mul_eq_mulVec_col, hk,
      h k (by simpa using k.isLt), sub_self, col_zero, Pi.zero_apply]
  intro k
  rw [← sub_eq_zero, ← hk]
  refine col_injective <| funext fun j ↦ ?_
  rw [col_mul_eq_mulVec_col, (mem_unobservableSubspace.1 (hmem j)) k, col_zero, Pi.zero_apply]

/-- The kernel of `(ctrbMatrix Aᵀ Cᵀ).vecMulLinear` is the unobservable subspace of `(A, C)`. -/
@[simp]
theorem ker_vecMulLinear_transpose_ctrbMatrix (A : Matrix n n R) (C : Matrix p n R) :
    LinearMap.ker (ctrbMatrix Aᵀ Cᵀ).vecMulLinear = unobservableSubspace A C := by
  rw [← mulVecLin_transpose]
  rw [unobservableSubspace_eq_iInf_fin_card]
  ext x
  simp only [LinearMap.mem_ker, mulVecLin_apply, Submodule.mem_iInf, funext_iff, Prod.forall,
    Pi.zero_apply, transpose_ctrbMatrix_mulVec]

/-- Over a commutative semiring, the transpose of a controllable pair is observable.
A state invisible to the transposed system annihilates every reachable state. -/
theorem IsControllable.isObservable_transpose {m : Type*} [Fintype m] {B : Matrix n m R}
    (hc : IsControllable A B) : IsObservable Aᵀ Bᵀ := by
  refine isObservable_iff_free_outputs_eq_zero.mpr fun x hx => dotProduct_eq_zero x fun y => ?_
  have hy : y ∈ reachableSubspace A B := by
    rw [(isControllable_iff A B).mp hc]
    exact Submodule.mem_top
  rw [reachableSubspace_def] at hy
  refine Submodule.iSup_induction (fun k : ℕ => LinearMap.range (A ^ k * B).mulVecLin)
    (motive := fun z => x ⬝ᵥ z = 0) hy (fun k z hz => ?_) (dotProduct_zero _)
    (fun _ _ h₁ h₂ => by rw [dotProduct_add, h₁, h₂, add_zero])
  obtain ⟨v, rfl⟩ := hz
  rw [mulVecLin_apply, dotProduct_mulVec, ← mulVec_transpose, transpose_mul, transpose_pow,
    hx, zero_dotProduct]

end CommSemiring

/-- Extending scalars from a field to a nontrivial commutative algebra preserves and reflects
observability, even with infinitely many outputs. -/
theorem _root_.RingHom.isObservable_map_iff [Field K] {L : Type*}
    [CommSemiring L] [Nontrivial L]
    (f : K →+* L) {A : Matrix n n K} {C : Matrix p n K} :
    IsObservable (A.map f) (C.map f) ↔ IsObservable A C := by
  rw [isObservable_iff_free_outputs_eq_zero, isObservable_iff_free_outputs_eq_zero]
  simp only [← Matrix.map_pow, ← Matrix.map_mul]
  constructor
  · intro h x hx
    have hz : f ∘ x = 0 := by
      apply h
      intro k
      funext i
      rw [← RingHom.map_mulVec, hx]
      exact map_zero f
    funext j
    exact f.injective ((congrFun hz j).trans (map_zero f).symm)
  · intro h x hx
    -- Via f, L is a K-vector space. To infer projectivity for dual separation, we need
    -- its additive group: keep the semiring addition and take -x = (-1 : K) • x.
    let _ := f.toAlgebra
    let _ : AddCommGroup L := Module.addCommMonoidToAddCommGroup K
    funext j
    -- Linear functionals separate points of L and recover the free outputs over K.
    apply (Module.forall_dual_apply_eq_zero_iff K (x j)).mp
    intro φ
    have hmul (a : K) (b : L) : φ (f a * b) = a * φ b := by
      simpa only [Algebra.smul_def, RingHom.algebraMap_toAlgebra, RingHom.id_apply] using
        φ.map_smul a b
    have hz : φ ∘ x = 0 := by
      apply h
      intro k
      funext i
      simpa only [mulVec, dotProduct, Matrix.map_apply, Function.comp_apply, map_sum, hmul,
        Pi.zero_apply, map_zero] using congrArg φ (congrFun (hx k) i)
    exact congrFun hz j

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

/-- Over a linearly ordered commutative ring, a symmetric solution of the observability
Lyapunov equation for an observable pair has nonzero determinant. Its kernel is invariant
under `A` and contained in the kernel of `C`. -/
theorem IsObservable.det_ne_zero_of_lyapunov [LinearOrder R] [IsStrictOrderedRing R] [Fintype p]
    {A Q : Matrix n n R} {C : Matrix p n R} (ho : IsObservable A C)
    (hs : Q.IsSymm) (hQ : Aᵀ * Q + Q * A + Cᵀ * C = 0) : Q.det ≠ 0 := by
  have step (z : n → R) (hz : z ∈ LinearMap.ker Q.mulVecLin) :
      C *ᵥ z = 0 ∧ A *ᵥ z ∈ LinearMap.ker Q.mulVecLin := by
    simp only [LinearMap.mem_ker, mulVecLin_apply] at hz ⊢
    have eq := congrArg (fun M => M *ᵥ z) hQ
    simp only [add_mulVec, ← mulVec_mulVec, hz, mulVec_zero, zero_add, zero_mulVec] at eq
    have hsq := congrArg (dotProduct z) eq
    rw [dotProduct_add, hs.dotProduct_mulVec_comm, hz, dotProduct_zero, zero_add,
      dotProduct_transpose_mulVec, dotProduct_zero] at hsq
    have hC := dotProduct_self_eq_zero.mp hsq
    exact ⟨hC, by simpa only [hC, mulVec_zero, add_zero] using eq⟩
  have hker : LinearMap.ker Q.mulVecLin ≤ unobservableSubspace A C :=
    le_unobservableSubspace (fun z hz => (step z hz).1) (fun z hz => (step z hz).2)
  rw [isObservable_iff] at ho
  rw [ho, le_bot_iff, ker_mulVecLin_eq_bot_iff] at hker
  intro hdet
  obtain ⟨z, hz, h⟩ := exists_mulVec_eq_zero_iff.mpr hdet
  exact hz (hker z h)

/-- Over a linearly ordered commutative ring, a symmetric solution of the controllability
Lyapunov equation for a controllable pair has nonzero determinant. -/
theorem IsControllable.det_ne_zero_of_lyapunov [LinearOrder R] [IsStrictOrderedRing R]
    {m : Type*} [Fintype m] {A : Matrix n n R} {B : Matrix n m R}
    (hc : IsControllable A B) {P : Matrix n n R}
    (hs : P.IsSymm) (hP : A * P + P * Aᵀ + B * Bᵀ = 0) : P.det ≠ 0 :=
  hc.isObservable_transpose.det_ne_zero_of_lyapunov hs
    (by simpa only [transpose_transpose] using hP)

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

/-- Extending scalars from a field to a nontrivial commutative algebra preserves and reflects
controllability. Reflection is `RingHom.isObservable_map_iff` for the dual pair; preservation
maps a right inverse of the controllability matrix. -/
@[simp]
theorem _root_.RingHom.isControllable_map_iff {L : Type*} [CommSemiring L] [Nontrivial L]
    (f : K →+* L) {m : Type*} [Fintype m] {A : Matrix n n K} {B : Matrix n m K} :
    IsControllable (A.map f) (B.map f) ↔ IsControllable A B := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have ho := h.isObservable_transpose
    rwa [← transpose_map, ← transpose_map, f.isObservable_map_iff,
      isObservable_iff_isControllable_transpose, transpose_transpose, transpose_transpose] at ho
  · rw [isControllable_iff_rank_ctrbMatrix, ← mulVec_surjective_iff_rank_eq_card] at h
    obtain ⟨X, hX⟩ := mulVec_surjective_iff_exists_right_inverse.mp h
    refine (isControllable_iff _ _).mpr (eq_top_iff.mpr fun y _ =>
      range_mulVecLin_extendedCtrbMatrix_le_reachableSubspace (Fintype.card n)
        ⟨X.map f *ᵥ y, ?_⟩)
    rw [mulVecLin_apply, extendedCtrbMatrix_card, mulVec_mulVec, ← ctrbMatrix_map,
      (ctrbMatrix A B).map_mul_map_eq_one f hX, one_mulVec]

/-- `(A, B)` is controllable if and only if the only row vector annihilating every `A ^ k * B` is
zero; this is observability of the dual pair `(Aᵀ, Bᵀ)`. -/
theorem isControllable_iff_forall_vecMul_pow_mul_eq_zero {m : Type*} [Fintype m]
    (B : Matrix n m K) :
    IsControllable A B ↔ ∀ w : n → K, (∀ k : ℕ, w ᵥ* (A ^ k * B) = 0) → w = 0 := by
  rw [← transpose_transpose A, ← transpose_transpose B,
    ← isObservable_iff_isControllable_transpose, isObservable_iff_free_outputs_eq_zero]
  simp only [← transpose_pow, ← transpose_mul, mulVec_transpose, transpose_transpose]

/-- Over a linearly ordered field, every symmetric solution of the observability Lyapunov
equation for an observable pair is invertible. No definiteness or stability is required. -/
theorem IsObservable.isUnit_of_lyapunov [LinearOrder K] [IsStrictOrderedRing K]
    {A Q : Matrix n n K} {C : Matrix p n K} (ho : IsObservable A C)
    (hs : Q.IsSymm) (hQ : Aᵀ * Q + Q * A + Cᵀ * C = 0) : IsUnit Q :=
  (isUnit_iff_isUnit_det Q).mpr (isUnit_iff_ne_zero.mpr (ho.det_ne_zero_of_lyapunov hs hQ))

/-- Over a linearly ordered field, every symmetric solution of the controllability Lyapunov
equation for a controllable pair is invertible. No definiteness or stability is required. -/
theorem IsControllable.isUnit_of_lyapunov [LinearOrder K] [IsStrictOrderedRing K]
    {m : Type*} [Fintype m] {A : Matrix n n K} {B : Matrix n m K}
    (hc : IsControllable A B) {P : Matrix n n K}
    (hs : P.IsSymm) (hP : A * P + P * Aᵀ + B * Bᵀ = 0) : IsUnit P :=
  (isUnit_iff_isUnit_det P).mpr (isUnit_iff_ne_zero.mpr (hc.det_ne_zero_of_lyapunov hs hP))

end Field

end Matrix

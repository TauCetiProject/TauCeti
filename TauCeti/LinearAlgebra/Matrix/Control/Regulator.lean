/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Control.DiscreteTime
public import TauCeti.LinearAlgebra.Matrix.Control.Riccati
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.PosDef.Basic
import TauCeti.LinearAlgebra.Matrix.Symmetric

/-!
# The finite-horizon linear-quadratic regulator

A controller steers the time-varying discrete-time system `x (k + 1) = A k x k + B k u k`, with
real `n × n` and `n × m` matrices, and pays at each time `k < N` the stage cost
`x kᵀ Q k x k + u kᵀ R k u k`, plus the terminal cost `x Nᵀ S x N`. The cost-to-go matrices
`P k` are defined backwards from `P N = S` by the control Riccati map

  `P k = A kᵀ P (k+1) A k - A kᵀ P (k+1) B k (R k + B kᵀ P (k+1) B k)⁻¹ B kᵀ P (k+1) A k + Q k`,

which is the Riccati map `Matrix.riccatiMap` of the Kalman filter applied to the transposed pair
`(A kᵀ, B kᵀ)`. The regulator gain of a cost-to-go matrix `P` is
`Matrix.lqrGain A B R P = -(R + Bᵀ P B)⁻¹ Bᵀ P A`.

The theorem of this file is that, when `S` and the `Q k` are symmetric and every
`M k = R k + B kᵀ P (k+1) B k` is positive definite, the least cost from `x₀` is `x₀ᵀ P 0 x₀`, and
it is attained exactly by the state feedback `u k = lqrGain (A k) (B k) (R k) (P (k+1)) x k`. No
sign condition on `Q`, `R` or `S` is needed. The proof completes the square: for one step,

  `(A x + B v)ᵀ P (A x + B v) + xᵀ Q x + vᵀ R v = xᵀ P' x + (v - K x)ᵀ M (v - K x)`,

where `P'` is the control Riccati map of `P`, `K` its gain and `M = R + Bᵀ P B`
(`Matrix.dotProduct_mulVec_add_eq_riccatiMap_add`); summed over the horizon this telescopes to
`lqCost_eq_add_sum`.

## Main definitions

* `TauCeti.ltvState A B x₀ u k`: the state at time `k` of the time-varying system.
* `TauCeti.lqCost A B Q R S N x₀ u`: the cost over the horizon `N`.
* `TauCeti.valueMatrix A B Q R S N k`: the cost-to-go matrix at time `k`.
* `Matrix.lqrGain A B R P`: the regulator gain of a cost-to-go matrix `P`.

## Main results

* `Matrix.dotProduct_mulVec_add_eq_riccatiMap_add`: the completion of the square for one step.
* `TauCeti.lqCost_eq_add_sum`: the cost is `x₀ᵀ P 0 x₀` plus a sum of squares weighted by the
  `M k`.
* `TauCeti.isLeast_lqCost`: the least cost is `x₀ᵀ P 0 x₀`.
* `TauCeti.lqCost_eq_iff`: an input attains it exactly when it is the regulator feedback.
* `TauCeti.posSemidef_valueMatrix` and `TauCeti.posDef_add_transpose_mul_valueMatrix_mul`: for
  positive semidefinite weights the cost-to-go matrices are positive semidefinite, and for
  positive definite input weights the matrices `M k` are positive definite.
* `TauCeti.valueMatrix_const`: for constant coefficients the cost-to-go matrices are iterates of
  the control Riccati map.

## References

* Brian D. O. Anderson and John B. Moore, *Optimal Control: Linear Quadratic Methods*,
  Prentice-Hall, 1989: §2.4, equations (2.4-11) to (2.4-14), the finite-time regulator for
  time-varying coefficients.
* Eduardo D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*,
  second edition, Springer, 1998: Exercise 8.2.7.
* Rudolf E. Kalman introduced the linear-quadratic regulator and its duality with filtering.
-/

public section

noncomputable section

open Finset

/-! ### The regulator gain and one step of the recursion -/

namespace Matrix

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]

/-- The regulator gain `-(R + Bᵀ P B)⁻¹ Bᵀ P A` of a cost-to-go matrix `P`, for the system
`x ↦ A x + B u` with input weight `R`. It is the feedback `u = K x` at which the square in
`Matrix.dotProduct_mulVec_add_eq_riccatiMap_add` vanishes. -/
def lqrGain (A : Matrix n n ℝ) (B : Matrix n m ℝ) (R : Matrix m m ℝ) (P : Matrix n n ℝ) :
    Matrix m n ℝ :=
  -((R + Bᵀ * P * B)⁻¹ * Bᵀ * P * A)

variable {A Q P : Matrix n n ℝ} {B : Matrix n m ℝ} {R : Matrix m m ℝ}

theorem lqrGain_def : lqrGain A B R P = -((R + Bᵀ * P * B)⁻¹ * Bᵀ * P * A) := (rfl)

/-- When `M = R + Bᵀ P B` is invertible, the gain solves `M K = -Bᵀ P A`. -/
theorem mul_lqrGain (hM : IsUnit (R + Bᵀ * P * B)) :
    (R + Bᵀ * P * B) * lqrGain A B R P = -(Bᵀ * P * A) := by
  rw [lqrGain_def, Matrix.mul_neg, Matrix.mul_assoc _ Bᵀ P, Matrix.mul_assoc _ (Bᵀ * P) A,
    mul_nonsing_inv_cancel_left _ _ ((isUnit_iff_isUnit_det _).mp hM), Matrix.mul_assoc]

/-- For symmetric `P` and `R` the regulator gain is the transposed Kalman gain of the dual
problem followed by `A`: `lqrGain A B R P = -(kalmanGain Bᵀ R P)ᵀ A`. -/
theorem lqrGain_eq_neg_transpose_kalmanGain_mul (hP : P.IsSymm) (hR : R.IsSymm) :
    lqrGain A B R P = -((kalmanGain Bᵀ R P)ᵀ * A) := by
  have hM : (Bᵀ * P * B + R)ᵀ = R + Bᵀ * P * B := by
    rw [transpose_add, transpose_mul, transpose_mul, transpose_transpose, hP.eq, hR.eq, add_comm,
      Matrix.mul_assoc]
  rw [lqrGain_def, kalmanGain_def, innovationCov_def, transpose_transpose, transpose_mul,
    transpose_mul, transpose_nonsing_inv, hM, hP.eq, Matrix.mul_assoc _ Bᵀ P]

/-- The control Riccati map in terms of the regulator gain:
`riccatiMap Aᵀ Bᵀ Q R P = Aᵀ P A + Aᵀ P B (lqrGain A B R P) + Q`. -/
theorem riccatiMap_transpose_eq :
    riccatiMap Aᵀ Bᵀ Q R P = Aᵀ * P * A + Aᵀ * P * B * lqrGain A B R P + Q := by
  rw [riccatiMap_def, timeUpdate_def, measurementUpdate_def, kalmanGain_def, innovationCov_def,
    lqrGain_def, transpose_transpose, transpose_transpose, add_comm (Bᵀ * P * B) R]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_neg, Matrix.mul_assoc]
  abel

/-- **Completion of the square.** If `P` and `R` are symmetric and `M = R + Bᵀ P B` is
invertible, then for every state `x` and input `v` the stage cost plus the cost-to-go after one
step of `x ↦ A x + B v` is the cost-to-go `xᵀ P' x` of the control Riccati map `P'` of `P` plus
`(v - K x)ᵀ M (v - K x)`, where `K` is the regulator gain of `P`. -/
theorem dotProduct_mulVec_add_eq_riccatiMap_add (hP : P.IsSymm) (hR : R.IsSymm)
    (hM : IsUnit (R + Bᵀ * P * B)) (x : n → ℝ) (v : m → ℝ) :
    (A *ᵥ x + B *ᵥ v) ⬝ᵥ P *ᵥ (A *ᵥ x + B *ᵥ v) + (x ⬝ᵥ Q *ᵥ x + v ⬝ᵥ R *ᵥ v) =
      x ⬝ᵥ riccatiMap Aᵀ Bᵀ Q R P *ᵥ x +
        (v - lqrGain A B R P *ᵥ x) ⬝ᵥ (R + Bᵀ * P * B) *ᵥ (v - lqrGain A B R P *ᵥ x) := by
  set K := lqrGain A B R P
  set M := R + Bᵀ * P * B with hMdef
  have hMs : M.IsSymm := hR.add (by simpa using hP.mul_mul_transpose Bᵀ)
  -- Every term is a value of the bilinear form `(a, b) ↦ aᵀ P b` at `A x`, `B v` and `B K x`.
  have h1 : x ⬝ᵥ riccatiMap Aᵀ Bᵀ Q R P *ᵥ x = (A *ᵥ x) ⬝ᵥ P *ᵥ (A *ᵥ x) +
      (A *ᵥ x) ⬝ᵥ P *ᵥ (B *ᵥ (K *ᵥ x)) + x ⬝ᵥ Q *ᵥ x := by
    rw [riccatiMap_transpose_eq, add_mulVec, add_mulVec, dotProduct_add, dotProduct_add,
      dotProduct_transpose_mul_mul_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec,
      dotProduct_mulVec x Aᵀ, vecMul_transpose]
  have h2 : v ⬝ᵥ M *ᵥ v = v ⬝ᵥ R *ᵥ v + (B *ᵥ v) ⬝ᵥ P *ᵥ (B *ᵥ v) := by
    rw [hMdef, add_mulVec, dotProduct_add, dotProduct_transpose_mul_mul_mulVec]
  have hBPA : ∀ w : m → ℝ, w ⬝ᵥ M *ᵥ (K *ᵥ x) = -((B *ᵥ w) ⬝ᵥ P *ᵥ (A *ᵥ x)) := fun w => by
    rw [mulVec_mulVec, mul_lqrGain hM, neg_mulVec, dotProduct_neg, ← mulVec_mulVec,
      ← mulVec_mulVec, dotProduct_mulVec w, vecMul_transpose]
  rw [hP.add_dotProduct_mulVec_add, hMs.sub_dotProduct_mulVec_sub, h1, h2, hBPA, hBPA,
    hP.dotProduct_mulVec_comm (x := B *ᵥ v) (y := A *ᵥ x),
    hP.dotProduct_mulVec_comm (x := B *ᵥ (K *ᵥ x)) (y := A *ᵥ x)]
  ring

end Matrix

/-! ### The system, the cost and the cost-to-go matrices -/

open Matrix

namespace TauCeti

variable {n m : Type*} [Fintype n] [Fintype m]

/-- The state at time `k` of the time-varying discrete-time system
`x (k + 1) = A k x k + B k u k` with initial state `x₀` and input sequence `u`. -/
def ltvState (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ) (x₀ : n → ℝ) (u : ℕ → m → ℝ) :
    ℕ → n → ℝ
  | 0 => x₀
  | k + 1 => A k *ᵥ ltvState A B x₀ u k + B k *ᵥ u k

section State

variable {A : ℕ → Matrix n n ℝ} {B : ℕ → Matrix n m ℝ} {x₀ : n → ℝ} {u : ℕ → m → ℝ}

@[simp]
theorem ltvState_zero : ltvState A B x₀ u 0 = x₀ := by
  simp [ltvState]

@[simp]
theorem ltvState_succ (k : ℕ) :
    ltvState A B x₀ u (k + 1) = A k *ᵥ ltvState A B x₀ u k + B k *ᵥ u k := by
  simp [ltvState]

/-- For constant coefficients the state is that of the time-invariant system. -/
theorem ltvState_const (A : Matrix n n ℝ) (B : Matrix n m ℝ) (x₀ : n → ℝ)
    (u : ℕ → m → ℝ) : ltvState (fun _ => A) (fun _ => B) x₀ u = discreteState A B x₀ u := by
  funext k
  induction k with
  | zero => simp
  | succ k ih => simp [ih]

/-- Every sequence of feedback gains is realized by an input sequence: for gains
`K : ℕ → Matrix m n ℝ` some input `u` satisfies `u k = K k x k` at every time `k`, where `x` is
the state driven by `u`. -/
theorem exists_forall_eq_mulVec_ltvState (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (K : ℕ → Matrix m n ℝ) (x₀ : n → ℝ) :
    ∃ u : ℕ → m → ℝ, ∀ k, u k = K k *ᵥ ltvState A B x₀ u k := by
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

end State

/-- The cost over the horizon `N` of the input sequence `u` from the initial state `x₀`: the
stage costs `x kᵀ Q k x k + u kᵀ R k u k` for `k < N` plus the terminal cost `x Nᵀ S x N`, along
the state `x = ltvState A B x₀ u`. -/
def lqCost (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ) (Q : ℕ → Matrix n n ℝ)
    (R : ℕ → Matrix m m ℝ) (S : Matrix n n ℝ) (N : ℕ) (x₀ : n → ℝ) (u : ℕ → m → ℝ) : ℝ :=
  (∑ k ∈ range N,
      (ltvState A B x₀ u k ⬝ᵥ Q k *ᵥ ltvState A B x₀ u k + u k ⬝ᵥ R k *ᵥ u k)) +
    ltvState A B x₀ u N ⬝ᵥ S *ᵥ ltvState A B x₀ u N

section Cost

variable {A : ℕ → Matrix n n ℝ} {B : ℕ → Matrix n m ℝ} {Q : ℕ → Matrix n n ℝ}
  {R : ℕ → Matrix m m ℝ} {S : Matrix n n ℝ} {N : ℕ} {x₀ : n → ℝ} {u : ℕ → m → ℝ}

theorem lqCost_def : lqCost A B Q R S N x₀ u =
    (∑ k ∈ range N,
      (ltvState A B x₀ u k ⬝ᵥ Q k *ᵥ ltvState A B x₀ u k + u k ⬝ᵥ R k *ᵥ u k)) +
    ltvState A B x₀ u N ⬝ᵥ S *ᵥ ltvState A B x₀ u N := (rfl)

/-- Over the horizon `0` only the terminal cost remains. -/
@[simp]
theorem lqCost_zero : lqCost A B Q R S 0 x₀ u = x₀ ⬝ᵥ S *ᵥ x₀ := by
  simp [lqCost_def]

end Cost

variable [DecidableEq m]

/-- The cost-to-go matrices of the Riccati recursion: `valueMatrix A B Q R S N k` is `S` for
`N ≤ k`, and for `k < N` it is the control Riccati map of `(A k, B k, Q k, R k)` applied to the
matrix at time `k + 1`. -/
def valueMatrix (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ) (Q : ℕ → Matrix n n ℝ)
    (R : ℕ → Matrix m m ℝ) (S : Matrix n n ℝ) (N k : ℕ) : Matrix n n ℝ :=
  if k < N then riccatiMap (A k)ᵀ (B k)ᵀ (Q k) (R k) (valueMatrix A B Q R S N (k + 1)) else S
termination_by N - k

section ValueMatrix

variable {A : ℕ → Matrix n n ℝ} {B : ℕ → Matrix n m ℝ} {Q : ℕ → Matrix n n ℝ}
  {R : ℕ → Matrix m m ℝ} {S : Matrix n n ℝ} {N k : ℕ}

theorem valueMatrix_of_le (h : N ≤ k) : valueMatrix A B Q R S N k = S := by
  rw [valueMatrix]
  simp [Nat.not_lt.2 h]

theorem valueMatrix_of_lt (h : k < N) :
    valueMatrix A B Q R S N k =
      riccatiMap (A k)ᵀ (B k)ᵀ (Q k) (R k) (valueMatrix A B Q R S N (k + 1)) := by
  rw [valueMatrix]
  simp [h]

@[simp]
theorem valueMatrix_self : valueMatrix A B Q R S N N = S :=
  valueMatrix_of_le le_rfl

/-- A property of matrices that holds at `S` and is preserved by the control Riccati maps at the
times `k < N` holds for every cost-to-go matrix. -/
private theorem valueMatrix_induction {p : Matrix n n ℝ → Prop} (hS : p S)
    (hstep : ∀ k < N, ∀ P, p P → p (riccatiMap (A k)ᵀ (B k)ᵀ (Q k) (R k) P)) (k : ℕ) :
    p (valueMatrix A B Q R S N k) := by
  obtain ⟨j, hj⟩ : ∃ j, N - k = j := ⟨_, rfl⟩
  induction j generalizing k with
  | zero => rwa [valueMatrix_of_le (by omega)]
  | succ j ih =>
    rw [valueMatrix_of_lt (by omega)]
    exact hstep k (by omega) _ (ih (k + 1) (by omega))

/-- If `S` and every `Q k` and `R k` with `k < N` are symmetric, so is every cost-to-go
matrix. -/
theorem isSymm_valueMatrix (hS : S.IsSymm) (hQ : ∀ k < N, (Q k).IsSymm)
    (hR : ∀ k < N, (R k).IsSymm) (k : ℕ) : (valueMatrix A B Q R S N k).IsSymm :=
  valueMatrix_induction hS (fun k hk _ hP => hP.riccatiMap (hQ k hk) (hR k hk) _ _) k

/-- If `S` and every `Q k` and `R k` with `k < N` are positive semidefinite, so is every
cost-to-go matrix. -/
theorem posSemidef_valueMatrix (hS : S.PosSemidef) (hQ : ∀ k < N, (Q k).PosSemidef)
    (hR : ∀ k < N, (R k).PosSemidef) (k : ℕ) : (valueMatrix A B Q R S N k).PosSemidef :=
  valueMatrix_induction hS (fun k hk _ hP => hP.riccatiMap (hQ k hk) (hR k hk) _ _) k

/-- If `S` and every `Q k` with `k < N` are positive semidefinite and every `R k` with `k < N` is
positive definite, then every `R k + B kᵀ P (k+1) B k` with `k < N` is positive definite. -/
theorem posDef_add_transpose_mul_valueMatrix_mul (hS : S.PosSemidef)
    (hQ : ∀ k < N, (Q k).PosSemidef) (hR : ∀ k < N, (R k).PosDef) (hk : k < N) :
    (R k + (B k)ᵀ * valueMatrix A B Q R S N (k + 1) * B k).PosDef := by
  have hP : (valueMatrix A B Q R S N (k + 1)).PosSemidef :=
    posSemidef_valueMatrix hS hQ (fun k hk => (hR k hk).posSemidef) (k + 1)
  exact (hR k hk).add_posSemidef (by simpa using hP.mul_mul_transpose_same (B k)ᵀ)

/-- For constant coefficients the cost-to-go matrix at time `k` is the `(N - k)`-th iterate of the
control Riccati map applied to `S`. -/
theorem valueMatrix_const (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (S : Matrix n n ℝ) (N k : ℕ) :
    valueMatrix (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) S N k =
      (riccatiMap Aᵀ Bᵀ Q R)^[N - k] S := by
  obtain ⟨j, hj⟩ : ∃ j, N - k = j := ⟨_, rfl⟩
  induction j generalizing k with
  | zero => rw [valueMatrix_of_le (by omega), hj, Function.iterate_zero_apply]
  | succ j ih =>
    rw [valueMatrix_of_lt (by omega), ih (k + 1) (by omega), hj, Function.iterate_succ_apply',
      show N - (k + 1) = j by omega]

end ValueMatrix

/-! ### The optimal cost and the optimal inputs -/

section Regulator

variable {A : ℕ → Matrix n n ℝ} {B : ℕ → Matrix n m ℝ} {Q : ℕ → Matrix n n ℝ}
  {R : ℕ → Matrix m m ℝ} {S : Matrix n n ℝ} {N : ℕ}

/-- **The cost as a sum of squares.** If `S` and every `Q k` and `R k` with `k < N` are symmetric
and every `M k = R k + B kᵀ P (k+1) B k` with `k < N` is invertible, the cost of every input `u`
is `x₀ᵀ P 0 x₀` plus the sum over `k < N` of `(u k - K k x k)ᵀ M k (u k - K k x k)`, where
`K k = lqrGain (A k) (B k) (R k) (P (k+1))` and `x` is the state driven by `u`. -/
theorem lqCost_eq_add_sum (hS : S.IsSymm) (hQ : ∀ k < N, (Q k).IsSymm)
    (hR : ∀ k < N, (R k).IsSymm)
    (hM : ∀ k < N, IsUnit (R k + (B k)ᵀ * valueMatrix A B Q R S N (k + 1) * B k))
    (x₀ : n → ℝ) (u : ℕ → m → ℝ) :
    lqCost A B Q R S N x₀ u = x₀ ⬝ᵥ valueMatrix A B Q R S N 0 *ᵥ x₀ +
      ∑ k ∈ range N,
        (u k - lqrGain (A k) (B k) (R k) (valueMatrix A B Q R S N (k + 1)) *ᵥ
            ltvState A B x₀ u k) ⬝ᵥ
          (R k + (B k)ᵀ * valueMatrix A B Q R S N (k + 1) * B k) *ᵥ
            (u k - lqrGain (A k) (B k) (R k) (valueMatrix A B Q R S N (k + 1)) *ᵥ
              ltvState A B x₀ u k) := by
  set x := ltvState A B x₀ u
  set P := valueMatrix A B Q R S N
  -- One step of the completion of the square, with `P (k+1)` in place of `P`.
  have hstep : ∀ k ∈ range N, x k ⬝ᵥ Q k *ᵥ x k + u k ⬝ᵥ R k *ᵥ u k =
      (x k ⬝ᵥ P k *ᵥ x k - x (k + 1) ⬝ᵥ P (k + 1) *ᵥ x (k + 1)) +
        (u k - lqrGain (A k) (B k) (R k) (P (k + 1)) *ᵥ x k) ⬝ᵥ
          (R k + (B k)ᵀ * P (k + 1) * B k) *ᵥ
            (u k - lqrGain (A k) (B k) (R k) (P (k + 1)) *ᵥ x k) := by
    intro k hk
    have hk := mem_range.1 hk
    have h := dotProduct_mulVec_add_eq_riccatiMap_add (A := A k) (Q := Q k)
      (isSymm_valueMatrix hS hQ hR (k + 1)) (hR k hk) (hM k hk) (x k) (u k)
    rw [← valueMatrix_of_lt hk] at h
    simp only [x, ltvState_succ, P] at h ⊢
    linarith
  rw [lqCost_def, sum_congr rfl hstep, sum_add_distrib, sum_range_sub' (fun k => x k ⬝ᵥ P k *ᵥ x k)]
  simp only [x, P, valueMatrix_self, ltvState_zero]
  ring

/-- If `S` and every `Q k` and `R k + B kᵀ P (k+1) B k` with `k < N` are symmetric, then every
`R k` with `k < N` is symmetric: by backward induction, `P (k+1)` is symmetric, hence so are
`B kᵀ P (k+1) B k` and `R k`, and then `P k`. -/
private theorem isSymm_of_isSymm_add (hS : S.IsSymm) (hQ : ∀ k < N, (Q k).IsSymm)
    (hM : ∀ k < N, (R k + (B k)ᵀ * valueMatrix A B Q R S N (k + 1) * B k).IsSymm) :
    ∀ k < N, (R k).IsSymm := by
  have hP : ∀ k, (valueMatrix A B Q R S N k).IsSymm ∧ (k < N → (R k).IsSymm) := by
    intro k
    obtain ⟨j, hj⟩ : ∃ j, N - k = j := ⟨_, rfl⟩
    induction j generalizing k with
    | zero => exact ⟨by rwa [valueMatrix_of_le (by omega)], fun hk => by omega⟩
    | succ j ih =>
      have hk : k < N := by omega
      have hRk : (R k).IsSymm := by
        simpa using (hM k hk).sub ((ih (k + 1) (by omega)).1.mul_mul_transpose (B k)ᵀ)
      refine ⟨?_, fun _ => hRk⟩
      rw [valueMatrix_of_lt hk]
      exact (ih (k + 1) (by omega)).1.riccatiMap (hQ k hk) hRk _ _
  exact fun k hk => (hP k).2 hk

/-- Under the hypotheses of the regulator theorem the cost of an input is `x₀ᵀ P 0 x₀` plus a sum
of terms `(u k - K k x k)ᵀ M k (u k - K k x k)`, each nonnegative and vanishing exactly when
`u k = K k x k`. -/
private theorem lqCost_eq_add_sum_of_posDef (hS : S.IsHermitian)
    (hQ : ∀ k < N, (Q k).IsHermitian)
    (hM : ∀ k < N, (R k + (B k)ᵀ * valueMatrix A B Q R S N (k + 1) * B k).PosDef)
    (x₀ : n → ℝ) (u : ℕ → m → ℝ) :
    lqCost A B Q R S N x₀ u = x₀ ⬝ᵥ valueMatrix A B Q R S N 0 *ᵥ x₀ +
      ∑ k ∈ range N,
        (u k - lqrGain (A k) (B k) (R k) (valueMatrix A B Q R S N (k + 1)) *ᵥ
            ltvState A B x₀ u k) ⬝ᵥ
          (R k + (B k)ᵀ * valueMatrix A B Q R S N (k + 1) * B k) *ᵥ
            (u k - lqrGain (A k) (B k) (R k) (valueMatrix A B Q R S N (k + 1)) *ᵥ
              ltvState A B x₀ u k) :=
  have hQ' := fun k hk => (hQ k hk).isSymm
  lqCost_eq_add_sum hS.isSymm hQ'
    (isSymm_of_isSymm_add hS.isSymm hQ' fun k hk => (hM k hk).isHermitian.isSymm)
    (fun k hk => (hM k hk).isUnit) x₀ u

omit [DecidableEq m] in
/-- The quadratic form of a positive definite real matrix vanishes only at `0`. -/
private theorem dotProduct_mulVec_eq_zero_iff {M : Matrix m m ℝ} (hM : M.PosDef) (w : m → ℝ) :
    w ⬝ᵥ M *ᵥ w = 0 ↔ w = 0 := by
  refine ⟨fun h => by_contra fun hw => ?_, fun h => by simp [h]⟩
  simpa only [star_trivial, h, lt_self_iff_false] using hM.dotProduct_mulVec_pos hw

/-- **The finite-horizon regulator: an input is optimal exactly when it is the regulator
feedback.** If `S` and every `Q k` with `k < N` are symmetric and every
`R k + B kᵀ P (k+1) B k` with `k < N` is positive definite, an input sequence `u` attains the cost
`x₀ᵀ P 0 x₀` exactly when `u k = K k x k` for every `k < N`, where
`K k = lqrGain (A k) (B k) (R k) (P (k+1))` and `x` is the state driven by `u`. -/
theorem lqCost_eq_iff (hS : S.IsHermitian) (hQ : ∀ k < N, (Q k).IsHermitian)
    (hM : ∀ k < N, (R k + (B k)ᵀ * valueMatrix A B Q R S N (k + 1) * B k).PosDef)
    (x₀ : n → ℝ) (u : ℕ → m → ℝ) :
    lqCost A B Q R S N x₀ u = x₀ ⬝ᵥ valueMatrix A B Q R S N 0 *ᵥ x₀ ↔
      ∀ k < N, u k = lqrGain (A k) (B k) (R k) (valueMatrix A B Q R S N (k + 1)) *ᵥ
        ltvState A B x₀ u k := by
  rw [lqCost_eq_add_sum_of_posDef hS hQ hM, add_eq_left,
    sum_eq_zero_iff_of_nonneg fun k hk => by
      simpa only [star_trivial] using (hM k (mem_range.1 hk)).posSemidef.dotProduct_mulVec_nonneg _]
  simp only [mem_range]
  exact forall₂_congr fun k hk => (dotProduct_mulVec_eq_zero_iff (hM k hk) _).trans sub_eq_zero

/-- **The finite-horizon regulator: the least cost.** If `S` and every `Q k` with `k < N` are
symmetric and every `R k + B kᵀ P (k+1) B k` with `k < N` is positive definite, the least cost
from `x₀` over all input sequences is `x₀ᵀ P 0 x₀`, where `P` is the cost-to-go matrix. The
weights `Q`, `R` and `S` need not be positive semidefinite. -/
theorem isLeast_lqCost (hS : S.IsHermitian) (hQ : ∀ k < N, (Q k).IsHermitian)
    (hM : ∀ k < N, (R k + (B k)ᵀ * valueMatrix A B Q R S N (k + 1) * B k).PosDef)
    (x₀ : n → ℝ) :
    IsLeast (Set.range (lqCost A B Q R S N x₀)) (x₀ ⬝ᵥ valueMatrix A B Q R S N 0 *ᵥ x₀) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨u, hu⟩ := exists_forall_eq_mulVec_ltvState A B
      (fun k => lqrGain (A k) (B k) (R k) (valueMatrix A B Q R S N (k + 1))) x₀
    exact ⟨u, (lqCost_eq_iff hS hQ hM x₀ u).2 fun k _ => hu k⟩
  · rintro _ ⟨u, rfl⟩
    rw [lqCost_eq_add_sum_of_posDef hS hQ hM]
    exact le_add_of_nonneg_right (sum_nonneg fun k hk => by
      simpa only [star_trivial] using (hM k (mem_range.1 hk)).posSemidef.dotProduct_mulVec_nonneg _)

end Regulator

end TauCeti

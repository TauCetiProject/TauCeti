/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Control.Observability

/-!
# Realizations of a Markov sequence that satisfies a recursion

A triple `(A, B, C)` of matrices *realizes* a sequence `M : ℕ → Matrix p m R` of Markov
parameters when `C * A ^ k * B = M k` for every `k : ℕ`. The sequence satisfies a *recursion* of
order `d` with coefficients `α : Fin d → R` when `M (k + d) = ∑ j, α j • M (k + j)` for every
`k`.

A recursion of order `d` gives two explicit realizations. The *observability form* has the
state type `Fin d × p`: its state matrix shifts block `i + 1` to block `i` and has the last
block row `(α 0 • 1, ..., α (d - 1) • 1)`, its input matrix has the blocks `M 0, ..., M (d - 1)`,
and its output matrix selects block `0`. This realization is observable. The transpose of the
observability form of the transposed sequence `k ↦ (M k)ᵀ` has the state type `Fin d × m`; it
realizes `M` and is controllable. The proofs work over a commutative semiring.

## Main definitions

* `Matrix.IsRealization M A B C`: the triple `(A, B, C)` realizes `M`.
* `Matrix.IsRecursion M d α`: `M` satisfies the recursion of order `d` with coefficients `α`.
* `Matrix.observabilityFormState`, `Matrix.observabilityFormInput`,
  `Matrix.observabilityFormOutput`: the state, input and output matrices of the observability
  form.

## Main results

* `Matrix.observabilityFormState_pow_mul_observabilityFormInput_apply`: block `i` of `A ^ k * B`
  is `M (k + i)`.
* `Matrix.isRealization_observabilityForm` and `Matrix.isObservable_observabilityForm`: the
  observability form realizes `M` and is observable.
* `Matrix.isRealization_transpose_observabilityForm` and
  `Matrix.isControllable_transpose_observabilityForm`: the controllability form realizes `M` and
  is controllable.
* `Matrix.exists_isRealization_of_isRecursion`: a recursion of order `d` gives a controllable
  realization with the state type `Fin d × m` and an observable realization with the state type
  `Fin d × p`.

## References

* Eduardo D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*,
  second edition, Texts in Applied Mathematics 6, Springer, 1998: Lemma 6.6.4 and Remark 6.6.5
  (pp. 292-293).
-/

public section

namespace Matrix

variable {R : Type*} {m p : Type*}

section Semiring

variable [Semiring R]

/-- The triple `(A, B, C)` realizes the Markov sequence `M`: `C * A ^ k * B = M k` for every
`k : ℕ`. -/
def IsRealization {n : Type*} [Fintype n] [DecidableEq n] (M : ℕ → Matrix p m R)
    (A : Matrix n n R) (B : Matrix n m R) (C : Matrix p n R) : Prop :=
  ∀ k : ℕ, C * A ^ k * B = M k

/-- The definition of `Matrix.IsRealization` as an `iff`. -/
theorem isRealization_iff {n : Type*} [Fintype n] [DecidableEq n] {M : ℕ → Matrix p m R}
    {A : Matrix n n R} {B : Matrix n m R} {C : Matrix p n R} :
    IsRealization M A B C ↔ ∀ k : ℕ, C * A ^ k * B = M k :=
  Iff.rfl

/-- `M` satisfies the recursion of order `d` with coefficients `α`:
`M (k + d) = ∑ j, α j • M (k + j)` for every `k : ℕ`. Entrywise this is
`LinearRecurrence.IsSolution` for the recurrence `⟨d, α⟩`; the matrix form shares the
coefficients between all entries. -/
def IsRecursion (M : ℕ → Matrix p m R) (d : ℕ) (α : Fin d → R) : Prop :=
  ∀ k : ℕ, M (k + d) = ∑ j : Fin d, α j • M (k + j)

/-- The definition of `Matrix.IsRecursion` as an `iff`. -/
theorem isRecursion_iff {M : ℕ → Matrix p m R} {d : ℕ} {α : Fin d → R} :
    IsRecursion M d α ↔ ∀ k : ℕ, M (k + d) = ∑ j : Fin d, α j • M (k + j) :=
  Iff.rfl

/-- A recursion of order `0` forces the sequence to be `0`. -/
theorem IsRecursion.eq_zero {M : ℕ → Matrix p m R} {α : Fin 0 → R} (h : IsRecursion M 0 α)
    (k : ℕ) : M k = 0 :=
  (h k).trans (Fin.sum_univ_zero _)

/-- The transposed sequence satisfies the same recursion. -/
theorem IsRecursion.transpose {M : ℕ → Matrix p m R} {d : ℕ} {α : Fin d → R}
    (h : IsRecursion M d α) : IsRecursion (fun k => (M k)ᵀ) d α := fun k => by
  simp only [h k, transpose_sum, transpose_smul]

/-- The state matrix of the observability form, with the state type `Fin d × p`. Its block
`(i, i + 1)` is the identity for `i + 1 < d`, its last block row is
`(α 0 • 1, ..., α (d - 1) • 1)`, and all other blocks are `0`.

Over a commutative ring it is the Kronecker product of the transpose of the companion matrix of
the polynomial `X ^ d - ∑ j, C (α j) * X ^ j` with the identity of `p`. The entries are defined
directly, so that the definition works over a semiring with the index `Fin d × p`. -/
def observabilityFormState (p : Type*) [DecidableEq p] {d : ℕ} (α : Fin d → R) :
    Matrix (Fin d × p) (Fin d × p) R :=
  of fun x y => if (x.1 : ℕ) + 1 = d then (if x.2 = y.2 then α y.1 else 0)
    else if (y.1 : ℕ) = x.1 + 1 then (if x.2 = y.2 then 1 else 0) else 0

/-- The entries of the state matrix of the observability form. -/
@[simp]
theorem observabilityFormState_apply [DecidableEq p] {d : ℕ} (α : Fin d → R) (i j : Fin d)
    (a b : p) :
    observabilityFormState p α (i, a) (j, b) =
      if (i : ℕ) + 1 = d then (if a = b then α j else 0)
      else if (j : ℕ) = i + 1 then (if a = b then 1 else 0) else 0 :=
  (rfl)

/-- The input matrix of the observability form: its block `i` is `M i`. -/
def observabilityFormInput (M : ℕ → Matrix p m R) (d : ℕ) : Matrix (Fin d × p) m R :=
  of fun x c => M (x.1 : ℕ) x.2 c

omit [Semiring R] in
/-- The entries of the input matrix of the observability form. -/
@[simp]
theorem observabilityFormInput_apply (M : ℕ → Matrix p m R) {d : ℕ} (i : Fin d) (a : p)
    (c : m) : observabilityFormInput M d (i, a) c = M i a c :=
  (rfl)

/-- The output matrix of the observability form: it selects block `0`. -/
def observabilityFormOutput (p : Type*) [DecidableEq p] (d : ℕ) : Matrix p (Fin d × p) R :=
  of fun a y => if (y.1 : ℕ) = 0 then (if a = y.2 then 1 else 0) else 0

/-- The entries of the output matrix of the observability form. -/
@[simp]
theorem observabilityFormOutput_apply [DecidableEq p] {d : ℕ} (a : p) (j : Fin d) (b : p) :
    observabilityFormOutput (R := R) p d a (j, b) =
      if (j : ℕ) = 0 then (if a = b then 1 else 0) else 0 :=
  (rfl)

variable [Fintype p] [DecidableEq p] {d : ℕ}

/-- The state matrix of the observability form moves block `i + 1` of a state to block `i`,
for `i + 1 < d`. -/
theorem observabilityFormState_mulVec_apply_of_val_eq_add_one (α : Fin d → R)
    (x : Fin d × p → R) {i j : Fin d} (h : (j : ℕ) = i + 1) (a : p) :
    (observabilityFormState p α *ᵥ x) (i, a) = x (j, a) := by
  have hi : (i : ℕ) + 1 ≠ d := by have := j.isLt; omega
  rw [mulVec, dotProduct, Fintype.sum_prod_type]
  simp only [observabilityFormState_apply, hi, ↓reduceIte, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_irrel, Finset.sum_ite_eq, Finset.mem_univ, Finset.sum_const_zero]
  rw [Fintype.sum_eq_single j fun j' hj' => ite_eq_right fun e => hj' (Fin.ext (e.trans h.symm))]
  exact ite_eq_left h

/-- The last block of the image of a state under the state matrix of the observability form
is `∑ j, α j • x_j`, where `x_j` is block `j` of the state. -/
theorem observabilityFormState_mulVec_apply_of_val_add_one_eq (α : Fin d → R)
    (x : Fin d × p → R) {i : Fin d} (h : (i : ℕ) + 1 = d) (a : p) :
    (observabilityFormState p α *ᵥ x) (i, a) = ∑ j, α j * x (j, a) := by
  rw [mulVec, dotProduct, Fintype.sum_prod_type]
  simp only [observabilityFormState_apply, h, ↓reduceIte, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ]

/-- The power `A ^ k` of the state matrix of the observability form moves block `i + k` of a
state to block `i`, for `i + k < d`. -/
theorem observabilityFormState_pow_mulVec_apply (α : Fin d → R) (x : Fin d × p → R) {k : ℕ}
    {i j : Fin d} (h : (j : ℕ) = i + k) (a : p) :
    (observabilityFormState p α ^ k *ᵥ x) (i, a) = x (j, a) := by
  induction k generalizing j x with
  | zero => rw [pow_zero, one_mulVec, Fin.ext (h.trans (add_zero _))]
  | succ k ih =>
    have hik : (i : ℕ) + k < d := by have := j.isLt; omega
    rw [pow_succ, ← mulVec_mulVec, ih (j := ⟨i + k, hik⟩) _ rfl,
      observabilityFormState_mulVec_apply_of_val_eq_add_one α x (i := ⟨i + k, hik⟩) (j := j)
        (by rw [Fin.val_mk, h, add_assoc])]

/-- The output matrix of the observability form selects block `0` of a state. -/
theorem observabilityFormOutput_mulVec_apply (x : Fin d × p → R) {j : Fin d}
    (h : (j : ℕ) = 0) (a : p) : (observabilityFormOutput p d *ᵥ x) a = x (j, a) := by
  rw [mulVec, dotProduct, Fintype.sum_prod_type]
  simp only [observabilityFormOutput_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_irrel, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const_zero]
  rw [Fintype.sum_eq_single j fun j' hj' => ite_eq_right fun e => hj' (Fin.ext (e.trans h.symm))]
  exact ite_eq_left h

/-- The free output `C * A ^ k` of the observability form selects block `k` of a state, for
`k < d`. -/
theorem observabilityFormOutput_mul_pow_mulVec_apply (α : Fin d → R) (x : Fin d × p → R)
    {j : Fin d} {k : ℕ} (h : (j : ℕ) = k) (a : p) :
    ((observabilityFormOutput p d * observabilityFormState p α ^ k) *ᵥ x) a = x (j, a) := by
  have hd : 0 < d := by have := j.isLt; omega
  rw [← mulVec_mulVec, observabilityFormOutput_mulVec_apply _ (j := ⟨0, hd⟩) rfl,
    observabilityFormState_pow_mulVec_apply α x (i := ⟨0, hd⟩) (j := j)
      (by rw [Fin.val_mk, zero_add, h])]

/-- Block `i` of `A ^ k * B` in the observability form of a recursive sequence `M` is
`M (k + i)`. -/
theorem observabilityFormState_pow_mul_observabilityFormInput_apply {M : ℕ → Matrix p m R}
    {α : Fin d → R} (h : IsRecursion M d α) (k : ℕ) (i : Fin d) (a : p) (c : m) :
    (observabilityFormState p α ^ k * observabilityFormInput M d) (i, a) c = M (k + i) a c := by
  induction k generalizing i with
  | zero => rw [pow_zero, Matrix.one_mul, zero_add, observabilityFormInput_apply]
  | succ k ih =>
    have hi := i.isLt
    rw [pow_succ', Matrix.mul_assoc, ← col_apply (observabilityFormState p α *
      (observabilityFormState p α ^ k * observabilityFormInput M d)) c (i, a),
      col_mul_eq_mulVec_col]
    rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hi) with hlt | heq
    · rw [observabilityFormState_mulVec_apply_of_val_eq_add_one α _ (j := ⟨i + 1, hlt⟩) rfl,
        col_apply, ih, Fin.val_mk, ← add_assoc, Nat.add_right_comm k 1]
    · have hk : k + 1 + (i : ℕ) = k + d := by omega
      simp only [observabilityFormState_mulVec_apply_of_val_add_one_eq α _ heq, col_apply, ih, hk,
        h k, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

/-- The observability form of a sequence `M` that satisfies a recursion of order `d` realizes
`M`. -/
theorem isRealization_observabilityForm {M : ℕ → Matrix p m R} {α : Fin d → R}
    (h : IsRecursion M d α) :
    IsRealization M (observabilityFormState p α) (observabilityFormInput M d)
      (observabilityFormOutput p d) := fun k => by
  ext a c
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [Matrix.mul_apply, Fintype.sum_empty, h.eq_zero k, Matrix.zero_apply]
  · rw [Matrix.mul_assoc, ← col_apply (observabilityFormOutput p d *
      (observabilityFormState p α ^ k * observabilityFormInput M d)) c a, col_mul_eq_mulVec_col,
      observabilityFormOutput_mulVec_apply _ (j := ⟨0, hd⟩) rfl, col_apply,
      observabilityFormState_pow_mul_observabilityFormInput_apply h, Fin.val_mk, add_zero]

end Semiring

section CommSemiring

variable [CommSemiring R]

/-- If `(A, B, C)` realizes `M`, then `(Aᵀ, Cᵀ, Bᵀ)` realizes the transposed sequence. -/
theorem IsRealization.transpose {n : Type*} [Fintype n] [DecidableEq n] {M : ℕ → Matrix p m R}
    {A : Matrix n n R} {B : Matrix n m R} {C : Matrix p n R} (h : IsRealization M A B C) :
    IsRealization (fun k => (M k)ᵀ) Aᵀ Cᵀ Bᵀ := fun k => by
  rw [← transpose_pow, ← transpose_mul, ← transpose_mul, ← Matrix.mul_assoc, h k]

variable {d : ℕ}

/-- The observability form is observable: the free output `C * A ^ k` selects block `k` of the
state, so a state with zero free output is zero. -/
theorem isObservable_observabilityForm [Fintype p] [DecidableEq p] (α : Fin d → R) :
    IsObservable (observabilityFormState p α) (observabilityFormOutput p d) := by
  rw [isObservable_iff_free_outputs_eq_zero]
  intro x hx
  ext ⟨j, a⟩
  rw [← observabilityFormOutput_mul_pow_mulVec_apply α x (j := j) rfl a]
  exact congrFun (hx j) a

/-- The controllability form `(Aᵀ, Cᵀ, Bᵀ)`, the transpose of the observability form of the
transposed sequence `k ↦ (M k)ᵀ`, realizes a sequence `M` that satisfies a recursion of
order `d`. -/
theorem isRealization_transpose_observabilityForm [Fintype m] [DecidableEq m]
    {M : ℕ → Matrix p m R} {α : Fin d → R} (h : IsRecursion M d α) :
    IsRealization M (observabilityFormState m α)ᵀ (observabilityFormOutput m d)ᵀ
      (observabilityFormInput (fun k => (M k)ᵀ) d)ᵀ := by
  simpa only [transpose_transpose] using (isRealization_observabilityForm h.transpose).transpose

/-- The controllability form is controllable: the column `a` of `(Aᵀ) ^ k * Cᵀ` is the unit
vector at `(k, a)`, for `k < d`. -/
theorem isControllable_transpose_observabilityForm [Fintype m] [DecidableEq m]
    (α : Fin d → R) :
    IsControllable (observabilityFormState m α)ᵀ (observabilityFormOutput m d)ᵀ := by
  rw [isControllable_iff, Submodule.eq_top_iff']
  intro x
  rw [pi_eq_sum_univ' x]
  refine Submodule.sum_mem _ fun y _ => Submodule.smul_mem _ _ ?_
  obtain ⟨k, a⟩ := y
  have key : ((observabilityFormState m α)ᵀ ^ (k : ℕ) * (observabilityFormOutput m d)ᵀ) *ᵥ
      Pi.single a 1 = Pi.single (k, a) 1 := by
    ext y
    rw [mulVec_single_one, col_apply, ← transpose_pow, ← transpose_mul, transpose_apply,
      ← col_apply (observabilityFormOutput m d * observabilityFormState m α ^ (k : ℕ)) y a,
      ← mulVec_single_one,
      observabilityFormOutput_mul_pow_mulVec_apply α _ (j := k) rfl, Pi.single_apply,
      Pi.single_apply]
    exact if_congr eq_comm rfl rfl
  rw [← key]
  exact pow_mul_mulVec_mem_reachableSubspace _ _

/-- **The controllability and observability forms.** A recursion of order `d` gives a
controllable realization with the state type `Fin d × m` and an observable realization with the
state type `Fin d × p`. -/
theorem exists_isRealization_of_isRecursion [Fintype m] [Fintype p] [DecidableEq m]
    [DecidableEq p] {M : ℕ → Matrix p m R} {α : Fin d → R} (h : IsRecursion M d α) :
    (∃ (A : Matrix (Fin d × m) (Fin d × m) R) (B : Matrix (Fin d × m) m R)
        (C : Matrix p (Fin d × m) R), IsRealization M A B C ∧ Matrix.IsControllable A B) ∧
      ∃ (A : Matrix (Fin d × p) (Fin d × p) R) (B : Matrix (Fin d × p) m R)
        (C : Matrix p (Fin d × p) R), IsRealization M A B C ∧ Matrix.IsObservable A C :=
  ⟨⟨_, _, _, isRealization_transpose_observabilityForm h,
      isControllable_transpose_observabilityForm α⟩,
    _, _, _, isRealization_observabilityForm h, isObservable_observabilityForm α⟩

/-- The sequence `k ↦ 2 ^ k` satisfies the recursion of order `1` with the coefficient `2`, so it
has an observable realization with a state space of dimension `1`. -/
example : ∃ (A : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℕ) (B : Matrix (Fin 1 × Fin 1) (Fin 1) ℕ)
    (C : Matrix (Fin 1) (Fin 1 × Fin 1) ℕ),
    IsRealization (fun k => of fun _ _ => 2 ^ k) A B C ∧ IsObservable A C :=
  (exists_isRealization_of_isRecursion (α := ![2]) fun k => by
    ext a b
    simp only [Fin.sum_univ_one, Matrix.smul_apply, of_apply, cons_val_zero, Fin.val_zero, add_zero,
      smul_eq_mul, pow_succ']).2

end CommSemiring

end Matrix

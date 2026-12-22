/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Optimization.Qubit.Mixer
import TauCeti.Analysis.Matrix.DotProduct
import TauCeti.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Basic

/-!
# Alternating states of the quantum approximate optimization algorithm

The quantum approximate optimization algorithm (QAOA) of Farhi, Goldstone and Gutmann prepares,
for a cost function `C : (ι → Bool) → ℝ` on the configurations of the qubits `ι`, the states
obtained from the uniform superposition `TauCeti.plusState ι` by alternating the phase operator
`exp (-i γ diagHam C)` with the mixing operator `exp (-i β mixer)`. Measuring such a state in the
computational basis gives a random configuration, and the algorithm maximizes the expected cost
over the angles.

A layer with angles `(γ, β)` is the unitary `TauCeti.qaoaLayer C (γ, β)`, the phase operator
followed by the mixing operator. A list `θ` of angle pairs describes the product
`TauCeti.qaoaUnitary C θ` of its layers, the head of the list acting first, and its length is the
depth. The alternating state `TauCeti.qaoaState C θ` is this product applied to the uniform
superposition, and `TauCeti.qaoaMean C D θ` is the expectation `∑ x, D x * ‖ψ x‖ ^ 2` of an
observable `D` in it, the expectation of the operator `diagHam D`.

Every layer is unitary, so every alternating state is a unit vector and its expectations are
averages of `D` with weights summing to `1`: they lie between the least and the greatest value of
`D`. The layer with both angles `0` is the identity, so padding a list with such layers changes
no alternating state, and the supremum of the expectations over the angles of depth `p` is
nondecreasing in `p`. Shifting an angle `β` by `π` multiplies the state by the sign `(-1) ^ n`
and leaves the expectations unchanged.

## Main definitions

* `TauCeti.qaoaLayer C (γ, β)`: the layer `exp (-i β mixer) * exp (-i γ diagHam C)`.
* `TauCeti.qaoaUnitary C θ`: the product of the layers of `θ`, the head acting first.
* `TauCeti.qaoaState C θ`: the alternating state of `θ`.
* `TauCeti.qaoaMean C D θ`: the expectation of `diagHam D` in the alternating state of `θ`.

## Main results

* `TauCeti.qaoaLayer_mem_unitary`, `TauCeti.qaoaUnitary_mem_unitary`: the layers and their
  products are unitary.
* `TauCeti.star_qaoaState_dotProduct_qaoaState`, `TauCeti.sum_norm_sq_qaoaState`: the
  alternating states are unit vectors.
* `TauCeti.ofReal_qaoaMean`: the expectation is `⟨ψ, diagHam D ψ⟩`.
* `TauCeti.qaoaMean_const`, `TauCeti.qaoaMean_add`, `TauCeti.qaoaMean_smul`,
  `TauCeti.qaoaMean_sum`: the expectation is linear in the observable and is `c` for the
  constant observable `c`.
* `TauCeti.qaoaMean_nil`: at depth `0` the expectation is the average of `D`.
* `TauCeti.qaoaMean_le_sup'`, `TauCeti.inf'_le_qaoaMean`: the expectation lies between the least
  and the greatest value of `D`.
* `TauCeti.exists_qaoaMean_eq_of_le`, `TauCeti.monotone_iSup_qaoaMean`: every expectation of
  depth `p` is one of each depth `q ≥ p`, so the supremum over the angles of depth `p` is
  nondecreasing in `p`.
* `TauCeti.qaoaMean_append_cons_add_pi`: the expectation is `π`-periodic in each angle `β`.

## References

* E. Farhi, J. Goldstone and S. Gutmann, *A quantum approximate optimization algorithm*,
  arXiv:1411.4028, 2014, equations (6)–(9).
-/

noncomputable section

public section

open Finset Matrix

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Layers and their products -/

/-- A **QAOA layer** for the cost function `C` with angles `a = (γ, β)`: the phase operator
`exp (-i γ diagHam C)` followed by the mixing operator `exp (-i β mixer)`. -/
def qaoaLayer (C : (ι → Bool) → ℝ) (a : ℝ × ℝ) : Matrix (ι → Bool) (ι → Bool) ℂ :=
  NormedSpace.exp (-(a.2 * Complex.I) • mixer ι) *
    NormedSpace.exp (-(a.1 * Complex.I) • diagHam C)

theorem qaoaLayer_def (C : (ι → Bool) → ℝ) (a : ℝ × ℝ) :
    qaoaLayer C a = NormedSpace.exp (-(a.2 * Complex.I) • mixer ι) *
      NormedSpace.exp (-(a.1 * Complex.I) • diagHam C) :=
  (rfl)

/-- The layer with both angles `0` is the identity. -/
@[simp]
theorem qaoaLayer_zero (C : (ι → Bool) → ℝ) : qaoaLayer C 0 = 1 := by
  simp [qaoaLayer_def]

/-- Every QAOA layer is unitary. -/
theorem qaoaLayer_mem_unitary (C : (ι → Bool) → ℝ) (a : ℝ × ℝ) :
    qaoaLayer C a ∈ unitary (Matrix (ι → Bool) (ι → Bool) ℂ) := by
  -- both exponents are imaginary multiples of Hermitian matrices, hence skew-adjoint
  have hI (t : ℝ) : -(t * Complex.I) ∈ skewAdjoint ℂ := by
    simp [skewAdjoint.mem_iff, Complex.conj_ofReal]
  exact mul_mem
    (exp_mem_unitary_of_mem_skewAdjoint (isHermitian_mixer.isSelfAdjoint.smul_mem_skewAdjoint
      (hI _)))
    (exp_mem_unitary_of_mem_skewAdjoint
      ((isHermitian_diagHam C).isSelfAdjoint.smul_mem_skewAdjoint (hI _)))

/-- Shifting the angle `β` of a layer by `π` multiplies it by `(-1) ^ n`, `n` the number of
qubits. -/
theorem qaoaLayer_add_pi (C : (ι → Bool) → ℝ) (γ β : ℝ) :
    qaoaLayer C (γ, β + Real.pi) = (-1 : ℂ) ^ Fintype.card ι • qaoaLayer C (γ, β) := by
  rw [qaoaLayer_def, qaoaLayer_def, Complex.ofReal_add, exp_neg_add_pi_mul_I_smul_mixer,
    smul_mul_assoc]

/-- The **QAOA unitary** of a list `θ` of angle pairs: the product of the layers of `θ`, the head
of the list acting first. -/
def qaoaUnitary (C : (ι → Bool) → ℝ) (θ : List (ℝ × ℝ)) : Matrix (ι → Bool) (ι → Bool) ℂ :=
  (θ.map (qaoaLayer C)).reverse.prod

theorem qaoaUnitary_def (C : (ι → Bool) → ℝ) (θ : List (ℝ × ℝ)) :
    qaoaUnitary C θ = (θ.map (qaoaLayer C)).reverse.prod :=
  (rfl)

@[simp]
theorem qaoaUnitary_nil (C : (ι → Bool) → ℝ) : qaoaUnitary C [] = 1 :=
  (rfl)

@[simp]
theorem qaoaUnitary_cons (C : (ι → Bool) → ℝ) (a : ℝ × ℝ) (θ : List (ℝ × ℝ)) :
    qaoaUnitary C (a :: θ) = qaoaUnitary C θ * qaoaLayer C a := by
  simp [qaoaUnitary_def]

@[simp]
theorem qaoaUnitary_append (C : (ι → Bool) → ℝ) (θ θ' : List (ℝ × ℝ)) :
    qaoaUnitary C (θ ++ θ') = qaoaUnitary C θ' * qaoaUnitary C θ := by
  simp [qaoaUnitary_def]

/-- Layers with both angles `0` do not change the QAOA unitary. -/
@[simp]
theorem qaoaUnitary_replicate_zero (C : (ι → Bool) → ℝ) (k : ℕ) :
    qaoaUnitary C (List.replicate k 0) = 1 := by
  simp [qaoaUnitary_def]

/-- The QAOA unitary is unitary. -/
theorem qaoaUnitary_mem_unitary (C : (ι → Bool) → ℝ) (θ : List (ℝ × ℝ)) :
    qaoaUnitary C θ ∈ unitary (Matrix (ι → Bool) (ι → Bool) ℂ) := by
  induction θ with
  | nil => exact one_mem _
  | cons a θ ih => rw [qaoaUnitary_cons]; exact mul_mem ih (qaoaLayer_mem_unitary C a)

/-! ### Alternating states -/

/-- The **alternating state** of the cost function `C` and the list `θ` of angle pairs: the QAOA
unitary of `θ` applied to the uniform superposition. -/
def qaoaState (C : (ι → Bool) → ℝ) (θ : List (ℝ × ℝ)) : (ι → Bool) → ℂ :=
  qaoaUnitary C θ *ᵥ plusState ι

theorem qaoaState_def (C : (ι → Bool) → ℝ) (θ : List (ℝ × ℝ)) :
    qaoaState C θ = qaoaUnitary C θ *ᵥ plusState ι :=
  (rfl)

@[simp]
theorem qaoaState_nil (C : (ι → Bool) → ℝ) : qaoaState C [] = plusState ι := by
  simp [qaoaState_def]

@[simp]
theorem qaoaState_cons (C : (ι → Bool) → ℝ) (a : ℝ × ℝ) (θ : List (ℝ × ℝ)) :
    qaoaState C (a :: θ) = qaoaUnitary C θ *ᵥ (qaoaLayer C a *ᵥ plusState ι) := by
  simp [qaoaState_def, mulVec_mulVec]

@[simp]
theorem qaoaState_append (C : (ι → Bool) → ℝ) (θ θ' : List (ℝ × ℝ)) :
    qaoaState C (θ ++ θ') = qaoaUnitary C θ' *ᵥ qaoaState C θ := by
  simp [qaoaState_def, mulVec_mulVec]

/-- Every alternating state is a unit vector. -/
theorem star_qaoaState_dotProduct_qaoaState (C : (ι → Bool) → ℝ) (θ : List (ℝ × ℝ)) :
    star (qaoaState C θ) ⬝ᵥ qaoaState C θ = 1 := by
  rw [qaoaState_def,
    star_mulVec_dotProduct_mulVec_of_mem_unitaryGroup (qaoaUnitary_mem_unitary C θ),
    star_plusState_dotProduct_plusState]

/-- **The alternating state of a deeper list.** Every alternating state of depth `p` is one of
each depth `q ≥ p`: pad the list with layers whose angles are both `0`. -/
theorem exists_qaoaState_eq_of_le (C : (ι → Bool) → ℝ) {θ : List (ℝ × ℝ)} {q : ℕ}
    (h : θ.length ≤ q) : ∃ θ' : List (ℝ × ℝ), θ'.length = q ∧ qaoaState C θ' = qaoaState C θ :=
  ⟨θ ++ List.replicate (q - θ.length) 0, by simp [h], by simp⟩

/-- Shifting an angle `β` by `π` multiplies the alternating state by `(-1) ^ n`, `n` the number of
qubits. -/
theorem qaoaState_append_cons_add_pi (C : (ι → Bool) → ℝ) (θ₁ θ₂ : List (ℝ × ℝ)) (γ β : ℝ) :
    qaoaState C (θ₁ ++ (γ, β + Real.pi) :: θ₂) =
      (-1 : ℂ) ^ Fintype.card ι • qaoaState C (θ₁ ++ (γ, β) :: θ₂) := by
  simp only [qaoaState_append, qaoaUnitary_cons, qaoaLayer_add_pi, mul_smul_comm, smul_mulVec]

/-! ### Expectations -/

/-- The **QAOA expectation** of the observable `D` in the alternating state of `C` and `θ`: the
average `∑ x, D x * ‖ψ x‖ ^ 2` of `D` over the outcomes of measuring `ψ = qaoaState C θ` in the
computational basis, which is the expectation of the operator `diagHam D`. -/
def qaoaMean (C D : (ι → Bool) → ℝ) (θ : List (ℝ × ℝ)) : ℝ :=
  ∑ x, D x * ‖qaoaState C θ x‖ ^ 2

theorem qaoaMean_def (C D : (ι → Bool) → ℝ) (θ : List (ℝ × ℝ)) :
    qaoaMean C D θ = ∑ x, D x * ‖qaoaState C θ x‖ ^ 2 :=
  (rfl)

/-- The QAOA expectation of `D` is the expectation `⟨ψ, diagHam D ψ⟩` of the operator `diagHam D`
in the alternating state `ψ`. -/
theorem ofReal_qaoaMean (C D : (ι → Bool) → ℝ) (θ : List (ℝ × ℝ)) :
    (qaoaMean C D θ : ℂ) = star (qaoaState C θ) ⬝ᵥ diagHam D *ᵥ qaoaState C θ := by
  rw [diagHam_eq_diagonal, star_dotProduct_diagonal_mulVec, qaoaMean_def]
  simp

/-- The squared moduli of the amplitudes of an alternating state sum to `1`: they are the
probabilities of the outcomes of measuring it in the computational basis. -/
theorem sum_norm_sq_qaoaState (C : (ι → Bool) → ℝ) (θ : List (ℝ × ℝ)) :
    ∑ x, ‖qaoaState C θ x‖ ^ 2 = 1 := by
  have h := ofReal_qaoaMean C (fun _ ↦ 1) θ
  rw [diagHam_const, one_smul, one_mulVec, star_qaoaState_dotProduct_qaoaState] at h
  simp only [qaoaMean_def, one_mul] at h
  exact_mod_cast h

/-- The QAOA expectation of a constant observable is its value. -/
@[simp]
theorem qaoaMean_const (C : (ι → Bool) → ℝ) (c : ℝ) (θ : List (ℝ × ℝ)) :
    qaoaMean C (fun _ ↦ c) θ = c := by
  rw [qaoaMean_def, ← mul_sum, sum_norm_sq_qaoaState, mul_one]

/-- The QAOA expectation is additive in the observable. -/
theorem qaoaMean_add (C D D' : (ι → Bool) → ℝ) (θ : List (ℝ × ℝ)) :
    qaoaMean C (D + D') θ = qaoaMean C D θ + qaoaMean C D' θ := by
  simp only [qaoaMean_def, Pi.add_apply, add_mul, sum_add_distrib]

/-- The QAOA expectation commutes with scaling the observable. -/
theorem qaoaMean_smul (C D : (ι → Bool) → ℝ) (c : ℝ) (θ : List (ℝ × ℝ)) :
    qaoaMean C (c • D) θ = c * qaoaMean C D θ := by
  simp only [qaoaMean_def, Pi.smul_apply, smul_eq_mul, mul_sum, mul_assoc]

/-- The QAOA expectation of a finite sum of observables is the sum of their expectations. -/
theorem qaoaMean_sum {κ : Type*} (C : (ι → Bool) → ℝ) (s : Finset κ) (D : κ → (ι → Bool) → ℝ)
    (θ : List (ℝ × ℝ)) : qaoaMean C (∑ i ∈ s, D i) θ = ∑ i ∈ s, qaoaMean C (D i) θ := by
  simp only [qaoaMean_def, Finset.sum_apply, sum_mul]
  exact sum_comm

/-- At depth `0` the QAOA expectation is the average of `D` over all configurations. -/
@[simp]
theorem qaoaMean_nil (C D : (ι → Bool) → ℝ) :
    qaoaMean C D [] = (∑ x, D x) / 2 ^ Fintype.card ι := by
  simp only [qaoaMean_def, qaoaState_nil, norm_plusState_apply_sq, ← sum_mul, div_eq_mul_inv]

/-- An upper bound on `D` bounds every QAOA expectation of `D`. -/
theorem qaoaMean_le_of_forall_le (C : (ι → Bool) → ℝ) {D : (ι → Bool) → ℝ} {c : ℝ}
    (h : ∀ x, D x ≤ c) (θ : List (ℝ × ℝ)) : qaoaMean C D θ ≤ c := by
  calc qaoaMean C D θ ≤ ∑ x, c * ‖qaoaState C θ x‖ ^ 2 :=
        sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_right (h x) (sq_nonneg _)
    _ = c := by rw [← mul_sum, sum_norm_sq_qaoaState, mul_one]

/-- A lower bound on `D` bounds every QAOA expectation of `D`. -/
theorem le_qaoaMean_of_forall_le (C : (ι → Bool) → ℝ) {D : (ι → Bool) → ℝ} {c : ℝ}
    (h : ∀ x, c ≤ D x) (θ : List (ℝ × ℝ)) : c ≤ qaoaMean C D θ := by
  calc c = ∑ x, c * ‖qaoaState C θ x‖ ^ 2 := by rw [← mul_sum, sum_norm_sq_qaoaState, mul_one]
    _ ≤ qaoaMean C D θ := sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_right (h x) (sq_nonneg _)

/-- Every QAOA expectation of `D` is at most the greatest value of `D`. -/
theorem qaoaMean_le_sup' (C D : (ι → Bool) → ℝ) (θ : List (ℝ × ℝ)) :
    qaoaMean C D θ ≤ univ.sup' univ_nonempty D :=
  qaoaMean_le_of_forall_le C (fun x ↦ le_sup' D (mem_univ x)) θ

/-- Every QAOA expectation of `D` is at least the least value of `D`. -/
theorem inf'_le_qaoaMean (C D : (ι → Bool) → ℝ) (θ : List (ℝ × ℝ)) :
    univ.inf' univ_nonempty D ≤ qaoaMean C D θ :=
  le_qaoaMean_of_forall_le C (fun x ↦ inf'_le D (mem_univ x)) θ

/-- Every QAOA expectation of depth `p` is one of each depth `q ≥ p`. -/
theorem exists_qaoaMean_eq_of_le (C D : (ι → Bool) → ℝ) {θ : List (ℝ × ℝ)} {q : ℕ}
    (h : θ.length ≤ q) : ∃ θ' : List (ℝ × ℝ), θ'.length = q ∧ qaoaMean C D θ' = qaoaMean C D θ :=
  (exists_qaoaState_eq_of_le C h).imp fun _ hθ' ↦
    ⟨hθ'.1, by rw [qaoaMean_def, hθ'.2, qaoaMean_def]⟩

/-- **The optimal QAOA expectation is nondecreasing in the depth.** The supremum of the QAOA
expectations of `D` over the angle lists of length `p` is a monotone function of `p`. -/
theorem monotone_iSup_qaoaMean (C D : (ι → Bool) → ℝ) :
    Monotone fun p : ℕ ↦ ⨆ θ : {θ : List (ℝ × ℝ) // θ.length = p}, qaoaMean C D θ := by
  intro p q hpq
  have : Nonempty {θ : List (ℝ × ℝ) // θ.length = p} := ⟨⟨List.replicate p 0, by simp⟩⟩
  refine ciSup_le fun θ ↦ ?_
  obtain ⟨θ', hθ', heq⟩ := exists_qaoaMean_eq_of_le C D (θ.property.le.trans hpq)
  rw [← heq]
  exact le_ciSup (f := fun θ : {θ : List (ℝ × ℝ) // θ.length = q} ↦ qaoaMean C D θ)
    ⟨univ.sup' univ_nonempty D, by rintro _ ⟨θ, rfl⟩; exact qaoaMean_le_sup' C D θ⟩ ⟨θ', hθ'⟩

/-- **The QAOA expectation is `π`-periodic in each angle `β`.** -/
theorem qaoaMean_append_cons_add_pi (C D : (ι → Bool) → ℝ) (θ₁ θ₂ : List (ℝ × ℝ)) (γ β : ℝ) :
    qaoaMean C D (θ₁ ++ (γ, β + Real.pi) :: θ₂) = qaoaMean C D (θ₁ ++ (γ, β) :: θ₂) := by
  rw [qaoaMean_def, qaoaMean_def, qaoaState_append_cons_add_pi]
  simp

end TauCeti

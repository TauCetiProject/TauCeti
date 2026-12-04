/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import TauCeti.RingTheory.Polynomial.ThreeTermRecurrence
import Mathlib.Algebra.BigOperators.Field

/-!
# Tridiagonal Toeplitz matrices and discrete sine vectors

The symmetric tridiagonal Toeplitz matrix `tridiag(b, a, b)` of order `n` is the Jacobi matrix
with constant coefficients. Its eigenvectors are the discrete sine vectors
`ℓ ↦ sin (π (j + 1) (ℓ + 1) / (n + 1))`, `j < n`, with eigenvalues
`a + 2 b cos (π (j + 1) / (n + 1))`, and these vectors are pairwise orthogonal with squared
Euclidean norm `(n + 1) / 2`.

## Main definitions

* `TauCeti.tridiagonalToeplitz n a b`: the `n × n` matrix with `a` on the diagonal and `b` on the
  two neighbouring diagonals.
* `TauCeti.sineVector n j`: the discrete sine vector of frequency `j + 1` on `n` interior points.

## Main results

* `TauCeti.tridiagonalToeplitz_mulVec_of_zero_boundary`: the matrix acts on the interior values
  of a sequence with zero boundary values by the three-point stencil
  `a w_i + b w_{i-1} + b w_{i+1}`.
* `TauCeti.tridiagonalToeplitz_mulVec_sineVector`: the sine vectors are nonzero eigenvectors of
  every `tridiagonalToeplitz n a b`, with eigenvalue `a + 2 b cos (π (j + 1) / (n + 1))`.
* `TauCeti.sineVector_dotProduct`: the sine vectors are pairwise orthogonal with squared norm
  `(n + 1) / 2`.

## References

* A. Iserles, *A First Course in the Numerical Analysis of Differential Equations*, 2nd ed.,
  Cambridge University Press, 2009, Lemma 12.5.

The eigenvector computation is adapted from `NASC.tridiagonalToeplitz_mulVec_sine` in
`NASC/FiniteDifferences/Stability.lean` of lean-NASC (https://github.com/bjbraams/lean-NASC).
-/

public section

noncomputable section

open Finset Matrix Real

namespace TauCeti

section Ring

variable {R : Type*} [CommRing R]

/-- The symmetric tridiagonal Toeplitz matrix of order `n` with `a` on the diagonal and `b` on the
two neighbouring diagonals: the Jacobi matrix with constant coefficients. -/
def tridiagonalToeplitz (n : ℕ) (a b : R) : Matrix (Fin n) (Fin n) R :=
  jacobiMatrix (fun _ ↦ b) (fun _ ↦ a) (fun _ ↦ b) n

/-- `tridiagonalToeplitz n a b` is the Jacobi matrix with constant coefficients. -/
theorem tridiagonalToeplitz_def (n : ℕ) (a b : R) :
    tridiagonalToeplitz n a b = jacobiMatrix (fun _ ↦ b) (fun _ ↦ a) (fun _ ↦ b) n :=
  (rfl)

/-- The entries of `tridiagonalToeplitz n a b`. -/
theorem tridiagonalToeplitz_apply (n : ℕ) (a b : R) (i j : Fin n) :
    tridiagonalToeplitz n a b i j =
      if i = j then a else if i.val + 1 = j.val ∨ j.val + 1 = i.val then b else 0 := by
  rw [tridiagonalToeplitz_def, jacobiMatrix_apply]
  by_cases h : i = j
  · simp [h]
  · have h' : (j : ℕ) ≠ i := fun h' ↦ h (Fin.ext h'.symm)
    by_cases h₁ : (j : ℕ) = i + 1 <;> by_cases h₂ : (i : ℕ) = j + 1 <;> grind

/-- The diagonal entries of `tridiagonalToeplitz n a b` are `a`. -/
@[simp]
theorem tridiagonalToeplitz_apply_self (n : ℕ) (a b : R) (i : Fin n) :
    tridiagonalToeplitz n a b i i = a :=
  jacobiMatrix_apply_self _ _ _ i

/-- A tridiagonal Toeplitz matrix is symmetric. -/
theorem isSymm_tridiagonalToeplitz (n : ℕ) (a b : R) : (tridiagonalToeplitz n a b).IsSymm :=
  (isSymm_jacobiMatrix_iff _ _ _).2 fun _ _ _ ↦ rfl

/-- A tridiagonal Toeplitz matrix acts on the interior values `w 1, …, w n` of a sequence with
`w 0 = 0` and `w (n + 1) = 0` by the three-point stencil `a w_{i+1} + b w_i + b w_{i+2}`. -/
theorem tridiagonalToeplitz_mulVec_of_zero_boundary {n : ℕ} (a b : R) {w : ℕ → R} (h₀ : w 0 = 0)
    (hₙ : w (n + 1) = 0) (i : Fin n) :
    (tridiagonalToeplitz n a b *ᵥ fun k : Fin n ↦ w (k + 1)) i =
      a * w (i + 1) + b * w i + b * w (i + 2) := by
  -- The summand of the matrix-vector product, indexed by `m = k + 1 ∈ [0, n + 1]`.
  let H : ℕ → R := fun m ↦ (if m = i + 1 then a * w m else 0) + (if m = i then b * w m else 0) +
    (if m = i + 2 then b * w m else 0)
  have hH (k : Fin n) : tridiagonalToeplitz n a b i k * w (k + 1) = H (k + 1) := by
    rw [tridiagonalToeplitz_apply]
    simp only [H, Fin.ext_iff]
    split_ifs <;> first | omega | simp
  have hsum : ∑ m ∈ range (n + 2), H m = ∑ k ∈ range n, H (k + 1) := by
    rw [sum_range_succ, sum_range_succ']
    simp [H, h₀, hₙ]
  simp only [mulVec, dotProduct, hH]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ H (k + 1)), ← hsum]
  simp only [H, sum_add_distrib, sum_ite_eq', mem_range]
  rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]

end Ring

/-- The discrete sine vector of frequency `j + 1` on `n` interior points:
`ℓ ↦ sin (π (j + 1) (ℓ + 1) / (n + 1))`. -/
def sineVector (n : ℕ) (j : Fin n) : Fin n → ℝ :=
  fun l ↦ sin (π * ((j : ℝ) + 1) * ((l : ℝ) + 1) / (n + 1))

/-- The entries of `sineVector n j`. -/
theorem sineVector_apply (n : ℕ) (j l : Fin n) :
    sineVector n j l = sin (π * ((j : ℝ) + 1) * ((l : ℝ) + 1) / (n + 1)) :=
  (rfl)

/-- The frequency `π (j + 1) / (n + 1)` of the sine vector `sineVector n j` lies strictly between
`0` and `π`. -/
theorem pi_mul_succ_div_succ_mem_Ioo {n : ℕ} (j : Fin n) :
    π * ((j : ℝ) + 1) / (n + 1) ∈ Set.Ioo 0 π := by
  have hj : (j : ℝ) + 1 < n + 1 := by exact_mod_cast Nat.succ_lt_succ j.isLt
  refine ⟨by positivity, (div_lt_iff₀ (by positivity)).2 ?_⟩
  nlinarith [pi_pos]

/-- The sine vectors are nonzero: their first entry is `sin (π (j + 1) / (n + 1)) > 0`. -/
theorem sineVector_ne_zero (n : ℕ) (j : Fin n) : sineVector n j ≠ 0 := by
  intro h
  have hθ := pi_mul_succ_div_succ_mem_Ioo j
  have h0 := congrFun h ⟨0, j.pos⟩
  rw [sineVector_apply, Pi.zero_apply, Fin.val_mk, Nat.cast_zero, zero_add, mul_one] at h0
  exact (sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne' h0

/-- The sine vectors are nonzero eigenvectors of every symmetric tridiagonal Toeplitz matrix:
the eigenvalue of `tridiagonalToeplitz n a b` at `sineVector n j` is
`a + 2 b cos (π (j + 1) / (n + 1))`. -/
theorem tridiagonalToeplitz_mulVec_sineVector (n : ℕ) (a b : ℝ) (j : Fin n) :
    sineVector n j ≠ 0 ∧
      tridiagonalToeplitz n a b *ᵥ sineVector n j =
        (a + 2 * b * cos (π * ((j : ℝ) + 1) / (n + 1))) • sineVector n j := by
  refine ⟨sineVector_ne_zero n j, ?_⟩
  set θ := π * ((j : ℝ) + 1) / (n + 1) with hθ
  have hv : sineVector n j = fun k : Fin n ↦ sin (θ * ((k + 1 : ℕ) : ℝ)) := by
    funext k
    rw [sineVector_apply, hθ]
    push_cast
    ring_nf
  have hₙ : sin (θ * ((n + 1 : ℕ) : ℝ)) = 0 := by
    rw [show θ * ((n + 1 : ℕ) : ℝ) = ((j + 1 : ℕ) : ℝ) * π by rw [hθ]; push_cast; field_simp]
    exact sin_nat_mul_pi _
  rw [hv]
  funext i
  have h := tridiagonalToeplitz_mulVec_of_zero_boundary a b (w := fun m : ℕ ↦ sin (θ * m))
    (by simp) hₙ i
  rw [h, Pi.smul_apply, smul_eq_mul]
  push_cast
  rw [show θ * (i : ℝ) = θ * ((i : ℝ) + 1) - θ by ring,
    show θ * ((i : ℝ) + 2) = θ * ((i : ℝ) + 1) + θ by ring, sin_sub, sin_add]
  ring

/-- Sine vectors of different frequencies are orthogonal. -/
theorem sineVector_dotProduct_of_ne {n : ℕ} {j k : Fin n} (hjk : j ≠ k) :
    sineVector n j ⬝ᵥ sineVector n k = 0 := by
  -- Eigenvectors of the symmetric matrix `tridiag(1, 0, 1)` for distinct eigenvalues.
  set c : Fin n → ℝ := fun j ↦ cos (π * ((j : ℝ) + 1) / (n + 1))
  have hT (j : Fin n) :
      tridiagonalToeplitz n 0 1 *ᵥ sineVector n j = (2 * c j) • sineVector n j := by
    simpa using (tridiagonalToeplitz_mulVec_sineVector n 0 1 j).2
  have key : sineVector n j ⬝ᵥ (tridiagonalToeplitz n 0 1 *ᵥ sineVector n k) =
      (tridiagonalToeplitz n 0 1 *ᵥ sineVector n j) ⬝ᵥ sineVector n k := by
    rw [dotProduct_mulVec, ← mulVec_transpose, (isSymm_tridiagonalToeplitz n (0 : ℝ) 1).eq]
  rw [hT, hT, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul] at key
  have hc : c k ≠ c j := by
    intro h
    have hk := pi_mul_succ_div_succ_mem_Ioo k
    have hj := pi_mul_succ_div_succ_mem_Ioo j
    have h' := injOn_cos (Set.Ioo_subset_Icc_self hk) (Set.Ioo_subset_Icc_self hj) h
    have hn : (0 : ℝ) < n + 1 := by positivity
    rw [div_left_inj₀ hn.ne', mul_right_inj' pi_ne_zero, add_left_inj] at h'
    exact hjk (Fin.ext (by exact_mod_cast h'.symm))
  have h : (c k - c j) * (sineVector n j ⬝ᵥ sineVector n k) = 0 := by linear_combination key / 2
  exact (mul_eq_zero.1 h).resolve_left (sub_ne_zero.2 hc)

/-- The squared Euclidean norm of every sine vector is `(n + 1) / 2`. -/
theorem sineVector_dotProduct_self (n : ℕ) (j : Fin n) :
    sineVector n j ⬝ᵥ sineVector n j = ((n : ℝ) + 1) / 2 := by
  set θ := π * ((j : ℝ) + 1) / (n + 1) with hθ
  have hθ' := pi_mul_succ_div_succ_mem_Ioo j
  have hs : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi hθ'.1 hθ'.2).ne'
  have hN : sin ((n + 1) * θ) = 0 := by
    rw [show (n + 1) * θ = ((j + 1 : ℕ) : ℝ) * π by rw [hθ]; push_cast; field_simp]
    exact sin_nat_mul_pi _
  -- The sum of `cos (2 θ (i + 1))` over `i < n` is `-1`.
  have hsum : ∑ i ∈ range n, cos (2 * θ * i + 2 * θ) = -1 := by
    have h := sin_mul_sum_cos n (2 * θ) (2 * θ)
    rw [show 2 * θ / 2 = θ by ring, show (n : ℝ) * (2 * θ) / 2 = (n + 1) * θ - θ by ring,
      show ((n : ℝ) - 1) * (2 * θ) / 2 + 2 * θ = (n + 1) * θ by ring, sin_sub, hN] at h
    have hc : cos ((n + 1) * θ) ^ 2 = 1 := by rw [cos_sq', hN]; ring
    apply mul_left_cancel₀ hs
    linear_combination h - sin θ * hc
  have hterm (l : Fin n) : sineVector n j l * sineVector n j l =
      1 / 2 - cos (2 * θ * (l : ℕ) + 2 * θ) / 2 := by
    rw [← sq, sineVector_apply, sin_sq_eq_half_sub, hθ]
    ring_nf
  simp only [dotProduct, hterm]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ 1 / 2 - cos (2 * θ * i + 2 * θ) / 2), sum_sub_distrib,
    ← Finset.sum_div _ (fun i : ℕ ↦ cos (2 * θ * i + 2 * θ)), hsum, sum_const, card_range,
    nsmul_eq_mul]
  ring

/-- The sine vectors are pairwise orthogonal, with squared Euclidean norm `(n + 1) / 2`. -/
theorem sineVector_dotProduct (n : ℕ) (j k : Fin n) :
    sineVector n j ⬝ᵥ sineVector n k = if j = k then ((n : ℝ) + 1) / 2 else 0 := by
  split_ifs with h
  · rw [h, sineVector_dotProduct_self]
  · exact sineVector_dotProduct_of_ne h

end TauCeti

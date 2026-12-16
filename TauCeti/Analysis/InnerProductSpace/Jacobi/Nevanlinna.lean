/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Jacobi.Recurrence

/-!
# Finite Nevanlinna polynomials of a Jacobi matrix

For two spectral parameters `z, w`, the four polynomials `Aₙ, Bₙ, Cₙ, Dₙ` describe the change
from the solutions at `w` to those at `z`. We define them by finite sums of products of the
first and second kinds, so that setting `w = 0` gives the partial sums for the Nevanlinna
functions of an indeterminate moment problem.

* `nevAPoly_eq_wronskian` through `nevDPoly_eq_wronskian` give the four boundary formulas
  when the off-diagonal entries through index `n` are nonzero. The last is the
  Christoffel–Darboux formula in orthonormal normalization.
* `firstKindSeq_succ_eq_nevDPoly_mul_sub` and `secondKindSeq_succ_eq_nevCPoly_mul_sub`
  give variation of constants. They express the value at index `n + 1` in terms of sums
  through `n`, as needed to propagate square summability between spectral parameters.
* `nevAPoly_mul_nevDPoly_sub_nevBPoly_mul_nevCPoly` gives the determinant identity
  `Aₙ Dₙ - Bₙ Cₙ = 1`. Like variation of constants it holds even for vanishing entries.

## References

* K. Schmüdgen, *The Moment Problem*, Springer, 2017, Proposition 5.24 and
  Corollaries 5.26–5.27, pp. 109–112.
* M. E. H. Ismail, *Classical and Quantum Orthogonal Polynomials in One Variable*,
  Cambridge University Press, 2005, (21.1.9).
-/

public section

noncomputable section

open Finset

namespace TauCeti.JacobiMatrix

section Polynomials

variable (a b : ℕ → ℝ) (n : ℕ) (z w : ℂ)

/-- The finite Nevanlinna polynomial `Aₙ(z,w)`, pairing two solutions of the second kind. -/
def nevAPoly : ℂ :=
  (z - w) * ∑ k ∈ range (n + 1), secondKindSeq a b z k * secondKindSeq a b w k

/-- The finite Nevanlinna polynomial `Bₙ(z,w)`, with diagonal value `-1`. -/
def nevBPoly : ℂ :=
  -1 + (z - w) * ∑ k ∈ range (n + 1), firstKindSeq a b z k * secondKindSeq a b w k

/-- The finite Nevanlinna polynomial `Cₙ(z,w)`, with diagonal value `1`. -/
def nevCPoly : ℂ :=
  1 + (z - w) * ∑ k ∈ range (n + 1), secondKindSeq a b z k * firstKindSeq a b w k

/-- The finite Nevanlinna polynomial `Dₙ(z,w)`, the Christoffel–Darboux kernel times `z - w`. -/
def nevDPoly : ℂ :=
  (z - w) * ∑ k ∈ range (n + 1), firstKindSeq a b z k * firstKindSeq a b w k

theorem nevAPoly_def :
    nevAPoly a b n z w =
      (z - w) * ∑ k ∈ range (n + 1), secondKindSeq a b z k * secondKindSeq a b w k :=
  (rfl)

theorem nevBPoly_def :
    nevBPoly a b n z w =
      -1 + (z - w) * ∑ k ∈ range (n + 1), firstKindSeq a b z k * secondKindSeq a b w k :=
  (rfl)

theorem nevCPoly_def :
    nevCPoly a b n z w =
      1 + (z - w) * ∑ k ∈ range (n + 1), secondKindSeq a b z k * firstKindSeq a b w k :=
  (rfl)

theorem nevDPoly_def :
    nevDPoly a b n z w =
      (z - w) * ∑ k ∈ range (n + 1), firstKindSeq a b z k * firstKindSeq a b w k :=
  (rfl)

@[simp] theorem nevAPoly_zero : nevAPoly a b 0 z w = 0 := by simp [nevAPoly_def]

@[simp] theorem nevBPoly_zero : nevBPoly a b 0 z w = -1 := by simp [nevBPoly_def]

@[simp] theorem nevCPoly_zero : nevCPoly a b 0 z w = 1 := by simp [nevCPoly_def]

@[simp] theorem nevDPoly_zero : nevDPoly a b 0 z w = z - w := by simp [nevDPoly_def]

@[simp] theorem nevAPoly_self : nevAPoly a b n z z = 0 := by simp [nevAPoly_def]

@[simp] theorem nevBPoly_self : nevBPoly a b n z z = -1 := by simp [nevBPoly_def]

@[simp] theorem nevCPoly_self : nevCPoly a b n z z = 1 := by simp [nevCPoly_def]

@[simp] theorem nevDPoly_self : nevDPoly a b n z z = 0 := by simp [nevDPoly_def]

theorem nevAPoly_swap : nevAPoly a b n w z = -nevAPoly a b n z w := by
  rw [nevAPoly_def, nevAPoly_def, ← neg_mul, neg_sub]
  simp only [mul_comm]

theorem nevCPoly_eq_neg_nevBPoly : nevCPoly a b n z w = -nevBPoly a b n w z := by
  rw [nevCPoly_def, nevBPoly_def, neg_add, neg_neg, ← neg_mul, neg_sub]
  simp only [mul_comm]

theorem nevDPoly_swap : nevDPoly a b n w z = -nevDPoly a b n z w := by
  rw [nevDPoly_def, nevDPoly_def, ← neg_mul, neg_sub]
  simp only [mul_comm]

theorem nevAPoly_succ :
    nevAPoly a b (n + 1) z w = nevAPoly a b n z w +
      (z - w) * (secondKindSeq a b z (n + 1) * secondKindSeq a b w (n + 1)) := by
  simp only [nevAPoly_def, sum_range_succ _ (n + 1), mul_add]

theorem nevBPoly_succ :
    nevBPoly a b (n + 1) z w = nevBPoly a b n z w +
      (z - w) * (firstKindSeq a b z (n + 1) * secondKindSeq a b w (n + 1)) := by
  simp only [nevBPoly_def, sum_range_succ _ (n + 1), mul_add, ← add_assoc]

theorem nevCPoly_succ :
    nevCPoly a b (n + 1) z w = nevCPoly a b n z w +
      (z - w) * (secondKindSeq a b z (n + 1) * firstKindSeq a b w (n + 1)) := by
  simp only [nevCPoly_def, sum_range_succ _ (n + 1), mul_add, ← add_assoc]

theorem nevDPoly_succ :
    nevDPoly a b (n + 1) z w = nevDPoly a b n z w +
      (z - w) * (firstKindSeq a b z (n + 1) * firstKindSeq a b w (n + 1)) := by
  simp only [nevDPoly_def, sum_range_succ _ (n + 1), mul_add]

end Polynomials

/-! ### Closed forms -/

section ClosedForms

variable {a : ℕ → ℝ} {n : ℕ}

/-- Green's identity for two solutions with respective source terms `c e₀` and `d e₀`.
The boundary contribution at zero accounts for the constants in the mixed kernels. -/
theorem wronskian_eq_of_jacobiExpr {b : ℕ → ℝ} {u v : ℕ → ℂ} {z w c d : ℂ}
    (hu : ∀ k ≤ n, jacobiExpr a b u k = c * (Pi.single 0 1 : ℕ → ℂ) k + z * u k)
    (hv : ∀ k ≤ n, jacobiExpr a b v k = d * (Pi.single 0 1 : ℕ → ℂ) k + w * v k) :
    wronskian a u v n =
      c * v 0 - u 0 * d + (z - w) * ∑ k ∈ range (n + 1), u k * v k := by
  rw [← sum_jacobiExpr_mul_sub a b, ← sub_eq_iff_eq_add, mul_sum, ← sum_sub_distrib,
    sum_eq_single_of_mem 0 (mem_range.mpr n.succ_pos)]
  · rw [hu 0 n.zero_le, hv 0 n.zero_le, Pi.single_eq_same]
    ring
  · intro k hk hk₀
    have hkn := Nat.le_of_lt_succ (mem_range.mp hk)
    rw [hu k hkn, hv k hkn, Pi.single_eq_of_ne hk₀]
    ring

variable (ha : ∀ k ≤ n, a k ≠ 0) (b : ℕ → ℝ) (z w : ℂ)
include ha

/-- The second-kind kernel is the Wronskian of the two second-kind solutions. -/
theorem nevAPoly_eq_wronskian :
    nevAPoly a b n z w = wronskian a (secondKindSeq a b z) (secondKindSeq a b w) n := by
  rw [nevAPoly_def, wronskian_eq_of_jacobiExpr (b := b) (z := z) (w := w) (c := 1) (d := 1)]
  · simp
  all_goals
    intro k hk
    rw [one_mul, jacobiExpr_secondKindSeq_apply (ha k hk)]

/-- The Wronskian of the first kind at `z` and the second kind at `w` has constant term `-1`
in the Green sum. -/
theorem nevBPoly_eq_wronskian :
    nevBPoly a b n z w = wronskian a (firstKindSeq a b z) (secondKindSeq a b w) n := by
  rw [nevBPoly_def, wronskian_eq_of_jacobiExpr (b := b) (z := z) (w := w) (c := 0) (d := 1)]
  · simp
  · intro k hk
    rw [zero_mul, zero_add, jacobiExpr_firstKindSeq_apply (ha k hk)]
  · intro k hk
    rw [one_mul, jacobiExpr_secondKindSeq_apply (ha k hk)]

/-- The Wronskian of the second kind at `z` and the first kind at `w` has constant term `1`
in the Green sum. -/
theorem nevCPoly_eq_wronskian :
    nevCPoly a b n z w = wronskian a (secondKindSeq a b z) (firstKindSeq a b w) n := by
  rw [nevCPoly_eq_neg_nevBPoly, nevBPoly_eq_wronskian ha, wronskian_def, wronskian_def]
  ring

/-- The Christoffel–Darboux identity for the normalized first-kind solutions. -/
theorem nevDPoly_eq_wronskian :
    nevDPoly a b n z w = wronskian a (firstKindSeq a b z) (firstKindSeq a b w) n := by
  rw [nevDPoly_def, wronskian_eq_of_jacobiExpr (b := b) (z := z) (w := w) (c := 0) (d := 0)]
  · simp
  all_goals
    intro k hk
    rw [zero_mul, zero_add, jacobiExpr_firstKindSeq_apply (ha k hk)]

end ClosedForms

/-! ### Variation of constants -/

variable (a b : ℕ → ℝ) (n : ℕ) (z w : ℂ)

-- Both kinds vanish beyond the first zero off-diagonal entry by their monic formulas.
private theorem kindSeq_succ_eq_zero (ha : ¬ ∀ k ≤ n, a k ≠ 0) :
    firstKindSeq a b z (n + 1) = 0 ∧ secondKindSeq a b z (n + 1) = 0 := by
  have hp : ∏ k ∈ range (n + 1), a k = 0 := by
    by_contra h
    exact ha fun k hk ↦ prod_ne_zero_iff.mp h k (mem_range.mpr (Nat.lt_succ_of_le hk))
  simp only [firstKindSeq_apply, secondKindSeq_apply, firstKind_eq_C_mul_monicThreeTerm,
    secondKind_eq_C_mul_corecursive, hp, inv_zero, map_zero, zero_mul, and_self]

-- Resolve the endpoint value of u in the unit-Wronskian pair at w. If a coefficient
-- vanishes, the Wronskian formulas need not hold, but all three endpoint values vanish.
private theorem variation_of_constants {u : ℕ → ℂ} {s t : ℂ}
    (hs : (∀ k ≤ n, a k ≠ 0) → s = wronskian a u (firstKindSeq a b w) n)
    (ht : (∀ k ≤ n, a k ≠ 0) → t = wronskian a u (secondKindSeq a b w) n)
    (hu : ¬ (∀ k ≤ n, a k ≠ 0) → u (n + 1) = 0) :
    u (n + 1) = s * secondKindSeq a b w (n + 1) - t * firstKindSeq a b w (n + 1) := by
  by_cases ha : ∀ k ≤ n, a k ≠ 0
  · have h := wronskian_secondKindSeq_firstKindSeq ha b w
    rw [hs ha, ht ha]
    simp only [wronskian_def] at h ⊢
    linear_combination -u (n + 1) * h
  · obtain ⟨hp, hq⟩ := kindSeq_succ_eq_zero a b n w ha
    simp only [hu ha, hp, hq, mul_zero, sub_zero]

/-- Variation of constants for the first kind (Schmüdgen 2017, (5.53)):
`pₙ₊₁(z) = Dₙ(z,w) qₙ₊₁(w) - Bₙ(z,w) pₙ₊₁(w)`. -/
theorem firstKindSeq_succ_eq_nevDPoly_mul_sub :
    firstKindSeq a b z (n + 1) = nevDPoly a b n z w * secondKindSeq a b w (n + 1) -
      nevBPoly a b n z w * firstKindSeq a b w (n + 1) :=
  variation_of_constants a b n w (fun ha ↦ nevDPoly_eq_wronskian ha b z w)
    (fun ha ↦ nevBPoly_eq_wronskian ha b z w) (fun ha ↦ (kindSeq_succ_eq_zero a b n z ha).1)

/-- Variation of constants for the second kind (Schmüdgen 2017, (5.54)):
`qₙ₊₁(z) = Cₙ(z,w) qₙ₊₁(w) - Aₙ(z,w) pₙ₊₁(w)`. -/
theorem secondKindSeq_succ_eq_nevCPoly_mul_sub :
    secondKindSeq a b z (n + 1) = nevCPoly a b n z w * secondKindSeq a b w (n + 1) -
      nevAPoly a b n z w * firstKindSeq a b w (n + 1) :=
  variation_of_constants a b n w (fun ha ↦ nevCPoly_eq_wronskian ha b z w)
    (fun ha ↦ nevAPoly_eq_wronskian ha b z w) (fun ha ↦ (kindSeq_succ_eq_zero a b n z ha).2)

/-! ### The determinant identity -/

/-- The determinant of the finite Nevanlinna matrix is one for every pair of spectral
parameters (Schmüdgen 2017, Corollary 5.27). -/
@[simp] theorem nevAPoly_mul_nevDPoly_sub_nevBPoly_mul_nevCPoly :
    nevAPoly a b n z w * nevDPoly a b n z w - nevBPoly a b n z w * nevCPoly a b n z w = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    -- Each extra summand is a rank-one update. Variation of constants cancels the cross terms.
    rw [nevAPoly_succ, nevDPoly_succ, nevBPoly_succ, nevCPoly_succ]
    linear_combination ih +
      (z - w) * firstKindSeq a b z (n + 1) * secondKindSeq_succ_eq_nevCPoly_mul_sub a b n z w -
      (z - w) * secondKindSeq a b z (n + 1) * firstKindSeq_succ_eq_nevDPoly_mul_sub a b n z w

end TauCeti.JacobiMatrix

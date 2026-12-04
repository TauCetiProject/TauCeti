/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Expanders.RotationMap.Basic

/-!
# Spectral parameter of a rotation map

Using the normalized adjacency matrix `TauCeti.normAdj`, we define the variational
parameter `TauCeti.secondEigenvalue`. We show that its defining values are bounded above
(`TauCeti.bddAbove_secondEigenvalue_values`), bound each admissible value by the parameter
(`TauCeti.abs_dotProduct_normAdj_mulVec_le_secondEigenvalue`), characterize upper bounds
(`TauCeti.secondEigenvalue_le_iff`), and prove nonnegativity
(`TauCeti.secondEigenvalue_nonneg`).

For an involutive rotation map with at least two vertices and at least one port, this is
the spectral expansion parameter λ(G) of Reingold, Vadhan, and Wigderson (Definition 2.2):
the largest absolute eigenvalue on the zero-sum subspace, or the second-largest absolute
eigenvalue counting multiplicities. It is the parameter used in zig-zag product bounds.
For a general rotation map, the definition is variational and does not assert an
eigenvalue interpretation.

## References

* O. Reingold, S. Vadhan, and A. Wigderson, *Entropy waves, the zig-zag graph product,
  and new constant-degree expanders*, Ann. of Math. 155 (2002), Definition 2.2.
-/

public section

open scoped BigOperators Matrix

namespace TauCeti

variable {V P : Type*} [Fintype V] [DecidableEq V] [Fintype P]

/-- The supremum of the absolute quadratic form of `normAdj R` over real vectors
with coordinate sum zero and squared Euclidean norm at most one. For an involutive
rotation map with at least two vertices and a nonempty port type, this is the second-largest
absolute eigenvalue of `normAdj R` (counting multiplicities), the spectral expansion
parameter λ(G) of Reingold, Vadhan, and Wigderson (Definition 2.2). No eigenvalue
interpretation is assumed for arbitrary `R`. -/
noncomputable def secondEigenvalue (R : V × P → V × P) : ℝ :=
  sSup {a : ℝ | ∃ x : V → ℝ, (∑ v, x v) = 0 ∧ (∑ v, (x v) ^ 2) ≤ 1 ∧
    a = |x ⬝ᵥ (normAdj R *ᵥ x)|}

/-- The absolute quadratic-form values defining `secondEigenvalue R` are bounded above. -/
theorem bddAbove_secondEigenvalue_values (R : V × P → V × P) :
    BddAbove {a : ℝ | ∃ x : V → ℝ, (∑ v, x v) = 0 ∧ (∑ v, (x v) ^ 2) ≤ 1 ∧
      a = |x ⬝ᵥ (normAdj R *ᵥ x)|} := by
  refine ⟨∑ i, ∑ j, |normAdj R i j|, ?_⟩
  rintro a ⟨x, _, hx, rfl⟩
  have hx_abs (i : V) : |x i| ≤ 1 := by
    have hi : x i ^ 2 ≤ ∑ j, x j ^ 2 :=
      Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ i)
    exact abs_le_of_sq_le_sq (by simpa only [one_pow] using hi.trans hx) zero_le_one
  have hrow (i : V) : |(normAdj R *ᵥ x) i| ≤ ∑ j, |normAdj R i j| := by
    rw [Matrix.mulVec, dotProduct]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hx_abs j)
  calc
    |x ⬝ᵥ (normAdj R *ᵥ x)| ≤ ∑ i, |x i * (normAdj R *ᵥ x) i| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, |normAdj R i j| := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hx_abs i)).trans (hrow i)

/-- The absolute quadratic-form value of a zero-sum vector of squared norm at most one
is at most `secondEigenvalue R`. -/
theorem abs_dotProduct_normAdj_mulVec_le_secondEigenvalue (R : V × P → V × P)
    {x : V → ℝ} (hx : (∑ v, x v) = 0) (hx1 : (∑ v, (x v) ^ 2) ≤ 1) :
    |x ⬝ᵥ (normAdj R *ᵥ x)| ≤ secondEigenvalue R := by
  rw [secondEigenvalue]
  exact le_csSup (bddAbove_secondEigenvalue_values R) ⟨x, hx, hx1, rfl⟩

-- Not @[simp]: rewriting would expand a scalar inequality into a universally quantified bound.
/-- An upper bound for `secondEigenvalue R` is exactly a bound on the absolute quadratic
form over all zero-sum vectors of squared norm at most one. -/
theorem secondEigenvalue_le_iff (R : V × P → V × P) {c : ℝ} :
    secondEigenvalue R ≤ c ↔
      ∀ x : V → ℝ, (∑ v, x v) = 0 → (∑ v, (x v) ^ 2) ≤ 1 →
        |x ⬝ᵥ (normAdj R *ᵥ x)| ≤ c := by
  refine ⟨fun h x hx hx1 ↦ (abs_dotProduct_normAdj_mulVec_le_secondEigenvalue R hx hx1).trans h, ?_⟩
  intro h
  rw [secondEigenvalue]
  refine csSup_le ⟨0, 0, by simp, by simp, by simp⟩ ?_
  rintro a ⟨x, hx, hx1, rfl⟩
  exact h x hx hx1

/-- The spectral parameter `secondEigenvalue R` is nonnegative. -/
@[simp] theorem secondEigenvalue_nonneg (R : V × P → V × P) : 0 ≤ secondEigenvalue R := by
  simpa using
    abs_dotProduct_normAdj_mulVec_le_secondEigenvalue R (x := 0) (by simp) (by simp)

end TauCeti

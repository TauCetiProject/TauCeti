/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.NumberTheory.DiophantineApproximation.ApproximationLattice.Basic
import TauCeti.Analysis.SpecialFunctions.Log.ScaledExp

/-!
# Lower bounds for linear forms from their approximation lattices

Let `Λ(x) = ∑ i, xᵢ θᵢ` be a linear form with real coefficients in `n + 1` integer variables, let
`C ≥ 0`, and let `φᵢ` be integers within `1` of `C θᵢ`. Suppose that the weights `Wᵢ` and the last
coefficient `φₙ` are nonzero, and that every nonzero vector of the approximation lattice of `φ` with
weights `W` has squared length at least `∑ i < n, Wᵢ² Xᵢ² + (∑ i, Xᵢ + μ)²`. Then `C |Λ(x)| ≥ μ` for
every nonzero integer vector `x` with `|xᵢ| ≤ Xᵢ` for all `i`.

For an inhomogeneous form `β + Λ(x)`, let `ψ` be within `1` of `C β`, and suppose that every vector
of the lattice, including zero, has squared distance at least
`∑ i < n, Wᵢ² Xᵢ² + (1 + ∑ i, Xᵢ + μ)²` from the point `(0, …, 0, -ψ)`; the additional `1` accounts
for the rounding of `C β`. Then `C |β + Λ(x)| ≥ μ` for every integer vector `x` with `|xᵢ| ≤ Xᵢ` for
all `i`. Here `x = 0` is allowed, and the weights and `φₙ` may vanish.

This is how the very large bounds supplied by the theory of linear forms in logarithms are reduced.
A solution of the original Diophantine problem gives an `x` with `|Λ(x)| < c exp (-δ maxᵢ |xᵢ|)`,
where `δ > 0`. If `μ > 0`, the lower bound turns this into `maxᵢ |xᵢ| < log (c C / μ) / δ`: the new
bound is about the logarithm of the old one. The hypothesis on the lattice is verified with a
reduced basis or by an enumeration of short vectors.

All bounds are stated for squared lengths. De Weger's Lemma 3.7 is the case of the homogeneous bound
in which all `Wᵢ` are equal and `Xᵢ = μ` for all `i`. His Lemma 3.10 follows from the inhomogeneous
bound with the same choices when `μ ≥ 1`. The norm `‖x‖` of an integer vector is `maxᵢ |xᵢ|`.

## Main results

* `TauCeti.sub_sum_abs_le_mul_abs_add_sum_of_approximationMatrix`: the bound for a single integer
  vector `x`, from which the others follow.
* `TauCeti.le_mul_abs_sum_of_approximationLattice`,
  `TauCeti.norm_lt_log_div_of_approximationLattice`: the reduction of a homogeneous form.
* `TauCeti.le_mul_abs_add_sum_of_approximationLattice`,
  `TauCeti.norm_lt_log_div_of_approximationLattice_sub_single`: the reduction of an inhomogeneous
  form.

## References

* B. M. M. de Weger, *Algorithms for Diophantine equations*, CWI Tract 65, 1989, §3.7, Lemma 3.7,
  printed p. 54, and §3.8, Lemma 3.10, printed p. 58.
* N. Tzanakis, B. M. M. de Weger, *On the practical solution of the Thue equation*, J. Number
  Theory 31 (1989), 99–132, §II.3, Propositions 3.1 and 3.2, printed p. 114.
-/

public section

open Matrix WithLp

namespace TauCeti

variable {n : ℕ} {W : Fin n → ℤ} {φ : Fin (n + 1) → ℤ} {θ X : Fin (n + 1) → ℝ}
  {β ψ C ε K μ B c δ : ℝ} {x : Fin (n + 1) → ℤ}

/-- **Lower bound for a linear form at one integer vector.** Let `φᵢ` be within `1` of `C θᵢ`, let
`ψ` be within `ε` of `C β`, and suppose that `|xᵢ| ≤ Xᵢ` for `i < n`. If the squared distance from
the lattice vector `A x` to `(0, …, 0, -ψ)` is at least `∑ i < n, Wᵢ² Xᵢ² + K²`, then
`C |β + ∑ i, xᵢ θᵢ| ≥ K - ε - ∑ i, |xᵢ|`. -/
theorem sub_sum_abs_le_mul_abs_add_sum_of_approximationMatrix (hC : 0 ≤ C)
    (hφ : ∀ i, |(φ i : ℝ) - C * θ i| ≤ 1) (hψ : |ψ - C * β| ≤ ε)
    (hx : ∀ i : Fin n, |(x i.castSucc : ℝ)| ≤ X i.castSucc)
    (h : ∑ i : Fin n, (W i : ℝ) ^ 2 * X i.castSucc ^ 2 + K ^ 2 ≤
      ‖toLp 2 (fun i ↦ ((approximationMatrix W φ *ᵥ x) i : ℝ)) -
        EuclideanSpace.single (Fin.last n) (-ψ)‖ ^ 2) :
    K - ε - ∑ i, |(x i : ℝ)| ≤ C * |β + ∑ i, (x i : ℝ) * θ i| := by
  rw [norm_sq_approximationMatrix_mulVec_sub_single] at h
  have hX : ∑ i : Fin n, (W i : ℝ) ^ 2 * (x i.castSucc : ℝ) ^ 2 ≤
      ∑ i : Fin n, (W i : ℝ) ^ 2 * X i.castSucc ^ 2 := by
    gcongr ∑ i, _ * ?_ with i
    exact sq_le_sq.mpr ((hx i).trans (le_abs_self _))
  have hK : K ≤ |ψ + ∑ i, (x i : ℝ) * φ i| :=
    (le_abs_self K).trans (sq_le_sq.mp (by linarith))
  have herr := abs_add_sum_mul_sub_mul_add_sum_mul_le hφ hψ x
  have htri := abs_sub_abs_le_abs_sub (ψ + ∑ i, (x i : ℝ) * φ i) (C * (β + ∑ i, (x i : ℝ) * θ i))
  rw [abs_mul, abs_of_nonneg hC] at htri
  linarith

/-- The bound at one integer vector `x` with `|xᵢ| ≤ Xᵢ` for all `i`, with an explicit margin
`μ`. -/
private theorem le_mul_abs_add_sum_of_approximationMatrix (hC : 0 ≤ C)
    (hφ : ∀ i, |(φ i : ℝ) - C * θ i| ≤ 1) (hψ : |ψ - C * β| ≤ ε) (hx : ∀ i, |(x i : ℝ)| ≤ X i)
    (h : ∑ i : Fin n, (W i : ℝ) ^ 2 * X i.castSucc ^ 2 + (ε + ∑ i, X i + μ) ^ 2 ≤
      ‖toLp 2 (fun i ↦ ((approximationMatrix W φ *ᵥ x) i : ℝ)) -
        EuclideanSpace.single (Fin.last n) (-ψ)‖ ^ 2) :
    μ ≤ C * |β + ∑ i, (x i : ℝ) * θ i| := by
  have := sub_sum_abs_le_mul_abs_add_sum_of_approximationMatrix hC hφ hψ
    (fun i ↦ hx i.castSucc) h
  have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hx i
  linarith

/-- **Reduction of a homogeneous linear form.** Let `φᵢ` be within `1` of `C θᵢ`, with nonzero
weights and `φₙ ≠ 0`. If every nonzero vector of the approximation lattice has squared length at
least `B ≥ ∑ i < n, Wᵢ² Xᵢ² + (∑ i, Xᵢ + μ)²`, then `C |∑ i, xᵢ θᵢ| ≥ μ` for every nonzero integer
vector `x` with `|xᵢ| ≤ Xᵢ` for all `i`. -/
theorem le_mul_abs_sum_of_approximationLattice (hC : 0 ≤ C) (hW : ∀ i, W i ≠ 0)
    (hφ₀ : φ (Fin.last n) ≠ 0) (hφ : ∀ i, |(φ i : ℝ) - C * θ i| ≤ 1)
    (hB : ∑ i : Fin n, (W i : ℝ) ^ 2 * X i.castSucc ^ 2 + (∑ i, X i + μ) ^ 2 ≤ B)
    (hΓ : ∀ v ∈ approximationLattice W φ, v ≠ 0 → B ≤ ‖toLp 2 (fun i ↦ (v i : ℝ))‖ ^ 2)
    (hx₀ : x ≠ 0) (hx : ∀ i, |(x i : ℝ)| ≤ X i) :
    μ ≤ C * |∑ i, (x i : ℝ) * θ i| := by
  have hv : approximationMatrix W φ *ᵥ x ≠ 0 := fun h ↦
    hx₀ (approximationMatrix_mulVec_injective hW hφ₀ (h.trans (mulVec_zero _).symm))
  have h := hB.trans (hΓ _ (approximationMatrix_mulVec_mem_approximationLattice x) hv)
  rw [norm_sq_approximationMatrix_mulVec] at h
  have := le_mul_abs_add_sum_of_approximationMatrix (β := 0) (ψ := 0) (ε := 0) (μ := μ) (W := W)
    hC hφ (by simp) hx (by rwa [norm_sq_approximationMatrix_mulVec_sub_single, zero_add, zero_add])
  rwa [zero_add] at this

/-- **Reduction of an inhomogeneous linear form.** Let `φᵢ` be within `1` of `C θᵢ` and `ψ` within
`1` of `C β`. If every vector of the approximation lattice has squared distance at least
`B ≥ ∑ i < n, Wᵢ² Xᵢ² + (1 + ∑ i, Xᵢ + μ)²` from `(0, …, 0, -ψ)`, then
`C |β + ∑ i, xᵢ θᵢ| ≥ μ` for every integer vector `x` with `|xᵢ| ≤ Xᵢ` for all `i`. -/
theorem le_mul_abs_add_sum_of_approximationLattice (hC : 0 ≤ C)
    (hφ : ∀ i, |(φ i : ℝ) - C * θ i| ≤ 1) (hψ : |ψ - C * β| ≤ 1)
    (hB : ∑ i : Fin n, (W i : ℝ) ^ 2 * X i.castSucc ^ 2 + (1 + ∑ i, X i + μ) ^ 2 ≤ B)
    (hΓ : ∀ v ∈ approximationLattice W φ,
      B ≤ ‖toLp 2 (fun i ↦ (v i : ℝ)) - EuclideanSpace.single (Fin.last n) (-ψ)‖ ^ 2)
    (hx : ∀ i, |(x i : ℝ)| ≤ X i) :
    μ ≤ C * |β + ∑ i, (x i : ℝ) * θ i| :=
  le_mul_abs_add_sum_of_approximationMatrix hC hφ hψ hx
    (hB.trans (hΓ _ (approximationMatrix_mulVec_mem_approximationLattice x)))

/-- **The reduced bound for a homogeneous linear form.** In the situation of
`TauCeti.le_mul_abs_sum_of_approximationLattice` with `μ > 0` and `δ > 0`, a nonzero integer vector
`x` with `|xᵢ| ≤ Xᵢ` for all `i` and `|∑ i, xᵢ θᵢ| < c exp (-δ maxᵢ |xᵢ|)` satisfies
`maxᵢ |xᵢ| < log (c C / μ) / δ`. -/
theorem norm_lt_log_div_of_approximationLattice (hC : 0 ≤ C) (hW : ∀ i, W i ≠ 0)
    (hφ₀ : φ (Fin.last n) ≠ 0) (hφ : ∀ i, |(φ i : ℝ) - C * θ i| ≤ 1) (hμ : 0 < μ)
    (hB : ∑ i : Fin n, (W i : ℝ) ^ 2 * X i.castSucc ^ 2 + (∑ i, X i + μ) ^ 2 ≤ B)
    (hΓ : ∀ v ∈ approximationLattice W φ, v ≠ 0 → B ≤ ‖toLp 2 (fun i ↦ (v i : ℝ))‖ ^ 2)
    (hx₀ : x ≠ 0) (hx : ∀ i, |(x i : ℝ)| ≤ X i) (hδ : 0 < δ)
    (hlt : |∑ i, (x i : ℝ) * θ i| < c * Real.exp (-(δ * ‖x‖))) :
    ‖x‖ < Real.log (c * C / μ) / δ :=
  Real.lt_log_div_of_le_mul_of_lt_mul_exp hμ hC hδ
    (le_mul_abs_sum_of_approximationLattice hC hW hφ₀ hφ hB hΓ hx₀ hx) hlt

/-- **The reduced bound for an inhomogeneous linear form.** In the situation of
`TauCeti.le_mul_abs_add_sum_of_approximationLattice` with `μ > 0` and `δ > 0`, an integer vector `x`
with `|xᵢ| ≤ Xᵢ` for all `i` and `|β + ∑ i, xᵢ θᵢ| < c exp (-δ maxᵢ |xᵢ|)` satisfies
`maxᵢ |xᵢ| < log (c C / μ) / δ`. -/
theorem norm_lt_log_div_of_approximationLattice_sub_single (hC : 0 ≤ C)
    (hφ : ∀ i, |(φ i : ℝ) - C * θ i| ≤ 1) (hψ : |ψ - C * β| ≤ 1) (hμ : 0 < μ)
    (hB : ∑ i : Fin n, (W i : ℝ) ^ 2 * X i.castSucc ^ 2 + (1 + ∑ i, X i + μ) ^ 2 ≤ B)
    (hΓ : ∀ v ∈ approximationLattice W φ,
      B ≤ ‖toLp 2 (fun i ↦ (v i : ℝ)) - EuclideanSpace.single (Fin.last n) (-ψ)‖ ^ 2)
    (hx : ∀ i, |(x i : ℝ)| ≤ X i) (hδ : 0 < δ)
    (hlt : |β + ∑ i, (x i : ℝ) * θ i| < c * Real.exp (-(δ * ‖x‖))) :
    ‖x‖ < Real.log (c * C / μ) / δ :=
  Real.lt_log_div_of_le_mul_of_lt_mul_exp hμ hC hδ
    (le_mul_abs_add_sum_of_approximationLattice hC hφ hψ hB hΓ hx) hlt

end TauCeti

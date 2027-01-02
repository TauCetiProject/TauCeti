/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.DiophantineApproximation.ApproximationLattice.Reduction
public import TauCeti.NumberTheory.GeometryOfNumbers.Ellipsoid
import TauCeti.Analysis.SpecialFunctions.Log.ScaledExp
import TauCeti.Data.Matrix.DotProduct

/-!
# Enumerating the short vectors of an approximation lattice

Let `Λ(x) = ∑ i, xᵢ θᵢ` be a linear form with real coefficients in `n + 1` integer variables, let
`φᵢ` be integers within `1` of `C θᵢ` and `ψ` within `ε` of `C β`, and let `A` be the matrix of
the approximation lattice of `φ` with weights `W`. When a reduced basis does not give a good enough
lower bound for the distance from the lattice to the target `y = (0, …, 0, -ψ)`, one enumerates
the lattice vectors close to `y` instead. For bounds `Xᵢ` and `K`, let `E` be the set of integer
vectors `x` with `‖A x - y‖² ≤ ∑ i < n, Wᵢ² Xᵢ² + K²`. It is the set of integer points of the
ellipsoid of `Aᵀ A` with centre `t`, where `A t = y`, which is finite when the weights and `φₙ`
are nonzero and is listed by the method of Fincke and Pohst.

If `C ≥ 0`, every integer vector `x` with `|xᵢ| ≤ Xᵢ` for `i < n` either lies in `E` or satisfies
`C |β + Λ(x)| > K - ε - ∑ i, |xᵢ|`; the right side is nonnegative when `ε + ∑ i, Xᵢ ≤ K` and
`|xᵢ| ≤ Xᵢ` for all `i`. If `x` moreover satisfies `|β + Λ(x)| < c exp (-δ maxᵢ |xᵢ|)`, with
`δ > 0` and `ε + ∑ i, |xᵢ| < K`, then `x ∈ E` or `maxᵢ |xᵢ| < log (c C / (K - ε - ∑ i, |xᵢ|)) / δ`,
and this holds for `C` of any sign. So the solutions in the box are among the finitely many
elements of `E`, each of which is checked individually, and those with small `maxᵢ |xᵢ|`. The
homogeneous form is the case `β = ψ = ε = 0`, with `t = 0`.

The norm `‖x‖` of an integer vector is `maxᵢ |xᵢ|`.

## Main results

* `TauCeti.mem_ellipsoidPoints_approximationMatrix`: membership in `E`, by the formula for the
  squared distance from `A x` to `y`.
* `TauCeti.finite_ellipsoidPoints_approximationMatrix`: the set `E` is finite when the weights and
  `φₙ` are nonzero.
* `TauCeti.mem_ellipsoidPoints_or_sub_sum_abs_lt_mul_abs_add_sum`: a vector in the box lies in
  `E` or satisfies the strict lower bound for `C |β + Λ(x)|`.
* `TauCeti.mem_ellipsoidPoints_or_norm_lt_log_div`: a vector in the box at which the form is
  exponentially small lies in `E` or satisfies the reduced bound for `maxᵢ |xᵢ|`.

## References

* B. M. M. de Weger, *Algorithms for Diophantine equations*, CWI Tract 65, 1989, §3.7, Lemma 3.8
  and the following paragraph, printed p. 55.
* U. Fincke and M. Pohst, *Improved methods for calculating vectors of short length in a lattice,
  including a complexity analysis*, Math. Comp. 44 (1985), 463–471, §2.
-/

public section

open Matrix WithLp

namespace TauCeti

variable {n : ℕ} {W : Fin n → ℤ} {φ : Fin (n + 1) → ℤ} {θ X : Fin (n + 1) → ℝ}
  {β ψ C ε K c δ : ℝ} {t : Fin (n + 1) → ℝ} {x : Fin (n + 1) → ℤ}

/-- **Membership in the enumerated set.** If `A t = (0, …, 0, -ψ)`, an integer vector `x` is an
integer point of the ellipsoid of `Aᵀ A` with centre `t` and bound `R` exactly when the squared
distance `∑ i < n, Wᵢ² xᵢ² + (ψ + ∑ i, xᵢ φᵢ)²` from the lattice vector `A x` to `(0, …, 0, -ψ)`
is at most `R`. -/
theorem mem_ellipsoidPoints_approximationMatrix
    (ht : (approximationMatrix W φ).map (Int.cast : ℤ → ℝ) *ᵥ t = Pi.single (Fin.last n) (-ψ))
    {R : ℝ} :
    x ∈ (((approximationMatrix W φ).map (Int.cast : ℤ → ℝ))ᵀ *
        (approximationMatrix W φ).map (Int.cast : ℤ → ℝ)).ellipsoidPoints t R ↔
      ∑ i : Fin n, (W i : ℝ) ^ 2 * (x i.castSucc : ℝ) ^ 2 + (ψ + ∑ i, (x i : ℝ) * φ i) ^ 2 ≤ R := by
  have h : (approximationMatrix W φ).map (Int.cast : ℤ → ℝ) *ᵥ (Int.cast ∘ x) =
      fun i ↦ ((approximationMatrix W φ *ᵥ x) i : ℝ) :=
    funext fun i ↦ ((Int.castRingHom ℝ).map_mulVec _ x i).symm
  rw [mem_ellipsoidPoints_transpose_mul_self ht, h, ← norm_sq_approximationMatrix_mulVec_sub_single,
    EuclideanSpace.real_norm_sq_eq, dotProduct_self_eq_sum_sq]
  simp [Pi.single_apply]

variable (t) in
/-- **The enumerated set is finite.** When the weights and the last coefficient `φₙ` are
nonzero, the ellipsoid of `Aᵀ A` has finitely many integer points, whatever the centre `t` and the
bound `R`. -/
theorem finite_ellipsoidPoints_approximationMatrix (hW : ∀ i, W i ≠ 0)
    (hφ₀ : φ (Fin.last n) ≠ 0) (R : ℝ) :
    ((((approximationMatrix W φ).map (Int.cast : ℤ → ℝ))ᵀ *
      (approximationMatrix W φ).map (Int.cast : ℤ → ℝ)).ellipsoidPoints t R).Finite := by
  refine finite_ellipsoidPoints_transpose_mul_self (mulVec_injective_of_det_ne_zero ?_) t R
  rw [← Int.cast_det, det_approximationMatrix]
  exact_mod_cast mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hW i) hφ₀

/-- **Enumeration of the short vectors of the approximation lattice.** Let `C ≥ 0`, let `φᵢ` be
within `1` of `C θᵢ` and `ψ` within `ε` of `C β`, and let `A t = (0, …, 0, -ψ)`. Every integer
vector `x` with `|xᵢ| ≤ Xᵢ` for `i < n` either is an integer point of the ellipsoid of `Aᵀ A` with
centre `t` and bound `∑ i < n, Wᵢ² Xᵢ² + K²`, that is, `A x` has squared distance at most this
bound from `(0, …, 0, -ψ)`, or satisfies `C |β + ∑ i, xᵢ θᵢ| > K - ε - ∑ i, |xᵢ|`. -/
theorem mem_ellipsoidPoints_or_sub_sum_abs_lt_mul_abs_add_sum (hC : 0 ≤ C)
    (hφ : ∀ i, |(φ i : ℝ) - C * θ i| ≤ 1) (hψ : |ψ - C * β| ≤ ε)
    (ht : (approximationMatrix W φ).map (Int.cast : ℤ → ℝ) *ᵥ t = Pi.single (Fin.last n) (-ψ))
    (hx : ∀ i : Fin n, |(x i.castSucc : ℝ)| ≤ X i.castSucc) :
    x ∈ (((approximationMatrix W φ).map (Int.cast : ℤ → ℝ))ᵀ *
        (approximationMatrix W φ).map (Int.cast : ℤ → ℝ)).ellipsoidPoints t
          (∑ i : Fin n, (W i : ℝ) ^ 2 * X i.castSucc ^ 2 + K ^ 2) ∨
      K - ε - ∑ i, |(x i : ℝ)| < C * |β + ∑ i, (x i : ℝ) * θ i| := by
  refine or_iff_not_imp_left.mpr fun hE ↦
    sub_sum_abs_lt_mul_abs_add_sum_of_approximationMatrix (W := W) hC hφ hψ hx ?_
  rw [norm_sq_approximationMatrix_mulVec_sub_single]
  exact not_le.mp ((mem_ellipsoidPoints_approximationMatrix ht).not.mp hE)

/-- **The reduced bound after enumeration.** Let `φᵢ` be within `1` of `C θᵢ` and `ψ` within `ε`
of `C β`, with `C` of any sign, let `A t = (0, …, 0, -ψ)` and `δ > 0`. Let `x` be an integer vector
with `|xᵢ| ≤ Xᵢ` for `i < n`, `ε + ∑ i, |xᵢ| < K` and `|β + ∑ i, xᵢ θᵢ| < c exp (-δ maxᵢ |xᵢ|)`.
Then either `x` is an integer point of the ellipsoid of `Aᵀ A` with centre `t` and bound
`∑ i < n, Wᵢ² Xᵢ² + K²`, or `maxᵢ |xᵢ| < log (c C / (K - ε - ∑ i, |xᵢ|)) / δ`. If `C < 0`, the
logarithm is that of `c |C| / (K - ε - ∑ i, |xᵢ|)`, because `Real.log` is even. -/
theorem mem_ellipsoidPoints_or_norm_lt_log_div (hφ : ∀ i, |(φ i : ℝ) - C * θ i| ≤ 1)
    (hψ : |ψ - C * β| ≤ ε)
    (ht : (approximationMatrix W φ).map (Int.cast : ℤ → ℝ) *ᵥ t = Pi.single (Fin.last n) (-ψ))
    (hx : ∀ i : Fin n, |(x i.castSucc : ℝ)| ≤ X i.castSucc) (hK : ε + ∑ i, |(x i : ℝ)| < K)
    (hδ : 0 < δ) (hlt : |β + ∑ i, (x i : ℝ) * θ i| < c * Real.exp (-(δ * ‖x‖))) :
    x ∈ (((approximationMatrix W φ).map (Int.cast : ℤ → ℝ))ᵀ *
        (approximationMatrix W φ).map (Int.cast : ℤ → ℝ)).ellipsoidPoints t
          (∑ i : Fin n, (W i : ℝ) ^ 2 * X i.castSucc ^ 2 + K ^ 2) ∨
      ‖x‖ < Real.log (c * C / (K - ε - ∑ i, |(x i : ℝ)|)) / δ := by
  -- As `Real.log` is even, nothing changes if `C`, `θ`, `β` are replaced by `-C`, `-θ`, `-β`.
  wlog hC : 0 ≤ C generalizing C θ β
  · have hlt' : |(-β) + ∑ i, (x i : ℝ) * (-θ) i| < c * Real.exp (-(δ * ‖x‖)) := by
      simpa only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, ← neg_add, abs_neg] using hlt
    simpa [neg_div] using this (C := -C) (by simpa using hφ) (by simpa using hψ) hlt'
      (neg_nonneg.mpr (le_of_not_ge hC))
  refine (mem_ellipsoidPoints_or_sub_sum_abs_lt_mul_abs_add_sum hC hφ hψ ht hx).imp_right
    fun h ↦ Real.lt_log_div_of_le_mul_of_lt_mul_exp (by linarith) hC hδ h.le hlt

end TauCeti

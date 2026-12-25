/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.Analysis.Spline.BSpline.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.Spline.BSpline.TotalPositivity

/-!
# The Schoenberg–Whitney theorem

Let `t` be a nondecreasing knot sequence and `τ 0 < ⋯ < τ (N - 1)` strictly increasing sites. The
Schoenberg–Whitney theorem says when interpolation at the sites by the first `N` B-splines of
degree `k` is a regular problem: the collocation matrix `(N_{j,k}(τ r))_{r, j < N}` is invertible
if and only if `N_{r,k}(τ r) ≠ 0` for every `r`, that is, if and only if each site lies where the
B-spline with the same index is positive. By `TauCeti.bSpline_pos_iff` this means
`t r < τ r < t (r + k + 1)`, up to the case `τ r = t r` at a knot repeated `k + 1` times.
Then every choice of values at the sites is interpolated by exactly one spline `∑ c_j N_{j,k}`.

It is not assumed that `t r < t (r + k + 1)`: if the B-spline `N_{r,k}` vanishes identically, both
sides of the equivalence are false.

The theorem is the case of consecutive indices of the criterion for positive collocation minors,
`TauCeti.det_bSpline_collocation_pos_iff`.

## Main results

* `TauCeti.det_bSpline_collocation_ne_zero_iff`: the Schoenberg–Whitney theorem.
* `TauCeti.forall_existsUnique_sum_mul_bSpline_eq_iff`: interpolation at the sites is uniquely
  solvable for all data exactly under the Schoenberg–Whitney condition.

## References

* I. J. Schoenberg and A. Whitney, *On Pólya frequency functions. III. The positivity of
  translation determinants with an application to the interpolation problem by spline curves*,
  Trans. Amer. Math. Soc. 74 (1953), 246–259.
* R. A. DeVore and G. G. Lorentz, *Constructive Approximation*, Springer, 1993, Chapter 5,
  Theorem 9.1, p. 161.
* L. L. Schumaker, *Spline Functions: Basic Theory*, 3rd ed., Cambridge University Press, 2007,
  Theorem 4.61, p. 165, and Corollary 4.62, p. 166.
-/

public section

namespace TauCeti

variable {t : ℕ → ℝ}

/-- **The Schoenberg–Whitney theorem.** For a nondecreasing knot sequence and strictly increasing
sites `τ 0 < ⋯ < τ (N - 1)`, the collocation matrix `(N_{j,k}(τ r))_{r, j < N}` of the first `N`
B-splines of degree `k` is invertible if and only if its diagonal entries `N_{r,k}(τ r)` do not
vanish. -/
theorem det_bSpline_collocation_ne_zero_iff (ht : Monotone t) (k N : ℕ) {τ : Fin N → ℝ}
    (hτ : StrictMono τ) :
    (Matrix.of fun r j : Fin N ↦ bSpline t k j (τ r)).det ≠ 0 ↔
      ∀ r : Fin N, bSpline t k r (τ r) ≠ 0 := by
  rw [← (det_bSpline_collocation_nonneg ht k N hτ.monotone Fin.val_strictMono.monotone).lt_iff_ne',
    det_bSpline_collocation_pos_iff ht k N hτ Fin.val_strictMono]
  exact forall_congr' fun r ↦ (bSpline_nonneg ht k r (τ r)).lt_iff_ne'

/-- **Spline interpolation.** For a nondecreasing knot sequence and strictly increasing sites
`τ 0 < ⋯ < τ (N - 1)`, the following are equivalent: for all data `y 0, …, y (N - 1)` there is
exactly one spline `∑_{j < N} c_j N_{j,k}` with the value `y r` at every site `τ r`; and
`N_{r,k}(τ r) ≠ 0` for every `r`. -/
theorem forall_existsUnique_sum_mul_bSpline_eq_iff (ht : Monotone t) (k N : ℕ) {τ : Fin N → ℝ}
    (hτ : StrictMono τ) :
    (∀ y : Fin N → ℝ, ∃! c : Fin N → ℝ, ∀ r, ∑ j, c j * bSpline t k j (τ r) = y r) ↔
      ∀ r : Fin N, bSpline t k r (τ r) ≠ 0 := by
  set A := Matrix.of fun r j : Fin N ↦ bSpline t k j (τ r)
  have hA (c y : Fin N → ℝ) : (∀ r, ∑ j, c j * bSpline t k j (τ r) = y r) ↔ A.mulVec c = y := by
    simp [A, funext_iff, Matrix.mulVec, dotProduct, mul_comm]
  simp only [hA]
  rw [← Function.bijective_iff_existsUnique, ← det_bSpline_collocation_ne_zero_iff ht k N hτ,
    ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det]
  exact ⟨fun h ↦ Matrix.mulVec_surjective_iff_isUnit.1 h.2, fun h ↦
    ⟨Matrix.mulVec_injective_iff_isUnit.2 h, Matrix.mulVec_surjective_iff_isUnit.2 h⟩⟩

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.FreeGroup.Sphere.Algebra
public import TauCeti.Probability.RandomWalk.Group.Basic

/-!
# The simple random walk on a free group

For `k > 0`, the simple random walk on the free group `F_k` of rank `k` has step distribution
`freeGroupStep k`, mass `1/(2k)` on each of the `2k` letters, an element of the group algebra
`MonoidAlgebra ℝ F_k`. For `k = 0` there are no letters and `freeGroupStep 0 = 0`
(`TauCeti.freeGroupStep_zero`), which is not a probability distribution; the identities below are
algebraic and hold for this convention too.

Writing `A₁ = TauCeti.sphereSum ℝ (Fin k) 1` for the sum of the letters,
`freeGroupStep k = (2k)⁻¹ A₁`. Hence `returnProb ⇑(freeGroupStep k).coeff n`, for `k > 0` the
probability that the walk is back at its starting point after `n` steps, is `(2k)⁻ⁿ` times the
coefficient at `1` of `A₁ⁿ` (`TauCeti.returnProb_freeGroupStep`), the number of words of length `n`
in the letters that reduce to `1`.

## Main definitions

* `TauCeti.freeGroupStep k`: for `k > 0`, the step distribution of the simple random walk on `F_k`.

## Main results

* `TauCeti.freeGroupStep_eq_smul_sphereSum`: `freeGroupStep k = (2k)⁻¹ A₁`.
* `TauCeti.returnProb_freeGroupStep`: the iterated convolution powers of `freeGroupStep k` at `1`
  through powers of `A₁`.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  §6.3, pp. 188–189.
-/

public section

open Finset FreeGroup MonoidAlgebra

namespace TauCeti

/-- For `k > 0`, the step distribution of the simple random walk on the free group of rank `k`: mass
`1/(2k)` on each of the `2k` generators and their inverses, a finitely supported element of the
group algebra. For `k = 0` the sum is empty and `freeGroupStep 0 = 0`, which is not a probability
distribution. -/
noncomputable def freeGroupStep (k : ℕ) : MonoidAlgebra ℝ (FreeGroup (Fin k)) :=
  ∑ i : Fin k, (MonoidAlgebra.single (FreeGroup.of i) ((2 * k : ℝ)⁻¹) +
    MonoidAlgebra.single (FreeGroup.of i)⁻¹ ((2 * k : ℝ)⁻¹))

/-- Unfolds `TauCeti.freeGroupStep`. -/
theorem freeGroupStep_def (k : ℕ) :
    freeGroupStep k = ∑ i : Fin k, (MonoidAlgebra.single (FreeGroup.of i) ((2 * k : ℝ)⁻¹) +
      MonoidAlgebra.single (FreeGroup.of i)⁻¹ ((2 * k : ℝ)⁻¹)) :=
  (rfl)

/-- The zero-rank convention: without letters, `freeGroupStep 0` is `0`. -/
@[simp]
theorem freeGroupStep_zero : freeGroupStep 0 = 0 := by
  simp [freeGroupStep]

/-- `freeGroupStep k`, for `k > 0` the step of the simple random walk, is `(2k)⁻¹` times the sum
`A₁` of the letters. For `k = 0` both sides are `0`. -/
theorem freeGroupStep_eq_smul_sphereSum (k : ℕ) :
    freeGroupStep k = (2 * k : ℝ)⁻¹ • sphereSum ℝ (Fin k) 1 := by
  rw [sphereSum_one, freeGroupStep, Finset.smul_sum, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ ↦ ?_
  simp [smul_single, add_comm, FreeGroup.of, inv_mk, invRev]

/-- `returnProb` of `freeGroupStep k` at `n`, for `k > 0` the probability that the simple random
walk is back at its starting point after `n` steps, is `(2k)⁻ⁿ` times the coefficient at `1` of
`A₁ⁿ`, the number of words of length `n` in the letters that reduce to `1`. For `k = 0` both sides
are `1` if `n = 0` and `0` otherwise. -/
theorem returnProb_freeGroupStep (k n : ℕ) :
    returnProb ⇑(freeGroupStep k).coeff n =
      (2 * k : ℝ)⁻¹ ^ n * (sphereSum ℝ (Fin k) 1 ^ n).coeff 1 := by
  rw [MonoidAlgebra.returnProb_coeff, freeGroupStep_eq_smul_sphereSum, smul_pow,
    coeff_smul_apply, smul_eq_mul]

end TauCeti

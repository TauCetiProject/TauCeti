/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.RCLike.Basic
import TauCeti.Analysis.Normed.Operator.RingOpNorm

/-!
# Functionals on sup-normed coordinate spaces

The dual norm of the sup norm on a finite coordinate space `ι → 𝕜` is the `ℓ¹` norm: a continuous
linear functional `f` has operator norm `∑ i, ‖f (Pi.single i 1)‖`, the `ℓ¹` norm of its values on
the standard basis vectors. The upper bound is `LinearMap.norm_pi_apply_le_sum`; the lower bound
evaluates `f` at a vector of sup norm at most `1` whose coordinates rotate each value
`f (Pi.single i 1)` to its norm. This is the finite-dimensional case of the duality between
`ℓ^∞` and `ℓ¹`, and computes, for instance, the dual norm of a row of a matrix acting on
sup-normed vectors.

## Main results

* `StrongDual.apply_eq_sum_mul_apply_single`, `StrongDual.apply_intCast_compLeft_eq_sum`: a
  functional is determined by its values on the standard basis vectors.
* `StrongDual.norm_eq_sum_norm_apply_single`: on the sup-normed space `ι → 𝕜`, the operator norm
  of a functional is the `ℓ¹` norm of its values on the standard basis vectors.
-/

public section

open RCLike

namespace StrongDual

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]

/-- A functional on the coordinate space `ι → 𝕜` is determined by its values on the standard
basis vectors: `f x = ∑ i, x i * f (Pi.single i 1)`. -/
theorem apply_eq_sum_mul_apply_single (f : StrongDual 𝕜 (ι → 𝕜)) (x : ι → 𝕜) :
    f x = ∑ i, x i * f (Pi.single i 1) := by
  have h (i : ι) : (Pi.single i (1 : 𝕜) : ι → 𝕜) = fun j ↦ if i = j then 1 else 0 :=
    funext fun j ↦ by simp [Pi.single_apply, eq_comm]
  simp_rw [h, ← smul_eq_mul]
  exact LinearMap.pi_apply_eq_sum_univ (f : (ι → 𝕜) →ₗ[𝕜] 𝕜) x

/-- A functional on `ι → 𝕜` sends the image of an integer vector `v` to
`∑ i, v i * f (Pi.single i 1)`. -/
theorem apply_intCast_compLeft_eq_sum (f : StrongDual 𝕜 (ι → 𝕜)) (v : ι → ℤ) :
    f ((Int.castAddHom 𝕜).compLeft ι v) = ∑ i, (v i : 𝕜) * f (Pi.single i 1) :=
  f.apply_eq_sum_mul_apply_single _

/-- On the coordinate space `ι → 𝕜` with its sup norm, the operator norm of a functional is the
`ℓ¹` norm of its values on the standard basis vectors. -/
theorem norm_eq_sum_norm_apply_single (f : StrongDual 𝕜 (ι → 𝕜)) :
    ‖f‖ = ∑ i, ‖f (Pi.single i 1)‖ := by
  refine le_antisymm (f.opNorm_le_bound (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    (f : (ι → 𝕜) →ₗ[𝕜] 𝕜).norm_pi_apply_le_sum) ?_
  -- Rotate each coordinate so that `f` takes the value `∑ i, ‖f (Pi.single i 1)‖` on a vector of
  -- sup norm at most `1`.
  choose a ha hfa using fun i ↦ exists_norm_eq_mul_self (f (Pi.single i 1))
  have hval : f a = ((∑ i, ‖f (Pi.single i 1)‖ : ℝ) : 𝕜) := by
    rw [f.apply_eq_sum_mul_apply_single, ofReal_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (hfa i).symm
  have hle : ‖a‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i ↦ (ha i).le
  calc ∑ i, ‖f (Pi.single i 1)‖ = ‖f a‖ := by
        rw [hval, norm_ofReal, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
    _ ≤ ‖f‖ := f.unit_le_opNorm a hle

end StrongDual

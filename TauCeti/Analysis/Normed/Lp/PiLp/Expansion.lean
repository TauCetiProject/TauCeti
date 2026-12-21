/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.PiLp

/-!
# Coordinate expansions on finite `PiLp` products

Expand linear maps and bilinear coordinate sums on finite `PiLp` spaces in the standard basis
vectors `PiLp.single p i 1`, independently of the exponent.

## Main results

* `LinearMap.apply_eq_sum_smul_piLpSingle`: a linear map on `PiLp p (fun _ : ι ↦ 𝕜)` expands as
  `L x = ∑ j, x j • L (PiLp.single p j 1)`.
* `LinearMap.sum_mul_apply_mul_apply`: expanding a bilinear coordinate sum
  `∑ k, ∑ l, M k l * (L v) k * (L w) l` in the standard basis of `PiLp`.

Adapted from https://github.com/TauCetiProject/TauCeti/pull/59837 (generalized here to
`AddCommMonoid F` and elementary sum rearrangement).
-/

public section

open scoped ENNReal

namespace LinearMap

variable {p q : ℝ≥0∞}

/-- Expanding a linear map on `PiLp` in the standard coordinate vectors:
`L x = ∑ j, x j • L (PiLp.single p j 1)`. -/
theorem apply_eq_sum_smul_piLpSingle {𝕜 ι F : Type*} [Ring 𝕜] [Fintype ι] [DecidableEq ι]
    [AddCommMonoid F] [Module 𝕜 F]
    (L : PiLp p (fun _ : ι ↦ 𝕜) →ₗ[𝕜] F) (x : PiLp p (fun _ : ι ↦ 𝕜)) :
    L x = ∑ j, x j • L (PiLp.single p j 1) := by
  have hx : x = ∑ j, x j • PiLp.single p j (1 : 𝕜) := by
    simpa using ((PiLp.basisFun p 𝕜 ι).sum_repr x).symm
  conv_lhs => rw [hx, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ map_smul L (x j) _

/-- Expanding a bilinear coordinate sum `∑ k, ∑ l, M k l * (L v) k * (L w) l` in the standard
coordinate vectors of `PiLp`. -/
theorem sum_mul_apply_mul_apply {𝕜 m n : Type*} [CommRing 𝕜] [Fintype m] [Fintype n]
    [DecidableEq m]
    (L : PiLp p (fun _ : m ↦ 𝕜) →ₗ[𝕜] PiLp q (fun _ : n ↦ 𝕜))
    (M : n → n → 𝕜) (v w : PiLp p (fun _ : m ↦ 𝕜)) :
    ∑ k, ∑ l, M k l * (L v) k * (L w) l =
      ∑ i, ∑ j, (∑ k, ∑ l, M k l * L (PiLp.single p i 1) k *
        L (PiLp.single p j 1) l) * v i * w j := by
  have hcoord (x : PiLp p (fun _ : m ↦ 𝕜)) (k : n) :
      (L x) k = ∑ i, x i * L (PiLp.single p i 1) k := by
    rw [L.apply_eq_sum_smul_piLpSingle x]
    simp [smul_eq_mul]
  simp_rw [hcoord v, hcoord w, Finset.mul_sum, Finset.sum_mul]
  calc ∑ k, ∑ l, ∑ j, ∑ i, M k l * (v i * L (PiLp.single p i 1) k) *
        (w j * L (PiLp.single p j 1) l)
      = ∑ kl : n × n, ∑ ji : m × m, M kl.1 kl.2 * (v ji.2 * L (PiLp.single p ji.2 1) kl.1) *
          (w ji.1 * L (PiLp.single p ji.1 1) kl.2) := by
        simp_rw [Fintype.sum_prod_type]
    _ = ∑ ji : m × m, ∑ kl : n × n, M kl.1 kl.2 * (v ji.2 * L (PiLp.single p ji.2 1) kl.1) *
          (w ji.1 * L (PiLp.single p ji.1 1) kl.2) := Finset.sum_comm
    _ = _ := by
        simp_rw [Fintype.sum_prod_type]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

end LinearMap

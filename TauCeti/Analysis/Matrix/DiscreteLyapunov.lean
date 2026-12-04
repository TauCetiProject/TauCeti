/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Topology.Algebra.TopologicallyNilpotent
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Topology.Instances.Matrix

/-!
# Powers of a matrix that strictly decreases a positive semidefinite form

Let `A` be a positive semidefinite matrix over `ℝ` or `ℂ`, with quadratic form
`q x = re (star x ⬝ᵥ A *ᵥ x)`, and let `G` be a square matrix with `A - Gᴴ * A * G` positive
definite. Then `q (G *ᵥ x) < q x` for every `x ≠ 0`, and this strict decrease forces the powers of
`G` to tend to zero (the direction of Stein's discrete Lyapunov theorem from a Lyapunov matrix to
stability). This is how the convergence of an iteration is proved from the decrease of an energy
norm, as for the successive over-relaxation iteration of a positive definite matrix.

The proof needs no compactness. Along the orbit `y k = G ^ k *ᵥ v`, the decrements
`q (y k) - q (y (k + 1)) = re (star (y k) ⬝ᵥ P *ᵥ y k)`, with `P = A - Gᴴ * A * G`, are
nonnegative and their partial sums are bounded by `q v`, so they tend to zero; and a sequence
along which the form of a positive definite matrix tends to zero tends to zero, as one sees in an
orthonormal eigenbasis of `P` (`Matrix.PosDef.tendsto_re_dotProduct_mulVec_nhds_zero_iff`).

## Main results

* `Matrix.isTopologicallyNilpotent_of_posDef_sub_conjTranspose_mul_mul`: if `A` is positive
  semidefinite and `A - Gᴴ * A * G` is positive definite, then `G ^ k → 0`.

## References

* P. Stein, *Some general theorems on iterants*, J. Research Nat. Bur. Standards 48 (1952),
  82–83.
-/

public section

open Filter Finset Topology
open scoped ComplexOrder

namespace Matrix

variable {ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜]

/-- If `A` is positive semidefinite and `A - Gᴴ * A * G` is positive definite, then the powers of
`G` tend to zero: the form `x ↦ re (star x ⬝ᵥ A *ᵥ x)` strictly decreases under `G`, and this
forces `G` to be topologically nilpotent. -/
theorem isTopologicallyNilpotent_of_posDef_sub_conjTranspose_mul_mul [DecidableEq ι]
    {A G : Matrix ι ι 𝕜} (hA : A.PosSemidef) (hG : (A - Gᴴ * A * G).PosDef) :
    IsTopologicallyNilpotent G := by
  set q : (ι → 𝕜) → ℝ := fun x ↦ RCLike.re (star x ⬝ᵥ A *ᵥ x)
  -- The form of `A - Gᴴ * A * G` is the decrement of `q` under `G`.
  have hstep (x : ι → 𝕜) :
      RCLike.re (star x ⬝ᵥ (A - Gᴴ * A * G) *ᵥ x) = q x - q (G *ᵥ x) := by
    simp only [q, sub_mulVec, dotProduct_sub, map_sub, star_mulVec, ← mulVec_mulVec,
      dotProduct_mulVec, vecMul_vecMul]
  refine tendsto_iff_forall_tendsto_mulVec.2 fun v ↦ ?_
  rw [zero_mulVec]
  -- The decrements along the orbit `G ^ k *ᵥ v` are summable, since their partial sums
  -- telescope to `q v - q (G ^ n *ᵥ v) ≤ q v`.
  have hsum : Summable fun k ↦
      RCLike.re (star (G ^ k *ᵥ v) ⬝ᵥ (A - Gᴴ * A * G) *ᵥ (G ^ k *ᵥ v)) := by
    refine summable_of_sum_range_le (c := q v)
      (fun k ↦ hG.posSemidef.re_dotProduct_nonneg _) fun n ↦ ?_
    simp_rw [hstep, mulVec_mulVec, ← pow_succ']
    rw [sum_range_sub' (fun k ↦ q (G ^ k *ᵥ v)), pow_zero, one_mulVec]
    linarith [hA.re_dotProduct_nonneg (G ^ n *ᵥ v)]
  exact hG.tendsto_re_dotProduct_mulVec_nhds_zero_iff.1 hsum.tendsto_atTop_zero

end Matrix

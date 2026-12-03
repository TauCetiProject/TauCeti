/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Topology.Algebra.TopologicallyNilpotent
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.Analysis.Matrix.DotProduct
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
orthonormal eigenbasis of `P`.

## Main results

* `Matrix.PosDef.tendsto_re_dotProduct_mulVec_nhds_zero_iff`: for positive definite `P`,
  `re (star (y a) ⬝ᵥ P *ᵥ y a) → 0` if and only if `y a → 0`.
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

/-- The form of a positive definite matrix `P` detects convergence to zero: a family of vectors
`y a` tends to `0` if and only if `re (star (y a) ⬝ᵥ P *ᵥ y a)` tends to `0`. -/
theorem PosDef.tendsto_re_dotProduct_mulVec_nhds_zero_iff {α : Type*} {l : Filter α}
    {P : Matrix ι ι 𝕜} (hP : P.PosDef) {y : α → ι → 𝕜} :
    Tendsto (fun a ↦ RCLike.re (star (y a) ⬝ᵥ P *ᵥ y a)) l (𝓝 0) ↔ Tendsto y l (𝓝 0) := by
  classical
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · -- In the eigenbasis of `P` the form is `∑ j, λ j * ‖(Uᴴ *ᵥ y a) j‖ ^ 2` with all `λ j > 0`.
    set U : Matrix ι ι 𝕜 := (hP.isHermitian.eigenvectorUnitary : Matrix ι ι 𝕜)
    have hform (x : ι → 𝕜) : RCLike.re (star x ⬝ᵥ P *ᵥ x) =
        ∑ j, hP.isHermitian.eigenvalues j * ‖(Uᴴ *ᵥ x) j‖ ^ 2 := by
      conv_lhs => rw [hP.isHermitian.spectral_theorem]
      rw [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
        star_dotProduct_mul_diagonal_mul_conjTranspose_mulVec]
      simp [U]
    have hcoord (j : ι) : Tendsto (fun a ↦ (Uᴴ *ᵥ y a) j) l (𝓝 0) := by
      have hle (a : α) : ‖(Uᴴ *ᵥ y a) j‖ ^ 2 ≤
          (hP.isHermitian.eigenvalues j)⁻¹ * RCLike.re (star (y a) ⬝ᵥ P *ᵥ y a) := by
        rw [hform, le_inv_mul_iff₀ (hP.eigenvalues_pos j)]
        exact single_le_sum (f := fun i ↦ hP.isHermitian.eigenvalues i * ‖(Uᴴ *ᵥ y a) i‖ ^ 2)
          (fun i _ ↦ mul_nonneg (hP.eigenvalues_pos i).le (sq_nonneg _)) (mem_univ j)
      have hsq : Tendsto (fun a ↦ ‖(Uᴴ *ᵥ y a) j‖ ^ 2) l (𝓝 0) :=
        squeeze_zero (fun _ ↦ sq_nonneg _) hle (by simpa using h.const_mul _)
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simpa [Real.sqrt_sq (norm_nonneg _)] using hsq.sqrt
    have hy (a : α) : y a = U *ᵥ (Uᴴ *ᵥ y a) := by
      rw [mulVec_mulVec, ← star_eq_conjTranspose, Unitary.mul_star_self_of_mem (by simp [U]),
        one_mulVec]
    have hlim := ((Continuous.matrix_mulVec (continuous_const (y := U)) continuous_id).tendsto
      0).comp (tendsto_pi_nhds.2 hcoord)
    simp only [id, mulVec_zero] at hlim
    exact hlim.congr fun a ↦ (hy a).symm
  · have hc : Continuous fun x : ι → 𝕜 ↦ RCLike.re (star x ⬝ᵥ P *ᵥ x) :=
      RCLike.continuous_re.comp
        (continuous_star.dotProduct (continuous_const.matrix_mulVec continuous_id))
    have hlim := (hc.tendsto 0).comp h
    rwa [star_zero, zero_dotProduct, map_zero] at hlim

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

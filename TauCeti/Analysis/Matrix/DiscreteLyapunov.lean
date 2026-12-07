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

Conversely, if the powers of `G` tend to zero and `A - Gᴴ * A * G` is positive definite, then `A`
is positive definite, with no hypothesis on `A`: the form `q` decreases along each orbit to its
value `0` at the limit. This is the direction of the Householder–John theorem from convergence to
positive definiteness.

## Main results

* `Matrix.isTopologicallyNilpotent_of_posDef_sub_conjTranspose_mul_mul`: if `A` is positive
  semidefinite and `A - Gᴴ * A * G` is positive definite, then `G ^ k → 0`.
* `Matrix.eq_zero_of_isTopologicallyNilpotent_of_conjTranspose_mul_mul_eq`: if `G ^ k → 0`, then
  `Gᴴ * S * G = S` forces `S = 0`, over any commutative Hausdorff topological star semiring.
* `Matrix.posDef_of_isTopologicallyNilpotent_of_posDef_sub_conjTranspose_mul_mul`: conversely, if
  `G ^ k → 0` and `A - Gᴴ * A * G` is positive definite, then `A` is positive definite.

## References

* P. Stein, *Some general theorems on iterants*, J. Research Nat. Bur. Standards 48 (1952),
  82–83.
-/

public section

open Filter Finset Topology
open scoped ComplexOrder

namespace Matrix

variable {ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜]

/-- The form of `A - Gᴴ * A * G` at `x` is the form of `A` at `x` minus the form of `A` at
`G *ᵥ x`. -/
private theorem dotProduct_sub_conjTranspose_mul_mul_mulVec (A G : Matrix ι ι 𝕜) (x : ι → 𝕜) :
    star x ⬝ᵥ (A - Gᴴ * A * G) *ᵥ x = star x ⬝ᵥ A *ᵥ x - star (G *ᵥ x) ⬝ᵥ A *ᵥ (G *ᵥ x) := by
  simp only [sub_mulVec, dotProduct_sub, star_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
    vecMul_vecMul]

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
    simp only [q, dotProduct_sub_conjTranspose_mul_mul_mulVec, map_sub]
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

/-- If the powers of `G` tend to zero, then the only matrix `S` with `Gᴴ * S * G = S` is zero:
`S = (G ^ k)ᴴ * S * G ^ k` for each `k`, and the right side tends to zero. -/
theorem eq_zero_of_isTopologicallyNilpotent_of_conjTranspose_mul_mul_eq {R : Type*}
    [CommSemiring R] [StarRing R] [TopologicalSpace R] [IsTopologicalSemiring R]
    [ContinuousStar R] [T2Space R] [DecidableEq ι] {G S : Matrix ι ι R}
    (hG : IsTopologicallyNilpotent G) (hS : Gᴴ * S * G = S) : S = 0 := by
  have hGc : Tendsto (fun k ↦ (G ^ k)ᴴ) atTop (𝓝 0) := by
    have h := (continuous_id.matrix_conjTranspose.tendsto 0).comp hG
    simp only [id_eq, conjTranspose_zero] at h
    exact h
  have hpow (k : ℕ) : (G ^ k)ᴴ * S * G ^ k = S := by
    induction k with
    | zero => simp
    | succ k ih =>
      calc (G ^ (k + 1))ᴴ * S * G ^ (k + 1)
          = (G ^ k)ᴴ * (Gᴴ * S * G) * G ^ k := by
            simp only [pow_succ', conjTranspose_mul, Matrix.mul_assoc]
        _ = S := by rw [hS, ih]
  have hlim := (hGc.mul_const S).mul hG
  rw [zero_mul, zero_mul] at hlim
  exact (tendsto_nhds_unique (hlim.congr hpow) tendsto_const_nhds).symm

/-- The converse of `Matrix.isTopologicallyNilpotent_of_posDef_sub_conjTranspose_mul_mul`: if the
powers of `G` tend to zero and `A - Gᴴ * A * G` is positive definite, then `A` is positive
definite. The lemma has no hypothesis on `A`: that `A` is Hermitian is part of the conclusion. -/
theorem posDef_of_isTopologicallyNilpotent_of_posDef_sub_conjTranspose_mul_mul [DecidableEq ι]
    {A G : Matrix ι ι 𝕜} (hG : IsTopologicallyNilpotent G) (hP : (A - Gᴴ * A * G).PosDef) :
    A.PosDef := by
  -- The skew part `Aᴴ - A` satisfies `Gᴴ * (Aᴴ - A) * G = Aᴴ - A`, so it is zero.
  have hA : A.IsHermitian := by
    refine sub_eq_zero.1 (eq_zero_of_isTopologicallyNilpotent_of_conjTranspose_mul_mul_eq hG ?_)
    have h := hP.isHermitian.eq
    simp only [conjTranspose_sub, conjTranspose_mul, conjTranspose_conjTranspose,
      Matrix.mul_assoc] at h
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    rw [← sub_eq_zero] at h ⊢
    rw [← neg_eq_zero, ← h]
    abel
  set q : (ι → 𝕜) → ℝ := fun x ↦ RCLike.re (star x ⬝ᵥ A *ᵥ x)
  have hstep (x : ι → 𝕜) :
      RCLike.re (star x ⬝ᵥ (A - Gᴴ * A * G) *ᵥ x) = q x - q (G *ᵥ x) := by
    simp only [q, dotProduct_sub_conjTranspose_mul_mul_mulVec, map_sub]
  refine PosDef.of_dotProduct_mulVec_pos hA fun x hx ↦
    RCLike.pos_iff.2 ⟨?_, hA.im_star_dotProduct_mulVec_self x⟩
  -- Along the orbit `G ^ k *ᵥ x` the form `q` decreases and tends to `q 0 = 0`.
  have hanti : Antitone fun k ↦ q (G ^ k *ᵥ x) := antitone_nat_of_succ_le fun k ↦ by
    have h := hstep (G ^ k *ᵥ x)
    rw [pow_succ', ← mulVec_mulVec]
    linarith [hP.posSemidef.re_dotProduct_nonneg (G ^ k *ᵥ x)]
  have hq : Continuous q := by fun_prop
  have hlim : Tendsto (fun k ↦ q (G ^ k *ᵥ x)) atTop (𝓝 0) := by
    have h := tendsto_iff_forall_tendsto_mulVec.1 hG x
    rw [zero_mulVec] at h
    simpa [q, Function.comp_def] using (hq.tendsto 0).comp h
  have h₁ := hanti.le_of_tendsto hlim 1
  have h₀ := hP.re_dotProduct_pos hx
  rw [pow_one] at h₁
  rw [hstep] at h₀
  simp only [q] at h₀ h₁
  linarith

end Matrix

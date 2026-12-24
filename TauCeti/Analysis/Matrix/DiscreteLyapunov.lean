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
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.Topology.Algebra.InfiniteSum.Real
import TauCeti.Topology.Algebra.TopologicallyNilpotent.Star
import TauCeti.Topology.Instances.Matrix

/-!
# Discrete Lyapunov equations and matrix stability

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

Conversely, let `R` be a topological star ring with continuous star and with a partial order
that is compatible with addition and closed in the topology. If the powers of `G` tend to zero
and `A - Gᴴ * A * G` is positive definite, then `A` is positive definite. No separate Hermitian or
positive semidefinite hypothesis on `A` is needed: the skew part `Aᴴ - A` is a fixed point of
`S ↦ Gᴴ * S * G`, so it is zero (`IsTopologicallyNilpotent.eq_zero_of_star_mul_mul_eq`); this
step needs no order and gives
`IsTopologicallyNilpotent.isHermitian_of_isHermitian_sub_conjTranspose_mul_mul`. The
form `x ↦ star x ⬝ᵥ A *ᵥ x` decreases along each orbit to its value `0` at the limit. This converse
of Stein's theorem is the step that proves the Householder–John theorem in the direction from
convergence to positive definiteness.

For positive semidefinite `A`, a weaker condition on the decrement still constrains
individual eigenvectors. If `A - Gᴴ * A * G = Kᴴ * H * K + Eᴴ * E` with `H` positive
definite, then both `K` and `E` annihilate every eigenvector of `G` whose eigenvalue
has modulus at least one.

## Main results

* `Matrix.mulVec_eq_zero_of_stein_of_one_le_norm`: the kernel constraint for a
  positive semidefinite decrement.
* `Matrix.isTopologicallyNilpotent_of_posDef_sub_conjTranspose_mul_mul`: if `A` is positive
  semidefinite and `A - Gᴴ * A * G` is positive definite, then `G ^ k → 0`.
* `IsTopologicallyNilpotent.isHermitian_of_isHermitian_sub_conjTranspose_mul_mul`: over a
  Hausdorff topological star ring with continuous star, if `G ^ k → 0` and `A - Gᴴ * A * G` is
  Hermitian, then `A` is Hermitian.
* `IsTopologicallyNilpotent.posDef_of_posDef_sub_conjTranspose_mul_mul`: conversely, over a
  topological star ring with continuous star and a partial order that is compatible with
  addition and closed in the topology, if `G ^ k → 0` and `A - Gᴴ * A * G` is positive definite,
  then `A` is positive definite.

## References

* P. Stein, *Some general theorems on iterants*, J. Research Nat. Bur. Standards 48 (1952),
  82–83.
-/

public section

open Filter Finset Topology
open scoped ComplexOrder

namespace Matrix

variable {ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜]

/-- Suppose `X` is positive semidefinite, `H` is positive definite and
`X = Dᴴ * X * D + Kᴴ * H * K + Eᴴ * E`. Then both `K` and `E` annihilate every
eigenvector of `D` whose eigenvalue has modulus at least one. -/
theorem mulVec_eq_zero_of_stein_of_one_le_norm {m p : Type*} [Fintype m] [Fintype p]
    {D X : Matrix ι ι 𝕜} {H : Matrix m m 𝕜} {K : Matrix m ι 𝕜} {E : Matrix p ι 𝕜}
    {v : ι → 𝕜} {μ : 𝕜} (hX : X.PosSemidef) (hH : H.PosDef)
    (he : X = Dᴴ * X * D + Kᴴ * H * K + Eᴴ * E)
    (hv : D *ᵥ v = μ • v) (hm : 1 ≤ ‖μ‖) : K *ᵥ v = 0 ∧ E *ᵥ v = 0 := by
  have hμ : 1 ≤ μ * star μ := by
    have hnorm : (1 : ℝ) ≤ ‖μ‖ ^ 2 := one_le_pow₀ hm
    simpa only [RCLike.star_def, RCLike.mul_conj, RCLike.ofReal_pow, RCLike.ofReal_one] using
      (RCLike.ofReal_le_ofReal (K := 𝕜)).mpr hnorm
  have h := congrArg (fun M : Matrix ι ι 𝕜 ↦ star v ⬝ᵥ M *ᵥ v) he
  simp only [add_mulVec, dotProduct_add, star_dotProduct_conjTranspose_mul_mul_mulVec,
    star_dotProduct_conjTranspose_mul_mulVec, hv, mulVec_smul, star_smul_dotProduct_smul] at h
  have hle := le_mul_of_one_le_left (hX.dotProduct_mulVec_nonneg v) hμ
  have hk := hH.posSemidef.dotProduct_mulVec_nonneg (K *ᵥ v)
  have hc := dotProduct_star_self_nonneg (E *ᵥ v)
  constructor
  · by_contra hn
    exact (hle.trans_lt ((lt_add_of_pos_right _ (hH.dotProduct_mulVec_pos hn)).trans_le
      (le_add_of_nonneg_right hc))).ne h
  · by_contra hn
    exact ((hle.trans (le_add_of_nonneg_right hk)).trans_lt
      (lt_add_of_pos_right _ (dotProduct_star_self_pos_iff.mpr hn))).ne h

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
    simp only [q, star_dotProduct_sub_conjTranspose_mul_mul_mulVec, map_sub]
  refine tendsto_iff_forall_tendsto_mulVec.2 fun v ↦ ?_
  rw [zero_mulVec]
  -- The decrements along the orbit `G ^ k *ᵥ v` are summable, since their partial sums
  -- telescope to `q v - q (G ^ n *ᵥ v) ≤ q v`.
  have hsum : Summable fun k ↦
      RCLike.re (star (G ^ k *ᵥ v) ⬝ᵥ (A - Gᴴ * A * G) *ᵥ (G ^ k *ᵥ v)) :=
    (TauCeti.summable_and_tsum_le_sub_of_add_le (e := fun k ↦ q (G ^ k *ᵥ v)) (m := 0)
      (fun k ↦ hG.posSemidef.re_dotProduct_nonneg _)
      (fun k ↦ by rw [hstep, mulVec_mulVec, ← pow_succ']; linarith)
      fun k ↦ hA.re_dotProduct_nonneg _).1
  exact hG.tendsto_re_dotProduct_mulVec_nhds_zero_iff.1 hsum.tendsto_atTop_zero

/-- If the powers of `G` tend to zero and `A - Gᴴ * A * G` is Hermitian, then `A` is Hermitian:
the skew part `Aᴴ - A` is a fixed point of `S ↦ Gᴴ * S * G`, so it is zero. -/
theorem _root_.IsTopologicallyNilpotent.isHermitian_of_isHermitian_sub_conjTranspose_mul_mul
    {R : Type*} [Ring R] [StarRing R] [TopologicalSpace R] [IsTopologicalSemiring R]
    [ContinuousStar R] [T2Space R] [DecidableEq ι] {A G : Matrix ι ι R}
    (hG : IsTopologicallyNilpotent G) (hP : (A - Gᴴ * A * G).IsHermitian) : A.IsHermitian := by
  rw [IsHermitian]
  refine sub_eq_zero.1 (hG.eq_zero_of_star_mul_mul_eq ?_)
  rw [star_eq_conjTranspose]
  have h := hP.eq
  simp only [conjTranspose_sub, conjTranspose_mul, conjTranspose_conjTranspose,
    Matrix.mul_assoc] at h
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  linear_combination (norm := abel) -h

/-- The converse of `Matrix.isTopologicallyNilpotent_of_posDef_sub_conjTranspose_mul_mul`, over a
topological star ring with continuous star and a partial order that is compatible with addition
and closed in the topology: if the powers of `G` tend to zero and `A - Gᴴ * A * G` is positive
definite, then `A` is positive definite. No separate Hermitian or positive semidefinite hypothesis
on `A` is needed: that `A` is Hermitian is part of the conclusion. -/
theorem _root_.IsTopologicallyNilpotent.posDef_of_posDef_sub_conjTranspose_mul_mul {R : Type*}
    [Ring R] [StarRing R] [PartialOrder R] [AddLeftMono R] [TopologicalSpace R]
    [IsTopologicalSemiring R] [ContinuousStar R] [OrderClosedTopology R] [DecidableEq ι]
    {A G : Matrix ι ι R} (hG : IsTopologicallyNilpotent G) (hP : (A - Gᴴ * A * G).PosDef) :
    A.PosDef := by
  have hA : A.IsHermitian :=
    hG.isHermitian_of_isHermitian_sub_conjTranspose_mul_mul hP.isHermitian
  set q : (ι → R) → R := fun x ↦ star x ⬝ᵥ A *ᵥ x
  -- The form of `A - Gᴴ * A * G` is the decrement of `q` under `G`.
  have hstep (x : ι → R) : star x ⬝ᵥ (A - Gᴴ * A * G) *ᵥ x = q x - q (G *ᵥ x) := by
    simp only [q, star_dotProduct_sub_conjTranspose_mul_mul_mulVec]
  refine PosDef.of_dotProduct_mulVec_pos hA fun x hx ↦ ?_
  -- Along the orbit `G ^ k *ᵥ x` the form `q` decreases and tends to `q 0 = 0`.
  have hanti : Antitone fun k ↦ q (G ^ k *ᵥ x) := antitone_nat_of_succ_le fun k ↦ by
    have h := hP.posSemidef.dotProduct_mulVec_nonneg (G ^ k *ᵥ x)
    rw [hstep, sub_nonneg] at h
    rwa [pow_succ', ← mulVec_mulVec]
  have hq : Continuous q := by fun_prop
  have hlim : Tendsto (fun k ↦ q (G ^ k *ᵥ x)) atTop (𝓝 0) := by
    unfold IsTopologicallyNilpotent at hG
    have h := tendsto_iff_forall_tendsto_mulVec.1 hG x
    rw [zero_mulVec] at h
    simpa [q, Function.comp_def] using (hq.tendsto 0).comp h
  have h₁ := hanti.le_of_tendsto hlim 1
  have h₀ := hP.dotProduct_mulVec_pos hx
  rw [pow_one] at h₁
  rw [hstep, sub_pos] at h₀
  exact h₁.trans_lt h₀

end Matrix

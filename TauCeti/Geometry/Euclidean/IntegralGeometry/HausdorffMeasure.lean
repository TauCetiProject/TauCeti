/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Euclidean.Volume.Measure
public import TauCeti.Geometry.Euclidean.IntegralGeometry.IntrinsicVolume
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Convex.Topology
import TauCeti.Analysis.Polynomial.Basic
import TauCeti.Geometry.Euclidean.IntegralGeometry.Steiner
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.Geometry.Euclidean.Volume.Parallel
import TauCeti.Geometry.Euclidean.Volume.SurfaceArea

/-!
# Intrinsic volumes as Hausdorff measures

Let `E` be a real inner product space of finite dimension `d` and `V_j = TauCeti.intrinsicVolume j`
the intrinsic volumes. Two of them are Euclidean Hausdorff measures `μHE[k]`.

* *Lower-dimensional bodies.* A compact convex set `K` in an affine subspace `A` of dimension `k`
  has `V_j(K) = 0` for `j > k`, and `V_k(K) = μHE[k](K)`
  (`Convex.intrinsicVolume_eq_zero_of_subset_affineSubspace`,
  `Convex.intrinsicVolume_eq_euclideanHausdorffMeasure_of_subset_affineSubspace`). So `V_k` is the
  `k`-dimensional volume of `K` in its own `k`-dimensional flat, whatever the ambient dimension,
  and a segment has `V_1` equal to its length (`TauCeti.intrinsicVolume_one_segment`).
* *Surface area.* A bounded convex set `K` with interior points has `2 V_(d-1)(K) = μHE[d-1]` of
  its frontier (`Convex.two_mul_intrinsicVolume_eq_euclideanHausdorffMeasure_frontier`).

Both come from Steiner's formula `vol(K + ε B) = ∑_{j ≤ d} ε ^ (d - j) ω_(d - j) V_j(K)`
(`Convex.steiner_formula`), with `ω_m` the volume of the unit ball of `ℝ ^ m`. For the first, the
parallel volume divided by the volume `ω_(d-k) ε ^ (d-k)` of the ball of radius `ε` in the
orthogonal complement of the direction of `A` tends to `μHE[k](K)` as `ε → 0⁺`
(`TauCeti.tendsto_volume_real_add_smul_closedBall_div`). A polynomial `p` for which
`p(ε) / ε ^ (d-k)` has a limit at `0⁺` has no coefficients below `ε ^ (d-k)`, and its coefficient
of `ε ^ (d-k)` is the limit (`Polynomial.coeff_eq_zero_of_tendsto_eval_div_pow`,
`Polynomial.coeff_eq_of_tendsto_eval_div_pow`). For the second, the right derivative at `0` of the
Steiner polynomial is its coefficient `ω_1 V_(d-1)(K) = 2 V_(d-1)(K)`, and the right derivative of
the parallel volume is the surface area
(`Convex.hasDerivWithinAt_volume_real_add_smul_closedBall`).

Convexity is needed, through Steiner's formula. For the two points `0` and `3 e` of a plane, with
`‖e‖ = 1`, the Steiner polynomial interpolates the parallel area at `ε = 0, 1, 2`, where the two
discs overlap only at `ε = 2`; its linear coefficient `2 V_1` is half the area of that overlap,
while `μHE[1]` of two points is `0`.

## Main results

* `Convex.intrinsicVolume_eq_zero_of_subset_affineSubspace`: `V_j(K) = 0` for `j > k`.
* `Convex.intrinsicVolume_eq_euclideanHausdorffMeasure_of_subset_affineSubspace`:
  `V_k(K) = μHE[k](K)`.
* `TauCeti.intrinsicVolume_one_segment`: `V_1([a, b]) = dist a b`.
* `Convex.two_mul_intrinsicVolume_eq_euclideanHausdorffMeasure_frontier`:
  `2 V_(d-1)(K) = μHE[d-1](∂K)`.

## References

* R. Schneider and W. Weil, *Stochastic and Integral Geometry*, Springer, 2008, p. 601, for the
  intrinsic volumes of lower-dimensional bodies and the surface area `2 V_(d-1)`.
* M. Kiderlen, *Introduction into integral geometry and stereology*, in E. Spodarev (ed.),
  *Stochastic Geometry, Spatial Statistics and Random Fields*, Lecture Notes in Mathematics 2068,
  Springer, 2013, p. 23.
-/

public section

open Filter MeasureTheory Metric Module Polynomial Set
open scoped Pointwise Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {K : Set E}

/-- For a compact convex set `K` in an affine subspace `A` of dimension `k`, the Steiner
polynomial of `K` divided by `ε ^ (d - k)` tends to `ω_(d - k) μHE[k](K)` as `ε → 0⁺`. -/
private theorem tendsto_eval_steinerPolynomial_div_pow (hKc : Convex ℝ K) (hK : IsCompact K)
    {A : AffineSubspace ℝ E} (hKA : K ⊆ A) :
    Tendsto (fun ε : ℝ ↦ (steinerPolynomial K).eval ε / ε ^ (finrank ℝ E - finrank ℝ A.direction))
      (𝓝[>] 0) (𝓝 ((unitBallVolume (finrank ℝ E - finrank ℝ A.direction)).toReal *
        (μHE[finrank ℝ A.direction] : Measure E).real K)) := by
  set m := finrank ℝ E - finrank ℝ A.direction
  have hm : finrank ℝ A.direction.orthogonal = m := by
    have := A.direction.finrank_add_finrank_orthogonal; lia
  rw [mul_comm]
  refine ((tendsto_volume_real_add_smul_closedBall_div hK hKA).mul_const _).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hball : volume.real (closedBall (0 : A.direction.orthogonal) ε) =
      (unitBallVolume m).toReal * ε ^ m := by
    rw [measureReal_def, volume_closedBall_eq_unitBallVolume_mul _ hε.le, hm, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal hε.le]
  rw [hball, smul_unitClosedBall_of_nonneg hε.le,
    hKc.volume_real_add_closedBall_eq_eval_steinerPolynomial hε.le, mul_comm _ (ε ^ m),
    ← div_div, div_mul_cancel₀ _ (ENNReal.toReal_ne_zero.2 ⟨unitBallVolume_ne_zero m,
      unitBallVolume_ne_top m⟩)]

/-- **Lower-dimensional bodies have no higher intrinsic volumes.** If a compact convex set `K` lies
in an affine subspace `A`, then `V_j(K) = 0` for every `j` above the dimension of `A`. -/
theorem _root_.Convex.intrinsicVolume_eq_zero_of_subset_affineSubspace (hKc : Convex ℝ K)
    (hK : IsCompact K) {A : AffineSubspace ℝ E} (hKA : K ⊆ A) {j : ℕ}
    (hj : finrank ℝ A.direction < j) :
    intrinsicVolume j K = 0 := by
  rcases lt_or_ge (finrank ℝ E) j with hjE | hjE
  · exact intrinsicVolume_eq_zero_of_finrank_lt hjE K
  have hcoeff := coeff_eq_zero_of_tendsto_eval_div_pow (nhdsGT_le_nhdsNE 0)
    (tendsto_eval_steinerPolynomial_div_pow hKc hK hKA)
    (i := finrank ℝ E - j) (by have := A.direction.finrank_le; lia)
  rwa [coeff_steinerPolynomial K hjE, mul_eq_zero, or_iff_right (ENNReal.toReal_ne_zero.2
    ⟨unitBallVolume_ne_zero _, unitBallVolume_ne_top _⟩)] at hcoeff

/-- **Intrinsic volumes of lower-dimensional bodies.** If a compact convex set `K` lies in an
affine subspace `A` of dimension `k`, then `V_k(K)` is the `k`-dimensional Euclidean Hausdorff
measure of `K`. -/
theorem _root_.Convex.intrinsicVolume_eq_euclideanHausdorffMeasure_of_subset_affineSubspace
    (hKc : Convex ℝ K) (hK : IsCompact K) {A : AffineSubspace ℝ E} (hKA : K ⊆ A) {k : ℕ}
    (hk : finrank ℝ A.direction = k) :
    intrinsicVolume k K = (μHE[k] : Measure E).real K := by
  subst hk
  have hcoeff := coeff_eq_of_tendsto_eval_div_pow (nhdsGT_le_nhdsNE 0)
    (tendsto_eval_steinerPolynomial_div_pow hKc hK hKA)
  rwa [coeff_steinerPolynomial K A.direction.finrank_le,
    mul_right_inj' (ENNReal.toReal_ne_zero.2 ⟨unitBallVolume_ne_zero _,
      unitBallVolume_ne_top _⟩)] at hcoeff

/-- **The intrinsic volume `V_1` of a segment is its length.** -/
theorem intrinsicVolume_one_segment (a b : E) : intrinsicVolume 1 (segment ℝ a b) = dist a b := by
  rcases eq_or_ne a b with rfl | hab
  · simp
  have hconv : convexHull ℝ {a, b} = segment ℝ a b := convexHull_pair a b
  have hK : IsCompact (segment ℝ a b) := hconv ▸ (Set.toFinite _).isCompact_convexHull (𝕜 := ℝ)
  have hKA : segment ℝ a b ⊆ line[ℝ, a, b] := hconv ▸ convexHull_subset_affineSpan _
  have hk : finrank ℝ line[ℝ, a, b].direction = 1 := by
    rw [direction_affineSpan, vectorSpan_pair, finrank_span_singleton (vsub_ne_zero.2 hab)]
  rw [(convex_segment a b).intrinsicVolume_eq_euclideanHausdorffMeasure_of_subset_affineSubspace
    hK hKA hk, Measure.euclideanHausdorffMeasure_one, measureReal_def, hausdorffMeasure_segment,
    edist_dist, ENNReal.toReal_ofReal dist_nonneg]

/-- **Surface area.** A bounded convex set `K` with interior points in a nontrivial real inner
product space of dimension `d` has `2 V_(d - 1)(K) = μHE[d - 1](frontier K)`. -/
theorem _root_.Convex.two_mul_intrinsicVolume_eq_euclideanHausdorffMeasure_frontier [Nontrivial E]
    (hKc : Convex ℝ K) (hKb : Bornology.IsBounded K) (hKi : (interior K).Nonempty) :
    2 * intrinsicVolume (finrank ℝ E - 1) K =
      (μHE[finrank ℝ E - 1] : Measure E).real (frontier K) := by
  -- The parallel volume agrees on `[0, ∞)` with the Steiner polynomial, whose right derivative
  -- at `0` is its linear coefficient `ω_1 V_(d - 1)(K)`.
  have hpoly : HasDerivWithinAt (fun ε : ℝ ↦ volume.real (K + ε • closedBall (0 : E) 1))
      ((steinerPolynomial K).coeff 1) (Ici 0) 0 := by
    have h := ((steinerPolynomial K).hasDerivAt 0).hasDerivWithinAt (s := Ici 0)
    rw [← coeff_zero_eq_eval_zero, coeff_derivative, zero_add, Nat.cast_zero, zero_add,
      mul_one] at h
    have heq {ε : ℝ} (hε : 0 ≤ ε) :
        volume.real (K + ε • closedBall (0 : E) 1) = (steinerPolynomial K).eval ε := by
      rw [smul_unitClosedBall_of_nonneg hε,
        hKc.volume_real_add_closedBall_eq_eval_steinerPolynomial hε]
    exact h.congr (fun ε hε ↦ heq hε) (heq le_rfl)
  have hd : finrank ℝ E - (finrank ℝ E - 1) = 1 := by have := finrank_pos (R := ℝ) (M := E); lia
  have hcoeff := coeff_steinerPolynomial K (Nat.sub_le (finrank ℝ E) 1)
  rw [hd, unitBallVolume_one, ENNReal.toReal_ofNat] at hcoeff
  rw [measureReal_def, (uniqueDiffWithinAt_Ici 0).eq_deriv _
    (hKc.hasDerivWithinAt_volume_real_add_smul_closedBall hKb hKi) hpoly, hcoeff]

end TauCeti

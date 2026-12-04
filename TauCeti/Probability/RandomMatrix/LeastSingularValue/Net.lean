/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Claude
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.MetricSpace.Cover
import TauCeti.Probability.Independence.SmallBall

/-!
# Net bounds for small images of random matrices with independent rows

Let `A` be a random `p × N` matrix with independent rows and `v` a vector. If every row `Aᵢ`
satisfies `|Aᵢ ⬝ v| ≤ s` with probability at most `q`, where `0 ≤ s`, and if
`t ^ 2 ≤ (k + 1) s ^ 2`, then `‖A v‖ ≤ t` has probability at most `C(p, p - k) q ^ (p - k)`:
at most `k` rows can satisfy `s < |Aᵢ ⬝ v|`. This is the single-scale tensorization
`ProbabilityTheory.iIndepFun.measure_sum_norm_sq_le_le` applied to the scalar products of the
rows with `v`.

A union bound over a finite `β`-net `V` of a set `S` of vectors then controls the probability
that `A` maps some vector of `S` into the closed ball of radius `t`. Outside the event that the
Euclidean operator norm of `A` exceeds `L`, such a vector has a net point mapped into the ball of
radius `t + L β`. Hence the probability is at most `P(‖A‖ > L) + #V C(p, p - k) q ^ (p - k)`
when `(t + L β) ^ 2 ≤ (k + 1) s ^ 2`, where `q` bounds the row small-ball probabilities of the
net points at scale `s`.

In Tao and Vu's polynomial lower bound for the least singular value of `M + X`, with `M`
deterministic and `X` an i.i.d. square matrix, this is the estimate that disposes of the *rich* unit
vectors, those whose small-ball probabilities lie in a fixed range: the inverse Littlewood–Offord
theorem supplies a small net of them in the sup norm, and the rows of `M + X` are
anti-concentrated along each net point. The *poor* vectors are handled in
`TauCeti.Probability.RandomMatrix.LeastSingularValue.PoorVectors`.

## Main results

* `ProbabilityTheory.iIndepFun.measure_norm_toEuclideanLin_le_le`: if `0 ≤ s`,
  `t ^ 2 ≤ (k + 1) s ^ 2` and each row satisfies `|Aᵢ ⬝ v| ≤ s` with probability at most `q`,
  then `‖A v‖ ≤ t` has probability at most `C(p, p - k) q ^ (p - k)`.
* `ProbabilityTheory.iIndepFun.measure_exists_mem_norm_toEuclideanLin_le_le`: if `V` is a
  finite `β`-net of `S`, `0 ≤ s` and `(t + L β) ^ 2 ≤ (k + 1) s ^ 2`, then the probability that
  `‖A v‖ ≤ t` for some `v ∈ S` is at most `P(‖A‖ > L) + #V C(p, p - k) q ^ (p - k)`, where `q`
  bounds the probabilities that `|Aᵢ ⬝ u| ≤ s` for the points `u` of `V`.

## References

* T. Tao and V. Vu, *Random matrices: the circular law*, Commun. Contemp. Math. 10 (2008),
  261–307, proof of Lemma 11.4, https://arxiv.org/abs/0708.2895.
-/

public section

open MeasureTheory Matrix Metric Set
open scoped ENNReal NNReal Matrix.Norms.L2Operator

namespace ProbabilityTheory.iIndepFun

variable {Ω m n 𝕜 : Type*} [MeasurableSpace Ω] [Fintype m] [Fintype n] [DecidableEq n]
  [RCLike 𝕜] [MeasurableSpace 𝕜] [OpensMeasurableSpace 𝕜] {P : Measure Ω}
  {A : Ω → Matrix m n 𝕜}

/-- **Single-scale tensorization for the rows of a random matrix.** Let `A` be a `p × N`
random matrix with independent rows, `v` a vector and `0 ≤ s`. If each row satisfies
`|Aᵢ ⬝ v| ≤ s` with probability at most `q` and `t ^ 2 ≤ (k + 1) s ^ 2`, then `‖A v‖ ≤ t` has
probability at most `C(p, p - k) q ^ (p - k)`. -/
theorem measure_norm_toEuclideanLin_le_le (hind : iIndepFun (fun i ω ↦ (A ω).row i) P)
    (v : EuclideanSpace 𝕜 n) {s t : ℝ} {k : ℕ} (hs : 0 ≤ s) (hts : t ^ 2 ≤ (k + 1) * s ^ 2)
    {q : ℝ≥0∞} (hq : ∀ i, P {ω | ‖A ω i ⬝ᵥ v‖ ≤ s} ≤ q) :
    P {ω | ‖toEuclideanLin (A ω) v‖ ≤ t} ≤
      (Fintype.card m).choose (Fintype.card m - k) * q ^ (Fintype.card m - k) := by
  have hmeas : Measurable fun x : n → 𝕜 ↦ ‖x ⬝ᵥ v‖ :=
    (continuous_id.dotProduct continuous_const).norm.measurable
  have hnorm := hind.comp (fun _ x ↦ ‖x ⬝ᵥ v‖) fun _ ↦ hmeas
  refine (measure_mono fun ω hω ↦ ?_).trans
    (measure_sum_norm_sq_le_le (ζ := fun i ω ↦ A ω i ⬝ᵥ v) hnorm hs hts hq)
  -- The squared norm of `A v` is the sum over the rows of `|Aᵢ ⬝ v| ^ 2`.
  have hsq : ‖toEuclideanLin (A ω) v‖ ^ 2 = ∑ i, ‖A ω i ⬝ᵥ v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [ofLp_toLpLin, mulVec, dotProduct]
  rw [Set.mem_ofPred_eq, ← hsq]
  exact pow_le_pow_left₀ (norm_nonneg _) hω 2

/-- **Net bound for small images.** Let `A` be a `p × N` random matrix with independent rows,
`S` a set of vectors and `V` a finite `β`-net of `S`. If every row satisfies `|Aᵢ ⬝ u| ≤ s`
with probability at most `q` for every net point `u ∈ V`, and if `0 ≤ s` and
`(t + L β) ^ 2 ≤ (k + 1) s ^ 2`, then the probability that `‖A v‖ ≤ t` for some `v ∈ S` is at
most the probability that the Euclidean operator norm of `A` exceeds `L`, plus
`#V C(p, p - k) q ^ (p - k)`. -/
theorem measure_exists_mem_norm_toEuclideanLin_le_le
    (hind : iIndepFun (fun i ω ↦ (A ω).row i) P) {S : Set (EuclideanSpace 𝕜 n)}
    {V : Finset (EuclideanSpace 𝕜 n)} {β : ℝ≥0} (hV : IsCover β S V) {L s t : ℝ} {k : ℕ}
    (hs : 0 ≤ s) (hts : (t + L * β) ^ 2 ≤ (k + 1) * s ^ 2) {q : ℝ≥0∞}
    (hq : ∀ i, ∀ u ∈ V, P {ω | ‖A ω i ⬝ᵥ u‖ ≤ s} ≤ q) :
    P {ω | ∃ v ∈ S, ‖toEuclideanLin (A ω) v‖ ≤ t} ≤ P {ω | L < ‖A ω‖} +
      V.card * ((Fintype.card m).choose (Fintype.card m - k) * q ^ (Fintype.card m - k)) := by
  -- Outside the event `L < ‖A‖`, a net point within `β` of `v` is mapped into the ball of
  -- radius `t + L β`.
  have hcover : {ω | ∃ v ∈ S, ‖toEuclideanLin (A ω) v‖ ≤ t} ⊆
      {ω | L < ‖A ω‖} ∪ ⋃ u ∈ V, {ω | ‖toEuclideanLin (A ω) u‖ ≤ t + L * β} := by
    rintro ω ⟨v, hv, hAv⟩
    refine or_iff_not_imp_left.2 fun hL ↦ ?_
    obtain ⟨u, hu, huv⟩ := mem_iUnion₂.1 (isCover_iff_subset_iUnion_closedBall.1 hV hv)
    have hdist : ‖v - u‖ ≤ β := by rwa [← dist_eq_norm, ← mem_closedBall]
    have hop := (LinearMap.toContinuousLinearMap (toEuclideanLin (A ω))).le_opNorm (v - u)
    rw [LinearMap.coe_toContinuousLinearMap', ← LinearEquiv.trans_apply, ← l2_opNorm_def] at hop
    refine mem_iUnion₂.2 ⟨u, hu, ?_⟩
    have hu' : toEuclideanLin (A ω) u =
        toEuclideanLin (A ω) v - toEuclideanLin (A ω) (v - u) := by
      simp
    calc ‖toEuclideanLin (A ω) u‖
        ≤ ‖toEuclideanLin (A ω) v‖ + ‖toEuclideanLin (A ω) (v - u)‖ := hu' ▸ norm_sub_le _ _
      _ ≤ t + L * β := add_le_add hAv (hop.trans (mul_le_mul (not_lt.1 hL) hdist
          (norm_nonneg _) ((norm_nonneg _).trans (not_lt.1 hL))))
  refine (measure_mono hcover).trans ((measure_union_le _ _).trans ?_)
  gcongr
  refine (measure_biUnion_finset_le _ _).trans ?_
  calc ∑ u ∈ V, P {ω | ‖toEuclideanLin (A ω) u‖ ≤ t + L * β}
      ≤ ∑ _u ∈ V, (Fintype.card m).choose (Fintype.card m - k) * q ^ (Fintype.card m - k) :=
        Finset.sum_le_sum fun u hu ↦
          hind.measure_norm_toEuclideanLin_le_le u hs hts fun i ↦ hq i u hu
    _ = _ := by simp

end ProbabilityTheory.iIndepFun

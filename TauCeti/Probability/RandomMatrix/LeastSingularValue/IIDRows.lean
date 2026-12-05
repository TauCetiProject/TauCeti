/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import Mathlib.Probability.HasLaw
public import TauCeti.Probability.LittlewoodOfford.Concentration
public import TauCeti.Probability.RandomMatrix.LeastSingularValue.Net
public import TauCeti.Probability.RandomMatrix.LeastSingularValue.PoorVectors

/-!
# Poor and rich vectors for a deterministic matrix plus a matrix with i.i.d. rows

Let `M` be a deterministic complex `N × N` matrix and `X` a random matrix with independent rows,
each of which has independent entries of law `ν`. Along a weight vector `u`, the scalar product
of a row of `M + X` with `u` is a deterministic shift of the random walk `∑ⱼ uⱼ xⱼ` with steps of
law `ν`. So its probability of lying in a closed disc of radius `r` is at most the small ball
probability `p_{r,ν}(u) = sup_z P(|∑ⱼ uⱼ xⱼ - z| ≤ r)` of Tao and Vu.

Tao and Vu bound the least singular value of `M + X` from below by splitting the unit sphere
into *poor* vectors `v`, whose small ball probability is below a threshold `q`, and *rich*
vectors. This file states both halves of that split in terms of `p_{r,ν}`:

* poor vectors: `‖(M + X) v‖ < t` for some unit vector `v` with `p_{2 √N t, ν}(v) ≤ q` has
  probability at most `N q`;
* rich vectors: if every vector of a set `S` has `p_{r,ν}(v) ≤ q` and `S` has a finite `β`-net
  `V` in the sup norm, and the entries are bounded by `T`, then `‖(M + X) v‖ ≤ t` for some
  `v ∈ S` has probability at most `P(‖M + X‖ > L) + #V C(N, N - k) q ^ (N - k)`, provided
  `0 ≤ s`, `s + T N β ≤ r` and `(t + L √N β) ^ 2 ≤ (k + 1) s ^ 2`.

The inverse Littlewood–Offord theorem of Tao and Vu supplies the sup-norm net of the vectors
whose small ball probabilities lie in a fixed range, which is how the second bound is used.

## Main results

* `ProbabilityTheory.HasLaw.measure_norm_add_dotProduct_le_le_smallBallProb`: if the random
  vector `Y` has independent coordinates of law `ν`, then `P(|c + Y ⬝ u| ≤ s) ≤ p_{s,ν}(u)` for
  every constant `c`.
* `ProbabilityTheory.iIndepFun.measure_exists_norm_toEuclideanLin_add_lt_le`: the probability
  that `‖(M + X) v‖ < t` for some unit vector `v` with `p_{2 √N t, ν}(v) ≤ q` is at most `N q`.
* `ProbabilityTheory.iIndepFun.measure_exists_mem_norm_toEuclideanLin_add_le_le`: if every
  `v ∈ S` has `p_{r,ν}(v) ≤ q`, every point of `S` is within sup distance `β` of the finite set
  `V`, the entries are bounded by `T`, `0 ≤ s`, `s + T N β ≤ r` and
  `(t + L √N β) ^ 2 ≤ (k + 1) s ^ 2`, then the probability that `‖(M + X) v‖ ≤ t` for some
  `v ∈ S` is at most `P(‖M + X‖ > L) + #V C(N, N - k) q ^ (N - k)`, where `‖M + X‖` is the
  Euclidean operator norm.

## Implementation notes

Both bounds specialise the matrix statements
`ProbabilityTheory.iIndepFun.measure_exists_mem_norm_toEuclideanLin_lt_le` (poor vectors) and
`ProbabilityTheory.iIndepFun.measure_exists_mem_norm_toEuclideanLin_le_le` (Euclidean nets) to the
rows of `M + X`. For the net bound, only the points of `V` within sup distance `β` of `S` are
used: such a point `u` is close to some `v ∈ S`, the walks along `u` and `v` differ by at most
`T ∑ⱼ |uⱼ - vⱼ| ≤ T N β`, and so `p_{s,ν}(u) ≤ p_{r,ν}(v) ≤ q`.

## References

* T. Tao and V. Vu, *Random matrices: the circular law*, Commun. Contemp. Math. 10 (2008),
  261–307, Lemmas 11.3 and 11.4, https://arxiv.org/abs/0708.2895.
-/

public section

open MeasureTheory Matrix Metric Set TauCeti.Probability
open scoped ENNReal NNReal Matrix.Norms.L2Operator

namespace ProbabilityTheory

variable {Ω n : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ν : Measure ℂ}

/-- If the random vector `Y` has independent coordinates of law `ν`, then its scalar product
with `u`, shifted by any constant `c`, lies in the closed disc of radius `s` about `0` with
probability at most the small ball probability `p_{s,ν}(u)`. -/
theorem HasLaw.measure_norm_add_dotProduct_le_le_smallBallProb [Fintype n] {Y : Ω → n → ℂ}
    (hY : HasLaw Y (Measure.pi fun _ : n ↦ ν) P) (c : ℂ) (u : n → ℂ) (s : ℝ) :
    P {ω | ‖c + Y ω ⬝ᵥ u‖ ≤ s} ≤ smallBallProb ν u s := by
  have hmeas : Measurable fun y : n → ℂ ↦ ∑ i, u i * y i := by fun_prop
  have hpre : {ω | ‖c + Y ω ⬝ᵥ u‖ ≤ s} =
      Y ⁻¹' ((fun y ↦ ∑ i, u i * y i) ⁻¹' closedBall (-c) s) := by
    ext ω
    simp [dotProduct, mul_comm, dist_eq_norm, add_comm]
  rw [hpre, ← Measure.map_apply_of_aemeasurable hY.aemeasurable
    (hmeas measurableSet_closedBall), hY.map_eq,
    ← weightedSumLaw_apply _ _ measurableSet_closedBall]
  exact measure_closedBall_le_smallBallProb _ _ _ _

variable {X : Ω → Matrix n n ℂ}

/-- The rows of a deterministic shift `M + X` of a random matrix `X` with independent rows are
independent. -/
private theorem iIndepFun.row_add (hind : iIndepFun (fun i ω ↦ (X ω).row i) P)
    (M : Matrix n n ℂ) : iIndepFun (fun i ω ↦ (M + X ω).row i) P := by
  simpa [row_add, Function.comp_def] using
    hind.comp (fun i y ↦ M.row i + y) fun i ↦ measurable_const_add _

variable [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- The scalar product of row `i` of `M + X` with `u` is that of row `i` of `M`, a constant, plus
that of row `i` of `X`, so it lies in the closed disc of radius `s` about `0` with probability at
most `p_{s,ν}(u)`. -/
private theorem measure_norm_add_row_dotProduct_le_le {i : n}
    (hX : HasLaw (fun ω ↦ (X ω).row i) (Measure.pi fun _ : n ↦ ν) P) (M : Matrix n n ℂ)
    (u : n → ℂ) (s : ℝ) :
    P {ω | ‖(M + X ω) i ⬝ᵥ u‖ ≤ s} ≤ smallBallProb ν u s := by
  have h (ω : Ω) : (M + X ω) i ⬝ᵥ u = M.row i ⬝ᵥ u + (X ω).row i ⬝ᵥ u := by
    rw [← row_apply' (M + X ω) i, row_add, Pi.add_apply, add_dotProduct]
  simpa only [h] using hX.measure_norm_add_dotProduct_le_le_smallBallProb (M.row i ⬝ᵥ u) u s

/-- **Poor vectors are negligible** (Tao–Vu). Let `M` be a deterministic `N × N` matrix and `X`
a random matrix with independent rows, each with independent entries of law `ν`. Then the
probability that `‖(M + X) v‖ < t` for some unit vector `v` whose small ball probability
`p_{2 √N t, ν}(v)` is at most `q` is at most `N q`. -/
theorem iIndepFun.measure_exists_norm_toEuclideanLin_add_lt_le
    (hind : iIndepFun (fun i ω ↦ (X ω).row i) P)
    (hX : ∀ i, HasLaw (fun ω ↦ (X ω).row i) (Measure.pi fun _ : n ↦ ν) P) (M : Matrix n n ℂ)
    (t : ℝ) (q : ℝ≥0∞) :
    P {ω | ∃ v : EuclideanSpace ℂ n, ‖v‖ = 1 ∧
        smallBallProb ν v (2 * √(Fintype.card n) * t) ≤ q ∧
        ‖toEuclideanLin (M + X ω) v‖ < t} ≤ Fintype.card n * q := by
  have hA : AEMeasurable (fun ω ↦ M + X ω) P :=
    (AEMeasurable.of_eval fun i ↦ (hX i).aemeasurable).const_add M
  set S := {v : EuclideanSpace ℂ n | ‖v‖ = 1 ∧ smallBallProb ν v (2 * √(Fintype.card n) * t) ≤ q}
  calc P {ω | ∃ v : EuclideanSpace ℂ n, ‖v‖ = 1 ∧
          smallBallProb ν v (2 * √(Fintype.card n) * t) ≤ q ∧ ‖toEuclideanLin (M + X ω) v‖ < t}
      ≤ P {ω | ∃ v ∈ S, ‖toEuclideanLin (M + X ω) v‖ < t} :=
        measure_mono fun ω ⟨v, hv, hpv, hMv⟩ ↦ ⟨v, ⟨hv, hpv⟩, hMv⟩
    _ ≤ Fintype.card n * q :=
        (hind.row_add M).measure_exists_mem_norm_toEuclideanLin_lt_le hA (S := S)
          (fun v hv ↦ mem_sphere_zero_iff_norm.2 hv.1) fun i u hu ↦ ?_
  refine le_trans (measure_mono fun ω (hω : ‖(M + X ω) i ⬝ᵥ u‖ < _) ↦ ?_)
    ((measure_norm_add_row_dotProduct_le_le (hX i) M u _).trans hu.2)
  exact (hω.le : ‖(M + X ω) i ⬝ᵥ u‖ ≤ _)

/-- **Net bound for vectors with small concentration** (Tao–Vu). Let `M` be a deterministic
`N × N` matrix and `X` a random matrix with independent rows, each with independent entries of
law `ν` bounded by `T`. Let `S` be a set of vectors whose small ball probabilities `p_{r,ν}(v)`
are at most `q`, and `V` a finite set containing, for every `v ∈ S`, a point within sup distance
`β` of `v`. If `0 ≤ s`, `s + T N β ≤ r` and `(t + L √N β) ^ 2 ≤ (k + 1) s ^ 2`, then the
probability that `‖(M + X) v‖ ≤ t` for some `v ∈ S` is at most the probability that the
Euclidean operator norm of `M + X` exceeds `L`, plus `#V C(N, N - k) q ^ (N - k)`. -/
theorem iIndepFun.measure_exists_mem_norm_toEuclideanLin_add_le_le [IsProbabilityMeasure ν]
    (hind : iIndepFun (fun i ω ↦ (X ω).row i) P)
    (hX : ∀ i, HasLaw (fun ω ↦ (X ω).row i) (Measure.pi fun _ : n ↦ ν) P) {T : ℝ}
    (hν : ∀ᵐ x ∂ν, ‖x‖ ≤ T) (M : Matrix n n ℂ) {S : Set (EuclideanSpace ℂ n)}
    {V : Finset (EuclideanSpace ℂ n)} {β : ℝ≥0} (hV : ∀ v ∈ S, ∃ u ∈ V, ∀ j, ‖v j - u j‖ ≤ β)
    {r s t L : ℝ} {k : ℕ} (hs : 0 ≤ s) (hr : s + T * (Fintype.card n * β) ≤ r)
    (hts : (t + L * (√(Fintype.card n) * β)) ^ 2 ≤ (k + 1) * s ^ 2) {q : ℝ≥0∞}
    (hq : ∀ v ∈ S, smallBallProb ν v r ≤ q) :
    P {ω | ∃ v ∈ S, ‖toEuclideanLin (M + X ω) v‖ ≤ t} ≤ P {ω | L < ‖M + X ω‖} +
      V.card * ((Fintype.card n).choose (Fintype.card n - k) * q ^ (Fintype.card n - k)) := by
  classical
  have hT : 0 ≤ T := (norm_nonneg _).trans hν.exists.choose_spec
  -- Only the points of `V` within sup distance `β` of `S` are needed.
  set V' := V.filter fun u ↦ ∃ v ∈ S, ∀ j, ‖v j - u j‖ ≤ β
  have hV' : IsCover (NNReal.sqrt (Fintype.card n) * β) S (V' : Set (EuclideanSpace ℂ n)) := by
    refine isCover_iff_subset_iUnion_closedBall.2 fun v hv ↦ ?_
    obtain ⟨u, hu, huv⟩ := hV v hv
    refine mem_iUnion₂.2 ⟨u, Finset.mem_filter.2 ⟨hu, v, hv, huv⟩, ?_⟩
    rw [mem_closedBall, dist_eq_norm, NNReal.coe_mul, Real.coe_sqrt, NNReal.coe_natCast]
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    calc ∑ j, ‖(v - u) j‖ ^ 2 ≤ ∑ _j : n, (β : ℝ) ^ 2 := Finset.sum_le_sum fun j _ ↦
          pow_le_pow_left₀ (norm_nonneg _) (by simpa using huv j) 2
      _ = Fintype.card n * (β : ℝ) ^ 2 := by simp
  refine ((hind.row_add M).measure_exists_mem_norm_toEuclideanLin_le_le hV' hs
    (by simpa using hts) (q := q) fun i u hu ↦ ?_).trans ?_
  · obtain ⟨-, v, hv, huv⟩ := Finset.mem_filter.1 hu
    have hδ : T * ∑ j, ‖u j - v j‖ ≤ T * (Fintype.card n * β) := by
      refine mul_le_mul_of_nonneg_left ?_ hT
      calc ∑ j, ‖u j - v j‖ ≤ ∑ _j : n, (β : ℝ) := Finset.sum_le_sum fun j _ ↦
            norm_sub_rev (u j) (v j) ▸ huv j
        _ = Fintype.card n * β := by simp
    calc P {ω | ‖(M + X ω) i ⬝ᵥ u‖ ≤ s}
        ≤ smallBallProb ν u s := measure_norm_add_row_dotProduct_le_le (hX i) M u s
      _ ≤ smallBallProb ν v (s + T * (Fintype.card n * β)) :=
          smallBallProb_le_smallBallProb_add ν hν hδ s
      _ ≤ q := (smallBallProb_mono ν v hr).trans (hq v hv)
  · gcongr
    exact Finset.filter_subset _ V

end ProbabilityTheory

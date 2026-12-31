/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Combinatorics.Tree.Plane.WalkRecords
public import TauCeti.Probability.GaltonWatson.Kernel
public import TauCeti.Topology.ContinuousMap.Interpolate
import TauCeti.Analysis.Asymptotics.CompCofinite
import TauCeti.Data.Real.Supremum
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure.InProbability
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.Order.PartialSups
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.GaltonWatson.Regeneration
import TauCeti.Probability.GaltonWatson.WalkRecords
import TauCeti.Probability.IndependentSeries.KolmogorovMaximal
import TauCeti.Probability.Independence.IdenticallyDistributed
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.Process.SkorokhodSpace.Donsker.RunningMaximum
import TauCeti.Probability.ProductMeasure

/-!
# The height process of a critical Bienaymé–Galton–Watson forest at fixed times

Let `x` be a sequence of independent offspring numbers of a critical law `ν` with variance
`σ² ∈ (0, ∞)`, let `S` be its walk, with steps `x i - 1`, and let `I` be the running minimum of `S`.
The height `H k` of the vertex `k` of the forest coded by `x` is close to `(2 / σ²) (S k - I k)`:
for indices `k n = O(n)`,

  `(H (k n) - (2 / σ²) (S (k n) - I (k n))) / √n → 0` in probability.

Reversing the first `k` offspring numbers turns `H k` into the number of weak records of the walk
up to time `k`, and `S k - I k` into its running maximum. By the law of large numbers for the weak
records, the running maximum is about `σ² / 2` times the number of records, with a relative error
that tends to `0` almost surely; by Kolmogorov's inequality the running maximum is of order `√k`.

With Donsker's theorem, this gives the limit in distribution of the walk and of the height process
at finitely many times: for a Brownian motion `B`, the pairs of `S ⌊n t⌋ / (σ √n)` and
`H ⌊n t⌋ / √n` converge jointly to the pairs of `B t` and `(2 / σ) (B t - inf_{s ≤ t} B s)`.

## Main results

* `MeasureTheory.Measure.tendstoInMeasure_forestHeight_sub`: the estimate at indices `k n = O(n)`.
* `MeasureTheory.Measure.tendsto_sup_infinitePi_forestHeight_sub`: the probability of an error above
  `ε √n` tends to `0` uniformly over the vertices `k ≤ A n`.
* `MeasureTheory.Measure.tendstoInMeasure_interpolate_forestHeight_sub`: the estimate at a fixed
  time for the linearly interpolated processes.
* `MeasureTheory.Measure.measureReal_le_partialSups_forestWalk_le`: the tail of the running maximum.
* `MeasureTheory.Measure.tendstoInDistribution_forestWalk_prodMk_forestWalkInf`: the joint limit in
  distribution of the walk and of its running minimum at finitely many times.
* `MeasureTheory.Measure.tendstoInDistribution_forestWalk_prodMk_forestHeight`: the joint limit in
  distribution of the walk and of the height process at finitely many times.
* `MeasureTheory.Measure.tendstoInDistribution_forestHeight_div_sqrt`: `H n / √n` converges in
  distribution to `(2 / σ) |Z|` for a standard normal variable `Z`.

The estimates concern one vertex at a time, and the limits finitely many times. These results do not
bound the maximum of the error over the vertices `k ≤ A n`, nor give convergence of the paths.

## References

* J.-F. Le Gall, *Random trees and applications*, Probab. Surveys 2 (2005), Theorem 1.8 and its
  proof, pp. 255–257.
* T. Duquesne and J.-F. Le Gall, *Random trees, Lévy processes and spatial branching processes*,
  Astérisque 281 (2002), Section 2.3.
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset Asymptotics TauCeti
open MeasureTheory.Measure (infinitePi)
open scoped ENNReal NNReal Topology

namespace MeasureTheory.Measure

variable {ν : Measure ℕ}

/-! ### The running maximum is of order `√k` -/

/-- The running maximum of a critical walk with offspring variance `v`: the probability that it
is at least `a > 0` at time `k` is at most `k * v / a ^ 2`. -/
theorem measureReal_le_partialSups_forestWalk_le (hcrit : ν.offspringMean = 1)
    (hL2 : MemLp (fun k : ℕ ↦ (k : ℝ)) 2 ν) (k : ℕ) {a : ℝ} (ha : 0 < a) :
    (infinitePi fun _ : ℕ ↦ ν).real {x | a ≤ (partialSups (forestWalk x) k : ℝ)} ≤
      k * Var[fun k : ℕ ↦ (k : ℝ); ν] / a ^ 2 := by
  by_cases hν : IsProbabilityMeasure ν
  swap
  · simpa [TauCeti.MeasureTheory.Measure.infinitePi_of_not_isProbabilityMeasure
      (μ := fun _ : ℕ ↦ ν) fun h ↦ hν (h 0)] using
      div_nonneg (mul_nonneg k.cast_nonneg (variance_nonneg _ _)) (sq_nonneg a)
  let X (i : ℕ) (x : ℕ → ℕ) : ℝ := (x i : ℝ) - 1
  have hgm : Measurable fun k : ℕ ↦ (k : ℝ) - 1 := measurable_of_countable _
  have heval (i : ℕ) := measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ν) i
  have hX (i : ℕ) : MemLp (X i) 2 (infinitePi fun _ : ℕ ↦ ν) :=
    (hL2.sub (memLp_const 1)).comp_measurePreserving (heval i)
  have hmean (i : ℕ) : ∫ x, X i x ∂infinitePi (fun _ : ℕ ↦ ν) = 0 := by
    calc ∫ x, X i x ∂infinitePi (fun _ : ℕ ↦ ν) = ∫ k, ((k : ℝ) - 1) ∂ν :=
          (heval i).hasLaw.integral_comp hgm.aestronglyMeasurable
      _ = 0 := by
        rw [integral_sub (hL2.integrable one_le_two) (integrable_const 1),
          integral_natCast_eq_one_of_offspringMean_eq_one hcrit]
        simp
  have hvar (i : ℕ) : Var[X i; infinitePi fun _ : ℕ ↦ ν] = Var[fun k : ℕ ↦ (k : ℝ); ν] :=
    ((heval i).variance_fun_comp hgm.aemeasurable).trans
      (variance_sub_const (measurable_of_countable _).aestronglyMeasurable 1)
  have hind : iIndepFun X (infinitePi fun _ : ℕ ↦ ν) :=
    (TauCeti.Probability.iIndepFun_eval_infinitePi fun _ : ℕ ↦ ν).comp (fun _ k ↦ (k : ℝ) - 1)
      fun _ ↦ hgm
  have h := hind.measureReal_exists_le_abs_partialSum_le (n := k) (fun i _ ↦ hX i)
    (fun i _ ↦ hmean i) ha
  simp only [hvar, sum_const, card_range, nsmul_eq_mul] at h
  refine (measureReal_mono fun x hx ↦ ?_).trans h
  obtain ⟨j, hj, hjk⟩ := exists_partialSups_eq (forestWalk x) k
  refine ⟨j, hj, ?_⟩
  have hS : (forestWalk x j : ℝ) = TauCeti.Probability.partialSum X j x := by
    simp [X, forestWalk_eq_sum, TauCeti.Probability.partialSum_apply]
  rw [Set.mem_ofPred_eq, hjk, hS] at hx
  exact hx.trans (le_abs_self _)

/-- The normalized running maximum `(M_k + 1) / √(k + 1)` of a critical walk of finite variance is
bounded in probability along any sequence of times. -/
private theorem isBoundedInProbabilityAlong_partialSups (hcrit : ν.offspringMean = 1)
    (hL2 : MemLp (fun k : ℕ ↦ (k : ℝ)) 2 ν) (k : ℕ → ℕ) :
    IsBoundedInProbabilityAlong (fun _ ↦ infinitePi fun _ : ℕ ↦ ν)
      (fun n x ↦ ((partialSups (forestWalk x) (k n) : ℝ) + 1) / √(k n + 1)) atTop := by
  refine isBoundedInProbabilityAlong_iff.2 fun ε hε ↦ ?_
  set v := Var[fun k : ℕ ↦ (k : ℝ); ν]
  have hv : 0 ≤ v := variance_nonneg _ _
  -- Beyond the level `a √(k + 1)` with `v / a ^ 2 ≤ ε`, use Kolmogorov's inequality.
  obtain ⟨a, ha, hav⟩ : ∃ a : ℝ, 0 < a ∧ v / a ^ 2 ≤ ε := by
    refine ⟨√(v / ε) + 1, by positivity, ?_⟩
    rw [div_le_iff₀ (by positivity), ← div_le_iff₀' hε]
    nlinarith [Real.sq_sqrt (div_nonneg hv hε.le), Real.sqrt_nonneg (v / ε)]
  refine ⟨a + 1, by positivity, .of_forall fun n ↦ ?_⟩
  have hs : 1 ≤ √((k n : ℝ) + 1) := Real.one_le_sqrt.2 (by linarith [(k n).cast_nonneg (α := ℝ)])
  have hsq : √((k n : ℝ) + 1) ^ 2 = k n + 1 := Real.sq_sqrt (by positivity)
  have hM (x : ℕ → ℕ) : (0 : ℝ) ≤ partialSups (forestWalk x) (k n) :=
    Int.cast_nonneg (partialSups_forestWalk_nonneg x _)
  refine (measureReal_mono fun x hx ↦ ?_).trans
    ((measureReal_le_partialSups_forestWalk_le hcrit hL2 (k n)
      (a := a * √((k n : ℝ) + 1)) (by positivity)).trans ?_)
  · rw [Set.mem_ofPred_eq, Real.norm_of_nonneg (div_nonneg (by linarith [hM x]) (by positivity)),
      lt_div_iff₀ (by positivity)] at hx
    rw [Set.mem_ofPred_eq]
    linarith
  · rw [mul_pow, hsq]
    refine le_trans ?_ hav
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg hv (sq_nonneg a)]

/-! ### The estimate at a fixed time -/

private theorem measurable_weakRecordCount_sub (c : ℝ) (k : ℕ) :
    Measurable fun x ↦ (weakRecordCount (forestWalk x) k : ℝ) - c * partialSups (forestWalk x) k :=
  ((measurable_of_countable Nat.cast).comp (measurable_weakRecordCount_forestWalk k)).sub
    (((measurable_of_countable Int.cast).comp (measurable_partialSups_forestWalk k)).const_mul c)

/-- For the number `K k` of weak records and the running maximum `M k` of a critical walk with
offspring variance `v > 0`, almost surely `(K k - 2 / v * M k) / (M k + 1) → 0`. -/
private theorem ae_tendsto_weakRecordCount_sub_div (hcrit : ν.offspringMean = 1)
    (hvar : 0 < Var[fun k : ℕ ↦ (k : ℝ); ν]) :
    ∀ᵐ x ∂infinitePi (fun _ : ℕ ↦ ν), Tendsto (fun k ↦
      ((weakRecordCount (forestWalk x) k : ℝ) -
        2 / Var[fun k : ℕ ↦ (k : ℝ); ν] * partialSups (forestWalk x) k) /
          (partialSups (forestWalk x) k + 1)) atTop (𝓝 0) := by
  by_cases hν : IsProbabilityMeasure ν
  swap
  · simp [TauCeti.MeasureTheory.Measure.infinitePi_of_not_isProbabilityMeasure
      (μ := fun _ : ℕ ↦ ν) fun h ↦ hν (h 0)]
  set v := Var[fun k : ℕ ↦ (k : ℝ); ν]
  filter_upwards [ae_tendsto_partialSups_div_weakRecordCount hcrit
    (memLp_two_of_variance_ne_zero
      (measurable_of_countable _).aestronglyMeasurable hvar.ne'),
    ae_forall_forestLadderTime_iterate_ne_zero hcrit.ge]
    with x hx hrec
  have hK : Tendsto (fun k ↦ (weakRecordCount (forestWalk x) k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_weakRecordCount_forestWalk hrec)
  -- Divide by `K k`.
  have hlim : Tendsto (fun k ↦
      (1 - 2 / v * ((partialSups (forestWalk x) k : ℝ) / weakRecordCount (forestWalk x) k)) /
        ((partialSups (forestWalk x) k : ℝ) / weakRecordCount (forestWalk x) k +
          (weakRecordCount (forestWalk x) k : ℝ)⁻¹)) atTop
      (𝓝 ((1 - 2 / v * (v / 2)) / (v / 2 + 0))) :=
    ((hx.const_mul _).const_sub 1).div (hx.add hK.inv_tendsto_atTop) (by positivity)
  have h0 : (1 - 2 / v * (v / 2)) / (v / 2 + 0) = 0 := by
    field_simp
    simp
  rw [h0] at hlim
  refine hlim.congr' ((hK.eventually_gt_atTop 0).mono fun k hk ↦ ?_)
  field_simp

/-- For the number of weak records and the running maximum of a critical walk at times
`k n = O(n)`: their difference, the second one multiplied by `2 / σ²`, is `o(√n)` in probability. -/
private theorem tendstoInMeasure_weakRecordCount_sub (hcrit : ν.offspringMean = 1)
    (hvar : 0 < Var[fun k : ℕ ↦ (k : ℝ); ν]) {k : ℕ → ℕ}
    (hk : (fun n ↦ (k n : ℝ)) =O[atTop] fun n ↦ (n : ℝ)) :
    TendstoInMeasure (infinitePi fun _ : ℕ ↦ ν)
      (fun n x ↦ ((weakRecordCount (forestWalk x) (k n) : ℝ) -
        2 / Var[fun k : ℕ ↦ (k : ℝ); ν] * (partialSups (forestWalk x) (k n) : ℝ)) / √n)
      atTop 0 := by
  by_cases hν : IsProbabilityMeasure ν
  swap
  · simp [TendstoInMeasure,
      TauCeti.MeasureTheory.Measure.infinitePi_of_not_isProbabilityMeasure
      (μ := fun _ : ℕ ↦ ν) fun h ↦ hν (h 0)]
  set v := Var[fun k : ℕ ↦ (k : ℝ); ν]
  have hL2 : MemLp (fun k : ℕ ↦ (k : ℝ)) 2 ν := memLp_two_of_variance_ne_zero
      (measurable_of_countable _).aestronglyMeasurable hvar.ne'
  let u (j : ℕ) (x : ℕ → ℕ) : ℝ := ((weakRecordCount (forestWalk x) j : ℝ) -
    2 / v * partialSups (forestWalk x) j) / (partialSups (forestWalk x) j + 1)
  have hum (j : ℕ) : Measurable (u j) := (measurable_weakRecordCount_sub _ j).div
    (((measurable_of_countable Int.cast).comp (measurable_partialSups_forestWalk j)).add_const 1)
  have hsqrt : Tendsto (fun n : ℕ ↦ √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hksqrt : (fun n ↦ √((k n : ℝ) + 1)) =O[atTop] fun n : ℕ ↦ √(n : ℝ) :=
    (hk.add (isLittleO_const_left.2 (.inr (tendsto_norm_atTop_atTop.comp
      tendsto_natCast_atTop_atTop))).isBigO).sqrt (.of_forall fun n ↦ n.cast_nonneg)
  -- As `u j → 0` almost surely, `√(j + 1) * u j = o(√(j + 1))`, whether or not `k n → ∞`.
  have hsmall : TendstoInMeasure (infinitePi fun _ : ℕ ↦ ν)
      (fun n x ↦ √((k n : ℝ) + 1) * u (k n) x / √n) atTop 0 := by
    refine tendstoInMeasure_of_tendsto_ae
      (fun n ↦ (((hum _).const_mul _).div_const _).aestronglyMeasurable) ?_
    filter_upwards [ae_tendsto_weakRecordCount_sub_div hcrit hvar] with x hx
    have hu := (isBigO_refl (fun j : ℕ ↦ √((j : ℝ) + 1)) atTop).mul_isLittleO
      ((isLittleO_one_iff ℝ).2 hx)
    simp only [mul_one] at hu
    exact ((Nat.cofinite_eq_atTop ▸ hu).comp_of_isBigO hksqrt
      (tendsto_norm_atTop_atTop.comp hsqrt)).tendsto_div_nhds_zero
  have h := (isBoundedInProbabilityAlong_partialSups hcrit hL2 k).smul_tendstoInProbability_zero
    (tendstoInProbability_iff_tendstoInMeasure.2 hsmall)
  refine (tendstoInProbability_iff_tendstoInMeasure.1 h).congr_left
    fun n ↦ ae_of_all _ fun x ↦ ?_
  have hM : (0 : ℝ) ≤ partialSups (forestWalk x) (k n) :=
    Int.cast_nonneg (partialSups_forestWalk_nonneg x _)
  simp only [u, smul_eq_mul]
  field_simp

/-- **The height of a critical forest at a fixed time.** Let `ν` be an offspring law of mean `1` and
variance `σ² ∈ (0, ∞)`, and `k n = O(n)`. For independent offspring numbers of law `ν`, the height
of the vertex `k n` differs from `2 / σ²` times the height of the walk above its running minimum by
`o(√n)` in probability. The hypothesis `0 < Var` includes that the variance is finite, as the
variance is `0` by convention otherwise. -/
theorem tendstoInMeasure_forestHeight_sub (hcrit : ν.offspringMean = 1)
    (hvar : 0 < Var[fun k : ℕ ↦ (k : ℝ); ν]) {k : ℕ → ℕ}
    (hk : (fun n ↦ (k n : ℝ)) =O[atTop] fun n ↦ (n : ℝ)) :
    TendstoInMeasure (infinitePi fun _ : ℕ ↦ ν)
      (fun n x ↦ ((forestHeight x (k n) : ℝ) - 2 / Var[fun k : ℕ ↦ (k : ℝ); ν] *
        (forestWalk x (k n) - forestWalkInf x (k n))) / √n)
      atTop 0 := by
  by_cases hν : IsProbabilityMeasure ν
  swap
  · simp [TendstoInMeasure,
      TauCeti.MeasureTheory.Measure.infinitePi_of_not_isProbabilityMeasure
      (μ := fun _ : ℕ ↦ ν) fun h ↦ hν (h 0)]
  -- Reversing the first `k n` letters preserves the law and gives the statement for records.
  intro ε hε
  refine (tendstoInMeasure_weakRecordCount_sub hcrit hvar hk ε hε).congr fun n ↦ ?_
  rw [← (measurePreserving_reversePrefix ν (k n)).measure_preimage]
  · congr 1
    ext x
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, forestHeight_eq_weakRecordCount,
      ← forestWalk_sub_forestWalkInf, Int.cast_sub, Pi.zero_apply]
  · exact (measurableSet_le measurable_const (((measurable_weakRecordCount_sub _ _).div_const
      _).edist measurable_const)).nullMeasurableSet

/-- **The height of a critical forest, uniformly over the vertex.** In the setting of
`MeasureTheory.Measure.tendstoInMeasure_forestHeight_sub`, the probability that the height of the
vertex `k` differs from `2 / σ²` times the height of the walk above its running minimum by more than
`ε √n` tends to `0` uniformly over `k ≤ A n`. -/
theorem tendsto_sup_infinitePi_forestHeight_sub (hcrit : ν.offspringMean = 1)
    (hvar : 0 < Var[fun k : ℕ ↦ (k : ℝ); ν]) (A : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (range (A * n + 1)).sup fun k ↦ infinitePi (fun _ : ℕ ↦ ν)
      {x | ε * √n < |(forestHeight x k : ℝ) - 2 / Var[fun k : ℕ ↦ (k : ℝ); ν] *
        (forestWalk x k - forestWalkInf x k)|}) atTop (𝓝 0) := by
  -- At each `n`, take a vertex `k n` for which the probability is largest.
  choose k hk hsup using fun n : ℕ ↦ exists_mem_eq_sup (range (A * n + 1)) nonempty_range_add_one
    fun k ↦ infinitePi (fun _ : ℕ ↦ ν)
      {x | ε * √n < |(forestHeight x k : ℝ) - 2 / Var[fun k : ℕ ↦ (k : ℝ); ν] *
        (forestWalk x k - forestWalkInf x k)|}
  have hkO : (fun n ↦ (k n : ℝ)) =O[atTop] fun n ↦ (n : ℝ) :=
    .of_bound A (.of_forall fun n ↦ by
      simpa using (by exact_mod_cast Nat.lt_succ_iff.1 (mem_range.1 (hk n)) :
        (k n : ℝ) ≤ A * n))
  have h := tendstoInMeasure_iff_norm.1 (tendstoInMeasure_forestHeight_sub hcrit hvar hkO) ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (.of_forall fun _ ↦ zero_le) ((eventually_gt_atTop 0).mono fun n hn ↦ ?_)
  rw [hsup n]
  refine measure_mono fun x hx ↦ ?_
  have hn' : 0 < √(n : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hn)
  rw [Set.mem_ofPred_eq, Pi.zero_apply, sub_zero, Real.norm_eq_abs, abs_div, abs_of_pos hn',
    le_div_iff₀ hn']
  exact hx.le

/-- **The rescaled height process of a critical forest at a fixed time.** In the setting of
`MeasureTheory.Measure.tendstoInMeasure_forestHeight_sub`, interpolate linearly, at speed `n` on the
time interval `[0, A]`, the differences between the height of the vertex `k` and `2 / σ²` times the
height of the walk above its running minimum. Divided by `√n`, the value at each fixed time `A t`,
`t ∈ [0, 1]`, tends to `0` in probability. -/
theorem tendstoInMeasure_interpolate_forestHeight_sub (hcrit : ν.offspringMean = 1)
    (hvar : 0 < Var[fun k : ℕ ↦ (k : ℝ); ν]) (A : ℕ) (t : unitInterval) :
    TendstoInMeasure (infinitePi fun _ : ℕ ↦ ν)
      (fun n x ↦ interpolate (A * n) (fun k ↦ ((forestHeight x k : ℝ) -
        2 / Var[fun k : ℕ ↦ (k : ℝ); ν] * (forestWalk x k - forestWalkInf x k)) / √n) t)
      atTop 0 := by
  let D (n k : ℕ) (x : ℕ → ℕ) : ℝ := ((forestHeight x k : ℝ) -
    2 / Var[fun k : ℕ ↦ (k : ℝ); ν] * (forestWalk x k - forestWalkInf x k)) / √n
  -- The value at `t` is between the values at the two neighbouring vertices `k n` and `k n + 1`.
  let k (n : ℕ) : ℕ := ⌊((A * n : ℕ) : ℝ) * t⌋₊
  have hkle (n : ℕ) : (k n : ℝ) ≤ A * n := by
    refine (Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (unitInterval.nonneg t))).trans ?_
    push_cast
    exact mul_le_of_le_one_right (by positivity) (unitInterval.le_one t)
  have hk₀ : (fun n ↦ (k n : ℝ)) =O[atTop] fun n ↦ (n : ℝ) :=
    .of_bound A (.of_forall fun n ↦ by simpa using hkle n)
  have hk₁ : (fun n ↦ ((k n + 1 : ℕ) : ℝ)) =O[atTop] fun n ↦ (n : ℝ) := by
    refine .of_bound (A + 1) ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
    have hn' : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    push_cast
    linarith [hkle n]
  have hprob {j : ℕ → ℕ} (hj : (fun n ↦ (j n : ℝ)) =O[atTop] fun n ↦ (n : ℝ)) :
      TendstoInProbability (fun _ ↦ infinitePi fun _ : ℕ ↦ ν) (fun n x ↦ D n (j n) x) atTop 0 :=
    tendstoInProbability_iff_tendstoInMeasure.2 (tendstoInMeasure_forestHeight_sub hcrit hvar hj)
  have hsum := ((hprob hk₀).prodMk (hprob hk₁)).continuousAt_comp
    (g := fun p : ℝ × ℝ ↦ |p.2 - p.1| + |p.1|) (by fun_prop)
  have hbound (n : ℕ) (x : ℕ → ℕ) : |interpolate (A * n) (fun j ↦ D n j x) t| ≤
      |D n (k n + 1) x - D n (k n) x| + |D n (k n) x| := by
    have h := abs_interpolate_apply_sub_eq (A * n) (fun j ↦ D n j x) t
    have hle := (mul_le_of_le_one_left (abs_nonneg _) (Nat.self_sub_floor_lt_one _).le).trans'
      h.le
    linarith [abs_sub_abs_le_abs_sub (interpolate (A * n) (fun j ↦ D n j x) t) (D n (k n) x)]
  refine tendstoInProbability_iff_tendstoInMeasure.1 (hsum.of_dist_le (a := (0 : ℝ))
    (.of_forall fun n ↦ ae_of_all _ fun x ↦ ?_))
  have hnonneg := add_nonneg (abs_nonneg (D n (k n + 1) x - D n (k n) x)) (abs_nonneg (D n (k n) x))
  simpa [abs_of_nonneg hnonneg] using hbound n x

/-! ### The limits in distribution -/

variable [IsProbabilityMeasure ν] {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} {Z : Ω → ℝ}

/-- **The walk of a critical forest and its running minimum at finitely many times.** Let `ν` be an
offspring law of mean `1` and variance `σ² ∈ (0, ∞)`. Let `S` be the walk of independent offspring
numbers of law `ν`, let `I` be its running minimum, and let `B` be a Brownian motion on any
probability space. For every finite set of times `t ≥ 0`, the pairs of `S ⌊n t⌋ / (σ √n)` and
`I ⌊n t⌋ / (σ √n)` converge jointly in distribution to the pairs of `B t` and `inf_{s ≤ t} B s`. The
hypothesis `0 < Var` includes that the variance is finite, as the variance is `0` by convention
otherwise. -/
theorem tendstoInDistribution_forestWalk_prodMk_forestWalkInf (hcrit : ν.offspringMean = 1)
    (hvar : 0 < Var[fun k : ℕ ↦ (k : ℝ); ν]) (hB : IsBrownianReal B P) (J : Finset ℝ≥0) :
    TendstoInDistribution (fun (n : ℕ) x (t : J) ↦
        ((forestWalk x ⌊n * (t : ℝ≥0)⌋₊ : ℝ) / (√Var[fun k : ℕ ↦ (k : ℝ); ν] * √n),
          (forestWalkInf x ⌊n * (t : ℝ≥0)⌋₊ : ℝ) / (√Var[fun k : ℕ ↦ (k : ℝ); ν] * √n))) atTop
      (fun ω (t : J) ↦ (B t ω, ⨅ s : Set.Iic (t : ℝ≥0), B s ω))
      (fun _ ↦ infinitePi fun _ : ℕ ↦ ν) P := by
  set v := Var[fun k : ℕ ↦ (k : ℝ); ν]
  have hσ : √v ≠ 0 := (Real.sqrt_pos.2 hvar).ne'
  -- Apply the limit theorem for a random walk and its running maximum to the opposite of the walk.
  have hf : Measurable fun k : ℕ ↦ -(k : ℝ) := measurable_of_countable _
  have hL2 : MemLp (fun k : ℕ ↦ (k : ℝ)) 2 ν :=
    memLp_two_of_variance_ne_zero (measurable_of_countable _).aestronglyMeasurable hvar.ne'
  have hmean : ∫ x, -(x 0 : ℝ) ∂infinitePi (fun _ : ℕ ↦ ν) = -1 := by
    rw [integral_neg, integral_natCast_eval_infinitePi,
      integral_natCast_eq_one_of_offspringMean_eq_one hcrit]
  have hvar' : Var[fun x ↦ -(x 0 : ℝ); infinitePi fun _ : ℕ ↦ ν] = v :=
    variance_fun_neg.trans (variance_natCast_eval_infinitePi ν 0)
  have hwalk (x : ℕ → ℕ) (k : ℕ) : ∑ i ∈ range k, -(x i : ℝ) - k * -1 = -forestWalk x k := by
    simp [forestWalk_eq_sum]
    ring
  have hmax (x : ℕ → ℕ) (k : ℕ) :
      partialSups (fun j ↦ -(forestWalk x j : ℝ)) k = -forestWalkInf x k := by
    simp [forestWalkInf_eq_neg_partialSups, Int.cast_mono.map_partialSups]
  have h := (((TauCeti.Probability.iIndepFun_eval_infinitePi fun _ : ℕ ↦ ν).comp
    (fun _ k ↦ -(k : ℝ)) fun _ ↦ hf).tendstoInDistribution_inv_sqrt_mul_prodMk_partialSups
      (fun i ↦ (ν.identDistrib_eval_infinitePi i 0).comp hf)
      (hL2.neg.comp_measurePreserving (measurePreserving_eval_infinitePi _ 0))
        hB.neg J).continuous_comp
          (g := fun p (t : J) ↦ (-(√v)⁻¹ * (p t).1, -(√v)⁻¹ * (p t).2)) (by fun_prop)
  simp only [Function.comp_def, hmean, hvar', hwalk, hmax] at h
  refine h.congr (fun n ↦ .of_forall fun x ↦ funext fun t ↦ ?_)
    (.of_forall fun ω ↦ funext fun t ↦ Prod.ext (by simp [hσ]) ?_)
  · ext <;> field_simp
  · have hinf : ⨅ s : Set.Iic (t : ℝ≥0), B s ω = -⨆ s : Set.Iic (t : ℝ≥0), (-B) s ω := by
      simp [← Real.iInf_neg]
    simp [hinf, hσ]

/-- **The walk and the height process of a critical forest at finitely many times.** Let `ν` be an
offspring law of mean `1` and variance `σ² ∈ (0, ∞)`. Let `S` and `H` be the walk and the height
process of independent offspring numbers of law `ν`, and let `B` be a Brownian motion on any
probability space. For every finite set of times `t ≥ 0`, the pairs of `S ⌊n t⌋ / (σ √n)` and
`H ⌊n t⌋ / √n` converge jointly in distribution to the pairs of `B t` and
`(2 / σ) (B t - inf_{s ≤ t} B s)`. The hypothesis `0 < Var` includes that the variance is finite, as
the variance is `0` by convention otherwise. -/
theorem tendstoInDistribution_forestWalk_prodMk_forestHeight (hcrit : ν.offspringMean = 1)
    (hvar : 0 < Var[fun k : ℕ ↦ (k : ℝ); ν]) (hB : IsBrownianReal B P) (J : Finset ℝ≥0) :
    TendstoInDistribution (fun (n : ℕ) x (t : J) ↦
        ((forestWalk x ⌊n * (t : ℝ≥0)⌋₊ : ℝ) / (√Var[fun k : ℕ ↦ (k : ℝ); ν] * √n),
          (forestHeight x ⌊n * (t : ℝ≥0)⌋₊ : ℝ) / √n)) atTop
      (fun ω (t : J) ↦ (B t ω, 2 / √Var[fun k : ℕ ↦ (k : ℝ); ν] *
        (B t ω - ⨅ s : Set.Iic (t : ℝ≥0), B s ω)))
      (fun _ ↦ infinitePi fun _ : ℕ ↦ ν) P := by
  set v := Var[fun k : ℕ ↦ (k : ℝ); ν]
  have h := (tendstoInDistribution_forestWalk_prodMk_forestWalkInf hcrit hvar hB J).continuous_comp
    (g := fun p (t : J) ↦ ((p t).1, 2 / √v * ((p t).1 - (p t).2))) (by fun_prop)
  -- By the estimate at a fixed time, the height may be replaced by its approximation.
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ h ?_ fun n ↦
    (Measurable.of_eval fun t ↦ ?_).aemeasurable
  · refine tendstoInProbability_iff_tendstoInMeasure.1 (tendstoInProbability_pi_iff.2 fun t ↦ ?_)
    have hk : (fun n : ℕ ↦ (⌊n * (t : ℝ≥0)⌋₊ : ℝ)) =O[atTop] fun n ↦ (n : ℝ) :=
      .of_bound t (.of_forall fun n ↦ by
        simpa [mul_comm] using NNReal.coe_le_coe.2 (Nat.floor_le (zero_le (a := n * (t : ℝ≥0)))))
    have hH := (tendstoInProbability_iff_tendstoInMeasure.2
      (tendstoInMeasure_forestHeight_sub hcrit hvar hk)).continuousAt_comp
        (g := fun y : ℝ ↦ ((0 : ℝ), y)) (by fun_prop)
    refine tendstoInProbability_iff_tendstoInMeasure.2
      ((tendstoInProbability_iff_tendstoInMeasure.1 hH).congr_left fun n ↦ ae_of_all _ fun x ↦
        Prod.ext (by simp [v]) ?_)
    have hσv : 2 / v = 2 / √v / √v := by rw [div_div, Real.mul_self_sqrt hvar.le]
    simp only [Pi.sub_apply, Prod.snd_sub, Function.comp_apply, v, hσv]
    ring
  · have := measurable_forestWalk.eval (a := ⌊n * (t : ℝ≥0)⌋₊)
    have := measurable_forestHeight.eval (a := ⌊n * (t : ℝ≥0)⌋₊)
    fun_prop

/-- **The height of a critical forest at a fixed time, in distribution.** Let `ν` be an offspring
law of mean `1` and variance `σ² ∈ (0, ∞)`. For independent offspring numbers of law `ν`, the height
of the vertex `n` divided by `√n` converges in distribution to `(2 / σ) |Z|`, where `Z` is a
standard normal variable on any probability space. The hypothesis `0 < Var` includes that the
variance is finite, as the variance is `0` by convention otherwise. -/
theorem tendstoInDistribution_forestHeight_div_sqrt (hcrit : ν.offspringMean = 1)
    (hvar : 0 < Var[fun k : ℕ ↦ (k : ℝ); ν]) (hZ : HasLaw Z (gaussianReal 0 1) P) :
    TendstoInDistribution (fun (n : ℕ) x ↦ (forestHeight x n : ℝ) / √n) atTop
      (fun ω ↦ 2 / √Var[fun k : ℕ ↦ (k : ℝ); ν] * |Z ω|)
      (fun _ ↦ infinitePi fun _ : ℕ ↦ ν) P := by
  set v := Var[fun k : ℕ ↦ (k : ℝ); ν]
  have hσ : 0 < √v := Real.sqrt_pos.2 hvar
  have hf : Measurable fun k : ℕ ↦ (k : ℝ) := measurable_of_countable _
  have hL2 : MemLp (fun k : ℕ ↦ (k : ℝ)) 2 ν :=
    memLp_two_of_variance_ne_zero hf.aestronglyMeasurable hvar.ne'
  have hmean : ∫ x, (x 0 : ℝ) ∂infinitePi (fun _ : ℕ ↦ ν) = 1 :=
    (integral_natCast_eval_infinitePi ν 0).trans
      (integral_natCast_eq_one_of_offspringMean_eq_one hcrit)
  have hvar' : Var[fun x ↦ (x 0 : ℝ); infinitePi fun _ : ℕ ↦ ν] = v :=
    variance_natCast_eval_infinitePi ν 0
  have hwalk (x : ℕ → ℕ) (k : ℕ) : ∑ i ∈ range k, (x i : ℝ) - k = forestWalk x k := by
    simp [forestWalk_eq_sum]
  have hZ' : HasLaw (fun ω ↦ √v * Z ω) (gaussianReal 0 v.toNNReal) P :=
    HasLaw.fun_comp ⟨by fun_prop, TauCeti.Probability.gaussianReal_zero_one_map_const_mul _
      (by simp [Real.sq_sqrt, hvar.le])⟩ hZ
  -- The theorem of Erdős and Kac gives the limit of the running maximum of the walk.
  have h := (((TauCeti.Probability.iIndepFun_eval_infinitePi fun _ : ℕ ↦ ν).comp
    (fun _ k ↦ (k : ℝ)) fun _ ↦ hf).tendstoInDistribution_inv_sqrt_mul_partialSups
      (fun i ↦ (ν.identDistrib_eval_infinitePi i 0).comp hf)
      (hL2.comp_measurePreserving (measurePreserving_eval_infinitePi _ 0)) (Z := fun ω ↦ √v * Z ω)
      (by simpa only [Function.comp_def, Function.eval, hvar'] using hZ')).continuous_comp
        (g := fun m ↦ 2 / v * m) (by fun_prop)
  simp only [Function.comp_def, hmean, mul_one, hwalk, ← Int.cast_mono.map_partialSups] at h
  -- Reversing the first `n` letters turns the maximum into the walk above its running minimum.
  have hrev : TendstoInDistribution (fun (n : ℕ) x ↦
      2 / v * ((√n)⁻¹ * ((forestWalk x n : ℝ) - forestWalkInf x n))) atTop
      (fun ω ↦ 2 / v * |√v * Z ω|) (fun _ ↦ infinitePi fun _ : ℕ ↦ ν) P := by
    refine h.congr_map (fun n ↦ ?_) h.aemeasurable_limit (.of_forall fun n ↦ ?_) rfl
    · have := measurable_forestWalk.eval (a := n)
      have := measurable_forestWalkInf n
      fun_prop
    · simp only [← Int.cast_sub, forestWalk_sub_forestWalkInf]
      conv_lhs => rw [← (measurePreserving_reversePrefix ν n).map_eq]
      have := measurable_partialSups_forestWalk n
      exact Measure.map_map (by fun_prop) (measurable_reversePrefix n)
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _
    (hrev.congr (fun _ ↦ .rfl) (.of_forall fun ω ↦ ?_)) ?_ fun n ↦ ?_
  · rw [abs_mul, abs_of_pos hσ]
    field_simp
    linear_combination |Z ω| * Real.mul_self_sqrt hvar.le
  · refine (tendstoInMeasure_forestHeight_sub hcrit hvar (isBigO_refl _ atTop)).congr_left
      fun n ↦ ae_of_all _ fun x ↦ ?_
    simp only [Pi.sub_apply]
    ring
  · have := measurable_forestHeight.eval (a := n)
    fun_prop

end MeasureTheory.Measure

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.ProductMeasure
public import TauCeti.Combinatorics.Tree.Plane.WalkRecords
public import TauCeti.Probability.GaltonWatson.Kernel
public import TauCeti.Topology.ContinuousMap.Interpolate
import TauCeti.Analysis.Asymptotics.CompCofinite
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure.InProbability
import TauCeti.Probability.GaltonWatson.WalkRecords
import TauCeti.Probability.IndependentSeries.KolmogorovMaximal
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.ProductMeasure

/-!
# The height process of a critical Bienaymé–Galton–Watson forest at a fixed time

Let `x` be a sequence of independent offspring numbers of a critical law `ν` with variance
`σ² ∈ (0, ∞)`, let `S` be its walk, with steps `x i - 1`, and let `I` be the running minimum of `S`.
The height `H k` of the vertex `k` of the forest coded by `x` is close to `(2 / σ²) (S k - I k)`:
for indices `k n = O(n)`,

  `(H (k n) - (2 / σ²) (S (k n) - I (k n))) / √n → 0` in probability.

Reversing the first `k` offspring numbers turns `H k` into the number of weak records of the walk
up to time `k`, and `S k - I k` into its running maximum. By the law of large numbers for the weak
records, the running maximum is about `σ² / 2` times the number of records, with a relative error
that tends to `0` almost surely; by Kolmogorov's inequality the running maximum is of order `√k`.

## Main results

* `MeasureTheory.Measure.tendstoInMeasure_forestHeight_sub`: the estimate at indices `k n = O(n)`.
* `MeasureTheory.Measure.tendsto_sup_infinitePi_forestHeight_sub`: the probability of an error above
  `ε √n` tends to `0` uniformly over the vertices `k ≤ A n`.
* `MeasureTheory.Measure.tendstoInMeasure_interpolate_forestHeight_sub`: the estimate at a fixed
  time for the linearly interpolated processes.
* `MeasureTheory.Measure.measureReal_le_partialSups_forestWalk_le`: the tail of the running maximum.

These statements concern one vertex at a time. They do not bound the maximum of the error over the
vertices `k ≤ A n`.

## References

* J.-F. Le Gall, *Random trees and applications*, Probab. Surveys 2 (2005), Theorem 1.8 and its
  proof, pp. 255–257.
* T. Duquesne and J.-F. Le Gall, *Random trees, Lévy processes and spatial branching processes*,
  Astérisque 281 (2002), Section 2.3.
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset Asymptotics TauCeti
open MeasureTheory.Measure (infinitePi)
open scoped ENNReal Topology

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

end MeasureTheory.Measure

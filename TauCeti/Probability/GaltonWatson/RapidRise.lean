/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import TauCeti.Combinatorics.Tree.Plane.Lukasiewicz
public import TauCeti.Probability.GaltonWatson.Tree
import TauCeti.Data.Nat.Cast.WithTop
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.Probability.GaltonWatson.HeightMaximum
import TauCeti.Probability.GaltonWatson.RiseTime
import TauCeti.Probability.Independence.IdenticallyDistributed
import TauCeti.Probability.Process.OneSidedOscillation
import TauCeti.Probability.Process.ShortGaps
import TauCeti.Probability.Process.SkorokhodSpace.RandomWalk.DomainOfAttraction

/-!
# Tightness of the rescaled height process of a Galton–Watson forest

Let `x 0, x 1, …` be independent offspring numbers of law `ν`, let `S = TauCeti.forestWalk x` be the
walk with steps `x i - 1`, and let `H = TauCeti.forestHeight x` be the height process of the forest
of independent Bienaymé–Galton–Watson (BGW) trees that the sequence codes in depth-first order. This
file shows that `H` rarely moves far in a short time, without any moment assumption, for example for
offspring laws in the domain of attraction of a stable law. The laws `ν i`, a time scale `a i`, a
scale `b i → ∞` of the walk and a scale `c i → ∞` of the height may vary together.

* **Rises.** Suppose that `b i` times the probability that a BGW tree of offspring law `ν i` reaches
  generation `⌈δ c i⌉` stays bounded for every `δ > 0`, and that the walk rarely falls by `η b i`
  within `x a i` steps, for small `x`. Then the height rarely rises by `δ c i` within `x a i` steps
  from some time at most `T a i`
  (`TauCeti.tendsto_limsup_infinitePi_exists_add_le_forestHeight`).
* **Descents.** If moreover the increments of `H` over fine grids of times are small, then the
  height rarely moves by `δ c i` in either direction
  (`TauCeti.tendsto_limsup_infinitePi_exists_le_abs_forestHeight_sub`). The grid condition follows
  from convergence of the rescaled height at fixed times to a process with continuous paths.
* **One offspring law.** If `S n / B n` converges in distribution, where `B n → ∞` and
  `n / B n → ∞`, then the condition on the walk holds for `a n = n`, `b n = B n` and `c n = n / B n`
  (`TauCeti.tendsto_limsup_infinitePi_exists_forestWalk_le`), and it remains to bound
  the survival probabilities. The results are
  `TauCeti.tendsto_limsup_infinitePi_exists_add_le_forestHeight_of_tendstoInDistribution` for the
  rises and
  `TauCeti.tendsto_limsup_infinitePi_exists_le_abs_forestHeight_sub_of_tendstoInDistribution` for
  both directions.

## Proof

A rise by more than `2 m + 1` contains two successive rise times above the threshold `m`, so a rapid
rise forces a short gap between them. By regeneration a gap has the law of the first rise time, and
Duquesne and Le Gall's union bound for short gaps reduces the claim to the first rise: the height
rarely exceeds `m` within `x a i` steps. In that time the walk stays above `-r`, for `r` about
`η b i`, so that at most `r` trees are visited, and each of them has height more than `m` with
probability `O(1 / b i)`. So the probability is at most a multiple of `η`.

## References

* T. Duquesne and J.-F. Le Gall, *Random trees, Lévy processes and spatial branching processes*,
  Astérisque 281 (2002), Theorem 2.3.1 and its proof, pp. 53–57, with Lemmas 2.3.3–2.3.5. The bound
  on the survival probabilities plays the role of their condition (2.28), that `b i` independent
  trees are extinct by generation `δ c i` with probability bounded below.
-/

public section

open Filter MeasureTheory Measure ProbabilityTheory
open scoped ENNReal Topology

namespace TauCeti

variable {ι : Type*} {l : Filter ι} {ν : ι → Measure ℕ} {a b c : ι → ℝ}

/-! ### Rises and descents at general scales -/

/-- The first rise is rarely early: the probability that the height reaches `h i` within `x a i`
steps has upper limit tending to `0` as `x ↓ 0`, if `b i` times the probability that a tree reaches
generation `h i` stays bounded and the walk rarely falls by `η b i` in a short time. -/
theorem tendsto_limsup_infinitePi_exists_le_forestHeight (hb : Tendsto b l atTop) {h : ι → ℕ}
    (hsurv : l.IsBoundedUnder (· ≤ ·) fun i ↦
      b i * (bgwLaw (ν i)).real {T | T.generationSize (h i) ≠ 0})
    (hwalk : ∀ η > (0 : ℝ), Tendsto (fun x : ℝ ↦ limsup (fun i ↦ infinitePi (fun _ : ℕ ↦ ν i)
      {y | ∃ j : ℕ, j ≤ x * a i ∧ (forestWalk y j : ℝ) ≤ -(η * b i)}) l) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun x : ℝ ↦ limsup (fun i ↦ infinitePi (fun _ : ℕ ↦ ν i)
      {y | ∃ j : ℕ, j ≤ x * a i ∧ h i ≤ forestHeight y j}) l) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C, hC⟩ := hsurv
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨e, he0, heε⟩ : ∃ e : ℝ, 0 < e ∧ ENNReal.ofReal e ≤ ε / 2 := by
    obtain ⟨e, he0, he⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (ENNReal.half_pos hε.ne')
    exact ⟨e, by exact_mod_cast he0, by simpa using he.le⟩
  -- Visit `r i = ⌈η b i⌉` trees, where `2 η C ≤ e`.
  set η := e / (2 * (|C| + 1))
  have hη : 0 < η := by positivity
  filter_upwards [ENNReal.tendsto_nhds_zero.1 (hwalk η hη) _ (ENNReal.half_pos hε.ne')] with x hx
  refine (limsup_le_limsup (v := fun i ↦ ENNReal.ofReal e + _) ?_).trans
    ((ENNReal.limsup_add_le _ _).trans ((add_le_add (limsup_le_of_le (h := ?_)) hx).trans_eq
      (ENNReal.add_halves ε)))
  · filter_upwards [hC, hb.eventually_ge_atTop η⁻¹] with i hCi hbi
    have hb0 : 0 < b i := (inv_pos.2 hη).trans_le hbi
    have hηb : 1 ≤ η * b i := by
      rwa [inv_eq_one_div, div_le_iff₀' hη] at hbi
    set s := (bgwLaw (ν i)).real {T | T.generationSize (h i) ≠ 0}
    have hsC : b i * s ≤ |C| + 1 := by linarith [show b i * s ≤ C from hCi, le_abs_self C]
    have hs : ⌈η * b i⌉₊ * s ≤ e := calc
      ⌈η * b i⌉₊ * s ≤ 2 * (η * b i) * s := by
        gcongr
        linarith [Nat.ceil_lt_add_one (mul_pos hη hb0).le]
      _ = 2 * η * (b i * s) := by ring
      _ ≤ 2 * η * (|C| + 1) := by gcongr
      _ = e := by simp only [η]; field_simp
    rcases lt_or_ge (x * a i) 0 with hxa | hxa
    · refine le_of_eq_of_le (measure_mono_null (t := ∅) ?_ measure_empty) zero_le
      rintro y ⟨j, hj, -⟩
      exact absurd (hj.trans_lt hxa) j.cast_nonneg.not_gt
    have hmax := infinitePi_exists_le_forestHeight_le (ν i) ⌊x * a i⌋₊ ⌈η * b i⌉₊ (h i)
    simp only [Nat.le_floor_iff hxa] at hmax
    refine hmax.trans (add_le_add ?_ (measure_mono ?_))
    · rw [← ofReal_measureReal, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      exact ENNReal.ofReal_le_ofReal hs
    · rintro y ⟨j, hj, hjr⟩
      refine ⟨j, hj, ?_⟩
      have : (forestWalk y j : ℝ) ≤ -(⌈η * b i⌉₊ : ℝ) := by exact_mod_cast hjr
      linarith [Nat.le_ceil (η * b i)]
  · exact Eventually.of_forall fun _ ↦ heε

/-- A finite time on the time scale `A > 0`, as an extended nonnegative real. -/
private theorem toENNReal_natCast_div_ofReal (n : ℕ) {A : ℝ} (hA : 0 < A) :
    ENat.toENNReal (n : WithTop ℕ) / ENNReal.ofReal A = ENNReal.ofReal (n / A) := by
  rw [ENNReal.ofReal_div_of_pos hA, ENNReal.ofReal_natCast, ← ENat.toENNReal_coe]
  -- Rise times are in `WithTop ℕ`, of which `ℕ∞` is a synonym with its own cast of `ℕ`.
  rfl

/-- The gap after the `j`-th rise time above the threshold `m`, on the time scale `A`: it is shorter
than `y` after a time before `T` with at most the probability that the height exceeds `m` within
`y A` steps. For `A ≤ 0`, where division by `0` gives `⊤` or `0 / 0 = 0`, there is no short gap. -/
private theorem measure_forestRiseTime_gap_le (ν : Measure ℕ) [IsProbabilityMeasure ν] (m j : ℕ)
    (A T : ℝ) {y : ℝ} (hy : 0 < y) :
    infinitePi (fun _ : ℕ ↦ ν)
        {x | ENat.toENNReal (forestRiseTime m x j) / ENNReal.ofReal A < ENNReal.ofReal T ∧
          ENat.toENNReal (forestRiseTime m x (j + 1)) / ENNReal.ofReal A -
            ENat.toENNReal (forestRiseTime m x j) / ENNReal.ofReal A < ENNReal.ofReal y} ≤
      infinitePi (fun _ : ℕ ↦ ν) {x | ∃ k : ℕ, k ≤ y * A ∧ m + 1 ≤ forestHeight x k} := by
  rcases le_or_gt A 0 with hA | hA
  · refine le_of_eq_of_le (measure_mono_null (t := ∅) ?_ measure_empty) zero_le
    rintro x ⟨hx, hx'⟩
    rw [ENNReal.ofReal_of_nonpos hA] at hx hx'
    have h0 : ENat.toENNReal (forestRiseTime m x j) = 0 := by
      by_contra h0
      rw [ENNReal.div_zero h0] at hx
      exact not_top_lt hx
    have h1 : forestRiseTime m x j ≠ ⊤ := fun h ↦ by
      rw [h] at h0
      exact ENNReal.top_ne_zero h0
    have h2 : ENat.toENNReal (forestRiseTime m x (j + 1)) ≠ 0 :=
      (zero_le.trans_lt (ENat.toENNReal_lt.2 (forestRiseTime_lt_succ h1))).ne'
    rw [ENNReal.div_zero h2, h0, ENNReal.zero_div, tsub_zero] at hx'
    exact absurd hx' not_top_lt
  -- By regeneration, a gap after a finite rise time has the law of the first rise time.
  have hreg := measure_inter_forestRiseTime_succ_lt_add (ν := ν) (m := m) (j := j)
    (MeasurableSet.univ (m := (isStoppingTime_forestRiseTime m j).measurableSpace)) (⌊y * A⌋₊ + 1)
  simp only [Set.univ_inter] at hreg
  calc _ ≤ _ := measure_mono ?_
    _ ≤ _ := hreg.trans_le (mul_le_of_le_one_left' prob_le_one)
    _ ≤ _ := measure_mono ?_
  · rintro x ⟨hx, hx'⟩
    obtain ⟨i, hi⟩ : ∃ i : ℕ, forestRiseTime m x j = i := WithTop.exists_eq_natCast fun h ↦ by
      rw [h] at hx
      exact absurd hx ((ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top).symm ▸ not_top_lt)
    obtain ⟨k, hk⟩ : ∃ k : ℕ, forestRiseTime m x (j + 1) = k := WithTop.exists_eq_natCast fun h ↦ by
      rw [h, hi, toENNReal_natCast_div_ofReal _ hA] at hx'
      -- `ENNReal.top_div_of_ne_top` applies as `ENat.toENNReal ⊤` is `⊤` by definition.
      exact absurd hx' (by
        rw [show ENat.toENNReal (⊤ : WithTop ℕ) / ENNReal.ofReal A = ⊤ from
          ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top, ENNReal.top_sub ENNReal.ofReal_ne_top]
        exact not_top_lt)
    rw [hi, hk, toENNReal_natCast_div_ofReal _ hA, toENNReal_natCast_div_ofReal _ hA,
      ← ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_lt_ofReal_iff hy, ← sub_div,
      div_lt_iff₀ hA] at hx'
    have hlt : (k : ℝ) < i + (⌊y * A⌋₊ + 1 : ℕ) := by
      push_cast
      linarith [Nat.lt_floor_add_one (y * A)]
    rw [Set.mem_ofPred_eq, hi, hk]
    exact_mod_cast hlt
  · rintro x hx
    obtain ⟨t, ht, hm⟩ := forestRiseTime_one_lt_iff.1 hx
    exact ⟨t, (Nat.le_floor_iff (by positivity)).1 (Nat.lt_succ_iff.1 ht), hm⟩

/-- A rise by more than `2 m + 1` within `x A` steps after some time at most `T A` forces two
successive rise times above the threshold `m`, the first before `(T + 1) A`, with a gap less than
`x A`. -/
private theorem exists_forestRiseTime_gap_lt {m j k : ℕ} {y : ℕ → ℕ} {A T x : ℝ} (hx : 0 < x)
    (hx1 : x < 1) (hj : j ≤ T * A) (hk : k ≤ x * A)
    (hH : forestHeight y j + 2 * m + 1 < forestHeight y (j + k)) :
    ∃ n, ENat.toENNReal (forestRiseTime m y n) / ENNReal.ofReal A < ENNReal.ofReal (T + 1) ∧
      ENat.toENNReal (forestRiseTime m y (n + 1)) / ENNReal.ofReal A -
        ENat.toENNReal (forestRiseTime m y n) / ENNReal.ofReal A < ENNReal.ofReal x := by
  obtain ⟨n, hn, hn'⟩ := exists_lt_forestRiseTime_and_succ_le (Nat.le_add_right j k) hH
  obtain ⟨q, hq⟩ :=
    WithTop.exists_eq_natCast (ne_top_of_le_ne_top (WithTop.natCast_ne_top (j + k)) hn')
  obtain ⟨p, hp⟩ := WithTop.exists_eq_natCast
    (ne_top_of_le_ne_top (WithTop.natCast_ne_top q) (hq ▸ forestRiseTime_le_succ m y n))
  have hpq := forestRiseTime_lt_succ (hp ▸ WithTop.natCast_ne_top p)
  rw [hp] at hn hpq
  rw [hq] at hn' hpq
  have hjp : (j : ℝ) + 1 ≤ p := by exact_mod_cast hn
  have hpq' : (p : ℝ) + 1 ≤ q := by exact_mod_cast hpq
  have hqk : (q : ℝ) ≤ j + k := by exact_mod_cast hn'
  have hA : 0 < A := pos_of_mul_pos_right (by linarith : 0 < x * A) hx.le
  refine ⟨n, ?_, ?_⟩
  · rw [hp, toENNReal_natCast_div_ofReal _ hA,
      ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity), div_lt_iff₀ hA]
    nlinarith
  · rw [hp, hq, toENNReal_natCast_div_ofReal _ hA, toENNReal_natCast_div_ofReal _ hA,
      ← ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_lt_ofReal_iff hx, ← sub_div,
      div_lt_iff₀ hA]
    linarith

/-- **The rescaled height of a Galton–Watson forest rarely rises rapidly** (the proof of
Duquesne–Le Gall, Theorem 2.3.1). Let `ν i` be offspring laws, `a i` time scales, and let `b i → ∞`
and `c i → ∞` be scales of the walk and of the height. Suppose that for every `δ > 0`, `b i` times
the probability that a BGW tree of offspring law `ν i` reaches generation `⌈δ c i⌉` stays bounded,
and that for every `η > 0` the probability that the walk falls to `-η b i` within `x a i` steps has
upper limit tending to `0` as `x ↓ 0`. Then for all `T` and `δ > 0`, the probability that the height
rises by at least `δ c i` within `x a i` steps after some time `j ≤ T a i` has upper limit tending
to `0` as `x ↓ 0`. -/
theorem tendsto_limsup_infinitePi_exists_add_le_forestHeight [∀ i, IsProbabilityMeasure (ν i)]
    (hb : Tendsto b l atTop) (hc : Tendsto c l atTop)
    (hsurv : ∀ δ > (0 : ℝ), l.IsBoundedUnder (· ≤ ·) fun i ↦
      b i * (bgwLaw (ν i)).real {T | T.generationSize ⌈δ * c i⌉₊ ≠ 0})
    (hwalk : ∀ η > (0 : ℝ), Tendsto (fun x : ℝ ↦ limsup (fun i ↦ infinitePi (fun _ : ℕ ↦ ν i)
      {y | ∃ j : ℕ, j ≤ x * a i ∧ (forestWalk y j : ℝ) ≤ -(η * b i)}) l) (𝓝[>] 0) (𝓝 0))
    (T : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun x : ℝ ↦ limsup (fun i ↦ infinitePi (fun _ : ℕ ↦ ν i) {y | ∃ j k : ℕ,
      j ≤ T * a i ∧ k ≤ x * a i ∧ (forestHeight y j : ℝ) + δ * c i ≤ forestHeight y (j + k)}) l)
      (𝓝[>] 0) (𝓝 0) := by
  let m (i : ι) : ℕ := ⌊δ / 4 * c i⌋₊
  -- The first rise above the threshold `m i` is rarely early.
  have hfirst : Tendsto (fun x : ℝ ↦ limsup (fun i ↦ infinitePi (fun _ : ℕ ↦ ν i)
      {y | ∃ k : ℕ, k ≤ x * a i ∧ m i + 1 ≤ forestHeight y k}) l) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_limsup_infinitePi_exists_le_forestHeight hb (hsurv (δ / 4) (by positivity)) hwalk)
      (fun _ ↦ zero_le) fun x ↦ limsup_le_limsup (Eventually.of_forall fun i ↦ measure_mono ?_)
    rintro y ⟨k, hk, hm⟩
    exact ⟨k, hk, (Nat.ceil_le_floor_add_one _).trans hm⟩
  -- So the gaps between successive rise times are rarely short.
  have hgap := tendsto_limsup_measure_exists_lt_and_sub_lt (l := l)
    (μ := fun i ↦ infinitePi (fun _ : ℕ ↦ ν i)) (T := T + 1)
    (τ := fun i j x ↦ ENat.toENNReal (forestRiseTime (m i) x j) / ENNReal.ofReal (a i))
    (fun i j ↦ ((measurable_of_countable fun t : WithTop ℕ ↦ ENat.toENNReal t).comp
      (isStoppingTime_forestRiseTime (m i) j).measurable').div_const _)
    (fun i x j k hjk ↦ ENNReal.div_le_div_right
      (ENat.toENNReal_le.2 (monotone_forestRiseTime (m i) x hjk)) _)
    (fun i j y hy ↦ measure_forestRiseTime_gap_le (ν i) (m i) j (a i) (T + 1) hy) hfirst
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hgap
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1)] with x hx
  refine limsup_le_limsup ?_
  filter_upwards [hc.eventually_gt_atTop (2 / δ)] with i hci
  rw [div_lt_iff₀' hδ] at hci
  refine measure_mono ?_
  rintro y ⟨j, k, hj, hk, hH⟩
  have hmc : (m i : ℝ) ≤ δ / 4 * c i := Nat.floor_le (by linarith)
  have hrise : (forestHeight y j : ℝ) + 2 * m i + 1 < forestHeight y (j + k) := by linarith
  exact exists_forestRiseTime_gap_lt hx.1 hx.2 hj hk (by exact_mod_cast hrise)

/-- **The rescaled height of a Galton–Watson forest rarely moves rapidly.** In the setting of
`TauCeti.tendsto_limsup_infinitePi_exists_add_le_forestHeight`, suppose also that for all `T`,
`δ > 0` and `ε > 0` there are arbitrarily small `x > 0` such that the probability that the height
moves by at least `δ c i` between two successive times `⌊r x a i⌋₊`, `r x ≤ T`, has upper limit at
most `ε`. Then for all `T` and `δ > 0` the probability that the height moves by at least `δ c i`
within `x a i` steps after some time `j ≤ T a i` has upper limit tending to `0` as `x ↓ 0`. -/
theorem tendsto_limsup_infinitePi_exists_le_abs_forestHeight_sub
    [∀ i, IsProbabilityMeasure (ν i)] (hb : Tendsto b l atTop) (hc : Tendsto c l atTop)
    (hsurv : ∀ δ > (0 : ℝ), l.IsBoundedUnder (· ≤ ·) fun i ↦
      b i * (bgwLaw (ν i)).real {T | T.generationSize ⌈δ * c i⌉₊ ≠ 0})
    (hwalk : ∀ η > (0 : ℝ), Tendsto (fun x : ℝ ↦ limsup (fun i ↦ infinitePi (fun _ : ℕ ↦ ν i)
      {y | ∃ j : ℕ, j ≤ x * a i ∧ (forestWalk y j : ℝ) ≤ -(η * b i)}) l) (𝓝[>] 0) (𝓝 0))
    (hgrid : ∀ T : ℝ, ∀ δ > (0 : ℝ), ∀ ε > (0 : ℝ≥0∞), ∃ᶠ x : ℝ in 𝓝[>] 0,
      limsup (fun i ↦ infinitePi (fun _ : ℕ ↦ ν i) {y | ∃ r : ℕ, r * x ≤ T ∧ δ * c i ≤
        |(forestHeight y ⌊(r + 1 : ℕ) * (x * a i)⌋₊ : ℝ) - forestHeight y ⌊r * (x * a i)⌋₊|}) l ≤ ε)
    (T : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun x : ℝ ↦ limsup (fun i ↦ infinitePi (fun _ : ℕ ↦ ν i) {y | ∃ j k : ℕ,
      j ≤ T * a i ∧ k ≤ x * a i ∧ δ * c i ≤ |(forestHeight y (j + k) : ℝ) - forestHeight y j|}) l)
      (𝓝[>] 0) (𝓝 0) :=
  tendsto_limsup_measure_exists_le_abs_sub (X := fun _ j y ↦ (forestHeight y j : ℝ))
    (hc.eventually_gt_atTop 0)
    (fun T _ hδ ↦ tendsto_limsup_infinitePi_exists_add_le_forestHeight hb hc hsurv hwalk T hδ)
    hgrid T hδ

/-! ### One offspring law -/

section OneLaw

open TauCeti.Probability

variable {ν : Measure ℕ} [IsProbabilityMeasure ν] {B : ℕ → ℝ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℝ}

/-- **The normalized walk of a Galton–Watson forest does not fall at once.** If `S n / B n`
converges in distribution, where `S` is the walk of the forest and `B n > 0` for large `n`, then for
every `η > 0` the probability that `S j ≤ -η B n` for some `j ≤ x n` has upper limit, as `n → ∞`,
tending to `0` as `x ↓ 0`. -/
theorem tendsto_limsup_infinitePi_exists_forestWalk_le (hB : ∀ᶠ n in atTop, 0 < B n)
    (hconv : TendstoInDistribution (fun n (y : ℕ → ℕ) ↦ (forestWalk y n : ℝ) / B n) atTop Z
      (fun _ ↦ infinitePi fun _ : ℕ ↦ ν) P) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun x : ℝ ↦ limsup (fun n : ℕ ↦ infinitePi (fun _ : ℕ ↦ ν)
      {y | ∃ j : ℕ, j ≤ x * n ∧ (forestWalk y j : ℝ) ≤ -(η * B n)}) atTop) (𝓝[>] 0) (𝓝 0) := by
  -- The reflected walk has the independent identically distributed steps `1 - y i`.
  have hf : Measurable fun k : ℕ ↦ 1 - (k : ℝ) := .of_discrete
  have hiid := (ν.isIndependentIdenticallyDistributed_eval_infinitePi (ι := ℕ)).comp hf
  have hsum (y : ℕ → ℕ) (n : ℕ) :
      ∑ i ∈ Finset.range n, (1 - (y i : ℝ)) = -(forestWalk y n : ℝ) := by
    simp [forestWalk_eq_sum]
  have hZ : AEMeasurable (fun ω ↦ -Z ω) P := hconv.aemeasurable_limit.neg
  have : IsProbabilityMeasure (P.map fun ω ↦ -Z ω) :=
    (isProbabilityMeasure_map_iff hZ).2 inferInstance
  have h : TendstoInDistribution (fun n (y : ℕ → ℕ) ↦
      (∑ i ∈ Finset.range n, (1 - (y i : ℝ)) - (0 : ℕ → ℝ) n) / B n) atTop id
      (fun _ ↦ infinitePi fun _ : ℕ ↦ ν) (P.map fun ω ↦ -Z ω) := by
    have hm (n : ℕ) : Measurable fun y : ℕ → ℕ ↦ ∑ i ∈ Finset.range n, (1 - (y i : ℝ)) :=
      Finset.measurable_fun_sum _ fun i _ ↦ hf.comp (measurable_pi_apply i)
    refine (hconv.continuous_comp continuous_neg).congr_map
      (fun n ↦ (((hm n).sub_const _).div_const _).aemeasurable) aemeasurable_id
      (.of_forall fun n ↦ ?_) ?_
    · simp [Function.comp_def, hsum, neg_div]
    · simp [Function.comp_def, Measure.map_id]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (hiid.iIndepFun.tendsto_limsup_measure_exists_lt_sum_range_div (fun i ↦ hiid.identDistrib i 0) h
      (half_pos hη)) (fun _ ↦ zero_le) fun x ↦ limsup_le_limsup ?_
  filter_upwards [hB] with n hn
  refine measure_mono ?_
  rintro y ⟨j, hj, hy⟩
  refine ⟨j, hj, ?_⟩
  have hsum' : ∑ i ∈ Finset.range j, ((fun k : ℕ ↦ 1 - (k : ℝ)) ∘ fun x : ℕ → ℕ ↦ x i) y =
      -(forestWalk y j : ℝ) := hsum y j
  rw [hsum', Pi.zero_apply, mul_zero, zero_div, sub_zero, lt_div_iff₀ hn]
  nlinarith

/-- **The height of a Galton–Watson forest rarely rises rapidly.** Let `S` be the walk and `H` the
height process of a forest of independent BGW trees of offspring law `ν`. Suppose that `S n / B n`
converges in distribution, where `B n → ∞` and `n / B n → ∞`, and that for every `δ > 0`, `B n`
times the probability that one tree reaches generation `⌈δ n / B n⌉` stays bounded. Then for all
`T` and `δ > 0`, the probability that `H` rises by at least `δ n / B n` within `x n` steps after
some time `j ≤ T n` has upper limit, as `n → ∞`, tending to `0` as `x ↓ 0`. -/
theorem tendsto_limsup_infinitePi_exists_add_le_forestHeight_of_tendstoInDistribution
    (hB : Tendsto B atTop atTop)
    (hB' : Tendsto (fun n : ℕ ↦ n / B n) atTop atTop)
    (hconv : TendstoInDistribution (fun n (y : ℕ → ℕ) ↦ (forestWalk y n : ℝ) / B n) atTop Z
      (fun _ ↦ infinitePi fun _ : ℕ ↦ ν) P)
    (hsurv : ∀ δ > (0 : ℝ), atTop.IsBoundedUnder (· ≤ ·) fun n : ℕ ↦
      B n * (bgwLaw ν).real {T | T.generationSize ⌈δ * (n / B n)⌉₊ ≠ 0})
    (T : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun x : ℝ ↦ limsup (fun n : ℕ ↦ infinitePi (fun _ : ℕ ↦ ν) {y | ∃ j k : ℕ,
      j ≤ T * n ∧ k ≤ x * n ∧ (forestHeight y j : ℝ) + δ * (n / B n) ≤ forestHeight y (j + k)})
      atTop) (𝓝[>] 0) (𝓝 0) :=
  tendsto_limsup_infinitePi_exists_add_le_forestHeight (ν := fun _ ↦ ν) hB hB' hsurv
    (fun _ hη ↦ tendsto_limsup_infinitePi_exists_forestWalk_le (hB.eventually_gt_atTop 0) hconv hη)
    T hδ

/-- **The height of a Galton–Watson forest rarely moves rapidly.** In the setting of
`TauCeti.tendsto_limsup_infinitePi_exists_add_le_forestHeight_of_tendstoInDistribution`, suppose
also that for all `T`, `δ > 0` and `ε > 0` there are arbitrarily small `x > 0` such that the
probability that `H` moves by at least `δ n / B n` between two successive times `⌊r x n⌋₊`,
`r x ≤ T`, has upper limit at most `ε`. Then for all `T` and `δ > 0`, the probability that `H` moves
by at least `δ n / B n` within `x n` steps after some time `j ≤ T n` has upper limit, as `n → ∞`,
tending to `0` as `x ↓ 0`. -/
theorem tendsto_limsup_infinitePi_exists_le_abs_forestHeight_sub_of_tendstoInDistribution
    (hB : Tendsto B atTop atTop)
    (hB' : Tendsto (fun n : ℕ ↦ n / B n) atTop atTop)
    (hconv : TendstoInDistribution (fun n (y : ℕ → ℕ) ↦ (forestWalk y n : ℝ) / B n) atTop Z
      (fun _ ↦ infinitePi fun _ : ℕ ↦ ν) P)
    (hsurv : ∀ δ > (0 : ℝ), atTop.IsBoundedUnder (· ≤ ·) fun n : ℕ ↦
      B n * (bgwLaw ν).real {T | T.generationSize ⌈δ * (n / B n)⌉₊ ≠ 0})
    (hgrid : ∀ T : ℝ, ∀ δ > (0 : ℝ), ∀ ε > (0 : ℝ≥0∞), ∃ᶠ x : ℝ in 𝓝[>] 0,
      limsup (fun n : ℕ ↦ infinitePi (fun _ : ℕ ↦ ν) {y | ∃ r : ℕ, r * x ≤ T ∧ δ * (n / B n) ≤
        |(forestHeight y ⌊(r + 1 : ℕ) * (x * n)⌋₊ : ℝ) - forestHeight y ⌊r * (x * n)⌋₊|})
        atTop ≤ ε)
    (T : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun x : ℝ ↦ limsup (fun n : ℕ ↦ infinitePi (fun _ : ℕ ↦ ν) {y | ∃ j k : ℕ,
      j ≤ T * n ∧ k ≤ x * n ∧
        δ * (n / B n) ≤ |(forestHeight y (j + k) : ℝ) - forestHeight y j|}) atTop)
      (𝓝[>] 0) (𝓝 0) :=
  tendsto_limsup_infinitePi_exists_le_abs_forestHeight_sub (ν := fun _ ↦ ν) hB hB' hsurv
    (fun _ hη ↦ tendsto_limsup_infinitePi_exists_forestWalk_le (hB.eventually_gt_atTop 0) hconv hη)
    hgrid T hδ

end OneLaw

end TauCeti

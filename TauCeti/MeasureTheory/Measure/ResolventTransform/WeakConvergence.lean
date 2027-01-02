/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.ResolventTransform.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Tight
import TauCeti.MeasureTheory.Measure.ResolventTransform.Atoms
import TauCeti.MeasureTheory.Measure.ResolventTransform.Expansion
import TauCeti.MeasureTheory.Measure.ResolventTransform.Inversion
import Mathlib.Analysis.Complex.HalfPlane
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.TightNormed
public import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Tactic.Positivity

/-!
# Weak convergence and the resolvent transform

Probability measures `μᵢ` on `ℝ` converge weakly to a probability measure `μ` if and only if
their resolvent transforms `m_{μᵢ}(z) = ∫ (x - z)⁻¹ dμᵢ(x)` converge to `m_μ(z)` at every point
`z` of the upper half-plane. This is the analytic route to the global laws of random matrix
theory: the resolvent transform of an empirical spectral measure is a normalized trace of a
resolvent matrix, and the limit is identified by an equation that the limiting transform solves.

One direction is immediate, since off the real axis the kernel `x ↦ (x - z)⁻¹` is bounded and
continuous. For the converse, the transform on the imaginary axis controls the tails,

`μ {x | y ≤ |x|} ≤ 2 (μ(ℝ) - y Im m_μ(iy))` for `y > 0`,

and the right-hand side tends to `0` as `y → ∞` (`tendsto_mul_I_mul_resolventTransform`). So
pointwise convergence of the transforms on the imaginary axis to a function `g` with
`iy g(iy) → -1` makes a sequence tight. By Prokhorov's theorem every cluster point of the
sequence is a probability measure, whose transform is the limit of the transforms; Stieltjes
inversion (`Measure.ext_of_resolventTransform`) then identifies it with `μ`.

For a tight family along a nontrivial filter, convergence of the transforms on a set with an
accumulation point in the upper half-plane gives a unique weak limit by the analytic identity
theorem.

The transforms of probability measures are uniformly Lipschitz on each half-plane
`|Im z| ≥ c > 0`, so convergence on a set `D` to a function continuous within `D` extends to every
nonreal point of the closure of `D`. Convergence on any subset `D` whose closure contains the
upper half-plane already suffices; `D` can be taken countable. Through this countable determining
set, convergence of the transforms almost surely at each fixed point gives almost sure weak
convergence of random probability measures, the form in which the almost sure semicircle and
Marchenko–Pastur laws are proved.

## Main results

* `MeasureTheory.measureReal_le_abs_le_two_mul_sub_mul_im_resolventTransform`: the tail bound.
* `MeasureTheory.isTightMeasureSet_range_of_tendsto_resolventTransform`: tightness from
  convergence of the transforms on the imaginary axis.
* `ProbabilityMeasure.existsUnique_tendsto_of_isTightMeasureSet_of_tendsto_resolventTransform`:
  existence and uniqueness of a weak limit for a tight family from transform convergence on a
  set with an upper-half-plane accumulation point.
* `MeasureTheory.ProbabilityMeasure.tendsto_iff_tendsto_resolventTransform`: weak convergence is
  convergence of the transforms on the upper half-plane.
* `MeasureTheory.ProbabilityMeasure.tendsto_of_tendsto_resolventTransform_of_subset_closure`:
  convergence on a set whose closure contains the upper half-plane suffices.
* `MeasureTheory.ProbabilityMeasure.isEmbedding_resolventTransform`: transforms on any set of
  nonreal points whose closure contains the upper half-plane induce the weak topology.
* `MeasureTheory.ProbabilityMeasure.ae_tendsto_of_ae_tendsto_resolventTransform`: the almost
  sure version for random probability measures.

## Implementation notes

The identification of cluster points follows the ultrafilter argument of Mathlib's
`MeasureTheory.ProbabilityMeasure.tendsto_of_tight_of_separatesPoints`, with Stieltjes inversion
in place of a separating algebra of test functions. To infer tightness from transform convergence,
the criteria for countably generated filters reduce to sequences.

## References

* G. W. Anderson, A. Guionnet and O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press (2010), Theorem 2.4.4.
* T. Tao, *Topics in Random Matrix Theory*, American Mathematical Society (2012), §2.4.3.
-/

public section

open Filter Complex Set Topology
open scoped Topology ENNReal

namespace MeasureTheory

variable {ι : Type*} {l : Filter ι}

/-- **Tail bound from the resolvent transform.** For a finite measure `ν` on `ℝ` and `y ≥ 0`,
`ν {x | y ≤ |x|} ≤ 2 (ν(ℝ) - y Im m_ν(iy))`. -/
theorem measureReal_le_abs_le_two_mul_sub_mul_im_resolventTransform {ν : Measure ℝ}
    [IsFiniteMeasure ν] {y : ℝ} (hy : 0 ≤ y) :
    ν.real {x | y ≤ |x|} ≤ 2 * (ν.real univ - y * (resolventTransform ν (y * I)).im) := by
  rcases hy.eq_or_lt with rfl | hy
  · simp [two_mul]
  have hpos (x : ℝ) : 0 < x ^ 2 + y ^ 2 := by positivity
  have hx : Integrable (fun x : ℝ ↦ x ^ 2 / (x ^ 2 + y ^ 2)) ν := by
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop : Measurable _).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_le_one (hpos x)]
    nlinarith
  -- Markov's inequality at level `1 / 2`, since `x² / (x² + y²) ≥ 1 / 2` when `y ≤ |x|`.
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun x ↦ by positivity) hx
    (1 / 2)
  have hsub : {x : ℝ | y ≤ |x|} ⊆ {x | 1 / 2 ≤ x ^ 2 / (x ^ 2 + y ^ 2)} := by
    intro x hxy
    simp only [mem_ofPred_eq] at hxy ⊢
    rw [le_div_iff₀ (hpos x)]
    nlinarith [mul_le_mul hxy hxy hy.le (abs_nonneg x), sq_abs x]
  rw [integral_sq_div_sq_add_sq_eq_sub_mul_im_resolventTransform hy.ne'] at hmarkov
  linarith [measureReal_mono hsub (μ := ν)]

/-- **Tightness from resolvent transforms.** If the resolvent transforms of a sequence of
probability measures on `ℝ` converge on the positive imaginary axis to a function `g` with
`iy g(iy) → -1` as `y → ∞`, then the sequence is tight. -/
theorem isTightMeasureSet_range_of_tendsto_resolventTransform {μ : ℕ → Measure ℝ}
    [∀ n, IsProbabilityMeasure (μ n)] {g : ℂ → ℂ}
    (hg : Tendsto (fun y : ℝ ↦ y * I * g (y * I)) atTop (𝓝 (-1)))
    (h : ∀ y : ℝ, 0 < y →
      Tendsto (fun n ↦ resolventTransform (μ n) (y * I)) atTop (𝓝 (g (y * I)))) :
    IsTightMeasureSet (range μ) := by
  -- `y Im g(iy) → 1`, since it is minus the real part of `iy g(iy)`.
  have hgim : Tendsto (fun y : ℝ ↦ y * (g (y * I)).im) atTop (𝓝 1) := by
    have := ((continuous_re.tendsto _).comp hg).neg
    simpa [Function.comp_def] using this
  -- For `y > 0`, the tail bound passes to the limit.
  have hbound (y : ℝ) (hy : 0 < y) : limsup (fun n ↦ μ n {x | y < ‖x‖}) atTop ≤
      ENNReal.ofReal (2 * (1 - y * (g (y * I)).im)) := by
    have hlim : Tendsto (fun n ↦ ENNReal.ofReal
        (2 * (1 - y * (resolventTransform (μ n) (y * I)).im))) atTop
        (𝓝 (ENNReal.ofReal (2 * (1 - y * (g (y * I)).im)))) :=
      ENNReal.tendsto_ofReal
        ((((continuous_im.tendsto _).comp (h y hy)).const_mul y).const_sub 1 |>.const_mul 2)
    rw [← hlim.limsup_eq]
    refine limsup_le_limsup (Eventually.of_forall fun n ↦ ?_)
    rw [← ofReal_measureReal]
    gcongr
    calc (μ n).real {x | y < ‖x‖} ≤ (μ n).real {x | y ≤ |x|} :=
          measureReal_mono fun x hx ↦ le_of_lt (by simpa using hx)
      _ ≤ 2 * ((μ n).real univ - y * (resolventTransform (μ n) (y * I)).im) :=
          measureReal_le_abs_le_two_mul_sub_mul_im_resolventTransform hy.le
      _ = 2 * (1 - y * (resolventTransform (μ n) (y * I)).im) := by simp
  refine isTightMeasureSet_range_of_tendsto_limsup_measure_norm_gt ?_
  have hR : Tendsto (fun y : ℝ ↦ ENNReal.ofReal (2 * (1 - y * (g (y * I)).im))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal ((hgim.const_sub 1).const_mul 2)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hR
    (Eventually.of_forall fun _ ↦ zero_le) ((eventually_gt_atTop 0).mono hbound)

/-- Resolvent transforms of real probability measures are equicontinuous off the real axis. -/
theorem ProbabilityMeasure.equicontinuousAt_resolventTransform {z : ℂ} (hz : z.im ≠ 0) :
    EquicontinuousAt (fun ρ : ProbabilityMeasure ℝ ↦ resolventTransform (ρ : Measure ℝ)) z := by
  refine Metric.equicontinuousAt_of_continuity_modulus
    (fun w ↦ ‖z - w‖ / (|z.im| * |w.im|)) ?_ _ ?_
  · have : Tendsto (fun w : ℂ ↦ ‖z - w‖ / (|z.im| * |w.im|)) (𝓝 z)
        (𝓝 (‖z - z‖ / (|z.im| * |z.im|))) :=
      ((tendsto_const_nhds.sub tendsto_id).norm.div
        (tendsto_const_nhds.mul (continuous_im.tendsto z).abs)
        (mul_ne_zero (abs_ne_zero.2 hz) (abs_ne_zero.2 hz)))
    simpa using this
  · filter_upwards [(continuous_im.tendsto z).eventually_ne hz] with w hw ρ
    simpa [dist_eq_norm] using norm_resolventTransform_sub_le (μ := (ρ : Measure ℝ)) hz hw

/-- If the resolvent transforms of probability measures `μᵢ` converge to a function `f` on a set
`D`, then they converge to `f z` at every nonreal point `z` of the closure of `D` at which `f` is
continuous within `D`. The transforms are uniformly Lipschitz on each half-plane
`|Im z| ≥ c > 0`. -/
theorem tendsto_resolventTransform_of_mem_closure {μ : ι → Measure ℝ}
    [∀ i, IsProbabilityMeasure (μ i)] {f : ℂ → ℂ} {D : Set ℂ}
    (h : ∀ w ∈ D, Tendsto (fun i ↦ resolventTransform (μ i) w) l (𝓝 (f w)))
    {z : ℂ} (hz : z.im ≠ 0) (hf : ContinuousWithinAt f D z) (hzD : z ∈ closure D) :
    Tendsto (fun i ↦ resolventTransform (μ i) z) l (𝓝 (f z)) := by
  have hF := ProbabilityMeasure.equicontinuousAt_resolventTransform hz
  exact (hF.comp fun i ↦ ⟨μ i, inferInstance⟩).tendsto_of_mem_closure hf h hzD

/-- If the resolvent transforms of probability measures `μᵢ` converge to those of a probability
measure `ν` on a set `D` whose closure contains the upper half-plane, then they converge at every
point of the upper half-plane. The transforms are uniformly Lipschitz on each half-plane
`Im z ≥ c > 0`. -/
theorem tendsto_resolventTransform_of_subset_closure {μ : ι → Measure ℝ}
    [∀ i, IsProbabilityMeasure (μ i)] {ν : Measure ℝ} [IsProbabilityMeasure ν] {D : Set ℂ}
    (hD : {z : ℂ | 0 < z.im} ⊆ closure D)
    (h : ∀ w ∈ D, Tendsto (fun i ↦ resolventTransform (μ i) w) l (𝓝 (resolventTransform ν w)))
    {z : ℂ} (hz : 0 < z.im) :
    Tendsto (fun i ↦ resolventTransform (μ i) z) l (𝓝 (resolventTransform ν z)) :=
  tendsto_resolventTransform_of_mem_closure h hz.ne'
    (analyticOnNhd_resolventTransform_setOf_im_pos z hz).continuousAt.continuousWithinAt (hD hz)

/-- Weak convergence of finite measures on `ℝ` gives convergence of the derivatives of their
resolvent transforms at every point off the real axis. -/
theorem FiniteMeasure.tendsto_deriv_resolventTransform_of_tendsto {μs : ι → FiniteMeasure ℝ}
    {μ : FiniteMeasure ℝ} (h : Tendsto μs l (𝓝 μ)) {z : ℂ} (hz : z.im ≠ 0) :
    Tendsto (fun i ↦ deriv (resolventTransform (μs i : Measure ℝ)) z) l
      (𝓝 (deriv (resolventTransform (μ : Measure ℝ)) z)) := by
  simp_rw [fun ν : FiniteMeasure ℝ ↦
    (hasDerivAt_resolventTransform_of_im_ne_zero (μ := (ν : Measure ℝ)) hz).deriv]
  have hb (x : ℝ) : ‖resolvent z x ^ 2‖ ≤ |z.im|⁻¹ ^ 2 := by
    rw [norm_pow]
    gcongr
    exact norm_resolvent_real_le z x hz
  rw [FiniteMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ] at h
  simpa only [BoundedContinuousFunction.coe_ofNormedAddCommGroup, Pi.pow_apply] using
    h (.ofNormedAddCommGroup _ ((continuous_resolvent_real hz).pow 2) _ hb)

/-- Weak convergence of finite measures on `ℝ` gives convergence of their resolvent
transforms at varying spectral parameters with a nonreal limit. -/
theorem FiniteMeasure.tendsto_resolventTransform_of_tendsto {μs : ι → FiniteMeasure ℝ}
    {μ : FiniteMeasure ℝ} (h : Tendsto μs l (𝓝 μ)) {zs : ι → ℂ} {z : ℂ}
    (hzs : Tendsto zs l (𝓝 z)) (hz : z.im ≠ 0) :
    Tendsto (fun i ↦ resolventTransform (μs i : Measure ℝ) (zs i)) l
      (𝓝 (resolventTransform (μ : Measure ℝ) z)) := by
  have hmass : Tendsto (fun i ↦ (μs i : Measure ℝ).real univ) l (𝓝 (μ.mass : ℝ)) := by
    simpa only [FiniteMeasure.measureReal_eq_coe_coeFn, FiniteMeasure.mass] using
      NNReal.tendsto_coe.2 h.mass
  have hdiff : Tendsto (fun i ↦ resolventTransform (μs i : Measure ℝ) (zs i) -
      resolventTransform (μs i : Measure ℝ) z) l (𝓝 0) := by
    have him := (continuous_im.tendsto z).comp hzs
    have hbound := (((hzs.sub_const z).norm.div
      (him.abs.mul_const |z.im|) (by positivity)).mul hmass)
    simp only [sub_self, norm_zero, zero_div, zero_mul] at hbound
    refine squeeze_zero_norm' ?_ hbound
    filter_upwards [him.eventually_ne hz] with i hi
    exact norm_resolventTransform_sub_le hi hz
  have hfixed := FiniteMeasure.tendsto_integral_of_continuous_of_norm_le _
    (Complex.continuous_resolvent_real hz) (Complex.norm_resolvent_real_le _ · hz) h
  simpa [resolventTransform_apply] using hdiff.add hfixed

namespace ProbabilityMeasure

/-- Weak convergence of probability measures on `ℝ` gives convergence of their resolvent
transforms at every point off the real axis. -/
theorem tendsto_resolventTransform_of_tendsto {μs : ι → ProbabilityMeasure ℝ}
    {μ : ProbabilityMeasure ℝ} (h : Tendsto μs l (𝓝 μ)) {z : ℂ} (hz : z.im ≠ 0) :
    Tendsto (fun i ↦ resolventTransform (μs i : Measure ℝ) z) l
      (𝓝 (resolventTransform (μ : Measure ℝ) z)) := by
  simpa only [Function.comp_apply, toMeasure_comp_toFiniteMeasure_eq_toMeasure] using
    FiniteMeasure.tendsto_resolventTransform_of_tendsto
      ((tendsto_nhds_iff_toFiniteMeasure_tendsto_nhds _).1 h) tendsto_const_nhds hz

/-- If the resolvent transforms of a tight family of probability measures on `ℝ` converge on
a set with an accumulation point in the upper half-plane, the family has a unique weak limit.
The limiting transform values need only be specified on that set. -/
theorem existsUnique_tendsto_of_isTightMeasureSet_of_tendsto_resolventTransform [l.NeBot]
    {μs : ι → ProbabilityMeasure ℝ} {D : Set ℂ} {z₀ : ℂ} {f : ℂ → ℂ}
    (h_tight : IsTightMeasureSet {(μs i : Measure ℝ) | i})
    (hz₀ : 0 < z₀.im) (hacc : z₀ ∈ closure (D \ {z₀}))
    (h : ∀ z ∈ D, Tendsto (fun i ↦ resolventTransform (μs i : Measure ℝ) z) l (𝓝 (f z))) :
    ∃! μ : ProbabilityMeasure ℝ, Tendsto μs l (𝓝 μ) := by
  have hcompact : IsCompact (closure (range μs)) :=
    isCompact_closure_of_isTightMeasureSet (by simpa using h_tight)
  have hmem : ∀ᶠ i in l, μs i ∈ closure (range μs) :=
    .of_forall fun i ↦ subset_closure (mem_range_self i)
  obtain ⟨μ, -, hμ⟩ := hcompact.exists_mapClusterPt_of_frequently hmem.frequently
  have hagrees {ν : ProbabilityMeasure ℝ} (hν : MapClusterPt ν l μs)
      {z : ℂ} (hz : z ∈ D) (hzim : 0 < z.im) :
      resolventTransform (ν : Measure ℝ) z = f z := by
    obtain ⟨U, hU, hνU⟩ := mapClusterPt_iff_ultrafilter.mp hν
    exact tendsto_nhds_unique (tendsto_resolventTransform_of_tendsto hνU hzim.ne')
      ((h z hz).mono_left hU)
  have htend : Tendsto μs l (𝓝 μ) := by
    refine hcompact.tendsto_nhds_of_unique_mapClusterPt hmem fun ν _ hν ↦
      toMeasure_injective (Measure.ext_of_frequently_resolventTransform_eq hz₀.ne' ?_)
    have hpos : ∀ᶠ z in 𝓝[≠] z₀, 0 < z.im :=
      eventually_nhdsWithin_of_eventually_nhds ((isOpen_im_gt 0).mem_nhds hz₀)
    exact ((mem_closure_ne_iff_frequently_within.mp hacc).and_eventually hpos).mono
      fun _ ⟨hz, hzim⟩ ↦ (hagrees hν hz hzim).trans (hagrees hμ hz hzim).symm
  exact ⟨μ, htend, fun _ hν ↦ tendsto_nhds_unique hν htend⟩

/-- A tight family of probability measures on `ℝ` whose resolvent transforms converge on the
upper half-plane to the transform of a probability measure `μ` converges weakly to `μ`. -/
theorem tendsto_of_isTightMeasureSet_of_tendsto_resolventTransform
    {μs : ι → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ}
    (h_tight : IsTightMeasureSet {(μs i : Measure ℝ) | i})
    (h : ∀ z : ℂ, 0 < z.im → Tendsto (fun i ↦ resolventTransform (μs i : Measure ℝ) z) l
      (𝓝 (resolventTransform (μ : Measure ℝ) z))) :
    Tendsto μs l (𝓝 μ) := by
  obtain rfl | hl := l.eq_or_neBot
  · exact tendsto_bot
  have hI : 0 < I.im := by simp
  have hacc : I ∈ closure ({z : ℂ | 0 < z.im} \ {I}) :=
    mem_closure_ne_iff_frequently_within.mpr
      (eventually_nhdsWithin_of_eventually_nhds ((isOpen_im_gt 0).mem_nhds hI)).frequently
  obtain ⟨ν, hν, -⟩ := existsUnique_tendsto_of_isTightMeasureSet_of_tendsto_resolventTransform
    (f := resolventTransform (μ : Measure ℝ)) h_tight hI hacc h
  obtain rfl : ν = μ := toMeasure_injective <| Measure.ext_of_resolventTransform fun z hz ↦
    tendsto_nhds_unique (tendsto_resolventTransform_of_tendsto hν hz.ne') (h z hz)
  exact hν

/-- **Weak convergence from resolvent transforms on a determining set.** Along a countably
generated filter, if the resolvent transforms of probability measures `μᵢ` on `ℝ` converge to
that of a probability measure `μ` on a set `D` whose closure contains the upper half-plane, then
`μᵢ → μ` weakly. -/
theorem tendsto_of_tendsto_resolventTransform_of_subset_closure [l.IsCountablyGenerated]
    {μs : ι → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ} {D : Set ℂ}
    (hD : {z : ℂ | 0 < z.im} ⊆ closure D)
    (h : ∀ z ∈ D, Tendsto (fun i ↦ resolventTransform (μs i : Measure ℝ) z) l
      (𝓝 (resolventTransform (μ : Measure ℝ) z))) :
    Tendsto μs l (𝓝 μ) := by
  have h' (z : ℂ) (hz : 0 < z.im) := tendsto_resolventTransform_of_subset_closure hD h hz
  refine tendsto_of_seq_tendsto fun x hx ↦
    tendsto_of_isTightMeasureSet_of_tendsto_resolventTransform ?_ fun z hz ↦ (h' z hz).comp hx
  refine isTightMeasureSet_range_of_tendsto_resolventTransform
    (μ := fun n ↦ (μs (x n) : Measure ℝ)) (g := resolventTransform (μ : Measure ℝ)) ?_
    fun y hy ↦ (h' _ (by simpa using hy)).comp hx
  simpa using tendsto_mul_I_mul_resolventTransform (μ := (μ : Measure ℝ))

/-- **Weak convergence and resolvent transforms.** Along a countably generated filter,
probability measures on `ℝ` converge weakly if and only if their resolvent transforms converge
at every point of the upper half-plane to the transform of the limit. -/
theorem tendsto_iff_tendsto_resolventTransform [l.IsCountablyGenerated]
    {μs : ι → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ} :
    Tendsto μs l (𝓝 μ) ↔ ∀ z : ℂ, 0 < z.im →
      Tendsto (fun i ↦ resolventTransform (μs i : Measure ℝ) z) l
        (𝓝 (resolventTransform (μ : Measure ℝ) z)) :=
  ⟨fun h _ hz ↦ tendsto_resolventTransform_of_tendsto h hz.ne',
    tendsto_of_tendsto_resolventTransform_of_subset_closure subset_closure⟩

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- **Almost sure weak convergence on a countable determining set.** Along a countably generated
filter, if for each `z` in a countable set `D` whose closure contains the upper half-plane the
resolvent transforms of random probability measures `μᵢ ω` converge almost surely to that of a
probability measure `μ`, then almost surely `μᵢ ω → μ` weakly. -/
theorem ae_tendsto_of_ae_tendsto_resolventTransform_of_subset_closure [l.IsCountablyGenerated]
    {μs : ι → Ω → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ} {D : Set ℂ}
    (hDc : D.Countable) (hD : {z : ℂ | 0 < z.im} ⊆ closure D)
    (h : ∀ z ∈ D, ∀ᵐ ω ∂P, Tendsto (fun i ↦ resolventTransform (μs i ω : Measure ℝ) z) l
      (𝓝 (resolventTransform (μ : Measure ℝ) z))) :
    ∀ᵐ ω ∂P, Tendsto (fun i ↦ μs i ω) l (𝓝 μ) := by
  filter_upwards [(ae_ball_iff hDc).2 h] with ω hω
  exact tendsto_of_tendsto_resolventTransform_of_subset_closure hD hω

/-- **Almost sure weak convergence from resolvent transforms.** Along a countably generated
filter, if for each `z` in the upper half-plane the resolvent transforms of random probability
measures `μᵢ ω` converge almost surely to that of a probability measure `μ`, then almost surely
`μᵢ ω → μ` weakly. The exceptional null set may depend on `z`. -/
theorem ae_tendsto_of_ae_tendsto_resolventTransform [l.IsCountablyGenerated]
    {μs : ι → Ω → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ}
    (h : ∀ z : ℂ, 0 < z.im → ∀ᵐ ω ∂P, Tendsto (fun i ↦ resolventTransform (μs i ω : Measure ℝ) z)
      l (𝓝 (resolventTransform (μ : Measure ℝ) z))) :
    ∀ᵐ ω ∂P, Tendsto (fun i ↦ μs i ω) l (𝓝 μ) := by
  obtain ⟨D, hDsub, hDc, hD⟩ := (TopologicalSpace.IsSeparable.of_separableSpace
    {z : ℂ | 0 < z.im}).exists_countable_dense_subset
  exact ae_tendsto_of_ae_tendsto_resolventTransform_of_subset_closure hDc hD
    fun z hz ↦ h z (hDsub hz)

/-- The resolvent tests on any set of nonreal points whose closure contains the upper
half-plane induce exactly the weak topology on real probability measures. In particular,
a countable dense subset of the upper half-plane suffices. -/
theorem isEmbedding_resolventTransform {D : Set ℂ}
    (hDim : ∀ z ∈ D, z.im ≠ 0) (hD : {z : ℂ | 0 < z.im} ⊆ closure D) :
    IsEmbedding (fun μ : ProbabilityMeasure ℝ ↦
      fun z : D ↦ resolventTransform (μ : Measure ℝ) (z : ℂ)) := by
  obtain ⟨S, hSD, hSc, hDS⟩ :=
    (TopologicalSpace.IsSeparable.of_separableSpace D).exists_countable_dense_subset
  have : Countable S := hSc.to_subtype
  let T := fun μ : ProbabilityMeasure ℝ ↦
    fun z : D ↦ resolventTransform (μ : Measure ℝ) (z : ℂ)
  let T₀ := fun μ : ProbabilityMeasure ℝ ↦
    fun z : S ↦ resolventTransform (μ : Measure ℝ) (z : ℂ)
  have hT : Continuous T := continuous_pi fun z : D ↦
    continuous_iff_continuousAt.2 fun _ ↦
      tendsto_resolventTransform_of_tendsto tendsto_id (hDim z z.property)
  have hT₀ : IsInducing T₀ := by
    apply isInducing_iff_nhds.2
    intro μ
    apply le_antisymm
    · exact (continuous_pi fun z : S ↦ continuous_iff_continuousAt.2 fun _ ↦
        tendsto_resolventTransform_of_tendsto tendsto_id
          (hDim z (hSD z.property))).continuousAt.le_comap
    · exact tendsto_of_tendsto_resolventTransform_of_subset_closure
        (l := comap T₀ (𝓝 (T₀ μ))) (μs := id) (μ := μ)
        (hD.trans (closure_minimal hDS isClosed_closure)) fun z hz ↦
          ((continuous_apply (⟨z, hz⟩ : S)).tendsto (T₀ μ)).comp (tendsto_comap (f := T₀))
  exact (IsInducing.of_comp hT
    (continuous_pi fun z : S ↦ continuous_apply (⟨z, hSD z.property⟩ : D)) hT₀).isEmbedding

end ProbabilityMeasure

end MeasureTheory

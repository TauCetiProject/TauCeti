/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Process.Stopping
public import Mathlib.Topology.Order.Cadlag
public import TauCeti.Topology.Instances.NNReal.Dyadic.Grid
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Topology.Order.LeftRightNhds
import TauCeti.Probability.Process.Filtration.RightCont
import TauCeti.Probability.Process.StoppedValue.Basic
import TauCeti.Probability.Process.Stopping

/-!
# Approximation of stopping times from above

On a second-countable linear order every stopping time is the decreasing limit of stopping times
with finitely many values
(`MeasureTheory.IsStoppingTime.exists_seq_antitone_finite_range_tendsto`): the approximating times
are the least points above it of growing finite sets of times. If the stopping time is bounded by
`t`, they can be chosen bounded by `t`
(`MeasureTheory.IsStoppingTime.exists_seq_antitone_finite_range_tendsto_of_le_const`). The values of
an almost surely right-continuous process along times which tend to a finite time and are eventually
above it converge almost surely (`TauCeti.ae_tendsto_stoppedValue_of_tendsto_of_le`). The process
stopped at such times converges at every deterministic time
(`TauCeti.tendsto_stoppedProcess_of_tendsto_of_le`), also if the limit time is infinite. The rest of
the file concerns the time index `ℝ≥0`, where the dyadic grids give an explicit approximation.

Round a nonnegative stopping time upwards to the grid of mesh `2⁻ⁿ`, leaving infinity unchanged. The
resulting times have countable range, remain stopping times on the original filtration, decrease to
the original time, and preserve zero. No completeness or right continuity of the filtration is
needed. These approximations allow countable-range sampling identities to be passed to
right-continuous processes at bounded stopping times. A finite stopping time is thus a limit from
above of rational stopping times (`MeasureTheory.IsStoppingTime.exists_seq_nnrat_tendsto`). The
dyadic approximations also show that the restarted increment path `t ↦ X (τ + t) - X τ` of an
almost-surely right-continuous process into a pseudo-metrizable Borel group whose shifted increment
paths are a.e.-measurable is almost-everywhere measurable in the product σ-algebra on path space
(`MeasureTheory.IsStoppingTime.aemeasurable_stoppedValue_add_const_sub_stoppedValue`).
The same approximation shows that a process with measurable coordinates and pseudo-metrizable
Borel values is almost-everywhere measurable at any stopping time when its paths are almost surely
right-continuous at the finite stopped time
(`MeasureTheory.IsStoppingTime.aemeasurable_stoppedValue`), without adaptation or a
finite-measure assumption. On a second-countable linear order, the same argument shows that the
value at a stopping time of a process with almost everywhere strongly measurable values is almost
everywhere strongly measurable, if its paths are almost surely right-continuous at the finite
stopped time
(`MeasureTheory.IsStoppingTime.aestronglyMeasurable_stoppedValue_of_continuousWithinAt`). Hence such
a process keeps almost everywhere strongly measurable values when it is stopped at a stopping time,
if its paths are almost surely right-continuous at the time of evaluation
(`MeasureTheory.IsStoppingTime.aestronglyMeasurable_stoppedProcess_of_continuousWithinAt`), in
particular if they are almost surely right-continuous
(`MeasureTheory.IsStoppingTime.aestronglyMeasurable_stoppedProcess`).

Finite stopping times for the right-continuation of the filtration are delayed a little before they
are rounded, and so become stopping times for the filtration itself
(`MeasureTheory.Filtration.exists_seq_forall_isStoppingTime_comp_of_rightCont`).

A measurable random time is a stopping time for the constant filtration, so the approximation also
applies to it. Hence, on a second-countable linear order, the value at an almost everywhere
measurable random time of a process with almost everywhere strongly measurable values is almost
everywhere strongly measurable, if the paths are almost surely right-continuous at that time when it
is finite (`AEMeasurable.aestronglyMeasurable_stoppedValue_of_continuousWithinAt`). If the paths are
almost surely right-continuous, then the values of the stopped process are almost everywhere
strongly measurable (`AEMeasurable.aestronglyMeasurable_stoppedProcess`).

Stopped-value convergence is asserted only at finite times: the native value at infinity
is a fallback, not a terminal path limit.

## References

* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Chapter 1, §3.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace TauCeti

/-- Upward rounding to the nonnegative dyadic grid of mesh `2⁻ⁿ`, preserving infinity.
Grid points, including zero, are unchanged. -/
def dyadicCeilTime (n : ℕ) : WithTop ℝ≥0 → WithTop ℝ≥0 :=
  WithTop.map (fun t => (⌈t * 2 ^ n⌉₊ : ℝ≥0) / 2 ^ n)

/-- The finite-time formula for dyadic ceiling in the native stopping-time carrier.
Use this as a rewrite: simplification normalizes this carrier's coercions through `ENNReal`. -/
theorem dyadicCeilTime_coe (n : ℕ) (t : ℝ≥0) :
    dyadicCeilTime n t = (↑((⌈t * 2 ^ n⌉₊ : ℝ≥0) / 2 ^ n) : WithTop ℝ≥0) := by
  exact WithTop.map_coe _ _

/-- Infinity remains infinity under dyadic ceiling. -/
@[simp]
theorem dyadicCeilTime_top (n : ℕ) : dyadicCeilTime n ⊤ = ⊤ := by
  simp [dyadicCeilTime]

/-- Dyadic ceiling preserves zero. -/
@[simp]
theorem dyadicCeilTime_zero (n : ℕ) : dyadicCeilTime n 0 = 0 := by
  simp [dyadicCeilTime]

/-- A rounded time is at or before `t` exactly when the original time is at or before the last grid
point at or before `t`. This is the sublevel-event identity used for stopping times. -/
theorem dyadicCeilTime_le_coe_iff (n : ℕ) (u : WithTop ℝ≥0) (t : ℝ≥0) :
    dyadicCeilTime n u ≤ t ↔ u ≤ (↑((⌊t * 2 ^ n⌋₊ : ℝ≥0) / 2 ^ n) : WithTop ℝ≥0) := by
  cases u with
  | top => simp only [dyadicCeilTime_top, WithTop.not_top_le_coe]
  | coe u =>
    simp only [dyadicCeilTime_coe, WithTop.coe_le_coe]
    rw [div_le_iff₀ (by positivity), ← Nat.le_floor_iff (by positivity),
      Nat.ceil_le, le_div_iff₀ (by positivity)]

/-- Dyadic ceiling rounds upwards. -/
theorem le_dyadicCeilTime (n : ℕ) (u : WithTop ℝ≥0) : u ≤ dyadicCeilTime n u := by
  cases u with
  | top => simp
  | coe u =>
    simp only [dyadicCeilTime_coe, WithTop.coe_le_coe]
    exact (le_div_iff₀ (by positivity)).2 (Nat.le_ceil _)

/-- Dyadic ceiling is zero exactly at zero, so the initial-time localization indicator
is unchanged by rounding. -/
@[simp]
theorem dyadicCeilTime_eq_zero_iff (n : ℕ) (u : WithTop ℝ≥0) :
    dyadicCeilTime n u = 0 ↔ u = 0 := by
  constructor
  · intro h
    exact le_antisymm ((le_dyadicCeilTime n u).trans_eq h) bot_le
  · rintro rfl
    exact dyadicCeilTime_zero n

/-- Rounding a finite time changes it by less than one mesh width. -/
theorem dyadicCeilTime_lt (n : ℕ) (t : ℝ≥0) :
    dyadicCeilTime n t < (↑(t + (2 ^ n : ℝ≥0)⁻¹) : WithTop ℝ≥0) := by
  simp only [dyadicCeilTime_coe, WithTop.coe_lt_coe]
  rw [div_lt_iff₀ (by positivity)]
  simpa [add_mul] using Nat.ceil_lt_add_one (by positivity : 0 ≤ t * (2 : ℝ≥0) ^ n)

/-- Dyadic ceiling is order-preserving in the time argument. -/
theorem monotone_dyadicCeilTime (n : ℕ) : Monotone (dyadicCeilTime n) := by
  intro u v huv
  cases v with
  | top => simp
  | coe v =>
    cases u with
    | top => exact False.elim (WithTop.not_top_le_coe v huv)
    | coe u =>
      simp only [dyadicCeilTime_coe, WithTop.coe_le_coe] at *
      have hc : (⌈u * 2 ^ n⌉₊ : ℝ≥0) ≤ ⌈v * 2 ^ n⌉₊ := by
        exact_mod_cast Nat.ceil_mono (mul_le_mul_of_nonneg_right huv (by positivity))
      exact div_le_div_of_nonneg_right hc (by positivity)

/-- Finite dyadic grid points are fixed by rounding. -/
theorem dyadicCeilTime_dyadic (n k : ℕ) :
    dyadicCeilTime n (↑((k : ℝ≥0) / 2 ^ n) : WithTop ℝ≥0) =
      (↑((k : ℝ≥0) / 2 ^ n) : WithTop ℝ≥0) := by
  rw [dyadicCeilTime_coe]
  congr 1
  rw [div_mul_cancel₀ _ (by positivity), Nat.ceil_natCast]

/-- Refining the dyadic grid decreases the rounded time. -/
theorem antitone_dyadicCeilTime (u : WithTop ℝ≥0) : Antitone (fun n => dyadicCeilTime n u) := by
  apply antitone_nat_of_succ_le
  intro n
  refine (monotone_dyadicCeilTime (n + 1) (le_dyadicCeilTime n u)).trans_eq ?_
  cases u with
  | top => simp
  | coe u =>
    have hgrid (k : ℕ) : (k : ℝ≥0) / 2 ^ n = ((2 * k : ℕ) : ℝ≥0) / 2 ^ (n + 1) := by
      push_cast
      rw [pow_succ]
      field_simp
    rw [dyadicCeilTime_coe n u, hgrid, dyadicCeilTime_dyadic]

/-- Dyadic ceilings converge to the original time, including infinity. -/
theorem tendsto_dyadicCeilTime (u : WithTop ℝ≥0) :
    Tendsto (fun n => dyadicCeilTime n u) atTop (𝓝 u) := by
  cases u with
  | top => simp
  | coe u =>
    have hmesh : Tendsto (fun n => (2 ^ n : ℝ≥0)⁻¹) atTop (𝓝 0) := by
      simpa using tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ≥0) ≤ 2⁻¹)
        (by norm_num : (2 : ℝ≥0)⁻¹ < 1)
    have hu : Tendsto (fun n => u + (2 ^ n : ℝ≥0)⁻¹) atTop (𝓝 u) := by
      simpa using tendsto_const_nhds.add hmesh
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((WithTop.continuous_coe.tendsto u).comp hu)
      (fun n => le_dyadicCeilTime n u) (fun n => (dyadicCeilTime_lt n u).le)

/-- Every rounded random time has countable range, even if the original time does not. -/
theorem countable_range_dyadicCeilTime {Ω : Type*} (τ : Ω → WithTop ℝ≥0) (n : ℕ) :
    (range fun ω => dyadicCeilTime n (τ ω)).Countable := by
  refine ((Set.countable_range (fun k : ℕ =>
    ((dyadicNNRat n k : ℝ≥0) : WithTop ℝ≥0))).insert ⊤).mono ?_
  rintro _ ⟨ω, rfl⟩
  dsimp only
  cases h : τ ω with
  | top => simp
  | coe t =>
    rw [dyadicCeilTime_coe]
    exact mem_insert_of_mem _ ⟨⌈t * 2 ^ n⌉₊, by simp only [coe_dyadicNNRat]⟩

/-- If `dyadicCeilTime k v < s`, then `v` is finite and `dyadicCeilTime k v` is the dyadic
grid point `dyadicNNRat k ⌈u * 2 ^ k⌉₊`. -/
theorem exists_eq_coe_dyadicCeilTime_of_lt {k : ℕ} {v s : WithTop ℝ≥0}
    (hv : dyadicCeilTime k v < s) :
    ∃ u : ℝ≥0, v = u ∧ dyadicCeilTime k v = ((dyadicNNRat k ⌈u * 2 ^ k⌉₊ : ℝ≥0) : WithTop ℝ≥0) := by
  cases v with
  | top => rw [dyadicCeilTime_top] at hv; exact (not_top_lt hv).elim
  | coe u => exact ⟨u, rfl, by rw [dyadicCeilTime_coe, coe_dyadicNNRat]⟩

/-- Clipping the upward dyadic approximation of any random time at a deterministic horizon `T`
leaves only finitely many values in `ℝ≥0`. -/
theorem finite_range_untopA_min_dyadicCeilTime {Ω : Type*}
    (τ : Ω → WithTop ℝ≥0) (n : ℕ) (T : ℝ≥0) :
    (range fun ω => (min (T : WithTop ℝ≥0) (dyadicCeilTime n (τ ω))).untopA).Finite := by
  refine ((Set.finite_Iio ⌈T * 2 ^ n⌉₊).image (fun k => (dyadicNNRat n k : ℝ≥0)) |>.insert T).subset
    ?_
  rintro _ ⟨ω, rfl⟩
  dsimp only
  rcases le_or_gt (T : WithTop ℝ≥0) (dyadicCeilTime n (τ ω)) with hle | hgt
  · left
    rw [min_eq_left hle, WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
  · obtain ⟨u, -, hρ⟩ := exists_eq_coe_dyadicCeilTime_of_lt hgt
    right
    rw [min_eq_right hgt.le, hρ, WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
    have hlt : (dyadicNNRat n ⌈u * 2 ^ n⌉₊ : ℝ≥0) < T := WithTop.coe_lt_coe.mp (hρ ▸ hgt)
    rw [coe_dyadicNNRat] at hlt
    exact ⟨⌈u * 2 ^ n⌉₊, Nat.lt_ceil.mpr ((div_lt_iff₀ (by positivity)).mp hlt), rfl⟩

/-- Rounding cannot turn a finite time into infinity. -/
@[simp]
theorem dyadicCeilTime_eq_top_iff (n : ℕ) (u : WithTop ℝ≥0) :
    dyadicCeilTime n u = ⊤ ↔ u = ⊤ := by
  cases u <;> simp only [dyadicCeilTime_top, dyadicCeilTime_coe, WithTop.coe_ne_top]

/-- Right-continuous stopped values converge along any random times tending from above to a
finite random time. No measurability hypothesis is needed for this pathwise assertion. -/
theorem tendsto_stoppedValue_of_tendsto_of_le {α Ω E ι : Type*} [TopologicalSpace E]
    [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι] [Nonempty ι]
    (X : ι → Ω → E) {l : Filter α} {σ : α → Ω → WithTop ι}
    {τ : Ω → WithTop ι} {ω : Ω} (hτ : τ ω ≠ ⊤)
    (hσ : Tendsto (fun a => σ a ω) l (𝓝 (τ ω))) (hle : ∀ᶠ a in l, τ ω ≤ σ a ω)
    (hX : ContinuousWithinAt (fun t => X t ω) (Ici (τ ω).untopA) (τ ω).untopA) :
    Tendsto (fun a => stoppedValue X (σ a) ω) l (𝓝 (stoppedValue X τ ω)) := by
  have h : Tendsto (fun a => (σ a ω).untopA) l (𝓝[≥] (τ ω).untopA) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(WithTop.tendsto_untopA hτ).comp hσ, ?_⟩
    filter_upwards [hσ.eventually (eventually_ne_nhds hτ), hle] with a ha hle
    exact WithTop.untopA_mono ha hle
  simpa only [stoppedValue, Function.comp_def] using hX.tendsto.comp h

/-- The values of an almost surely right-continuous process along random times which almost surely
tend to an almost surely finite time `τ`, and are eventually above it, converge almost surely to its
value at `τ`. No measurability is needed. -/
theorem ae_tendsto_stoppedValue_of_tendsto_of_le {α Ω E ι : Type*} [TopologicalSpace E]
    [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι] [Nonempty ι] {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {X : ι → Ω → E} {l : Filter α} {σ : α → Ω → WithTop ι} {τ : Ω → WithTop ι}
    (hτ : ∀ᵐ ω ∂μ, τ ω ≠ ⊤) (hσ : ∀ᵐ ω ∂μ, Tendsto (σ · ω) l (𝓝 (τ ω)))
    (hle : ∀ᵐ ω ∂μ, ∀ᶠ a in l, τ ω ≤ σ a ω) (hX : ∀ᵐ ω ∂μ, IsRightContinuous (X · ω)) :
    ∀ᵐ ω ∂μ, Tendsto (fun a ↦ stoppedValue X (σ a) ω) l (𝓝 (stoppedValue X τ ω)) := by
  filter_upwards [hτ, hσ, hle, hX] with ω hτω hσω hleω hXω
  exact tendsto_stoppedValue_of_tendsto_of_le X hτω hσω hleω
    (continuousWithinAt_Ioi_iff_Ici.1 (hXω _))

/-- At every deterministic time `t`, the values of a process stopped at random times which tend from
above to `τ` converge to its value stopped at `τ`, if the path is right-continuous at `min t τ`. The
time `τ` may be infinite, and no measurability is needed. -/
theorem tendsto_stoppedProcess_of_tendsto_of_le {α Ω E ι : Type*} [TopologicalSpace E]
    [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι] [Nonempty ι]
    (X : ι → Ω → E) {l : Filter α} {σ : α → Ω → WithTop ι} {τ : Ω → WithTop ι} (t : ι) {ω : Ω}
    (hσ : Tendsto (σ · ω) l (𝓝 (τ ω))) (hle : ∀ᶠ a in l, τ ω ≤ σ a ω)
    (hX : ContinuousWithinAt (X · ω) (Ici (min (t : WithTop ι) (τ ω)).untopA)
      (min (t : WithTop ι) (τ ω)).untopA) :
    Tendsto (fun a ↦ stoppedProcess X (σ a) t ω) l (𝓝 (stoppedProcess X τ t ω)) := by
  simp only [stoppedProcess_eq_stoppedValue_apply]
  exact tendsto_stoppedValue_of_tendsto_of_le X
    (σ := fun a ω ↦ min (t : WithTop ι) (σ a ω)) (τ := fun ω ↦ min (t : WithTop ι) (τ ω))
    (min_lt_of_left_lt (WithTop.coe_lt_top t)).ne (tendsto_const_nhds.min hσ)
    (hle.mono fun _ h ↦ min_le_min_left _ h) hX

/-- Right-continuous paths converge along the dyadic approximations at a finite random time.
No measurability hypothesis is needed for this pathwise assertion. -/
theorem tendsto_stoppedValue_dyadicCeilTime {Ω E : Type*} [TopologicalSpace E]
    (X : ℝ≥0 → Ω → E) (τ : Ω → WithTop ℝ≥0) (ω : Ω) (hτ : τ ω ≠ ⊤)
    (hX : ContinuousWithinAt (fun t => X t ω) (Ici (τ ω).untopA) (τ ω).untopA) :
    Tendsto (fun n => stoppedValue X (fun ω => dyadicCeilTime n (τ ω)) ω)
      atTop (𝓝 (stoppedValue X τ ω)) := by
  exact tendsto_stoppedValue_of_tendsto_of_le X hτ (tendsto_dyadicCeilTime (τ ω))
    (Eventually.of_forall fun n => le_dyadicCeilTime n _) hX

/-- At every deterministic horizon, stopped paths converge along dyadic approximations if
right-continuous at the evaluated time, including paths with infinite stopping time. -/
theorem tendsto_stoppedProcess_dyadicCeilTime {Ω E : Type*} [TopologicalSpace E]
    (X : ℝ≥0 → Ω → E) (τ : Ω → WithTop ℝ≥0) (t : ℝ≥0) (ω : Ω)
    (hX : ContinuousWithinAt (fun u => X u ω)
      (Ici (min (t : WithTop ℝ≥0) (τ ω)).untopA) (min (t : WithTop ℝ≥0) (τ ω)).untopA) :
    Tendsto (fun n => stoppedProcess X (fun ω => dyadicCeilTime n (τ ω)) t ω)
      atTop (𝓝 (stoppedProcess X τ t ω)) :=
  tendsto_stoppedProcess_of_tendsto_of_le X t (tendsto_dyadicCeilTime (τ ω))
    (Eventually.of_forall fun n => le_dyadicCeilTime n _) hX

end TauCeti

namespace MeasureTheory.IsStoppingTime

/-- Every stopping time on a second-countable linear order is the pointwise limit of a decreasing
sequence of stopping times which are above it and take finitely many values. Neither density of the
order nor right continuity of the filtration is needed. -/
theorem exists_seq_antitone_finite_range_tendsto {Ω ι : Type*} [LinearOrder ι] [Nonempty ι]
    [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ι mΩ} {τ : Ω → WithTop ι} (hτ : IsStoppingTime ℱ τ) :
    ∃ σ : ℕ → Ω → WithTop ι, (∀ n, IsStoppingTime ℱ (σ n)) ∧ (∀ n, (range (σ n)).Finite) ∧
      Antitone σ ∧ (∀ n, τ ≤ σ n) ∧ ∀ ω, Tendsto (σ · ω) atTop (𝓝 (τ ω)) := by
  classical
  -- Enumerate a countable set of times which approximates every time from above.
  obtain ⟨D, -, hDc, hD⟩ := exists_countable_subset_mem_closure_inter_Ici (univ : Set ι)
  obtain ⟨d, hd⟩ := countable_iff_exists_subset_range.1 hDc
  -- The `n`-th time is the least of the first `n` points of the enumeration at or above `τ`.
  let s (n : ℕ) : Finset ι := (Finset.range n).image d
  let σ (n : ℕ) (ω : Ω) : WithTop ι := ({x ∈ s n | τ ω ≤ x} : Finset ι).min
  have hle_σ (n : ℕ) (ω : Ω) : τ ω ≤ σ n ω := Finset.le_min fun x hx ↦ (Finset.mem_filter.1 hx).2
  refine ⟨σ, fun n ↦ hτ.finset_min_filter_le (s n), fun n ↦ ?_, fun n k hnk ω ↦ ?_, hle_σ,
    fun ω ↦ ?_⟩
  · refine ((s n).powerset.finite_toSet.image Finset.min).subset ?_
    rintro _ ⟨ω, rfl⟩
    exact ⟨_, Finset.mem_powerset.2 (Finset.filter_subset _ _), rfl⟩
  · exact Finset.min_mono (Finset.filter_subset_filter _
      (Finset.image_subset_image (Finset.range_mono hnk)))
  · refine tendsto_order.2 ⟨fun a ha ↦ .of_forall fun n ↦ ha.trans_le (hle_σ n ω), fun b hb ↦ ?_⟩
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 hb.ne_top
    obtain ⟨x, hxb, hxD, htx⟩ := mem_closure_iff.1 (hD t (mem_univ t)) _
      (isOpen_Iio.preimage WithTop.continuous_coe) (mem_preimage.2 (ht ▸ hb : (t : WithTop ι) < b))
    obtain ⟨i, rfl⟩ := hd hxD
    filter_upwards [eventually_gt_atTop i] with n hn
    exact (Finset.min_le (Finset.mem_filter.2 ⟨Finset.mem_image_of_mem d (Finset.mem_range.2 hn),
      ht ▸ WithTop.coe_le_coe.2 htx⟩)).trans_lt hxb

/-- On a second-countable linear order, a stopping time bounded by `t` is the pointwise limit of a
decreasing sequence of stopping times which are above it, bounded by `t`, and take finitely many
values. -/
theorem exists_seq_antitone_finite_range_tendsto_of_le_const {Ω ι : Type*} [LinearOrder ι]
    [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ι mΩ} {τ : Ω → WithTop ι} {t : ι} (hτ : IsStoppingTime ℱ τ)
    (hb : ∀ ω, τ ω ≤ t) :
    ∃ σ : ℕ → Ω → WithTop ι, (∀ n, IsStoppingTime ℱ (σ n)) ∧ (∀ n, (range (σ n)).Finite) ∧
      Antitone σ ∧ (∀ n, τ ≤ σ n) ∧ (∀ n ω, σ n ω ≤ t) ∧
        ∀ ω, Tendsto (σ · ω) atTop (𝓝 (τ ω)) := by
  have : Nonempty ι := ⟨t⟩
  obtain ⟨σ, hσ, hfin, hanti, hle, hlim⟩ := hτ.exists_seq_antitone_finite_range_tendsto
  refine ⟨fun n ω ↦ min (σ n ω) t, fun n ↦ (hσ n).min_const t, fun n ↦ ?_,
    fun n k hnk ω ↦ min_le_min_right _ (hanti hnk ω), fun n ω ↦ le_min (hle n ω) (hb ω),
    fun n ω ↦ min_le_right _ _, fun ω ↦ ?_⟩
  · rw [range_comp' (min · (t : WithTop ι)) (σ n)]
    exact (hfin n).image _
  · simpa only [min_eq_left (hb ω)] using
      (hlim ω).min (tendsto_const_nhds (x := (t : WithTop ι)))

/-- Let `X` be a process with almost everywhere strongly measurable values and `τ` a stopping time.
If the paths of `X` are almost surely right-continuous at the time `τ` when it is finite, then the
value of `X` at `τ` is almost everywhere strongly measurable. The process need not be adapted, and
the stopping time may be infinite. -/
theorem aestronglyMeasurable_stoppedValue_of_continuousWithinAt {Ω ι E : Type*} [LinearOrder ι]
    [Nonempty ι] [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι]
    [TopologicalSpace E] [TopologicalSpace.PseudoMetrizableSpace E] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ι mΩ} {τ : Ω → WithTop ι} {X : ι → Ω → E}
    (hτ : IsStoppingTime ℱ τ) (hX : ∀ t, AEStronglyMeasurable (X t) P)
    (hX_rc : ∀ᵐ ω ∂P, τ ω ≠ ⊤ →
      ContinuousWithinAt (X · ω) (Ici (τ ω).untopA) (τ ω).untopA) :
    AEStronglyMeasurable (stoppedValue X τ) P := by
  obtain ⟨σ, hσ, hfin, -, hle, hlim⟩ := hτ.exists_seq_antitone_finite_range_tendsto
  refine aestronglyMeasurable_of_tendsto_ae atTop (f := fun n ↦ stoppedValue X (σ n))
    (fun n ↦ ?_) (hX_rc.mono fun ω hω ↦ ?_)
  · -- the time `σ n` takes countably many values, and `X` may be modified at each of them
    have hσ_stop : IsStoppingTime (Filtration.const ι mΩ le_rfl) (σ n) := fun s ↦ ℱ.le s _ (hσ n s)
    have h_meas := (StronglyAdapted.stronglyMeasurable_stoppedValue_of_countable_range
      (ℱ := Filtration.const ι mΩ le_rfl) (fun s ↦ (hX s).stronglyMeasurable_mk) hσ_stop
      (hfin n).countable).mono hσ_stop.measurableSpace_le
    exact ⟨_, h_meas,
      stoppedValue_ae_eq_of_countable_range (fun s ↦ (hX s).ae_eq_mk) (hfin n).countable⟩
  · by_cases hτω : τ ω = ⊤
    · -- the approximating times are infinite as well
      have h (n : ℕ) : stoppedValue X (σ n) ω = stoppedValue X τ ω := by
        simp only [stoppedValue, hτω, top_le_iff.1 (hτω.symm.trans_le (hle n ω))]
      simpa only [h] using tendsto_const_nhds
    · exact TauCeti.tendsto_stoppedValue_of_tendsto_of_le X hτω (hlim ω) (.of_forall (hle · ω))
        (hω hτω)

/-- Let `X` be a process with almost everywhere strongly measurable values, `τ` a stopping time and
`t` a time. If the paths of `X` are almost surely right-continuous at the time `min t τ`, then the
value at `t` of `X` stopped at `τ` is almost everywhere strongly measurable. The process need not be
adapted, and the stopping time may be infinite. -/
theorem aestronglyMeasurable_stoppedProcess_of_continuousWithinAt {Ω ι E : Type*} [LinearOrder ι]
    [Nonempty ι] [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι]
    [TopologicalSpace E] [TopologicalSpace.PseudoMetrizableSpace E] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ι mΩ} {τ : Ω → WithTop ι} {X : ι → Ω → E}
    (hτ : IsStoppingTime ℱ τ) (hX : ∀ t, AEStronglyMeasurable (X t) P) (t : ι)
    (hX_rc : ∀ᵐ ω ∂P, ContinuousWithinAt (X · ω) (Ici (min (t : WithTop ι) (τ ω)).untopA)
      (min (t : WithTop ι) (τ ω)).untopA) :
    AEStronglyMeasurable (stoppedProcess X τ t) P := by
  rw [stoppedProcess_eq_stoppedValue]
  exact ((isStoppingTime_const ℱ t).min hτ).aestronglyMeasurable_stoppedValue_of_continuousWithinAt
    hX (hX_rc.mono fun _ hω _ ↦ hω)

/-- Let `X` be a process with almost everywhere strongly measurable values and almost surely
right-continuous paths. The values of `X` stopped at a stopping time are almost everywhere strongly
measurable. The process need not be adapted, and the stopping time may be infinite. -/
theorem aestronglyMeasurable_stoppedProcess {Ω ι E : Type*} [LinearOrder ι] [Nonempty ι]
    [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι] [TopologicalSpace E]
    [TopologicalSpace.PseudoMetrizableSpace E] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ι mΩ} {τ : Ω → WithTop ι} {X : ι → Ω → E} (hτ : IsStoppingTime ℱ τ)
    (hX : ∀ t, AEStronglyMeasurable (X t) P) (hX_rc : ∀ᵐ ω ∂P, IsRightContinuous (X · ω)) (t : ι) :
    AEStronglyMeasurable (stoppedProcess X τ t) P :=
  hτ.aestronglyMeasurable_stoppedProcess_of_continuousWithinAt hX t <|
    hX_rc.mono fun _ hω ↦ continuousWithinAt_Ioi_iff_Ici.1 (hω _)

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {τ : Ω → WithTop ℝ≥0}

/-- Upward dyadic approximation preserves the stopping-time property on a raw filtration. -/
theorem dyadicCeilTime (hτ : IsStoppingTime ℱ τ) (n : ℕ) :
    IsStoppingTime ℱ (fun ω => TauCeti.dyadicCeilTime n (τ ω)) := by
  intro t
  simp only [TauCeti.dyadicCeilTime_le_coe_iff]
  exact ℱ.mono (by
    rw [div_le_iff₀ (by positivity)]
    exact Nat.floor_le (by positivity)) _ (hτ _)

/-- At any stopping time `τ` on a raw filtration indexed by `ℝ≥0`, the restarted increment path
`t ↦ stoppedValue X (fun ω' ↦ τ ω' + t) ω - stoppedValue X τ ω` of an almost-surely
right-continuous process into a pseudo-metrizable Borel additive group whose deterministic shifted
increment paths are almost-everywhere measurable is almost-everywhere measurable as a map into path
space `ℝ≥0 → E`. -/
theorem aemeasurable_stoppedValue_add_const_sub_stoppedValue {E : Type*} [TopologicalSpace E]
    [TopologicalSpace.PseudoMetrizableSpace E] [AddGroup E] [ContinuousSub E]
    [MeasurableSpace E] [BorelSpace E] {P : Measure Ω} {X : ℝ≥0 → Ω → E}
    (hτ : IsStoppingTime ℱ τ)
    (hmeas : ∀ s, AEMeasurable (fun ω (t : ℝ≥0) ↦ X (s + t) ω - X s ω) P)
    (hrc : ∀ᵐ ω ∂P, IsRightContinuous (X · ω)) :
    AEMeasurable
      (fun ω (t : ℝ≥0) ↦ stoppedValue X (fun ω' ↦ τ ω' + t) ω - stoppedValue X τ ω) P := by
  classical
  let σ (n : ℕ) (ω : Ω) := TauCeti.dyadicCeilTime n (τ ω)
  let D : Set ℝ≥0 := ⋃ n : ℕ, {s | (s : WithTop ℝ≥0) ∈ range (σ n)}
  have hD : D.Countable := countable_iUnion fun n ↦
    (TauCeti.countable_range_dyadicCeilTime τ n).preimage WithTop.coe_injective
  let V (s : ℝ≥0) : Ω → ℝ≥0 → E := (hmeas s).mk (fun ω t ↦ X (s + t) ω - X s ω)
  have hgood : ∀ᵐ ω ∂P, IsRightContinuous (X · ω) ∧
      ∀ s ∈ D, (fun t ↦ X (s + t) ω - X s ω) = V s ω :=
    hrc.and ((ae_ball_iff hD).2 fun s _ ↦ (hmeas s).ae_eq_mk)
  obtain ⟨N, hN_sub, hN_meas, hN_null⟩ := exists_measurable_superset_of_null (ae_iff.1 hgood)
  let G : Set Ω := Nᶜ ∩ {ω | τ ω ≠ ⊤}
  have hG_meas : MeasurableSet G := hN_meas.compl.inter hτ.measurableSet_eq_top.compl
  let g : Ω → ℝ≥0 → E := fun ω t ↦
    G.indicator (fun ω' ↦ stoppedValue X (fun ω'' ↦ τ ω'' + t) ω' - stoppedValue X τ ω') ω
  have hg_meas : Measurable g := by
    refine measurable_pi_iff.2 fun t ↦ measurable_of_tendsto_metrizable
      (f := fun n ↦ G.indicator (stoppedValue (fun s ω' ↦ V s ω' t) (σ n)))
      (fun n ↦ (((hτ.dyadicCeilTime n).measurable_stoppedValue_of_countable_range
        (TauCeti.countable_range_dyadicCeilTime τ n) fun s ↦
          (measurable_pi_apply t).comp (hmeas s).measurable_mk)).indicator hG_meas)
      (tendsto_pi_nhds.2 fun ω ↦ ?_)
    by_cases hωG : ω ∈ G
    · obtain ⟨hωrc, hωD⟩ := not_not.1 fun h ↦ hωG.1 (hN_sub h)
      have hinc_rc : IsRightContinuous (fun s : ℝ≥0 ↦ X (s + t) ω - X s ω) := fun s ↦
        ((hωrc (s + t)).comp (f := fun u : ℝ≥0 ↦ u + t) (s := Ioi s) (by fun_prop)
          fun u (hu : s < u) ↦ add_lt_add_of_lt_of_le hu le_rfl).sub (hωrc s)
      have heq (n : ℕ) : stoppedValue (fun s ω' ↦ V s ω' t) (σ n) ω =
          stoppedValue (fun s ω' ↦ X (s + t) ω' - X s ω') (σ n) ω := by
        cases hσ : σ n ω with
        | top => exact absurd ((TauCeti.dyadicCeilTime_eq_top_iff n (τ ω)).1 hσ) hωG.2
        | coe s =>
          rw [stoppedValue_of_eq hσ, stoppedValue_of_eq hσ,
            ← congrFun (hωD s (mem_iUnion.2 ⟨n, ω, hσ⟩)) t]
      simpa only [g, indicator_of_mem hωG, heq,
        stoppedValue_add_const_sub_stoppedValue (u := X) (τ := τ) t hωG.2] using
        TauCeti.tendsto_stoppedValue_dyadicCeilTime
          (fun s ω' ↦ X (s + t) ω' - X s ω') τ ω hωG.2
          ((isRightContinuous_iff_continuousWithinAt_Ici.1 hinc_rc) _)
    · simpa only [g, indicator_of_notMem hωG] using tendsto_const_nhds
  refine hg_meas.aemeasurable.congr ?_
  filter_upwards [compl_mem_ae_iff.2 hN_null] with ω hωN
  funext t
  by_cases hτω : τ ω = ⊤
  · exact (indicator_of_notMem (fun h : ω ∈ G ↦ h.2 hτω) _).trans
      (stoppedValue_add_const_sub_stoppedValue_of_eq_top (u := X) t hτω).symm
  · exact indicator_of_mem (⟨hωN, hτω⟩ : ω ∈ G) _

/-- A process with measurable coordinates evaluated at a stopping time is almost everywhere
measurable if its paths are almost surely right-continuous at the finite stopped time.
No adaptation, finiteness of the stopping time, or usual conditions on the filtration are needed. -/
theorem aemeasurable_stoppedValue {β : Type*} [MeasurableSpace β] [TopologicalSpace β]
    [TopologicalSpace.PseudoMetrizableSpace β] [BorelSpace β] {P : Measure Ω} {U : ℝ≥0 → Ω → β}
    (hτ : IsStoppingTime ℱ τ) (hm : ∀ s, Measurable (U s))
    (hrc : ∀ᵐ ω ∂P, τ ω ≠ ⊤ →
      ContinuousWithinAt (fun u => U u ω) (Ici (τ ω).untopA) (τ ω).untopA) :
    AEMeasurable (stoppedValue U τ) P := by
  apply aemeasurable_of_tendsto_metrizable_ae'
    (f := fun n => stoppedValue U (fun ω => TauCeti.dyadicCeilTime n (τ ω)))
    (fun n => ((hτ.dyadicCeilTime n).measurable_stoppedValue_of_countable_range
      (TauCeti.countable_range_dyadicCeilTime τ n) hm).aemeasurable)
  filter_upwards [hrc] with ω hω
  by_cases hfin : τ ω = ⊤
  · simpa only [stoppedValue, hfin, TauCeti.dyadicCeilTime_top] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => U (⊤ : WithTop ℝ≥0).untopA ω)
        atTop (𝓝 (U (⊤ : WithTop ℝ≥0).untopA ω)))
  · exact TauCeti.tendsto_stoppedValue_dyadicCeilTime U τ ω hfin (hω hfin)

/-- A finite stopping time `τ` is the limit of rational stopping times `σ k` with
`τ ≤ σ k ≤ τ + 1`. If `τ` is bounded, then each `σ k` takes finitely many values. -/
theorem exists_seq_nnrat_tendsto {τ : Ω → ℝ≥0} (hτ : IsStoppingTime ℱ fun ω ↦ (τ ω : WithTop ℝ≥0)) :
    ∃ σ : ℕ → Ω → ℚ≥0, (∀ k, IsStoppingTime ℱ fun ω ↦ ((σ k ω : ℝ≥0) : WithTop ℝ≥0)) ∧
      (∀ k ω, τ ω ≤ σ k ω) ∧ (∀ k ω, (σ k ω : ℝ≥0) ≤ τ ω + 1) ∧
      (BddAbove (range τ) → ∀ k, (range (σ k)).Finite) ∧
      ∀ ω, Tendsto (fun k ↦ (σ k ω : ℝ≥0)) atTop (𝓝 (τ ω)) := by
  let σ (k : ℕ) (ω : Ω) : ℚ≥0 := TauCeti.dyadicNNRat k ⌈τ ω * 2 ^ k⌉₊
  have hσ (k ω) : TauCeti.dyadicCeilTime k (τ ω) = ((σ k ω : ℝ≥0) : WithTop ℝ≥0) := by
    rw [TauCeti.dyadicCeilTime_coe, TauCeti.coe_dyadicNNRat]
  refine ⟨σ, fun k ↦ ?_, fun k ω ↦ ?_, fun k ω ↦ ?_, fun ⟨N, hN⟩ k ↦ ?_, fun ω ↦ ?_⟩
  · simpa only [hσ] using hτ.dyadicCeilTime k
  · exact WithTop.coe_le_coe.1 (hσ k ω ▸ TauCeti.le_dyadicCeilTime k (τ ω))
  · refine (WithTop.coe_lt_coe.1 (hσ k ω ▸ TauCeti.dyadicCeilTime_lt k (τ ω))).le.trans ?_
    gcongr
    exact inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
  · refine ((finite_Iic ⌈N * 2 ^ k⌉₊).image (TauCeti.dyadicNNRat k)).subset ?_
    rintro _ ⟨ω, rfl⟩
    exact mem_image_of_mem _ (Nat.ceil_mono (by gcongr; exact hN (mem_range_self ω)))
  · refine WithTop.isEmbedding_coe.tendsto_nhds_iff.2 ?_
    simpa only [hσ, Function.comp_def] using TauCeti.tendsto_dyadicCeilTime (τ ω : WithTop ℝ≥0)

end MeasureTheory.IsStoppingTime

namespace MeasureTheory

/-- **Approximation of stopping times for the right-continuation.** There are nondecreasing maps
`ρ k : ℝ≥0 → ℝ≥0` with countable range and `t < ρ k t < t + 2⁻ᵏ` which turn every finite stopping
time `τ` for the right-continuation of a filtration `ℱ` into a stopping time `ρ k ∘ τ` for `ℱ`
itself. As the same maps serve for all `τ`, inequalities between stopping times are kept. -/
theorem Filtration.exists_seq_forall_isStoppingTime_comp_of_rightCont
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ) : ∃ ρ : ℕ → ℝ≥0 → ℝ≥0,
      (∀ k, Monotone (ρ k)) ∧ (∀ k, (range (ρ k)).Countable) ∧
      (∀ k t, t < ρ k t ∧ ρ k t < t + (2 ^ k)⁻¹) ∧
      ∀ k (τ : Ω → ℝ≥0), IsStoppingTime ℱ.rightCont (fun ω ↦ (τ ω : WithTop ℝ≥0)) →
        IsStoppingTime ℱ (fun ω ↦ (ρ k (τ ω) : WithTop ℝ≥0)) := by
  let a (k : ℕ) : ℝ≥0 := (2 ^ (k + 1))⁻¹
  let ρ (k : ℕ) (t : ℝ≥0) : ℝ≥0 := ⌈(t + a k) * 2 ^ (k + 1)⌉₊ / 2 ^ (k + 1)
  have hρ (k : ℕ) (t : ℝ≥0) :
      (ρ k t : WithTop ℝ≥0) = TauCeti.dyadicCeilTime (k + 1) ((t + a k : ℝ≥0) : WithTop ℝ≥0) :=
    (TauCeti.dyadicCeilTime_coe _ _).symm
  have ha (k : ℕ) : 0 < a k := by positivity
  refine ⟨ρ, fun k s t hst ↦ ?_, fun k ↦ ?_, fun k t ↦ ⟨?_, ?_⟩, fun k τ hτ ↦ ?_⟩
  · rw [← WithTop.coe_le_coe, hρ, hρ]
    exact TauCeti.monotone_dyadicCeilTime _ (WithTop.coe_le_coe.2 (by gcongr))
  · exact (countable_range fun n : ℕ ↦ (n : ℝ≥0) / 2 ^ (k + 1)).mono
      (by rintro _ ⟨t, rfl⟩; exact mem_range_self ⌈(t + a k) * 2 ^ (k + 1)⌉₊)
  · refine (lt_add_of_pos_right t (ha k)).trans_le (WithTop.coe_le_coe.1 ?_)
    rw [hρ]
    exact TauCeti.le_dyadicCeilTime _ _
  · have h2 : t + a k + a k = t + (2 ^ k)⁻¹ := by
      simp only [a]
      rw [add_assoc, ← two_mul, pow_succ', mul_inv, mul_inv_cancel_left₀ two_ne_zero]
    rw [← h2, ← WithTop.coe_lt_coe, hρ]
    exact TauCeti.dyadicCeilTime_lt _ _
  · simp only [hρ, WithTop.coe_add]
    exact (hτ.add_const_of_rightCont (ha k)).dyadicCeilTime (k + 1)

end MeasureTheory

namespace AEMeasurable

variable {Ω ι E : Type*} [LinearOrder ι] [Nonempty ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] [TopologicalSpace E] [TopologicalSpace.PseudoMetrizableSpace E]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {τ : Ω → WithTop ι} {X : ι → Ω → E}

/-- Let `X` be a process with almost everywhere strongly measurable values and `τ` an almost
everywhere measurable random time. If the paths of `X` are almost surely right-continuous at the
time `τ` when it is finite, then the value of `X` at `τ` is almost everywhere strongly measurable.
No filtration is involved, and `τ` may be infinite. -/
theorem aestronglyMeasurable_stoppedValue_of_continuousWithinAt (hτ : AEMeasurable τ P)
    (hX : ∀ t, AEStronglyMeasurable (X t) P)
    (hX_rc : ∀ᵐ ω ∂P, τ ω ≠ ⊤ →
      ContinuousWithinAt (X · ω) (Ici (τ ω).untopA) (τ ω).untopA) :
    AEStronglyMeasurable (stoppedValue X τ) P := by
  -- a measurable version of `τ` is a stopping time for the constant filtration
  have hρ : IsStoppingTime (Filtration.const ι mΩ le_rfl) (hτ.mk τ) := fun _ ↦
    hτ.measurable_mk measurableSet_Iic
  obtain ⟨σ, hσ, hfin, -, hle, hlim⟩ := hρ.exists_seq_antitone_finite_range_tendsto
  refine aestronglyMeasurable_of_tendsto_ae atTop (f := fun n ↦ stoppedValue X (σ n))
    (fun n ↦ (hσ n).measurable'.aemeasurable.aestronglyMeasurable_stoppedValue_of_countable_range
      hX (hfin n).countable) ?_
  filter_upwards [hX_rc, hτ.ae_eq_mk] with ω hω h_eq
  have h_val : stoppedValue X τ ω = stoppedValue X (hτ.mk τ) ω := by
    simp only [stoppedValue, h_eq]
  rw [h_eq] at hω
  rw [h_val]
  by_cases h_top : hτ.mk τ ω = ⊤
  · -- the approximating times are infinite as well
    have h (n : ℕ) : stoppedValue X (σ n) ω = stoppedValue X (hτ.mk τ) ω := by
      simp only [stoppedValue, h_top, top_le_iff.1 (h_top.symm.trans_le (hle n ω))]
    simpa only [h] using tendsto_const_nhds
  · exact TauCeti.tendsto_stoppedValue_of_tendsto_of_le X h_top (hlim ω) (.of_forall (hle · ω))
      (hω h_top)

/-- A process with almost everywhere strongly measurable values and almost surely right-continuous
paths keeps almost everywhere strongly measurable values when it is stopped at an almost everywhere
measurable random time. No filtration is involved. -/
theorem aestronglyMeasurable_stoppedProcess (hτ : AEMeasurable τ P)
    (hX : ∀ t, AEStronglyMeasurable (X t) P) (hX_rc : ∀ᵐ ω ∂P, IsRightContinuous (X · ω)) (t : ι) :
    AEStronglyMeasurable (stoppedProcess X τ t) P := by
  rw [stoppedProcess_eq_stoppedValue]
  exact (aemeasurable_const.min hτ).aestronglyMeasurable_stoppedValue_of_continuousWithinAt hX
    (hX_rc.mono fun _ hω _ ↦ continuousWithinAt_Ioi_iff_Ici.1 (hω _))

end AEMeasurable

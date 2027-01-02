/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Probability.Martingale.Centering
public import Mathlib.Probability.Process.Predictable
public import Mathlib.Topology.Order.Cadlag
public import TauCeti.Probability.Martingale.ClassD
import TauCeti.Analysis.Convex.ForwardCombination
import TauCeti.Data.Nat.Count
import TauCeti.MeasureTheory.Function.UniformIntegrable
import TauCeti.Probability.Martingale.DoobMeyer.Discrete
import TauCeti.Probability.Martingale.Basic
import TauCeti.Probability.Martingale.ContinuousStopping
import TauCeti.Probability.Martingale.DoobMeyer.UniformIntegrable
import TauCeti.Probability.Process.Predictable.Basic
import TauCeti.Topology.Order.Grid

/-!
# The Doob compensator along a grid as a process on the whole time set

Let `X` be a process indexed by a preorder `ι` and `g 0 ≤ g 1 ≤ ⋯ ≤ g N` a finite grid of times.
The process `X ∘ g` sampled along the grid splits as `X (g k) = M k + A k`, where `A` is Mathlib's
`MeasureTheory.predictablePart` for the sampled filtration and `M` is
`MeasureTheory.martingalePart`. When the sampled process is adapted and integrable and the sampled
filtration is σ-finite, `M` is a martingale and this is the Doob decomposition of `X ∘ g`. The
increment `A (k + 1) - A k = E[X (g (k + 1)) - X (g k) | ℱ (g k)]` is known at time `g k`. This
file extends `A` to a process on `ι` which charges that increment immediately after `g k`:

`gridPredictablePart X ℱ μ g N t = ∑ k < N, 1_{g k < t} E[X (g (k + 1)) - X (g k) | ℱ (g k)]`.

It is equal to `A (k + 1)` on `(g k, g (k + 1)]`, to `A k` at `g k`, and to `A N` after `g N`. It is
predictable, and when `X` is a submartingale almost every path is nondecreasing. In the
construction of the Doob–Meyer decomposition of a submartingale of class D, the predictable
increasing process is a limit of convex combinations of these processes along finer and finer
grids. The predictability of the limit rests on the convergence of the expectations at stopping
times, which holds because the first grid time at or after a stopping time `τ` tends to `τ` as
the grid is refined.

## Main statements

* `Monotone.gridPredictablePart_eq_predictablePart_count`: the value at `t` is `A j`, where `j` is
  the number of indices `k < N` with `g k < t`. The special cases are
  `Monotone.gridPredictablePart_eq_predictablePart_of_mem_Ioc`,
  `Monotone.gridPredictablePart_apply_grid` and
  `Monotone.gridPredictablePart_eq_predictablePart_of_le`. Freezing time after the last grid time
  leaves the extension unchanged (`Monotone.gridPredictablePart_min`).
* `TauCeti.stronglyAdapted_gridPredictablePart` and
  `TauCeti.isStronglyPredictable_gridPredictablePart`: the extension is adapted and predictable.
  Linear combinations along several grids are also predictable
  (`TauCeti.isStronglyPredictable_sum_smul_gridPredictablePart`).
* `MeasureTheory.Submartingale.monotone_gridPredictablePart`: for a submartingale, almost every path
  is nondecreasing. This also holds for combinations with nonnegative weights along several grids
  (`MeasureTheory.Submartingale.monotone_sum_smul_gridPredictablePart`).
* `Monotone.gridPredictablePart_ae_eq_sub_condExp_martingalePart`: at a grid time `s`, the
  extension is almost surely equal to `X s - E[M N | ℱ s]`.
* `Monotone.integral_stoppedValue_gridPredictablePart`: at an almost surely finite stopping time,
  the extension has the expectation of `X` at the next grid time minus that of `X (g 0)`.
* `TauCeti.IsClassDL.uniformIntegrable_stoppedValue_gridPredictablePart`: for a submartingale of
  class DL, the values of the extensions at almost surely finite stopping times are uniformly
  integrable, jointly in the stopping time and in the grid before a fixed horizon.
* `TauCeti.IsClassDL.tendsto_integral_stoppedValue_gridPredictablePart`: for a process of class DL
  with almost surely right-continuous paths, along grids which refine `[r, T]`, the expectations of
  the compensators at a stopping time `τ` with values in `[r, T]` converge to `E[X_τ] - E[X_r]`.
* `TauCeti.IsClassDL.tendsto_integral_stoppedValue_sum_smul_gridPredictablePart`: the same
  limit for forward convex combinations of the compensators. If `M` is a right-continuous martingale
  with `E[M_r] = E[X_r]`, the limit is the expectation of `X - M` at `τ`
  (`TauCeti.IsClassDL.tendsto_integral_stoppedValue_sum_smul_gridPredictablePart_sub`).

## References

* M. Beiglböck, W. Schachermayer, B. Veliyev, *A short proof of the Doob–Meyer theorem*,
  Stochastic Process. Appl. 122 (2012), 1204–1209.

## Provenance

The step extension of the discrete compensator and the list of its properties follow
brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2025 Rémy Degenne: file
`BrownianMotion/StochasticIntegral/DoobMeyer.lean` by Rémy Degenne, with code by Yongxi Lin,
Francesco Chotuck and Raphael Coelho, declarations `predictableSeqStep`,
`stronglyAdapted_predictableSeqStep`, `isStronglyPredictable_predictableSeqStep`,
`predictableSeqStep_monotone_ae`, `predictableSeqStep_ae_eq_sub_martingaleSeqStep`,
`stoppedValue_predictableSeqStep_ceil_mesh`, `integral_stoppedValue_predictableSeqStep`,
`tendsto_integral_stoppedValue_ceil_mesh` and
`integral_stoppedValue_predictableConvexStep_tendsto_stoppedValue_predictablePartLim`.
There the grids are the meshes of a dense set of times; here they are arbitrary.
-/

public section

open Filter Finset MeasureTheory Set
open scoped ENNReal Topology

namespace TauCeti

variable {Ω ι E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

section Preorder

variable [Preorder ι] {X : ι → Ω → E} {ℱ : Filtration ι mΩ} {g : ℕ → ι} {N : ℕ}

/-- The **Doob compensator of `X` along the grid** `g 0, …, g N`, as a process on the whole time
set: the increment `E[X (g (k + 1)) - X (g k) | ℱ (g k)]` is charged immediately after `g k`. -/
noncomputable def gridPredictablePart (X : ι → Ω → E) (ℱ : Filtration ι mΩ) (μ : Measure Ω)
    (g : ℕ → ι) (N : ℕ) (t : ι) (ω : Ω) : E :=
  ∑ k ∈ range N, (Ioi (g k)).indicator (fun _ ↦ μ[X (g (k + 1)) - X (g k) | ℱ (g k)] ω) t

/-- The compensator along a grid as the sum of its increments. -/
theorem gridPredictablePart_apply (X : ι → Ω → E) (ℱ : Filtration ι mΩ) (μ : Measure Ω)
    (g : ℕ → ι) (N : ℕ) (t : ι) (ω : Ω) :
    gridPredictablePart X ℱ μ g N t ω =
      ∑ k ∈ range N, (Ioi (g k)).indicator (fun _ ↦ μ[X (g (k + 1)) - X (g k) | ℱ (g k)] ω) t :=
  (rfl)

/-- The compensator along a grid without intervals vanishes. -/
@[simp]
theorem gridPredictablePart_zero (X : ι → Ω → E) (ℱ : Filtration ι mΩ) (μ : Measure Ω)
    (g : ℕ → ι) : gridPredictablePart X ℱ μ g 0 = 0 := by
  ext t ω
  simp [gridPredictablePart_apply]

/-- The compensator along a grid vanishes at the initial time. -/
@[simp]
theorem gridPredictablePart_bot [OrderBot ι] (X : ι → Ω → E) (ℱ : Filtration ι mΩ)
    (μ : Measure Ω) (g : ℕ → ι) (N : ℕ) : gridPredictablePart X ℱ μ g N ⊥ = 0 := by
  ext ω
  simp [gridPredictablePart_apply]

/-- The compensator along a grid is strongly adapted. -/
theorem stronglyAdapted_gridPredictablePart :
    StronglyAdapted ℱ (gridPredictablePart X ℱ μ g N) := by
  classical
  intro t
  refine Finset.stronglyMeasurable_fun_sum _ fun k _ ↦ ?_
  by_cases hk : g k < t
  · simpa [indicator_apply, hk] using stronglyMeasurable_condExp.mono (ℱ.mono hk.le)
  · simpa [indicator_apply, hk] using stronglyMeasurable_const

/-- The compensator along a grid is integrable at every time. -/
theorem integrable_gridPredictablePart [CompleteSpace E] (t : ι) :
    Integrable (gridPredictablePart X ℱ μ g N t) μ := by
  classical
  refine integrable_finsetSum _ fun k _ ↦ ?_
  by_cases hk : g k < t
  · simpa [hk] using integrable_condExp
  · simp [hk]

end Preorder

/-- The compensator along a grid is strongly predictable. -/
theorem isStronglyPredictable_gridPredictablePart [LinearOrder ι] [OrderBot ι] {X : ι → Ω → E}
    {ℱ : Filtration ι mΩ} {g : ℕ → ι} {N : ℕ} :
    IsStronglyPredictable ℱ (gridPredictablePart X ℱ μ g N) := by
  simp only [IsStronglyPredictable, Function.uncurry_def, gridPredictablePart_apply]
  exact Finset.stronglyMeasurable_fun_sum _ fun k _ ↦
    ℱ.stronglyMeasurable_indicator_Ioi_predictable (g k) stronglyMeasurable_condExp

/-- Linear combinations of compensators along grids are strongly predictable. -/
theorem isStronglyPredictable_sum_smul_gridPredictablePart [LinearOrder ι] [OrderBot ι]
    {X : ι → Ω → E} {ℱ : Filtration ι mΩ} {κ : Type*} {g : κ → ℕ → ι} {N : κ → ℕ} {w : κ →₀ ℝ} :
    IsStronglyPredictable ℱ (w.sum fun m c ↦ c • gridPredictablePart X ℱ μ (g m) (N m)) :=
  .finsetSum fun _ _ ↦ isStronglyPredictable_gridPredictablePart.const_smul _

end TauCeti

namespace MeasureTheory.IsStoppingTime

open TauCeti

variable {Ω ι E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [LinearOrder ι] [Nonempty ι] {X : ι → Ω → E}
  {ℱ : Filtration ι mΩ} {g : ℕ → ι} {N : ℕ} {τ : Ω → WithTop ι}

/-- The compensator along a grid is integrable at every almost surely finite stopping time. -/
theorem integrable_stoppedValue_gridPredictablePart [CompleteSpace E] (hτ : IsStoppingTime ℱ τ)
    (hτ_top : ∀ᵐ ω ∂μ, τ ω ≠ ⊤) :
    Integrable (stoppedValue (gridPredictablePart X ℱ μ g N) τ) μ := by
  refine (integrable_finsetSum (range N) fun k _ ↦
    (integrable_condExp (μ := μ) (m := ℱ (g k)) (f := X (g (k + 1)) - X (g k))).indicator
      (ℱ.le (g k) _ (hτ.measurableSet_gt (g k)))).congr ?_
  filter_upwards [hτ_top] with ω hω
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 hω
  simp only [stoppedValue, gridPredictablePart_apply, indicator_apply, mem_ofPred_eq, Set.mem_Ioi,
    ← ht, WithTop.untopA, WithTop.untopD_coe, WithTop.coe_lt_coe]

end MeasureTheory.IsStoppingTime

namespace Monotone

open TauCeti

variable {Ω ι E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

section Preorder

variable [Preorder ι] {X : ι → Ω → E} {ℱ : Filtration ι mΩ} {g : ℕ → ι} {N : ℕ}

/-- The compensator along a grid vanishes up to the first grid time. -/
@[simp]
theorem gridPredictablePart_eq_zero_of_le (hg : Monotone g) {t : ι} (ht : t ≤ g 0) :
    gridPredictablePart X ℱ μ g N t = 0 := by
  ext ω
  exact Finset.sum_eq_zero fun k _ ↦
    indicator_of_notMem (fun h ↦ (h.trans_le (ht.trans (hg k.zero_le))).false) _

variable [DecidableLT ι]

/-- The value at `t` of the compensator along a grid is the discrete compensator at the number of
indices `k < N` with `g k < t`. -/
theorem gridPredictablePart_eq_predictablePart_count (hg : Monotone g) (t : ι) :
    gridPredictablePart X ℱ μ g N t =
      predictablePart (fun k ↦ X (g k)) (ℱ.comp hg) μ (Nat.count (g · < t) N) := by
  ext ω
  have hp : Antitone (g · < t) := fun _ _ hkl h ↦ (hg hkl).trans_lt h
  have hrange : range (Nat.count (g · < t) N) = {k ∈ range N | g k < t} := by
    ext k
    simp [Nat.lt_count_iff_of_antitone hp]
  simp [gridPredictablePart_apply, predictablePart, hrange, Finset.sum_filter, indicator_apply]

/-- At a random time `τ`, at an outcome `ω` where `τ` is finite, the compensator along a grid is the
discrete compensator at the number of indices `k < N` with `g k < τ ω`. -/
theorem stoppedValue_gridPredictablePart [Nonempty ι] (hg : Monotone g) {τ : Ω → WithTop ι}
    {ω : Ω} (hω : τ ω ≠ ⊤) :
    stoppedValue (gridPredictablePart X ℱ μ g N) τ ω =
      stoppedValue (predictablePart (fun k ↦ X (g k)) (ℱ.comp hg) μ)
        (fun ω ↦ (Nat.count (fun k ↦ (g k : WithTop ι) < τ ω) N : WithTop ℕ)) ω := by
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 hω
  simp only [stoppedValue, ← ht, hg.gridPredictablePart_eq_predictablePart_count,
    Nat.cast_withTop, WithTop.untopA, WithTop.untopD_coe, WithTop.coe_lt_coe]

omit [DecidableLT ι] in
/-- The compensator along a grid is equal on `(g j, g (j + 1)]` to the discrete compensator at
`j + 1`. -/
theorem gridPredictablePart_eq_predictablePart_of_mem_Ioc (hg : Monotone g) {j : ℕ}
    (hj : j < N) {t : ι} (ht : t ∈ Set.Ioc (g j) (g (j + 1))) :
    gridPredictablePart X ℱ μ g N t =
      predictablePart (fun k ↦ X (g k)) (ℱ.comp hg) μ (j + 1) := by
  classical
  have hp : Antitone (g · < t) := fun _ _ hkl h ↦ (hg hkl).trans_lt h
  rw [hg.gridPredictablePart_eq_predictablePart_count]
  congr 1
  refine le_antisymm (not_lt.1 fun h ↦ ?_) ((Nat.lt_count_iff_of_antitone hp).2 ⟨hj, ht.1⟩)
  exact ((Nat.lt_count_iff_of_antitone hp).1 h).2.not_ge ht.2

end Preorder

section PartialOrder

variable [PartialOrder ι] {X : ι → Ω → E} {ℱ : Filtration ι mΩ} {g : ℕ → ι} {N : ℕ}

/-- If no grid time `g k` with `j ≤ k < N` is strictly before `t ≥ g j`, then the compensator along
the grid at `t` is the discrete compensator at `j`. -/
private theorem gridPredictablePart_eq_predictablePart_of_forall_le (hg : Monotone g) {j : ℕ}
    (hj : j ≤ N) {t : ι} (ht : g j ≤ t) (h : ∀ k, j ≤ k → k < N → t ≤ g k) :
    gridPredictablePart X ℱ μ g N t = predictablePart (fun k ↦ X (g k)) (ℱ.comp hg) μ j := by
  classical
  ext ω
  rw [gridPredictablePart_apply, predictablePart, Finset.sum_apply]
  symm
  refine (Finset.sum_congr rfl fun k hk ↦ ?_).trans
    (Finset.sum_subset (range_mono hj) fun k hkN hkj ↦ indicator_of_notMem
      (h k (by simpa using hkj) (Finset.mem_range.1 hkN)).not_gt _)
  have hkj := Finset.mem_range.1 hk
  by_cases hkt : g k < t
  · simp [hkt]
  · -- The grid is constant from `k` to `j`, so the increment is zero.
    have hkt' : g k = t := ((hg hkj.le).trans ht).eq_of_not_lt hkt
    have hk1 : g (k + 1) = g k :=
      le_antisymm ((hg hkj).trans (ht.trans hkt'.ge)) (hg k.le_succ)
    simp [hkt, hk1]

/-- The compensator along a grid is equal at a grid time `g j` to the discrete compensator
at `j`. -/
@[simp]
theorem gridPredictablePart_apply_grid (hg : Monotone g) {j : ℕ} (hj : j ≤ N) :
    gridPredictablePart X ℱ μ g N (g j) =
      predictablePart (fun k ↦ X (g k)) (ℱ.comp hg) μ j :=
  hg.gridPredictablePart_eq_predictablePart_of_forall_le hj le_rfl fun _ hk _ ↦ hg hk

/-- The compensator along a grid is constant after the last grid time, equal to the last value of
the discrete compensator. -/
@[simp]
theorem gridPredictablePart_eq_predictablePart_of_le (hg : Monotone g) {t : ι} (ht : g N ≤ t) :
    gridPredictablePart X ℱ μ g N t = predictablePart (fun k ↦ X (g k)) (ℱ.comp hg) μ N :=
  hg.gridPredictablePart_eq_predictablePart_of_forall_le le_rfl ht
    fun _ hk hk' ↦ absurd hk' hk.not_gt

/-- At a grid time `g j`, the compensator along the grid is almost surely `X (g j)` minus the
conditional expectation of the last value of the discrete martingale part, as soon as `X (g j)` is
known at time `g j`. -/
theorem gridPredictablePart_ae_eq_sub_condExp_martingalePart [CompleteSpace E] (hg : Monotone g)
    [SigmaFiniteFiltration μ (ℱ.comp hg)] (hint : ∀ k, Integrable (X (g k)) μ) {j : ℕ}
    (hX : StronglyMeasurable[ℱ (g j)] (X (g j))) (hj : j ≤ N) :
    gridPredictablePart X ℱ μ g N (g j) =ᵐ[μ]
      X (g j) - μ[martingalePart (fun k ↦ X (g k)) (ℱ.comp hg) μ N | ℱ (g j)] := by
  rw [← ℱ.comp_apply hg] at hX ⊢
  have h := condExp_martingalePart_ae_eq hint hX hj
  rw [hg.gridPredictablePart_apply_grid hj, predictablePart_eq_sub]
  exact .sub .rfl h.symm

end PartialOrder

section LinearOrder

variable [LinearOrder ι] [Nonempty ι] {X : ι → Ω → E} {ℱ : Filtration ι mΩ} {g : ℕ → ι} {N : ℕ}
  {τ : Ω → WithTop ι}

omit [Nonempty ι] in
/-- The compensator along a grid is unaffected by freezing time at any `b` after the last grid
time. -/
@[simp]
theorem gridPredictablePart_min {b : ι} (hg : Monotone g) (hb : g N ≤ b) (t : ι) :
    gridPredictablePart X ℱ μ g N (min t b) = gridPredictablePart X ℱ μ g N t := by
  rcases le_total t b with ht | ht
  · rw [min_eq_left ht]
  rw [min_eq_right ht, hg.gridPredictablePart_eq_predictablePart_of_le hb,
    hg.gridPredictablePart_eq_predictablePart_of_le (hb.trans ht)]

/-- **Optional sampling for the compensator along a grid.** At an almost surely finite stopping
time `τ`, the expectation of the compensator is that of `X` at the next grid time (the first grid
time at or after `τ`, or `g N` if there is none) minus that of `X (g 0)`. -/
theorem integral_stoppedValue_gridPredictablePart [CompleteSpace E] (hg : Monotone g)
    [SigmaFiniteFiltration μ (ℱ.comp hg)] (hint : ∀ k, Integrable (X (g k)) μ)
    (hτ : IsStoppingTime ℱ τ) (hτ_top : ∀ᵐ ω ∂μ, τ ω ≠ ⊤) :
    ∫ ω, stoppedValue (gridPredictablePart X ℱ μ g N) τ ω ∂μ =
      ∫ ω, X (g (Nat.count (fun k ↦ (g k : WithTop ι) < τ ω) N)) ω ∂μ - ∫ ω, X (g 0) ω ∂μ := by
  have hσ := hτ.count_comp hg N
  have hσN (ω : Ω) : (Nat.count (fun k ↦ (g k : WithTop ι) < τ ω) N : WithTop ℕ) ≤ N :=
    WithTop.coe_le_coe.2 (Nat.count_le _)
  have h := setIntegral_predictablePart_sub_stoppedValue hint hσ hσN .univ
  rw [setIntegral_univ, setIntegral_univ,
    integral_sub (integrable_predictablePart hint N)
      (integrable_stoppedValue ℕ hσ (integrable_predictablePart hint) hσN),
    integral_sub (hint N) (integrable_stoppedValue ℕ hσ hint hσN),
    integral_predictablePart hint] at h
  rw [sub_sub, sub_right_inj] at h
  rw [integral_congr_ae (hτ_top.mono fun ω hω ↦ hg.stoppedValue_gridPredictablePart hω)]
  simpa only [stoppedValue, Nat.cast_withTop, WithTop.untopA, WithTop.untopD_coe] using
    eq_sub_of_add_eq' h

end LinearOrder

end Monotone

namespace MeasureTheory.Submartingale

open TauCeti

variable {Ω ι E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [Preorder ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [PartialOrder E]
  [IsOrderedAddMonoid E] {X : ι → Ω → E} {ℱ : Filtration ι mΩ} {g : ℕ → ι}

/-- For a submartingale, almost every path of the compensator along a grid is nondecreasing. -/
theorem monotone_gridPredictablePart (hX : Submartingale X ℱ μ) (hg : Monotone g) (N : ℕ) :
    ∀ᵐ ω ∂μ, Monotone (gridPredictablePart X ℱ μ g N · ω) := by
  classical
  filter_upwards [(hX.comp hg).monotone_predictablePart] with ω hω s t hst
  simp only [hg.gridPredictablePart_eq_predictablePart_count]
  exact hω (Nat.count_mono_left fun _ _ h ↦ h.trans_le hst)

/-- For a submartingale, almost every path of a combination with nonnegative weights of compensators
along grids is nondecreasing. -/
theorem monotone_sum_smul_gridPredictablePart [PosSMulMono ℝ E] (hX : Submartingale X ℱ μ)
    {κ : Type*} {g : κ → ℕ → ι} (hg : ∀ m, Monotone (g m)) (N : κ → ℕ) {w : κ →₀ ℝ} (hw : 0 ≤ w) :
    ∀ᵐ ω ∂μ, Monotone fun t ↦
      w.sum fun m c ↦ c • gridPredictablePart X ℱ μ (g m) (N m) t ω := by
  filter_upwards [(ae_ball_iff w.support.countable_toSet).2 fun m _ ↦
    hX.monotone_gridPredictablePart (hg m) (N m)] with ω hω s t hst
  exact Finset.sum_le_sum fun m hm ↦ smul_le_smul_of_nonneg_left (hω m hm hst) (hw m)

/-- For a submartingale, almost every path of the compensator along a grid is nonnegative. -/
theorem gridPredictablePart_nonneg (hX : Submartingale X ℱ μ) (hg : Monotone g) (N : ℕ) :
    ∀ᵐ ω ∂μ, ∀ t, 0 ≤ gridPredictablePart X ℱ μ g N t ω := by
  classical
  filter_upwards [(hX.comp hg).predictablePart_nonneg] with ω hω t
  rw [hg.gridPredictablePart_eq_predictablePart_count]
  exact hω _

/-- For a submartingale, almost every path of the compensator along a grid is bounded by the last
value of the discrete compensator. -/
theorem gridPredictablePart_le_predictablePart (hX : Submartingale X ℱ μ) (hg : Monotone g)
    (N : ℕ) :
    ∀ᵐ ω ∂μ, ∀ t, gridPredictablePart X ℱ μ g N t ω ≤
      predictablePart (fun k ↦ X (g k)) (ℱ.comp hg) μ N ω := by
  classical
  filter_upwards [(hX.comp hg).monotone_predictablePart] with ω hω t
  rw [hg.gridPredictablePart_eq_predictablePart_count]
  exact hω (Nat.count_le _)

end MeasureTheory.Submartingale

namespace TauCeti

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
  [LinearOrder ι] [Nonempty ι] {X : ι → Ω → ℝ} {ℱ : Filtration ι mΩ}

/-- **Uniform integrability of the compensators along grids.** For a submartingale of class DL, the
values at almost surely finite stopping times of its compensators along grids which end before a
fixed time `T` are uniformly integrable, jointly in the grid and in the stopping time. -/
theorem IsClassDL.uniformIntegrable_stoppedValue_gridPredictablePart (hD : IsClassDL X ℱ μ)
    (hX : Submartingale X ℱ μ) {T : ι} {κ : Type*} {g : κ → ℕ → ι} (hg : ∀ i, Monotone (g i))
    {N : κ → ℕ} (hgN : ∀ i, g i (N i) ≤ T) {τ : κ → Ω → WithTop ι}
    (hτ : ∀ i, IsStoppingTime ℱ (τ i)) (hτ_top : ∀ i, ∀ᵐ ω ∂μ, τ i ω ≠ ⊤) :
    UniformIntegrable (fun i ↦ stoppedValue (gridPredictablePart X ℱ μ (g i) (N i)) (τ i)) 1 μ := by
  refine (hD.uniformIntegrable_predictablePart hX T hg hgN).ae_mono
    (fun i ↦ ((hτ i).integrable_stoppedValue_gridPredictablePart (hτ_top i)).aestronglyMeasurable)
    fun i ↦ ?_
  filter_upwards [hX.gridPredictablePart_nonneg (hg i) (N i),
    hX.gridPredictablePart_le_predictablePart (hg i) (N i)] with ω h0 hle
  rw [stoppedValue, eNorm_le_iff_norm_le, Real.norm_eq_abs, Real.norm_eq_abs]
  exact abs_le_abs_of_nonneg (h0 _) (hle _)

end TauCeti

/-! ### Limits of expectations at stopping times along refining grids -/

namespace TauCeti.IsClassDL

variable {Ω ι E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [LinearOrder ι] [Nonempty ι] [TopologicalSpace ι] [OrderTopology ι]
  {X : ι → Ω → E} {ℱ : Filtration ι mΩ} {g : ℕ → ℕ → ι} {N : ℕ → ℕ} {r T : ι}
  {τ : Ω → WithTop ι}

/-- **Expectations of the compensators along refining grids.** Let `X` be of class DL with almost
surely right-continuous paths, and let the grids `g m 0, …, g m (N m)` go from `r` to `T` and
eventually meet every interval `[s, t)` with `r ≤ s < t ≤ T`. At a stopping time `τ` with values in
`[r, T]`, the expectations of the compensators of `X` along these grids converge to
`E[X_τ] - E[X_r]`.

The condition on the grids holds if they eventually contain each point of a dense set of times
which contains the points of `[r, T)` isolated on the right. -/
theorem tendsto_integral_stoppedValue_gridPredictablePart (hD : IsClassDL X ℱ μ)
    (hX : ∀ᵐ ω ∂μ, IsRightContinuous (X · ω)) (hg : ∀ m, Monotone (g m))
    (hg0 : ∀ m, g m 0 = r) (hgN : ∀ m, g m (N m) = T)
    (hgrid : ∀ s t, r ≤ s → s < t → t ≤ T → ∀ᶠ m in atTop, ∃ k, g m k ∈ Set.Ico s t)
    (hτ : IsStoppingTime ℱ τ) (hrτ : ∀ ω, r ≤ τ ω) (hτT : ∀ ω, τ ω ≤ T) :
    Tendsto (fun m ↦ ∫ ω, stoppedValue (gridPredictablePart X ℱ μ (g m) (N m)) τ ω ∂μ) atTop
      (𝓝 (∫ ω, stoppedValue X τ ω ∂μ - ∫ ω, X r ω ∂μ)) := by
  have hτ_top (ω : Ω) : τ ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top (hτT ω)
  -- `ρ m` is the first time of the `m`-th grid which is at least `τ`
  let ρ (m : ℕ) : BoundedStoppingTime ℱ T :=
    .ofComp (hg m) (hgN m).le (hτ.count_comp (hg m) (N m)) fun ω ↦
      WithTop.coe_le_coe.2 (Nat.count_le _)
  have hρ (m : ℕ) : (ρ m).val = fun ω ↦
      (g m (Nat.count (fun k ↦ (g m k : WithTop ι) < τ ω) (N m)) : WithTop ι) := by
    simp only [ρ, BoundedStoppingTime.val_ofComp, Nat.cast_withTop, WithTop.map_coe]
  have hmono (m : ℕ) : Monotone fun k ↦ (g m k : WithTop ι) := WithTop.coe_mono.comp (hg m)
  have hlim (ω : Ω) : Tendsto (fun m ↦ (ρ m).val ω) atTop (𝓝 (τ ω)) := by
    simp only [hρ]
    refine tendsto_apply_count hmono (fun m ↦ congrArg _ (hgN m)) (hτT ω) fun b hb hbT ↦ ?_
    obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 (hτ_top ω)
    obtain ⟨b, rfl⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top WithTop.coe_ne_top hbT)
    have hrs := hrτ ω
    rw [← hs] at hb hrs ⊢
    simpa using hgrid s b (by simpa using hrs) (by simpa using hb) (by simpa using hbT)
  have hle (m : ℕ) (ω : Ω) : τ ω ≤ (ρ m).val ω := by
    rw [hρ]
    exact (hmono m).le_apply_count ((hτT ω).trans (congrArg _ (hgN m)).ge)
  have hexp := tendsto_integral_of_L1' _
    (.of_forall fun m ↦ hD.integrable_stoppedValue (ρ m).property.1 (ρ m).property.2)
    (hD.tendsto_eLpNorm_stoppedValue hX (fun m ↦ (ρ m).property.1) (fun m ↦ (ρ m).property.2)
      (.of_forall hlim) (.of_forall fun ω ↦ .of_forall fun m ↦ hle m ω))
  refine (hexp.sub_const (∫ ω, X r ω ∂μ)).congr fun m ↦ ?_
  rw [(hg m).integral_stoppedValue_gridPredictablePart (fun k ↦ hD.integrable _) hτ
    (.of_forall hτ_top), hg0 m, BoundedStoppingTime.stoppedValue_ofComp]
  simp only [stoppedValue, Nat.cast_withTop, WithTop.untopA, WithTop.untopD_coe]

/-- **Expectations of forward convex combinations of the compensators along refining grids.** In the
setting of `TauCeti.IsClassDL.tendsto_integral_stoppedValue_gridPredictablePart`, the expectations
at `τ` of convex combinations of the compensators whose `n`-th weights vanish below `n` also
converge to `E[X_τ] - E[X_r]`. -/
theorem tendsto_integral_stoppedValue_sum_smul_gridPredictablePart
    (hD : IsClassDL X ℱ μ) (hX : ∀ᵐ ω ∂μ, IsRightContinuous (X · ω)) (hg : ∀ m, Monotone (g m))
    (hg0 : ∀ m, g m 0 = r) (hgN : ∀ m, g m (N m) = T)
    (hgrid : ∀ s t, r ≤ s → s < t → t ≤ T → ∀ᶠ m in atTop, ∃ k, g m k ∈ Set.Ico s t)
    {η : ℕ → Convexity.StdSimplex ℝ ℕ} (hη : ∀ n, ∀ m < n, (η n).weights m = 0)
    (hτ : IsStoppingTime ℱ τ) (hrτ : ∀ ω, r ≤ τ ω) (hτT : ∀ ω, τ ω ≤ T) :
    Tendsto (fun n ↦ ∫ ω, stoppedValue ((η n).weights.sum fun m c ↦
        c • gridPredictablePart X ℱ μ (g m) (N m)) τ ω ∂μ) atTop
      (𝓝 (∫ ω, stoppedValue X τ ω ∂μ - ∫ ω, X r ω ∂μ)) := by
  refine ((hD.tendsto_integral_stoppedValue_gridPredictablePart hX hg hg0 hgN hgrid hτ hrτ
    hτT).sum_weights_smul_of_forall_lt_eq_zero hη).congr fun n ↦ ?_
  have hint (m : ℕ) :
      Integrable (fun ω ↦ stoppedValue (gridPredictablePart X ℱ μ (g m) (N m)) τ ω) μ :=
    hτ.integrable_stoppedValue_gridPredictablePart
      (.of_forall fun ω ↦ ne_top_of_le_ne_top WithTop.coe_ne_top (hτT ω))
  simp only [stoppedValue] at hint
  simp only [Finsupp.sum, stoppedValue, Finset.sum_apply, Pi.smul_apply]
  simp only [integral_finsetSum _ fun m _ ↦ (hint m).fun_smul _, integral_smul]

/-- In the setting of `TauCeti.IsClassDL.tendsto_integral_stoppedValue_gridPredictablePart`, let `M`
be a martingale with almost surely right-continuous paths and `E[M_r] = E[X_r]`. Then the
expectations at `τ` of convex combinations of the compensators whose `n`-th weights vanish below `n`
converge to that of `X - M`. In the Doob–Meyer decomposition `X = M + A`, this says that the
expectations of the approximating compensators at `τ` converge to `E[A_τ]`. -/
theorem tendsto_integral_stoppedValue_sum_smul_gridPredictablePart_sub
    [SecondCountableTopology ι] (hD : IsClassDL X ℱ μ)
    (hX : ∀ᵐ ω ∂μ, IsRightContinuous (X · ω)) {M : ι → Ω → E} (hM : Martingale M ℱ μ)
    (hMcont : ∀ᵐ ω ∂μ, IsRightContinuous (M · ω)) (hMr : ∫ ω, M r ω ∂μ = ∫ ω, X r ω ∂μ)
    (hg : ∀ m, Monotone (g m)) (hg0 : ∀ m, g m 0 = r) (hgN : ∀ m, g m (N m) = T)
    (hgrid : ∀ s t, r ≤ s → s < t → t ≤ T → ∀ᶠ m in atTop, ∃ k, g m k ∈ Set.Ico s t)
    {η : ℕ → Convexity.StdSimplex ℝ ℕ} (hη : ∀ n, ∀ m < n, (η n).weights m = 0)
    (hτ : IsStoppingTime ℱ τ) (hrτ : ∀ ω, r ≤ τ ω) (hτT : ∀ ω, τ ω ≤ T) :
    Tendsto (fun n ↦ ∫ ω, stoppedValue ((η n).weights.sum fun m c ↦
        c • gridPredictablePart X ℱ μ (g m) (N m)) τ ω ∂μ) atTop
      (𝓝 (∫ ω, stoppedValue (X - M) τ ω ∂μ)) := by
  have hrT : r ≤ T := (hg0 0).ge.trans ((hg 0 (Nat.zero_le _)).trans (hgN 0).le)
  have hMτ : ∫ ω, stoppedValue M τ ω ∂μ = ∫ ω, X r ω ∂μ := by
    have h₁ := hM.setIntegral_stoppedValue_eq hMcont hτ hτT .univ
    have h₂ := hM.setIntegral_eq hrT .univ
    simp only [setIntegral_univ] at h₁ h₂
    rw [h₁, ← h₂, hMr]
  have h := hD.tendsto_integral_stoppedValue_sum_smul_gridPredictablePart hX hg hg0 hgN
    hgrid hη hτ hrτ hτT
  rw [← hMτ, ← integral_sub (hD.integrable_stoppedValue hτ hτT)
    (hM.integrable_stoppedValue hMcont hτ hτT)] at h
  simpa only [stoppedValue, Pi.sub_apply] using h

end TauCeti.IsClassDL

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Martingale.Centering
public import Mathlib.Probability.Process.Predictable
public import TauCeti.Probability.Martingale.ClassD
import TauCeti.Data.Nat.Count
import TauCeti.MeasureTheory.Function.UniformIntegrable
import TauCeti.Probability.Martingale.DoobMeyer.Discrete
import TauCeti.Probability.Martingale.DoobMeyer.UniformIntegrable
import TauCeti.Probability.Process.Predictable.Basic

/-!
# The Doob compensator along a grid as a process on the whole time set

Let `X` be a process indexed by a linear order `ι` and `g 0 ≤ g 1 ≤ ⋯ ≤ g N` a finite grid of times.
The process `X ∘ g` sampled along the grid has a Doob decomposition `X (g k) = M k + A k` for the
sampled filtration, where `A` is Mathlib's `MeasureTheory.predictablePart`. The increment
`A (k + 1) - A k = E[X (g (k + 1)) - X (g k) | ℱ (g k)]` is known at time `g k`. This file extends
`A` to a process on `ι` which charges that increment immediately after `g k`:

`gridPredictablePart X ℱ μ g N t = ∑ k < N, 1_{g k < t} E[X (g (k + 1)) - X (g k) | ℱ (g k)]`.

It is equal to `A (k + 1)` on `(g k, g (k + 1)]`, to `A k` at `g k`, and to `A N` after `g N`. It is
predictable, and nondecreasing when `X` is a submartingale. In the construction of the Doob–Meyer
decomposition of a submartingale of class D, the predictable increasing process is a limit of convex
combinations of these processes along finer and finer grids.

## Main statements

* `TauCeti.gridPredictablePart_eq_predictablePart_count`: the value at `t` is `A j`, where `j` is
  the number of grid times before `g N` which are strictly before `t`. The special cases are
  `TauCeti.gridPredictablePart_of_mem_Ioc`, `TauCeti.gridPredictablePart_apply_grid` and
  `TauCeti.gridPredictablePart_eq_predictablePart_of_le`.
* `TauCeti.stronglyAdapted_gridPredictablePart` and
  `TauCeti.isStronglyPredictable_gridPredictablePart`: the extension is adapted and predictable.
* `MeasureTheory.Submartingale.monotone_gridPredictablePart`: for a submartingale, almost every path
  is nondecreasing.
* `TauCeti.gridPredictablePart_ae_eq_sub_condExp_martingalePart`: at a grid time `s`, the extension
  is `X s - E[M N | ℱ s]`.
* `TauCeti.integral_stoppedValue_gridPredictablePart`: at a finite stopping time, the extension has
  the expectation of `X` at the next grid time minus that of `X (g 0)`.
* `TauCeti.IsClassDL.uniformIntegrable_stoppedValue_gridPredictablePart`: for a submartingale of
  class DL, the values of the extensions at finite stopping times are uniformly integrable, jointly
  in the stopping time and in the grid before a fixed horizon.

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
`stoppedValue_predictableSeqStep_ceil_mesh` and `integral_stoppedValue_predictableSeqStep`.
There the grids are the meshes of a dense set of times; here they are arbitrary.
-/

public section

open Filter Finset MeasureTheory Set
open scoped ENNReal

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

/-- The compensator along a grid vanishes up to the first grid time. -/
theorem gridPredictablePart_eq_zero_of_le (hg : Monotone g) {t : ι} (ht : t ≤ g 0) :
    gridPredictablePart X ℱ μ g N t = 0 := by
  ext ω
  exact Finset.sum_eq_zero fun k _ ↦
    indicator_of_notMem (fun h ↦ (h.trans_le (ht.trans (hg k.zero_le))).false) _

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

section LinearOrder

variable [LinearOrder ι] {X : ι → Ω → E} {ℱ : Filtration ι mΩ} {g : ℕ → ι} {N : ℕ}

/-- The value at `t` of the compensator along a grid is the discrete compensator at the number of
grid times before `g N` which are strictly before `t`. -/
theorem gridPredictablePart_eq_predictablePart_count (hg : Monotone g) (t : ι) :
    gridPredictablePart X ℱ μ g N t =
      predictablePart (fun k ↦ X (g k)) (ℱ.comp hg) μ (Nat.count (g · < t) N) := by
  ext ω
  have hp : Antitone (g · < t) := fun _ _ hkl h ↦ (hg hkl).trans_lt h
  have hrange : range (Nat.count (g · < t) N) = {k ∈ range N | g k < t} := by
    ext k
    simp [Nat.lt_count_iff_of_antitone hp]
  simp [gridPredictablePart_apply, predictablePart, hrange, Finset.sum_filter, indicator_apply]

/-- The compensator along a grid is equal on `(g j, g (j + 1)]` to the discrete compensator at
`j + 1`. -/
theorem gridPredictablePart_of_mem_Ioc (hg : Monotone g) {j : ℕ} (hj : j < N) {t : ι}
    (ht : t ∈ Set.Ioc (g j) (g (j + 1))) :
    gridPredictablePart X ℱ μ g N t =
      predictablePart (fun k ↦ X (g k)) (ℱ.comp hg) μ (j + 1) := by
  have hp : Antitone (g · < t) := fun _ _ hkl h ↦ (hg hkl).trans_lt h
  rw [gridPredictablePart_eq_predictablePart_count hg]
  congr 1
  refine le_antisymm (not_lt.1 fun h ↦ ?_) ((Nat.lt_count_iff_of_antitone hp).2 ⟨hj, ht.1⟩)
  exact ((Nat.lt_count_iff_of_antitone hp).1 h).2.not_ge ht.2

/-- If no grid time `g k` with `j ≤ k < N` is strictly before `t ≥ g j`, then the compensator along
the grid at `t` is the discrete compensator at `j`. -/
private theorem gridPredictablePart_eq_predictablePart_of_forall_le (hg : Monotone g) {j : ℕ}
    (hj : j ≤ N) {t : ι} (ht : g j ≤ t) (h : ∀ k, j ≤ k → k < N → t ≤ g k) :
    gridPredictablePart X ℱ μ g N t = predictablePart (fun k ↦ X (g k)) (ℱ.comp hg) μ j := by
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
    have hk1 : g (k + 1) = g k :=
      le_antisymm ((hg hkj).trans (ht.trans (not_lt.1 hkt))) (hg k.le_succ)
    simp [hkt, hk1]

/-- The compensator along a grid is equal at a grid time `g j` to the discrete compensator
at `j`. -/
theorem gridPredictablePart_apply_grid (hg : Monotone g) {j : ℕ} (hj : j ≤ N) :
    gridPredictablePart X ℱ μ g N (g j) =
      predictablePart (fun k ↦ X (g k)) (ℱ.comp hg) μ j :=
  gridPredictablePart_eq_predictablePart_of_forall_le hg hj le_rfl fun _ hk _ ↦ hg hk

/-- The compensator along a grid is constant after the last grid time, equal to the last value of
the discrete compensator. -/
theorem gridPredictablePart_eq_predictablePart_of_le (hg : Monotone g) {t : ι} (ht : g N ≤ t) :
    gridPredictablePart X ℱ μ g N t = predictablePart (fun k ↦ X (g k)) (ℱ.comp hg) μ N :=
  gridPredictablePart_eq_predictablePart_of_forall_le hg le_rfl ht
    fun _ hk hk' ↦ absurd hk' hk.not_gt

/-- At a grid time `g j`, the compensator along the grid is `X (g j)` minus the conditional
expectation of the last value of the discrete martingale part. -/
theorem gridPredictablePart_ae_eq_sub_condExp_martingalePart [CompleteSpace E]
    [SigmaFiniteFiltration μ ℱ] (hX : StronglyAdapted ℱ X) (hint : ∀ k, Integrable (X (g k)) μ)
    (hg : Monotone g) {j : ℕ} (hj : j ≤ N) :
    gridPredictablePart X ℱ μ g N (g j) =ᵐ[μ]
      X (g j) - μ[martingalePart (fun k ↦ X (g k)) (ℱ.comp hg) μ N | ℱ (g j)] := by
  have h := (martingale_martingalePart (μ := μ) (hX.comp hg) hint).condExp_ae_eq hj
  rw [Filtration.comp_apply] at h
  rw [gridPredictablePart_apply_grid hg hj, predictablePart_eq_sub]
  exact .sub .rfl h.symm

section StoppingTime

variable [Nonempty ι] {τ : Ω → WithTop ι}

/-- At a finite random time `τ`, the compensator along a grid is the discrete compensator at the
number of grid times before `g N` which are strictly before `τ`. -/
theorem stoppedValue_gridPredictablePart (hg : Monotone g) (hτ : ∀ ω, τ ω ≠ ⊤) :
    stoppedValue (gridPredictablePart X ℱ μ g N) τ =
      stoppedValue (predictablePart (fun k ↦ X (g k)) (ℱ.comp hg) μ)
        fun ω ↦ (Nat.count (fun k ↦ (g k : WithTop ι) < τ ω) N : WithTop ℕ) := by
  ext ω
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 (hτ ω)
  simp only [stoppedValue, ← ht, gridPredictablePart_eq_predictablePart_count hg, Nat.cast_withTop,
    WithTop.untopA, WithTop.untopD_coe, WithTop.coe_lt_coe]

/-- The compensator along a grid is integrable at every finite stopping time. -/
theorem integrable_stoppedValue_gridPredictablePart [CompleteSpace E] (hg : Monotone g)
    (hτ : IsStoppingTime ℱ τ) (hτ_top : ∀ ω, τ ω ≠ ⊤) :
    Integrable (stoppedValue (gridPredictablePart X ℱ μ g N) τ) μ := by
  rw [stoppedValue_gridPredictablePart hg hτ_top]
  exact integrable_stoppedValue ℕ (hτ.count_comp hg N)
    (fun _ ↦ integrable_finsetSum' _ fun _ _ ↦ integrable_condExp)
    fun ω ↦ WithTop.coe_le_coe.2 (Nat.count_le _)

/-- **Optional sampling for the compensator along a grid.** At a finite stopping time `τ`, the
expectation of the compensator is that of `X` at the next grid time (the first grid time at or after
`τ`, or `g N` if there is none) minus that of `X (g 0)`. -/
theorem integral_stoppedValue_gridPredictablePart [CompleteSpace E] [SigmaFiniteFiltration μ ℱ]
    (hX : StronglyAdapted ℱ X) (hint : ∀ k, Integrable (X (g k)) μ) (hg : Monotone g)
    (hτ : IsStoppingTime ℱ τ) (hτ_top : ∀ ω, τ ω ≠ ⊤) :
    ∫ ω, stoppedValue (gridPredictablePart X ℱ μ g N) τ ω ∂μ =
      ∫ ω, X (g (Nat.count (fun k ↦ (g k : WithTop ι) < τ ω) N)) ω ∂μ - ∫ ω, X (g 0) ω ∂μ := by
  have hσ := hτ.count_comp hg N
  have hσN (ω : Ω) : (Nat.count (fun k ↦ (g k : WithTop ι) < τ ω) N : WithTop ℕ) ≤ N :=
    WithTop.coe_le_coe.2 (Nat.count_le _)
  have h := setIntegral_predictablePart_sub_stoppedValue (hX.comp hg) hint hσ hσN .univ
  rw [setIntegral_univ, setIntegral_univ,
    integral_sub (integrable_predictablePart hint N)
      (integrable_stoppedValue ℕ hσ (integrable_predictablePart hint) hσN),
    integral_sub (hint N) (integrable_stoppedValue ℕ hσ hint hσN),
    integral_predictablePart hint] at h
  rw [sub_sub, sub_right_inj] at h
  rw [stoppedValue_gridPredictablePart hg hτ_top]
  exact eq_sub_of_add_eq' h

end StoppingTime

end LinearOrder

end TauCeti

namespace MeasureTheory.Submartingale

open TauCeti

variable {Ω ι E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [Preorder ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [PartialOrder E]
  [IsOrderedAddMonoid E] {X : ι → Ω → E} {ℱ : Filtration ι mΩ} {g : ℕ → ι}

/-- The conditional increments of a submartingale along a grid are nonnegative. -/
private theorem ae_forall_condExp_sub_nonneg (hX : Submartingale X ℱ μ) (hg : Monotone g) :
    ∀ᵐ ω ∂μ, ∀ k, 0 ≤ μ[X (g (k + 1)) - X (g k) | ℱ (g k)] ω :=
  ae_all_iff.2 fun k ↦ hX.condExp_sub_nonneg (hg k.le_succ)

/-- For a submartingale, almost every path of the compensator along a grid is nondecreasing. -/
theorem monotone_gridPredictablePart (hX : Submartingale X ℱ μ) (hg : Monotone g) (N : ℕ) :
    ∀ᵐ ω ∂μ, Monotone (gridPredictablePart X ℱ μ g N · ω) := by
  filter_upwards [hX.ae_forall_condExp_sub_nonneg hg] with ω hω s t hst
  refine Finset.sum_le_sum fun k _ ↦ ?_
  by_cases hk : g k < s
  · simp [hk, hk.trans_le hst]
  · exact (indicator_of_notMem hk _).trans_le (indicator_nonneg (fun _ _ ↦ hω k) t)

/-- For a submartingale, almost every path of the compensator along a grid is nonnegative. -/
theorem gridPredictablePart_nonneg (hX : Submartingale X ℱ μ) (hg : Monotone g) (N : ℕ) :
    ∀ᵐ ω ∂μ, ∀ t, 0 ≤ gridPredictablePart X ℱ μ g N t ω := by
  filter_upwards [hX.ae_forall_condExp_sub_nonneg hg] with ω hω t
  exact Finset.sum_nonneg fun k _ ↦ indicator_nonneg (fun _ _ ↦ hω k) t

/-- For a submartingale, almost every path of the compensator along a grid is bounded by the last
value of the discrete compensator. -/
theorem gridPredictablePart_le_predictablePart (hX : Submartingale X ℱ μ) (hg : Monotone g)
    (N : ℕ) :
    ∀ᵐ ω ∂μ, ∀ t, gridPredictablePart X ℱ μ g N t ω ≤
      predictablePart (fun k ↦ X (g k)) (ℱ.comp hg) μ N ω := by
  filter_upwards [hX.ae_forall_condExp_sub_nonneg hg] with ω hω t
  simp only [gridPredictablePart_apply, predictablePart, Finset.sum_apply, Filtration.comp_apply]
  exact Finset.sum_le_sum fun k _ ↦ indicator_le_self' (fun _ _ ↦ hω k) t

end MeasureTheory.Submartingale

namespace TauCeti

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
  [LinearOrder ι] [Nonempty ι] {X : ι → Ω → ℝ} {ℱ : Filtration ι mΩ}

/-- **Uniform integrability of the compensators along grids.** For a submartingale of class DL, the
values at finite stopping times of its compensators along grids which end before a fixed time `T`
are uniformly integrable, jointly in the grid and in the stopping time. -/
theorem IsClassDL.uniformIntegrable_stoppedValue_gridPredictablePart (hD : IsClassDL X ℱ μ)
    (hX : Submartingale X ℱ μ) {T : ι} {κ : Type*} {g : κ → ℕ → ι} (hg : ∀ i, Monotone (g i))
    {N : κ → ℕ} (hgN : ∀ i, g i (N i) ≤ T) {τ : κ → Ω → WithTop ι}
    (hτ : ∀ i, IsStoppingTime ℱ (τ i)) (hτ_top : ∀ i ω, τ i ω ≠ ⊤) :
    UniformIntegrable (fun i ↦ stoppedValue (gridPredictablePart X ℱ μ (g i) (N i)) (τ i)) 1 μ := by
  refine (hD.uniformIntegrable_predictablePart hX T hg hgN).ae_mono
    (fun i ↦ (integrable_stoppedValue_gridPredictablePart (hg i) (hτ i)
      (hτ_top i)).aestronglyMeasurable) fun i ↦ ?_
  filter_upwards [hX.gridPredictablePart_nonneg (hg i) (N i),
    hX.gridPredictablePart_le_predictablePart (hg i) (N i)] with ω h0 hle
  exact eNorm_le_iff_norm_le.2 (abs_le_abs_of_nonneg (h0 _) (hle _))

end TauCeti

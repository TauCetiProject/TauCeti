/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.Process.Stopping
public import Mathlib.Topology.Order.Cadlag
public import TauCeti.Probability.Process.Filtration.Comp
public import TauCeti.Probability.Process.IntegrableSup
import Mathlib.Topology.Metrizable.Urysohn
import TauCeti.MeasureTheory.Function.ConditionalExpectation.UniformIntegrable
import TauCeti.MeasureTheory.Function.UniformIntegrable
import TauCeti.Probability.Martingale.CountableStopping
import TauCeti.Probability.Martingale.CountableStopping.Submartingale
import TauCeti.Probability.Process.IntegrableSup.Localization
import TauCeti.Probability.Process.LocalProperty
import TauCeti.Probability.Process.StoppedValue.Basic
import TauCeti.Probability.Process.StoppingApproximation
import TauCeti.Probability.Process.SupremumProcess

/-!
# Processes of class D and class DL

A process `X` is of class D when its values `X_τ` at bounded stopping times `τ` form a uniformly
integrable family, and of class DL when, for every horizon `T`, its values at stopping times
`τ ≤ T` do. Class D implies class DL. On a filtration satisfying the usual conditions, class DL is
the hypothesis under which a right-continuous submartingale has a Doob–Meyer decomposition, and
the compactness step of that construction uses it in the form that values at stopping times
bounded by one horizon are uniformly integrable.

Stopping times take values in `WithTop ι`; only bounded ones are used, so the junk value of
`MeasureTheory.stoppedValue` at an infinite time never enters. Class D is defined here over
bounded stopping times, for every time domain; Karatzas and Shreve use all almost surely finite
stopping times on `[0, ∞)`. When the time domain has a countable cofinal sequence, all finite
stopping times give the same class (`TauCeti.isClassD_iff_uniformIntegrable_finite`).

* `TauCeti.BoundedStoppingTime`: stopping times bounded by a horizon `T`, the index set of the
  class DL family, with deterministic times `TauCeti.BoundedStoppingTime.const`, at which a
  process stops at its value there (`TauCeti.BoundedStoppingTime.stoppedValue_const`).
* `TauCeti.BoundedStoppingTime.ofComp`: a stopping time `σ ≤ N` of a filtration sampled along a
  monotone grid `g` with `g N ≤ T`, read through `g`, as a stopping time bounded by `T`. Stopping
  a process there gives the sampled process stopped at `σ`
  (`TauCeti.BoundedStoppingTime.stoppedValue_ofComp`).
* `TauCeti.FiniteHorizonStoppingTime`: stopping times bounded by some horizon, the index set of
  the class D family, with the inclusion
  `TauCeti.BoundedStoppingTime.toFiniteHorizonStoppingTime`.
* `TauCeti.IsClassD`, `TauCeti.IsClassDL`: the two classes, with the characterizations
  `TauCeti.isClassD_iff` and `TauCeti.isClassDL_iff` and the eliminations
  `TauCeti.IsClassD.uniformIntegrable`, `TauCeti.IsClassDL.uniformIntegrable` and
  `TauCeti.IsClassDL.integrable_stoppedValue`.
* `TauCeti.IsClassD.isClassDL`: class D implies class DL. The converse holds on a time domain with
  a greatest element (`TauCeti.IsClassDL.isClassD`).
* `TauCeti.IsClassD.add`, `TauCeti.IsClassD.neg`, `TauCeti.IsClassD.sub`,
  `TauCeti.IsClassD.const_smul`, and the same for class DL: the two classes are closed under sums,
  negatives, differences and scalar multiples. For progressive processes they pass to processes with
  smaller norm (`TauCeti.IsClassD.mono_eNorm`) and depend only on the norm
  (`TauCeti.isClassD_iff_norm`, `TauCeti.isClassDL_iff_norm`).
* `MeasureTheory.Filtration.isStable_isClassD`, `MeasureTheory.Filtration.isStable_isClassDL`: the
  two classes are stable under stopping. Stopping a process of class DL at a bounded stopping time
  gives a process of class D (`TauCeti.IsClassDL.isClassD_stoppedProcess`), so that, if `atTop` is
  countably generated on the time index, the two classes agree locally
  (`TauCeti.locally_isClassD_iff_locally_isClassDL`), also jointly with a property preserved by
  stopping at deterministic times, without killing at `⊥`
  (`TauCeti.locally_and_isClassD_iff_locally_and_isClassDL`).
* `TauCeti.HasIntegrableSup.isClassDL`, `TauCeti.HasLocallyIntegrableSup.locally_isClassDL`: a
  progressive process with integrable supremum is of class DL, and a locally progressive process
  with locally integrable supremum is locally of class DL.
* `TauCeti.IsClassDL.ae_biSup_eNorm_lt_top`: on a second-countable linear order with its order
  topology, almost every path of a strongly adapted process of class DL with almost surely
  right-continuous paths has a finite running supremum.
* `TauCeti.IsClassDL.hasLocallyIntegrableSup`,
  `ProbabilityTheory.Locally.hasLocallyIntegrableSup_of_isClassDL`: conversely, a strongly adapted
  process with right-continuous paths which is of class DL, or a process which is locally such a
  process, has locally integrable supremum, on a time index which is a conditionally complete linear
  order with a least element, a second-countable order topology and a σ-algebra containing the open
  sets, for a measure σ-finite on the initial σ-algebra.
* `MeasureTheory.IsStronglyProgressive.isClassD_of_lintegral_iSup_eNorm_lt_top`: if the time index
  is a second-countable linear order with its order topology and Borel σ-algebra, a strongly
  progressive process is of class D if the supremum over all times of its extended norm has finite
  lower integral. This supremum need not be measurable.
* `TauCeti.IsClassDL.tendsto_eLpNorm_stoppedValue`: the values of a process of class DL with
  almost surely right-continuous paths, at stopping times bounded by `T` which tend to `τ` and are
  eventually above it, converge in `L¹` to its value at `τ`.
* `TauCeti.isClassD_of_uniformIntegrable_countable_range`,
  `TauCeti.isClassDL_of_uniformIntegrable_countable_range`, and
  `TauCeti.uniformIntegrable_stoppedValue_of_countable_range` for one horizon: for a process
  indexed by a second-countable linear order, with almost surely right-continuous paths, the
  stopping times with countable range are enough to test either class.

For a time index which is a second-countable linear order with its order topology, and a σ-finite
filtration:

* `MeasureTheory.Martingale.isClassDL_of_ae_isRightContinuous`: a martingale with values in a Banach
  space and almost surely right-continuous paths is of class DL. It is of class D if and only if it
  is uniformly integrable (`MeasureTheory.Martingale.isClassD_iff_uniformIntegrable`).
* `MeasureTheory.Submartingale.isClassDL_of_ae_isRightContinuous`: a submartingale with values in a
  Banach lattice and almost surely right-continuous paths is of class DL if, up to each horizon, it
  is bounded below by an integrable function. If one integrable function bounds it below at all
  times, it is of class D if and only if it is uniformly integrable
  (`MeasureTheory.Submartingale.isClassD_iff_uniformIntegrable`). Both apply to nonnegative
  submartingales.
* `TauCeti.isClassD_of_ae_eq_condExp`: a process with almost surely right-continuous paths of the
  form `M_t = E[ξ | ℱ_t]` almost surely, for an integrable `ξ`, is of class D.

## References

* I. Karatzas, S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Springer, 1991, §1.4, Definition 1.4.8.

## Provenance

The sections on algebraic operations, stopping, integrable suprema and localization are adapted from
brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2025 Rémy Degenne: file
`BrownianMotion/StochasticIntegral/ClassD.lean` by Rémy Degenne, with code by nick-kuhn, Yongxi Lin,
Etienne Marion, WojciechCzernous, The-Anh Vu-Le and Kexing Ying.

`TauCeti.IsClassDL.hasLocallyIntegrableSup` and
`ProbabilityTheory.Locally.hasLocallyIntegrableSup_of_isClassDL` follow the declarations
`ProbabilityTheory.ClassDL.hasLocallyIntegrableSup` and
`ProbabilityTheory.hasLocallyIntegrableSup_of_locally_classDL` of the same file. There the measure
is finite and the filtration satisfies the usual conditions.

The statements of the criteria for martingales and submartingales follow the same file, declarations
`MeasureTheory.Martingale.classDL`, `MeasureTheory.Martingale.classD_iff_uniformIntegrable`,
`MeasureTheory.Submartingale.classDL` and
`MeasureTheory.Submartingale.classD_iff_uniformIntegrable`. There the measure is finite, the paths
are all right-continuous, the submartingales are nonnegative, and optional sampling is applied at
every bounded stopping time. Here the filtration is σ-finite, the paths are almost surely
right-continuous, the submartingales are bounded below by integrable functions, and the proofs
reduce to stopping times with countable range.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace TauCeti

variable {Ω ι E : Type*} {mΩ : MeasurableSpace Ω} [Preorder ι] [Nonempty ι]
  [NormedAddCommGroup E] {X Y : ι → Ω → E} {ℱ : Filtration ι mΩ} {μ : Measure Ω}

/-- Stopping times bounded by `T`, the index set of the class DL family at horizon `T`. -/
abbrev BoundedStoppingTime (ℱ : Filtration ι mΩ) (T : ι) :=
  {τ : Ω → WithTop ι // IsStoppingTime ℱ τ ∧ ∀ ω, τ ω ≤ T}

/-- A deterministic time bounded by `T`, as a stopping time bounded by `T`. -/
def BoundedStoppingTime.const {T t : ι} (ht : t ≤ T) : BoundedStoppingTime ℱ T :=
  ⟨fun _ ↦ t, isStoppingTime_const ℱ t, fun _ ↦ WithTop.coe_le_coe.2 ht⟩

omit [Nonempty ι] in
/-- The stopping time underlying a deterministic time `t` is constantly `t`. -/
@[simp]
theorem BoundedStoppingTime.val_const {T t : ι} (ht : t ≤ T) :
    (BoundedStoppingTime.const (ℱ := ℱ) ht).val = fun _ : Ω ↦ (t : WithTop ι) :=
  (rfl)

omit [NormedAddCommGroup E] in
/-- Stopping a process at a deterministic time `t ≤ T` gives its value at `t`. -/
theorem BoundedStoppingTime.stoppedValue_const {T t : ι} (ht : t ≤ T) :
    stoppedValue X (BoundedStoppingTime.const (ℱ := ℱ) ht).val = X t := by
  rw [val_const, MeasureTheory.stoppedValue_const]

omit [Nonempty ι] in
/-- A stopping time `σ ≤ N` of the filtration sampled along a monotone grid `g` with `g N ≤ T`,
read through `g`, as a stopping time bounded by `T`. -/
def BoundedStoppingTime.ofComp {T : ι} {g : ℕ → ι} (hg : Monotone g) {N : ℕ} (hgN : g N ≤ T)
    {σ : Ω → WithTop ℕ} (hσ : IsStoppingTime (ℱ.comp hg) σ) (hσN : ∀ ω, σ ω ≤ N) :
    BoundedStoppingTime ℱ T :=
  ⟨fun ω ↦ (σ ω).map g, hσ.map hg, fun ω ↦ by
    obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top WithTop.coe_ne_top (hσN ω))
    have hkN : k ≤ N := by simpa [← hk] using hσN ω
    simpa [← hk] using (hg hkN).trans hgN⟩

omit [Nonempty ι] in
/-- The stopping time underlying `BoundedStoppingTime.ofComp` is the grid stopping time read
through the grid. -/
@[simp]
theorem BoundedStoppingTime.val_ofComp {T : ι} {g : ℕ → ι} (hg : Monotone g) {N : ℕ}
    (hgN : g N ≤ T) {σ : Ω → WithTop ℕ} (hσ : IsStoppingTime (ℱ.comp hg) σ)
    (hσN : ∀ ω, σ ω ≤ N) :
    (BoundedStoppingTime.ofComp hg hgN hσ hσN).val = fun ω ↦ (σ ω).map g :=
  (rfl)

omit [NormedAddCommGroup E] in
/-- Stopping a process at `BoundedStoppingTime.ofComp` is stopping the process sampled along the
grid at the grid stopping time. -/
theorem BoundedStoppingTime.stoppedValue_ofComp {T : ι} {g : ℕ → ι} (hg : Monotone g) {N : ℕ}
    (hgN : g N ≤ T) {σ : Ω → WithTop ℕ} (hσ : IsStoppingTime (ℱ.comp hg) σ)
    (hσN : ∀ ω, σ ω ≤ N) :
    stoppedValue X (BoundedStoppingTime.ofComp hg hgN hσ hσN).val =
      stoppedValue (fun k ↦ X (g k)) σ := by
  funext ω
  rw [val_ofComp]
  exact (stoppedValue_comp_of_ne_top (ne_top_of_le_ne_top WithTop.coe_ne_top (hσN ω))).symm

/-- Stopping times bounded by some horizon, the index set of the class D family. -/
abbrev FiniteHorizonStoppingTime (ℱ : Filtration ι mΩ) :=
  {τ : Ω → WithTop ι // IsStoppingTime ℱ τ ∧ ∃ T : ι, ∀ ω, τ ω ≤ T}

/-- A stopping time bounded by `T` is bounded by some horizon. -/
def BoundedStoppingTime.toFiniteHorizonStoppingTime {T : ι}
    (τ : BoundedStoppingTime ℱ T) : FiniteHorizonStoppingTime ℱ :=
  ⟨τ.val, τ.property.1, T, τ.property.2⟩

omit [Nonempty ι] in
/-- The inclusion into stopping times bounded by some horizon keeps the stopping time. -/
@[simp]
theorem BoundedStoppingTime.val_toFiniteHorizonStoppingTime {T : ι}
    (τ : BoundedStoppingTime ℱ T) : τ.toFiniteHorizonStoppingTime.val = τ.val :=
  (rfl)

/-- A process is of **class D** when its values at bounded stopping times form a uniformly
integrable family. -/
def IsClassD (X : ι → Ω → E) (ℱ : Filtration ι mΩ) (μ : Measure Ω) : Prop :=
  UniformIntegrable
    (fun τ : FiniteHorizonStoppingTime ℱ ↦ stoppedValue X τ.val) 1 μ

/-- A process is of **class DL** when, for every horizon `T`, its values at stopping times
bounded by `T` form a uniformly integrable family. -/
def IsClassDL (X : ι → Ω → E) (ℱ : Filtration ι mΩ) (μ : Measure Ω) : Prop :=
  ∀ T : ι, UniformIntegrable (fun τ : BoundedStoppingTime ℱ T ↦ stoppedValue X τ.val) 1 μ

/-- Unfolding class D: the values at bounded stopping times are uniformly integrable. -/
theorem isClassD_iff : IsClassD X ℱ μ ↔
    UniformIntegrable (fun τ : FiniteHorizonStoppingTime ℱ ↦ stoppedValue X τ.val) 1 μ :=
  Iff.rfl

/-- Unfolding class DL: for each horizon, the values at stopping times bounded by it are
uniformly integrable. -/
theorem isClassDL_iff : IsClassDL X ℱ μ ↔
    ∀ T : ι, UniformIntegrable (fun τ : BoundedStoppingTime ℱ T ↦ stoppedValue X τ.val) 1 μ :=
  Iff.rfl

/-- The values of a process of class D at bounded stopping times are uniformly integrable. -/
theorem IsClassD.uniformIntegrable (h : IsClassD X ℱ μ) :
    UniformIntegrable (fun τ : FiniteHorizonStoppingTime ℱ ↦ stoppedValue X τ.val) 1 μ :=
  h

/-- The values of a process of class DL at stopping times bounded by `T` are uniformly
integrable. -/
theorem IsClassDL.uniformIntegrable (h : IsClassDL X ℱ μ) (T : ι) :
    UniformIntegrable (fun τ : BoundedStoppingTime ℱ T ↦ stoppedValue X τ.val) 1 μ :=
  h T

/-- The value of a process of class DL at a stopping time bounded by a constant is
integrable. -/
theorem IsClassDL.integrable_stoppedValue (h : IsClassDL X ℱ μ) {τ : Ω → WithTop ι} {T : ι}
    (hτ : IsStoppingTime ℱ τ) (hτT : ∀ ω, τ ω ≤ T) : Integrable (stoppedValue X τ) μ :=
  memLp_one_iff_integrable.1 ((h.uniformIntegrable T).memLp one_ne_zero ⟨τ, hτ, hτT⟩)

/-- A process of class D is of class DL. -/
theorem IsClassD.isClassDL (h : IsClassD X ℱ μ) : IsClassDL X ℱ μ := fun _ ↦
  h.uniformIntegrable.comp BoundedStoppingTime.toFiniteHorizonStoppingTime

/-! ### Algebraic operations, stopping and domination -/

/-- The opposite of a process of class D is of class D. -/
protected theorem IsClassD.neg (hX : IsClassD X ℱ μ) : IsClassD (-X) ℱ μ := by
  simp only [isClassD_iff, stoppedValue_neg]
  simpa only [Pi.neg_def] using hX.uniformIntegrable.neg

/-- The difference of two processes of class D is of class D. -/
protected theorem IsClassD.sub (hX : IsClassD X ℱ μ) (hY : IsClassD Y ℱ μ) :
    IsClassD (X - Y) ℱ μ := by
  simp only [isClassD_iff, stoppedValue_sub]
  simpa only [Pi.sub_def] using hX.uniformIntegrable.sub hY.uniformIntegrable

/-- The sum of two processes of class D is of class D. -/
protected theorem IsClassD.add (hX : IsClassD X ℱ μ) (hY : IsClassD Y ℱ μ) :
    IsClassD (X + Y) ℱ μ := by
  simpa only [sub_neg_eq_add] using hX.sub hY.neg

/-- A scalar multiple of a process of class D is of class D. -/
protected theorem IsClassD.const_smul {𝕜 : Type*} [NormedRing 𝕜] [MulActionWithZero 𝕜 E]
    [IsBoundedSMul 𝕜 E] (hX : IsClassD X ℱ μ) (c : 𝕜) : IsClassD (c • X) ℱ μ := by
  simp only [isClassD_iff, stoppedValue_const_smul]
  simpa only [Pi.smul_def] using hX.uniformIntegrable.const_smul c

/-- The opposite of a process of class DL is of class DL. -/
protected theorem IsClassDL.neg (hX : IsClassDL X ℱ μ) : IsClassDL (-X) ℱ μ := by
  simp only [isClassDL_iff, stoppedValue_neg]
  exact fun T ↦ by simpa only [Pi.neg_def] using (hX.uniformIntegrable T).neg

/-- The difference of two processes of class DL is of class DL. -/
protected theorem IsClassDL.sub (hX : IsClassDL X ℱ μ) (hY : IsClassDL Y ℱ μ) :
    IsClassDL (X - Y) ℱ μ := by
  simp only [isClassDL_iff, stoppedValue_sub]
  exact fun T ↦ by
    simpa only [Pi.sub_def] using (hX.uniformIntegrable T).sub (hY.uniformIntegrable T)

/-- The sum of two processes of class DL is of class DL. -/
protected theorem IsClassDL.add (hX : IsClassDL X ℱ μ) (hY : IsClassDL Y ℱ μ) :
    IsClassDL (X + Y) ℱ μ := by
  simpa only [sub_neg_eq_add] using hX.sub hY.neg

/-- A scalar multiple of a process of class DL is of class DL. -/
protected theorem IsClassDL.const_smul {𝕜 : Type*} [NormedRing 𝕜] [MulActionWithZero 𝕜 E]
    [IsBoundedSMul 𝕜 E] (hX : IsClassDL X ℱ μ) (c : 𝕜) : IsClassDL (c • X) ℱ μ := by
  simp only [isClassDL_iff, stoppedValue_const_smul]
  exact fun T ↦ by simpa only [Pi.smul_def] using (hX.uniformIntegrable T).const_smul c

/-- A process indistinguishable from a process of class D is of class D. -/
protected theorem IsClassD.congr (hX : IsClassD X ℱ μ) (h : ∀ᵐ ω ∂μ, ∀ t, X t ω = Y t ω) :
    IsClassD Y ℱ μ :=
  hX.uniformIntegrable.ae_eq fun _ ↦ h.mono fun _ hω ↦ by simp only [stoppedValue, hω]

/-- A process indistinguishable from a process of class DL is of class DL. -/
protected theorem IsClassDL.congr (hX : IsClassDL X ℱ μ) (h : ∀ᵐ ω ∂μ, ∀ t, X t ω = Y t ω) :
    IsClassDL Y ℱ μ := fun T ↦
  (hX.uniformIntegrable T).ae_eq fun _ ↦ h.mono fun _ hω ↦ by simp only [stoppedValue, hω]

/-- Restricting a process of class D to a null-measurable set of sample points gives a process
of class D. -/
protected theorem IsClassD.indicator (hX : IsClassD X ℱ μ) {A : Set Ω}
    (hA : NullMeasurableSet A μ) : IsClassD (fun t ↦ A.indicator (X t)) ℱ μ := by
  simpa only [isClassD_iff, stoppedValue_indicator] using
    hX.uniformIntegrable.indicator hA

/-- Restricting a process of class DL to a null-measurable set of sample points gives a process
of class DL. -/
protected theorem IsClassDL.indicator (hX : IsClassDL X ℱ μ) {A : Set Ω}
    (hA : NullMeasurableSet A μ) : IsClassDL (fun t ↦ A.indicator (X t)) ℱ μ := by
  simpa only [isClassDL_iff, stoppedValue_indicator] using fun T ↦
    (hX.uniformIntegrable T).indicator hA

/-- A process of class D is a uniformly integrable family of random variables. -/
theorem IsClassD.uniformIntegrable_self (hX : IsClassD X ℱ μ) : UniformIntegrable X 1 μ := by
  let f (t : ι) : FiniteHorizonStoppingTime ℱ :=
    (BoundedStoppingTime.const (le_refl t)).toFiniteHorizonStoppingTime
  exact (hX.uniformIntegrable.comp f).ae_eq fun t ↦
    .of_eq (BoundedStoppingTime.stoppedValue_const (ℱ := ℱ) le_rfl)

/-- A process of class DL is integrable at each time. -/
theorem IsClassDL.integrable (hX : IsClassDL X ℱ μ) (t : ι) : Integrable (X t) μ := by
  simpa only [MeasureTheory.stoppedValue_const] using
    hX.integrable_stoppedValue (isStoppingTime_const ℱ t) fun _ ↦ le_rfl

/-- On a time index with a greatest element, every process of class DL is of class D. -/
theorem IsClassDL.isClassD {ι : Type*} [Preorder ι] [OrderTop ι] {X : ι → Ω → E}
    {ℱ : Filtration ι mΩ} (hX : IsClassDL X ℱ μ) : IsClassD X ℱ μ := by
  let f (τ : FiniteHorizonStoppingTime ℱ) : BoundedStoppingTime ℱ ⊤ :=
    ⟨τ.val, τ.property.1, fun ω ↦
      (τ.property.2.choose_spec ω).trans (WithTop.coe_le_coe.2 le_top)⟩
  exact (hX.uniformIntegrable ⊤).comp f

section LinearOrder

variable {ι F : Type*} [LinearOrder ι] [Nonempty ι] [NormedAddCommGroup F] {X : ι → Ω → E}
  {Y : ι → Ω → F} {ℱ : Filtration ι mΩ} {τ : Ω → WithTop ι}

/-- The values of a process of class D at all finite stopping times, and not only at the bounded
ones, are uniformly integrable; this characterizes class D. -/
theorem isClassD_iff_uniformIntegrable_finite [(atTop : Filter ι).IsCountablyGenerated] :
    IsClassD X ℱ μ ↔
      UniformIntegrable (fun τ : {τ : Ω → WithTop ι // IsStoppingTime ℱ τ ∧ ∀ ω, τ ω ≠ ⊤} ↦
        stoppedValue X τ.val) 1 μ := by
  let f (τ : FiniteHorizonStoppingTime ℱ) :
      {τ : Ω → WithTop ι // IsStoppingTime ℱ τ ∧ ∀ ω, τ ω ≠ ⊤} :=
    ⟨τ.val, τ.property.1, fun ω ↦
      ne_top_of_le_ne_top WithTop.coe_ne_top (τ.property.2.choose_spec ω)⟩
  refine ⟨fun hX ↦ ?_, fun hX ↦ hX.comp f⟩
  obtain ⟨v, -, hv⟩ := exists_seq_monotone_tendsto_atTop_atTop ι
  let g (n : ℕ) (τ : {τ : Ω → WithTop ι // IsStoppingTime ℱ τ ∧ ∀ ω, τ ω ≠ ⊤}) :
      FiniteHorizonStoppingTime ℱ :=
    ⟨fun ω ↦ min (τ.val ω) (v n), τ.property.1.min_const (v n), v n, fun ω ↦ min_le_right _ _⟩
  -- At each sample point the truncated time `min (τ ω) (v n)` is eventually `τ ω`.
  suffices h : ∀ (τ : {τ : Ω → WithTop ι // IsStoppingTime ℱ τ ∧ ∀ ω, τ ω ≠ ⊤}) (ω : Ω),
      Tendsto (fun n ↦ stoppedValue X (g n τ).val ω) atTop (𝓝 (stoppedValue X τ.val ω)) from
    (hX.uniformIntegrable.uniformIntegrable_of_ae_tendsto atTop).comp fun τ ↦
      ⟨stoppedValue X τ.val, (g · τ), .of_forall (h τ)⟩
  refine fun τ ω ↦ tendsto_const_nhds.congr' ?_
  filter_upwards [hv.eventually_ge_atTop (τ.val ω).untopA] with n hn
  simp only [g, stoppedValue, min_eq_left ((WithTop.untopA_le_iff (τ.property.2 ω)).1 hn)]

/-- The process stopped at a stopping time inherits class D. -/
protected theorem IsClassD.stoppedProcess (hX : IsClassD X ℱ μ) (hτ : IsStoppingTime ℱ τ) :
    IsClassD (stoppedProcess X τ) ℱ μ := by
  let f (σ : FiniteHorizonStoppingTime ℱ) : FiniteHorizonStoppingTime ℱ :=
    ⟨fun ω ↦ min (σ.val ω) (τ ω), σ.property.1.min hτ, σ.property.2.choose,
      fun ω ↦ (min_le_left _ _).trans (σ.property.2.choose_spec ω)⟩
  exact (hX.uniformIntegrable.comp f).ae_eq fun σ ↦ .of_forall fun ω ↦
    (stoppedValue_stoppedProcess_apply
      (ne_top_of_le_ne_top WithTop.coe_ne_top (σ.property.2.choose_spec ω))).symm

/-- The process stopped at a stopping time inherits class DL. -/
protected theorem IsClassDL.stoppedProcess (hX : IsClassDL X ℱ μ) (hτ : IsStoppingTime ℱ τ) :
    IsClassDL (stoppedProcess X τ) ℱ μ := fun T ↦ by
  let f (σ : BoundedStoppingTime ℱ T) : BoundedStoppingTime ℱ T :=
    ⟨fun ω ↦ min (σ.val ω) (τ ω), σ.property.1.min hτ,
      fun ω ↦ (min_le_left _ _).trans (σ.property.2 ω)⟩
  exact ((hX.uniformIntegrable T).comp f).ae_eq fun σ ↦ .of_forall fun ω ↦
    (stoppedValue_stoppedProcess_apply
      (ne_top_of_le_ne_top WithTop.coe_ne_top (σ.property.2 ω))).symm

/-- Stopping a process of class DL at a bounded stopping time gives a process of class D. -/
theorem IsClassDL.isClassD_stoppedProcess (hX : IsClassDL X ℱ μ) (hτ : IsStoppingTime ℱ τ)
    {T : ι} (hτT : ∀ ω, τ ω ≤ T) : IsClassD (stoppedProcess X τ) ℱ μ := by
  let f (σ : FiniteHorizonStoppingTime ℱ) : BoundedStoppingTime ℱ T :=
    ⟨fun ω ↦ min (σ.val ω) (τ ω), σ.property.1.min hτ, fun ω ↦ (min_le_right _ _).trans (hτT ω)⟩
  exact ((hX.uniformIntegrable T).comp f).ae_eq fun σ ↦ .of_forall fun ω ↦
    (stoppedValue_stoppedProcess_apply
      (ne_top_of_le_ne_top WithTop.coe_ne_top (σ.property.2.choose_spec ω))).symm

section Progressive

variable [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι] [MeasurableSpace ι]
  [BorelSpace ι]

/-- A progressive process dominated in norm by a process of class D is of class D. -/
theorem IsClassD.mono_eNorm (hX : IsClassD X ℱ μ) (hY : IsStronglyProgressive ℱ Y)
    (h : ∀ᵐ ω ∂μ, ∀ t, ‖Y t ω‖ₑ ≤ ‖X t ω‖ₑ) : IsClassD Y ℱ μ :=
  hX.uniformIntegrable.ae_mono (fun τ ↦ ((stronglyMeasurable_stoppedValue_of_le hY τ.property.1
    τ.property.2.choose_spec).mono (ℱ.le _)).aestronglyMeasurable) fun τ ↦ h.mono fun ω hω ↦ by
      simpa only [stoppedValue] using hω (τ.val ω).untopA

/-- A progressive process dominated in norm by a process of class DL is of class DL. -/
theorem IsClassDL.mono_eNorm (hX : IsClassDL X ℱ μ) (hY : IsStronglyProgressive ℱ Y)
    (h : ∀ᵐ ω ∂μ, ∀ t, ‖Y t ω‖ₑ ≤ ‖X t ω‖ₑ) : IsClassDL Y ℱ μ := fun T ↦
  (hX.uniformIntegrable T).ae_mono (fun τ ↦ ((stronglyMeasurable_stoppedValue_of_le hY
    τ.property.1 τ.property.2).mono (ℱ.le _)).aestronglyMeasurable) fun τ ↦ h.mono fun ω hω ↦ by
      simpa only [stoppedValue] using hω (τ.val ω).untopA

/-- A progressive process is of class D if and only if its norm is. -/
theorem isClassD_iff_norm (hX : IsStronglyProgressive ℱ X) :
    IsClassD X ℱ μ ↔ IsClassD (fun t ω ↦ ‖X t ω‖) ℱ μ :=
  ⟨fun h ↦ h.mono_eNorm hX.norm (.of_forall fun ω t ↦ (eNorm_norm (X t ω)).le),
    fun h ↦ h.mono_eNorm hX (.of_forall fun ω t ↦ (eNorm_norm (X t ω)).ge)⟩

/-- A progressive process is of class DL if and only if its norm is. -/
theorem isClassDL_iff_norm (hX : IsStronglyProgressive ℱ X) :
    IsClassDL X ℱ μ ↔ IsClassDL (fun t ω ↦ ‖X t ω‖) ℱ μ :=
  ⟨fun h ↦ h.mono_eNorm hX.norm (.of_forall fun ω t ↦ (eNorm_norm (X t ω)).le),
    fun h ↦ h.mono_eNorm hX (.of_forall fun ω t ↦ (eNorm_norm (X t ω)).ge)⟩

/-- A progressive process whose supremum over each interval `{s | s ≤ t}` is integrable is of
class DL. -/
theorem isClassDL_of_integrable_biSup_eNorm (hX : IsStronglyProgressive ℱ X)
    (h : ∀ t, Integrable (fun ω ↦ ⨆ s ≤ t, ‖X s ω‖ₑ) μ) : IsClassDL X ℱ μ := fun T ↦
  uniformIntegrable_of_eNorm_le_of_integrable (h T)
    (fun τ ↦ ((stronglyMeasurable_stoppedValue_of_le hX τ.property.1 τ.property.2).mono
      (ℱ.le _)).aestronglyMeasurable) fun τ ↦ .of_forall fun ω ↦ by
    simpa only [stoppedValue] using le_iSup₂ (f := fun s (_ : s ≤ T) ↦ ‖X s ω‖ₑ) (τ.val ω).untopA
      (WithTop.untopA_le (τ.property.2 ω))

/-- If the time index is a second-countable linear order with its order topology and Borel
σ-algebra, a strongly progressive process is of class D if the supremum over all times of its
extended norm has finite lower integral. This supremum need not be measurable. -/
theorem _root_.MeasureTheory.IsStronglyProgressive.isClassD_of_lintegral_iSup_eNorm_lt_top
    (hX : IsStronglyProgressive ℱ X) (h : ∫⁻ ω, ⨆ t, ‖X t ω‖ₑ ∂μ < ∞) : IsClassD X ℱ μ := by
  have hm (τ : FiniteHorizonStoppingTime ℱ) : StronglyMeasurable (stoppedValue X τ.val) :=
    (stronglyMeasurable_stoppedValue_of_le hX τ.property.1 τ.property.2.choose_spec).mono (ℱ.le _)
  exact isClassD_iff.2 <| uniformIntegrable_of_eNorm_rpow_le_of_lintegral_lt_top le_rfl
    ENNReal.one_ne_top (fun τ ↦ (hm τ).aestronglyMeasurable) h fun τ ↦ ae_of_all _ fun ω ↦ by
      simpa only [ENNReal.toReal_one, ENNReal.rpow_one, stoppedValue] using
        le_iSup (fun t ↦ ‖X t ω‖ₑ) (τ.val ω).untopA

/-- If the time index is a second-countable linear order with its order topology and Borel
σ-algebra, a strongly progressive process is of class D if the supremum over all times of its
extended norm is integrable. -/
theorem isClassD_of_integrable_iSup_eNorm (hX : IsStronglyProgressive ℱ X)
    (h : Integrable (fun ω ↦ ⨆ t, ‖X t ω‖ₑ) μ) : IsClassD X ℱ μ :=
  hX.isClassD_of_lintegral_iSup_eNorm_lt_top <| by
    simpa only [hasFiniteIntegral_def, eNorm_eq_self] using h.hasFiniteIntegral

/-- A progressive process with integrable supremum is of class DL. -/
theorem HasIntegrableSup.isClassDL (hX : HasIntegrableSup X μ)
    (hX_prog : IsStronglyProgressive ℱ X) : IsClassDL X ℱ μ :=
  isClassDL_of_integrable_biSup_eNorm hX_prog hX.integrable_biSup

end Progressive

end LinearOrder

/-! ### Localization -/

section Localization

variable {ι : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  {X : ι → Ω → E} {ℱ : Filtration ι mΩ}

/-- Let `p` be a property of processes which is preserved by stopping at deterministic times: if `Y`
has it, so does `t ↦ Y (min v t)` for every time `v`. The process is not killed when `v = ⊥`, so `p`
need not hold for the zero process. When `atTop` is countably generated, a process has locally the
property `p` together with class D if and only if it has locally the property `p` together with
class DL. -/
theorem locally_and_isClassD_iff_locally_and_isClassDL [(atTop : Filter ι).IsCountablyGenerated]
    {p : (ι → Ω → E) → Prop} (hp : ∀ Y, p Y → ∀ v : ι, p fun t ↦ Y (min v t)) :
    Locally (fun Y ↦ p Y ∧ IsClassD Y ℱ μ) ℱ X μ ↔
      Locally (fun Y ↦ p Y ∧ IsClassDL Y ℱ μ) ℱ X μ := by
  refine ⟨Locally.mono fun _ h ↦ ⟨h.1, h.2.isClassDL⟩, fun hX ↦ ?_⟩
  -- Freezing a process of class DL at a deterministic time gives a process of class D.
  refine hX.mono_of_comp_min fun Y hY w ↦ ⟨hp Y hY.1 w, ?_⟩
  convert hY.2.isClassD_stoppedProcess (isStoppingTime_const ℱ w) fun _ ↦ le_rfl using 1
  ext t ω
  rw [stoppedProcess, ← WithTop.coe_min, WithTop.untopA, WithTop.untopD_coe, min_comm]

/-- When `atTop` is countably generated, being locally of class D and being locally of class DL are
the same property. -/
theorem locally_isClassD_iff_locally_isClassDL [(atTop : Filter ι).IsCountablyGenerated] :
    Locally (IsClassD · ℱ μ) ℱ X μ ↔ Locally (IsClassDL · ℱ μ) ℱ X μ := by
  simpa only [true_and] using
    locally_and_isClassD_iff_locally_and_isClassDL (p := fun _ ↦ True) fun _ _ _ ↦ trivial

/-- A process of class DL is locally of class D. -/
theorem IsClassDL.locally_isClassD [(atTop : Filter ι).IsCountablyGenerated]
    (hX : IsClassDL X ℱ μ) : Locally (IsClassD · ℱ μ) ℱ X μ :=
  locally_isClassD_iff_locally_isClassDL.2 (.of_prop hX)

variable [SecondCountableTopology ι] [MeasurableSpace ι] [BorelSpace ι]

/-- A locally progressive process with locally integrable supremum is locally of class DL. -/
theorem HasLocallyIntegrableSup.locally_isClassDL (hX : HasLocallyIntegrableSup X ℱ μ)
    (hX_prog : Locally (IsStronglyProgressive ℱ) ℱ X μ) :
    Locally (IsClassDL · ℱ μ) ℱ X μ :=
  ((ℱ.isStable_isStronglyProgressive.locally_and_iff (ℱ.isStable_hasIntegrableSup μ)).2
    ⟨hX_prog, hasLocallyIntegrableSup_iff.1 hX⟩).mono fun _ h ↦ h.2.isClassDL h.1

/-- A locally progressive process with locally integrable supremum is locally of class D. -/
theorem HasLocallyIntegrableSup.locally_isClassD (hX : HasLocallyIntegrableSup X ℱ μ)
    (hX_prog : Locally (IsStronglyProgressive ℱ) ℱ X μ) :
    Locally (IsClassD · ℱ μ) ℱ X μ :=
  locally_isClassD_iff_locally_isClassDL.2 (hX.locally_isClassDL hX_prog)

end Localization

/-! ### From class DL to a locally integrable supremum -/

section ClassDLFinite

variable {ι : Type*} [LinearOrder ι] [Nonempty ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] {X : ι → Ω → E} {ℱ : Filtration ι mΩ}

/-- Almost every path of a strongly adapted process of class DL with almost surely
right-continuous paths has a finite running supremum at every time. Left limits of the paths are not
assumed, and the measure is arbitrary. -/
theorem IsClassDL.ae_biSup_eNorm_lt_top (h : IsClassDL X ℱ μ) (hX : StronglyAdapted ℱ X)
    (hc : ∀ᵐ ω ∂μ, IsRightContinuous (X · ω)) : ∀ᵐ ω ∂μ, ∀ t, ⨆ s ≤ t, ‖X s ω‖ₑ < ∞ := by
  refine hX.ae_biSup_eNorm_lt_top_of_lintegral_stoppedValue_le hc fun T ↦ ?_
  have hC := (h.uniformIntegrable T).iSup_eLpNorm_lt
  refine ⟨(⨆ τ : BoundedStoppingTime ℱ T, eLpNorm (stoppedValue X τ.val) 1 μ).toNNReal,
    fun τ hτ hτT _ ↦ ?_⟩
  rw [ENNReal.coe_toNNReal hC.ne,
    ← eLpNorm_one_eq_lintegral_eNorm (h.integrable_stoppedValue hτ hτT).aestronglyMeasurable]
  exact le_iSup_of_le ⟨τ, hτ, hτT⟩ le_rfl

end ClassDLFinite

section ClassDLSupremum

variable {ι : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] [MeasurableSpace ι] [OpensMeasurableSpace ι] {X : ι → Ω → E}
  {ℱ : Filtration ι mΩ} [SigmaFinite (μ.trim (ℱ.le ⊥))]

/-- A process which is locally strongly adapted, with right-continuous paths, and of class DL has
locally integrable supremum. The measure is σ-finite on the initial σ-algebra, and the filtration
is arbitrary. -/
theorem _root_.ProbabilityTheory.Locally.hasLocallyIntegrableSup_of_isClassDL
    (hX : Locally (fun Y ↦ StronglyAdapted ℱ Y ∧ (∀ ω, IsRightContinuous (Y · ω)) ∧
      IsClassDL Y ℱ μ) ℱ X μ) :
    HasLocallyIntegrableSup X ℱ μ :=
  Locally.hasLocallyIntegrableSup_of_integrable_stoppedValue <| hX.mono fun _ h ↦
    ⟨h.1, h.2.1, h.2.2.ae_biSup_eNorm_lt_top h.1 (ae_of_all _ h.2.1),
      fun _ _ ↦ h.2.2.integrable_stoppedValue⟩

/-- A strongly adapted process of class DL with right-continuous paths has locally integrable
supremum, for a measure σ-finite on the initial σ-algebra. -/
theorem IsClassDL.hasLocallyIntegrableSup (h : IsClassDL X ℱ μ) (hX : StronglyAdapted ℱ X)
    (hc : ∀ ω, IsRightContinuous (X · ω)) : HasLocallyIntegrableSup X ℱ μ :=
  Locally.hasLocallyIntegrableSup_of_isClassDL (.of_prop ⟨hX, hc, h⟩)

end ClassDLSupremum

end TauCeti

namespace MeasureTheory.Filtration

open TauCeti

variable {ι Ω E : Type*} {mΩ : MeasurableSpace Ω} [LinearOrder ι] [OrderBot ι]
  [NormedAddCommGroup E]

/-- The class D is stable under stopping. -/
theorem isStable_isClassD (ℱ : Filtration ι mΩ) (μ : Measure Ω) :
    IsStable ℱ fun X : ι → Ω → E ↦ IsClassD X ℱ μ := fun _ hX _ hτ ↦
  (hX.indicator (ℱ.le ⊥ _ (hτ.measurableSet_gt ⊥)).nullMeasurableSet).stoppedProcess hτ

/-- The class DL is stable under stopping. -/
theorem isStable_isClassDL (ℱ : Filtration ι mΩ) (μ : Measure Ω) :
    IsStable ℱ fun X : ι → Ω → E ↦ IsClassDL X ℱ μ := fun _ hX _ hτ ↦
  (hX.indicator (ℱ.le ⊥ _ (hτ.measurableSet_gt ⊥)).nullMeasurableSet).stoppedProcess hτ

end MeasureTheory.Filtration

namespace TauCeti

variable {Ω ι E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] [LinearOrder ι] [Nonempty ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] {ℱ : Filtration ι mΩ} {M : ι → Ω → E}

/-- The value of an almost surely right-continuous process at a stopping time bounded by `T` is the
almost sure limit of its values at countable-range stopping times bounded by `T`. -/
private theorem BoundedStoppingTime.exists_seq_countable_range_ae_tendsto
    (hcont : ∀ᵐ ω ∂μ, IsRightContinuous (M · ω)) {T : ι} (τ : BoundedStoppingTime ℱ T) :
    ∃ ρ : ℕ → BoundedStoppingTime ℱ T, (∀ n, (Set.range (ρ n).val).Countable) ∧
      ∀ᵐ ω ∂μ, Tendsto (fun n ↦ stoppedValue M (ρ n).val ω) atTop
        (𝓝 (stoppedValue M τ.val ω)) := by
  obtain ⟨ρ, hρ, hfin, -, hle, hρT, hlim⟩ :=
    τ.property.1.exists_seq_antitone_finite_range_tendsto_of_le_const τ.property.2
  exact ⟨fun n ↦ ⟨ρ n, hρ n, hρT n⟩, fun n ↦ (hfin n).countable,
    ae_tendsto_stoppedValue_of_tendsto_of_le
      (.of_forall fun ω ↦ ne_top_of_le_ne_top WithTop.coe_ne_top (τ.property.2 ω))
      (.of_forall hlim) (.of_forall fun ω ↦ .of_forall fun n ↦ hle n ω) hcont⟩

omit [SecondCountableTopology ι] in
/-- Let `X` be of class DL with almost surely right-continuous paths. If stopping times `ρ a ≤ T`
almost surely tend to `τ` and are eventually above it, then `X_{ρ a}` converges to `X_τ` in `L¹`.
The limit `τ` need not be a stopping time. -/
theorem IsClassDL.tendsto_eLpNorm_stoppedValue {κ : Type*} [IsFiniteMeasure μ] {X : ι → Ω → E}
    {l : Filter κ} [l.IsCountablyGenerated] {T : ι} {ρ : κ → Ω → WithTop ι} {τ : Ω → WithTop ι}
    (hD : IsClassDL X ℱ μ) (hX : ∀ᵐ ω ∂μ, IsRightContinuous (X · ω))
    (hρ : ∀ a, IsStoppingTime ℱ (ρ a)) (hρT : ∀ a ω, ρ a ω ≤ T)
    (hlim : ∀ᵐ ω ∂μ, Tendsto (ρ · ω) l (𝓝 (τ ω))) (hle : ∀ᵐ ω ∂μ, ∀ᶠ a in l, τ ω ≤ ρ a ω) :
    Tendsto (fun a ↦ eLpNorm (stoppedValue X (ρ a) - stoppedValue X τ) 1 μ) l (𝓝 0) := by
  refine tendsto_of_seq_tendsto fun u hu ↦ ?_
  have hle' : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, τ ω ≤ ρ (u n) ω := hle.mono fun ω h ↦ hu.eventually h
  have hτ : ∀ᵐ ω ∂μ, τ ω ≠ ⊤ := hle'.mono fun ω h ↦
    let ⟨n, hn⟩ := h.exists
    ne_top_of_le_ne_top WithTop.coe_ne_top (hn.trans (hρT (u n) ω))
  have hae := ae_tendsto_stoppedValue_of_tendsto_of_le hτ (hlim.mono fun ω h ↦ h.comp hu) hle' hX
  have hui := (hD.uniformIntegrable T).comp fun n ↦
    (⟨ρ (u n), hρ (u n), hρT (u n)⟩ : BoundedStoppingTime ℱ T)
  exact tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top hui.aestronglyMeasurable
    (hui.memLp_of_ae_tendsto hae one_ne_zero) hui.unifIntegrable hae

/-- If the values of a process with almost surely right-continuous paths at the countable-range
stopping times bounded by `T` are uniformly integrable in `Lᵖ`, then so are its values at all
stopping times bounded by `T`. -/
theorem uniformIntegrable_stoppedValue_of_countable_range
    (hcont : ∀ᵐ ω ∂μ, IsRightContinuous (M · ω)) {T : ι} {p : ℝ≥0∞}
    (hui : UniformIntegrable (fun ρ : {ρ : BoundedStoppingTime ℱ T //
      (Set.range ρ.val).Countable} ↦ stoppedValue M ρ.val.val) p μ) :
    UniformIntegrable (fun τ : BoundedStoppingTime ℱ T ↦ stoppedValue M τ.val) p μ := by
  choose ρ hc hlim using fun τ : BoundedStoppingTime ℱ T ↦
    τ.exists_seq_countable_range_ae_tendsto hcont
  exact (hui.uniformIntegrable_of_ae_tendsto atTop).comp fun τ : BoundedStoppingTime ℱ T ↦
    ⟨stoppedValue M τ.val, fun n ↦ ⟨ρ τ n, hc τ n⟩, hlim τ⟩

/-- A process with almost surely right-continuous paths is of class DL as soon as, for every horizon
`T`, its values at the countable-range stopping times bounded by `T` are uniformly integrable. -/
theorem isClassDL_of_uniformIntegrable_countable_range
    (hcont : ∀ᵐ ω ∂μ, IsRightContinuous (M · ω))
    (hui : ∀ T, UniformIntegrable (fun ρ : {ρ : BoundedStoppingTime ℱ T //
      (Set.range ρ.val).Countable} ↦ stoppedValue M ρ.val.val) 1 μ) : IsClassDL M ℱ μ := fun T ↦
  uniformIntegrable_stoppedValue_of_countable_range hcont (hui T)

/-- A process with almost surely right-continuous paths is of class D as soon as its values at the
bounded stopping times with countable range are uniformly integrable. -/
theorem isClassD_of_uniformIntegrable_countable_range
    (hcont : ∀ᵐ ω ∂μ, IsRightContinuous (M · ω))
    (hui : UniformIntegrable (fun ρ : {ρ : FiniteHorizonStoppingTime ℱ //
      (Set.range ρ.val).Countable} ↦ stoppedValue M ρ.val.val) 1 μ) : IsClassD M ℱ μ := by
  have hlim (τ : FiniteHorizonStoppingTime ℱ) : ∃ ρ : ℕ → {ρ : FiniteHorizonStoppingTime ℱ //
      (Set.range ρ.val).Countable}, ∀ᵐ ω ∂μ, Tendsto (fun n ↦ stoppedValue M (ρ n).val.val ω) atTop
        (𝓝 (stoppedValue M τ.val ω)) := by
    obtain ⟨T, hT⟩ := τ.property.2
    obtain ⟨ρ, hc, hlim⟩ := BoundedStoppingTime.exists_seq_countable_range_ae_tendsto hcont
      ⟨τ.val, τ.property.1, hT⟩
    exact ⟨fun n ↦ ⟨(ρ n).toFiniteHorizonStoppingTime, hc n⟩, hlim⟩
  exact (hui.uniformIntegrable_of_ae_tendsto atTop).comp fun τ : FiniteHorizonStoppingTime ℱ ↦
    ⟨stoppedValue M τ.val, hlim τ⟩

variable [NormedSpace ℝ E] [CompleteSpace E] [SigmaFiniteFiltration μ ℱ]

/-- A martingale for a σ-finite filtration, with values in a Banach space and almost surely
right-continuous paths, is of class DL. -/
theorem _root_.MeasureTheory.Martingale.isClassDL_of_ae_isRightContinuous (hM : Martingale M ℱ μ)
    (hcont : ∀ᵐ ω ∂μ, IsRightContinuous (fun t ↦ M t ω)) : IsClassDL M ℱ μ :=
  -- At a countable-range stopping time `ρ ≤ T`, `M_ρ` is a conditional expectation of `M_T`.
  isClassDL_of_uniformIntegrable_countable_range hcont fun T ↦
    hM.uniformIntegrable_stoppedValue_of_countable_range (T := fun _ ↦ T)
      (fun ρ ↦ ρ.val.property.1) (fun ρ ↦ ρ.property) (fun ρ ↦ ρ.val.property.2) le_rfl
      ENNReal.one_ne_top (uniformIntegrable_const le_rfl ENNReal.one_ne_top
        (memLp_one_iff_integrable.2 (hM.integrable T)))

/-- A martingale for a σ-finite filtration, with values in a Banach space and almost surely
right-continuous paths, is of class D if and only if it is uniformly integrable. -/
theorem _root_.MeasureTheory.Martingale.isClassD_iff_uniformIntegrable (hM : Martingale M ℱ μ)
    (hcont : ∀ᵐ ω ∂μ, IsRightContinuous (M · ω)) :
    IsClassD M ℱ μ ↔ UniformIntegrable M 1 μ := by
  refine ⟨IsClassD.uniformIntegrable_self, fun h ↦
    isClassD_of_uniformIntegrable_countable_range hcont ?_⟩
  choose T hT using fun ρ : {ρ : FiniteHorizonStoppingTime ℱ // (Set.range ρ.val).Countable} ↦
    ρ.val.property.2
  -- At a countable-range stopping time `ρ ≤ T ρ`, `M_ρ` is a conditional expectation of `M_{T ρ}`.
  exact hM.uniformIntegrable_stoppedValue_of_countable_range (fun ρ ↦ ρ.val.property.1)
    (fun ρ ↦ ρ.property) hT le_rfl ENNReal.one_ne_top (h.comp T)

/-- A process with almost surely right-continuous paths that is, at each time, almost surely the
conditional expectation `M_t = E[ξ | ℱ_t]` of one integrable variable `ξ` is of class D. The process
itself need not be adapted. -/
theorem isClassD_of_ae_eq_condExp
    (hcont : ∀ᵐ ω ∂μ, IsRightContinuous (fun t ↦ M t ω)) {ξ : Ω → E}
    (hξ : Integrable ξ μ) (hMξ : ∀ t, M t =ᵐ[μ] μ[ξ | ℱ t]) : IsClassD M ℱ μ := by
  refine isClassD_of_uniformIntegrable_countable_range hcont ?_
  choose T hT using fun ρ : {ρ : FiniteHorizonStoppingTime ℱ // (Set.range ρ.val).Countable} ↦
    ρ.val.property.2
  -- At a countable-range time, `M` takes the value of the martingale `t ↦ E[ξ | ℱ_t]`.
  exact ((martingale_condExp ξ ℱ μ).uniformIntegrable_stoppedValue_of_countable_range
    (fun ρ ↦ ρ.val.property.1) (fun ρ ↦ ρ.property) hT le_rfl ENNReal.one_ne_top
    (uniformIntegrable_of_isRelativeCondExp (fun ρ ↦ ℱ.le (T ρ))
      (fun ρ ↦ hξ.isRelativeCondExp_condExp (hm := ℱ.le (T ρ))) (memLp_one_iff_integrable.2 hξ)
      le_rfl ENNReal.one_ne_top)).ae_eq fun ρ ↦
        (stoppedValue_ae_eq_of_countable_range hMξ ρ.property).symm

section Submartingale

variable [Lattice E] [HasSolidNorm E] [IsOrderedAddMonoid E] [IsOrderedModule ℝ E]

/-- A submartingale for a σ-finite filtration, with values in a Banach lattice and almost surely
right-continuous paths, is of class DL if, for every horizon `T`, it is bounded below up to time `T`
by an integrable function `Z T`. For a nonnegative submartingale take `Z = 0`. The lower bounds
cannot be omitted: the negative of an adapted nonnegative continuous local martingale with
integrable initial value which is not a martingale is a submartingale, and it is not of class DL. -/
theorem _root_.MeasureTheory.Submartingale.isClassDL_of_ae_isRightContinuous
    (hM : Submartingale M ℱ μ) (hcont : ∀ᵐ ω ∂μ, IsRightContinuous (M · ω)) {Z : ι → Ω → E}
    (hZ : ∀ T, Integrable (Z T) μ) (hZM : ∀ T, ∀ t ≤ T, Z T ≤ᵐ[μ] M t) : IsClassDL M ℱ μ :=
  isClassDL_of_uniformIntegrable_countable_range hcont fun T ↦
    hM.uniformIntegrable_stoppedValue_of_countable_range (T := fun _ ↦ T)
      (fun ρ ↦ ρ.val.property.1) (fun ρ ↦ ρ.property) (fun ρ ↦ .of_forall ρ.val.property.2) le_rfl
      ENNReal.one_ne_top (uniformIntegrable_const le_rfl ENNReal.one_ne_top
        (memLp_one_iff_integrable.2 (hM.integrable T)))
      (memLp_one_iff_integrable.2 (hZ T)) fun _ ↦ hZM T

/-- A submartingale for a σ-finite filtration, with values in a Banach lattice and almost surely
right-continuous paths, which is bounded below at all times by one integrable function `Z`, is of
class D if and only if it is uniformly integrable. For a nonnegative submartingale take `Z = 0`. -/
theorem _root_.MeasureTheory.Submartingale.isClassD_iff_uniformIntegrable
    (hM : Submartingale M ℱ μ) (hcont : ∀ᵐ ω ∂μ, IsRightContinuous (M · ω)) {Z : Ω → E}
    (hZ : Integrable Z μ) (hZM : ∀ t, Z ≤ᵐ[μ] M t) :
    IsClassD M ℱ μ ↔ UniformIntegrable M 1 μ := by
  refine ⟨IsClassD.uniformIntegrable_self, fun h ↦
    isClassD_of_uniformIntegrable_countable_range hcont ?_⟩
  choose T hT using fun ρ : {ρ : FiniteHorizonStoppingTime ℱ // (Set.range ρ.val).Countable} ↦
    ρ.val.property.2
  exact hM.uniformIntegrable_stoppedValue_of_countable_range (fun ρ ↦ ρ.val.property.1)
    (fun ρ ↦ ρ.property) (fun ρ ↦ .of_forall (hT ρ)) le_rfl ENNReal.one_ne_top (h.comp T)
    (memLp_one_iff_integrable.2 hZ) fun _ t _ ↦ hZM t

end Submartingale

end TauCeti

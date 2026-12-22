/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.Process.Stopping
public import Mathlib.Topology.Order.Cadlag
public import TauCeti.Probability.Process.Filtration.Comp
public import TauCeti.Probability.Process.IntegrableSup
import TauCeti.MeasureTheory.Function.ConditionalExpectation.UniformIntegrable
import TauCeti.MeasureTheory.Function.UniformIntegrable
import TauCeti.Probability.Martingale.ContinuousStopping
import TauCeti.Probability.Process.LocalProperty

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
* `TauCeti.IsClassD.add`, `TauCeti.IsClassD.neg`, `TauCeti.IsClassD.sub`, and the same for class DL:
  the two classes are closed under sums, negatives and differences. For progressive processes they
  pass to processes with smaller norm (`TauCeti.IsClassD.mono_eNorm`) and depend only on the norm
  (`TauCeti.isClassD_iff_norm`, `TauCeti.isClassDL_iff_norm`).
* `MeasureTheory.Filtration.isStable_isClassD`, `MeasureTheory.Filtration.isStable_isClassDL`: the
  two classes are stable under stopping. Stopping a process of class DL at a bounded stopping time
  gives a process of class D (`TauCeti.IsClassDL.isClassD_stoppedProcess`), so that locally the two
  classes agree
  (`TauCeti.locally_isClassD_iff_locally_isClassDL`).
* `TauCeti.HasIntegrableSup.isClassDL`, `TauCeti.HasLocallyIntegrableSup.locally_isClassDL`: a
  progressive process with integrable supremum is of class DL, and locally so when its supremum is
  locally integrable.
* `MeasureTheory.Martingale.isClassDL_of_ae_isRightContinuous`: a strongly progressive martingale
  indexed by `ℝ≥0` with almost surely right-continuous paths is of class DL.
* `TauCeti.isClassD_of_ae_eq_condExp`: a strongly progressive process with almost surely
  right-continuous paths of the form `M_t = E[ξ | ℱ_t]` for an integrable `ξ` is of class D.

## References

* I. Karatzas, S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Springer, 1991, §1.4, Definition 1.4.8.

## Provenance

The sections on algebraic operations, stopping, integrable suprema and localization are adapted from
brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2025 Rémy Degenne: file
`BrownianMotion/StochasticIntegral/ClassD.lean` by Rémy Degenne, with code by nick-kuhn, Yongxi Lin,
Etienne Marion, WojciechCzernous, The-Anh Vu-Le and Kexing Ying.
-/

public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal Topology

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

/-- A process indistinguishable from a process of class D is of class D. -/
protected theorem IsClassD.congr (hX : IsClassD X ℱ μ) (h : ∀ᵐ ω ∂μ, ∀ t, X t ω = Y t ω) :
    IsClassD Y ℱ μ :=
  hX.uniformIntegrable.ae_eq fun _ ↦ h.mono fun _ hω ↦ by simp only [stoppedValue, hω]

/-- A process indistinguishable from a process of class DL is of class DL. -/
protected theorem IsClassDL.congr (hX : IsClassDL X ℱ μ) (h : ∀ᵐ ω ∂μ, ∀ t, X t ω = Y t ω) :
    IsClassDL Y ℱ μ := fun T ↦
  (hX.uniformIntegrable T).ae_eq fun _ ↦ h.mono fun _ hω ↦ by simp only [stoppedValue, hω]

/-- Restricting a process of class D to a measurable set of sample points gives a process of
class D. -/
protected theorem IsClassD.indicator (hX : IsClassD X ℱ μ) {A : Set Ω} (hA : MeasurableSet A) :
    IsClassD (fun t ↦ A.indicator (X t)) ℱ μ := by
  simpa only [isClassD_iff, stoppedValue_indicator] using
    hX.uniformIntegrable.indicator hA.nullMeasurableSet

/-- Restricting a process of class DL to a measurable set of sample points gives a process of
class DL. -/
protected theorem IsClassDL.indicator (hX : IsClassDL X ℱ μ) {A : Set Ω}
    (hA : MeasurableSet A) : IsClassDL (fun t ↦ A.indicator (X t)) ℱ μ := by
  simpa only [isClassDL_iff, stoppedValue_indicator] using fun T ↦
    (hX.uniformIntegrable T).indicator hA.nullMeasurableSet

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

/-- A family dominated in norm by one integrable function with values in `[0, ∞]` is uniformly
integrable. -/
private theorem uniformIntegrable_of_eNorm_le_of_integrable {κ : Type*} {V : κ → Ω → E}
    {G : Ω → ℝ≥0∞} (hG : Integrable G μ) (hV : ∀ i, AEStronglyMeasurable (V i) μ)
    (hle : ∀ i ω, ‖V i ω‖ₑ ≤ G ω) : UniformIntegrable V 1 μ :=
  uniformIntegrable_of_eNorm_rpow_le_of_lintegral_lt_top le_rfl ENNReal.one_ne_top hV
    hG.aestronglyMeasurable.aemeasurable
    (by simpa only [hasFiniteIntegral_def, eNorm_eq_self] using hG.hasFiniteIntegral)
    fun i ↦ .of_forall fun ω ↦ by simpa only [ENNReal.toReal_one, ENNReal.rpow_one] using hle i ω

/-- A progressive process whose supremum over each interval `{s | s ≤ t}` is integrable is of
class DL. -/
theorem isClassDL_of_integrable_biSup_eNorm (hX : IsStronglyProgressive ℱ X)
    (h : ∀ t, Integrable (fun ω ↦ ⨆ s ≤ t, ‖X s ω‖ₑ) μ) : IsClassDL X ℱ μ := fun T ↦
  uniformIntegrable_of_eNorm_le_of_integrable (h T)
    (fun τ ↦ ((stronglyMeasurable_stoppedValue_of_le hX τ.property.1 τ.property.2).mono
      (ℱ.le _)).aestronglyMeasurable) fun τ ω ↦ by
    simpa only [stoppedValue] using le_iSup₂ (f := fun s (_ : s ≤ T) ↦ ‖X s ω‖ₑ) (τ.val ω).untopA
      (WithTop.untopA_le (τ.property.2 ω))

/-- A progressive process whose supremum over all times is integrable is of class D. -/
theorem isClassD_of_integrable_iSup_eNorm (hX : IsStronglyProgressive ℱ X)
    (h : Integrable (fun ω ↦ ⨆ t, ‖X t ω‖ₑ) μ) : IsClassD X ℱ μ :=
  uniformIntegrable_of_eNorm_le_of_integrable h
    (fun τ ↦ ((stronglyMeasurable_stoppedValue_of_le hX τ.property.1
      τ.property.2.choose_spec).mono (ℱ.le _)).aestronglyMeasurable) fun τ ω ↦ by
    simpa only [stoppedValue] using le_iSup (fun t ↦ ‖X t ω‖ₑ) (τ.val ω).untopA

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

/-- When `atTop` is countably generated, being locally of class D and being locally of class DL are
the same property. -/
theorem locally_isClassD_iff_locally_isClassDL [(atTop : Filter ι).IsCountablyGenerated] :
    Locally (IsClassD · ℱ μ) ℱ X μ ↔ Locally (IsClassDL · ℱ μ) ℱ X μ := by
  refine ⟨Locally.mono fun _ h ↦ h.isClassDL, fun hX ↦ ?_⟩
  obtain _ | _ := topOrderOrNoTopOrder ι
  · exact hX.mono fun _ h ↦ h.isClassD
  have := NoTopOrder.to_noMaxOrder ι
  -- Stopping moreover at deterministic times increasing to infinity turns class DL into class D.
  obtain ⟨v, hv, hv_top⟩ := exists_seq_monotone_tendsto_atTop_atTop ι
  have hτ := (isLocalizingSequence_coe ℱ μ hv hv_top).min hX.isLocalizingSequence_localSeq
  refine locally_iff_stopIndicator.2 ⟨_, hτ, fun n ↦ ?_⟩
  -- Stop the `n`-th localized process, which is of class DL, at the time `v n`.
  have hv_stop := isStoppingTime_const ℱ (v n)
  have h : IsClassD (stopIndicator (fun _ ↦ (v n : WithTop ι)) (stopIndicator (hX.localSeq n) X))
      ℱ μ := by
    rw [stopIndicator_eq_indicator']
    exact ((hX.stopIndicator_localSeq n).isClassD_stoppedProcess hv_stop fun _ ↦ le_rfl).indicator
      (ℱ.le ⊥ _ (hv_stop.measurableSet_gt ⊥))
  rwa [stopIndicator_stopIndicator] at h

/-- A process of class DL is locally of class D. -/
theorem IsClassDL.locally_isClassD [(atTop : Filter ι).IsCountablyGenerated]
    (hX : IsClassDL X ℱ μ) : Locally (IsClassD · ℱ μ) ℱ X μ :=
  locally_isClassD_iff_locally_isClassDL.2 (.of_prop hX)

variable [SecondCountableTopology ι] [MeasurableSpace ι] [BorelSpace ι]

/-- A progressive process with locally integrable supremum is locally of class DL. -/
theorem HasLocallyIntegrableSup.locally_isClassDL [PseudoMetrizableSpace ι]
    (hX : HasLocallyIntegrableSup X ℱ μ) (hX_prog : IsStronglyProgressive ℱ X) :
    Locally (IsClassDL · ℱ μ) ℱ X μ :=
  ((ℱ.isStable_isStronglyProgressive.locally_and_iff_of_prop hX_prog).2
    (hasLocallyIntegrableSup_iff.1 hX)).mono fun _ h ↦ h.1.isClassDL h.2

/-- A progressive process with locally integrable supremum is locally of class D. -/
theorem HasLocallyIntegrableSup.locally_isClassD [PseudoMetrizableSpace ι]
    (hX : HasLocallyIntegrableSup X ℱ μ) (hX_prog : IsStronglyProgressive ℱ X) :
    Locally (IsClassD · ℱ μ) ℱ X μ :=
  locally_isClassD_iff_locally_isClassDL.2 (hX.locally_isClassDL hX_prog)

end Localization

end TauCeti

namespace MeasureTheory.Filtration

open TauCeti

variable {ι Ω E : Type*} {mΩ : MeasurableSpace Ω} [LinearOrder ι] [OrderBot ι]
  [NormedAddCommGroup E]

/-- The class D is stable under stopping. -/
theorem isStable_isClassD (ℱ : Filtration ι mΩ) (μ : Measure Ω) :
    IsStable ℱ fun X : ι → Ω → E ↦ IsClassD X ℱ μ := fun _ hX _ hτ ↦
  (hX.indicator (ℱ.le ⊥ _ (hτ.measurableSet_gt ⊥))).stoppedProcess hτ

/-- The class DL is stable under stopping. -/
theorem isStable_isClassDL (ℱ : Filtration ι mΩ) (μ : Measure Ω) :
    IsStable ℱ fun X : ι → Ω → E ↦ IsClassDL X ℱ μ := fun _ hX _ hτ ↦
  (hX.indicator (ℱ.le ⊥ _ (hτ.measurableSet_gt ⊥))).stoppedProcess hτ

end MeasureTheory.Filtration

namespace MeasureTheory.Martingale

open TauCeti

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {ℱ : Filtration ℝ≥0 mΩ} {M : ℝ≥0 → Ω → E}

/-- A strongly progressive martingale with almost surely right-continuous paths is of class DL:
at a stopping time `τ ≤ T` its value is the conditional expectation of `M_T` given `ℱ_τ`. -/
theorem isClassDL_of_ae_isRightContinuous (hM : Martingale M ℱ μ)
    (hprog : IsStronglyProgressive ℱ M)
    (hcont : ∀ᵐ ω ∂μ, IsRightContinuous (fun t ↦ M t ω)) : IsClassDL M ℱ μ := by
  intro T
  exact ((memLp_one_iff_integrable.2 (hM.integrable T)).uniformIntegrable_condExp le_rfl
    ENNReal.one_ne_top (fun τ ↦ τ.property.1.measurableSpace_le)).ae_eq fun τ ↦
      (hM.stoppedValue_ae_eq_condExp_of_le_const_of_ae_isRightContinuous hprog hcont τ.property.1
        τ.property.2).symm

end MeasureTheory.Martingale

namespace TauCeti

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {ℱ : Filtration ℝ≥0 mΩ} {M : ℝ≥0 → Ω → E}

/-- A strongly progressive process with almost surely right-continuous paths that is the
conditional expectation `M_t = E[ξ | ℱ_t]` of one integrable variable `ξ` is of class D. -/
theorem isClassD_of_ae_eq_condExp (hprog : IsStronglyProgressive ℱ M)
    (hcont : ∀ᵐ ω ∂μ, IsRightContinuous (fun t ↦ M t ω)) {ξ : Ω → E}
    (hξ : Integrable ξ μ) (hMξ : ∀ t, M t =ᵐ[μ] μ[ξ | ℱ t]) : IsClassD M ℱ μ := by
  have hM : Martingale M ℱ μ := by
    refine ⟨hprog.stronglyAdapted, fun {s t} hst ↦ ?_⟩
    exact (condExp_congr_ae (hMξ t)).trans
      ((condExp_condExp_of_le (ℱ.mono hst) (ℱ.le t)).trans (hMξ s).symm)
  refine ((memLp_one_iff_integrable.2 hξ).uniformIntegrable_condExp le_rfl ENNReal.one_ne_top
    (fun τ ↦ τ.property.1.measurableSpace_le)).ae_eq fun τ ↦ ?_
  obtain ⟨T, hT⟩ := τ.property.2
  refine (condExp_condExp_of_le (τ.property.1.measurableSpace_le_of_le_const hT)
      (ℱ.le T)).symm.trans ?_
  exact (condExp_congr_ae (hMξ T)).symm.trans
    (hM.stoppedValue_ae_eq_condExp_of_le_const_of_ae_isRightContinuous hprog hcont τ.property.1
        hT).symm

end TauCeti

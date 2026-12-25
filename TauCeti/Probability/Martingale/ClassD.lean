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
import TauCeti.MeasureTheory.Function.ConditionalExpectation.UniformIntegrable
import TauCeti.MeasureTheory.Function.UniformIntegrable
import TauCeti.Probability.Martingale.CountableStopping
import TauCeti.Probability.Martingale.CountableStopping.Submartingale
import TauCeti.Probability.Process.StoppedValue
import TauCeti.Probability.Process.StoppingApproximation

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
stopping times on `[0, ∞)`.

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
* `TauCeti.IsClassD.isClassDL`: class D implies class DL.
* `TauCeti.isClassD_of_uniformIntegrable_countable_range`,
  `TauCeti.isClassDL_of_uniformIntegrable_countable_range`: for a process indexed by a
  second-countable linear order, with almost surely right-continuous paths, the stopping times with
  countable range are enough to test either class.
* `MeasureTheory.Martingale.isClassDL_of_ae_isRightContinuous`: a martingale with almost surely
  right-continuous paths is of class DL. It is of class D if and only if it is uniformly integrable
  (`MeasureTheory.Martingale.isClassD_iff_uniformIntegrable`).
* `MeasureTheory.Submartingale.isClassDL_of_ae_isRightContinuous`,
  `MeasureTheory.Submartingale.isClassD_iff_uniformIntegrable`: the same two statements for a real
  submartingale bounded below by an integrable function, in particular for a nonnegative one.
* `TauCeti.isClassD_of_ae_eq_condExp`: a process with almost surely right-continuous paths of the
  form `M_t = E[ξ | ℱ_t]` almost surely, for an integrable `ξ`, is of class D.

## References

* I. Karatzas, S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Springer, 1991, §1.4, Definition 1.4.8.
-/

public section

open Filter
open scoped Topology

namespace TauCeti

open _root_.MeasureTheory

variable {Ω ι E : Type*} {mΩ : MeasurableSpace Ω} [Preorder ι] [Nonempty ι]
  [NormedAddCommGroup E] {X : ι → Ω → E} {ℱ : Filtration ι mΩ} {μ : Measure Ω}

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

end TauCeti

namespace TauCeti

open _root_.MeasureTheory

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

/-- A process with almost surely right-continuous paths is of class DL as soon as, for every horizon
`T`, its values at the countable-range stopping times bounded by `T` are uniformly integrable. -/
theorem isClassDL_of_uniformIntegrable_countable_range
    (hcont : ∀ᵐ ω ∂μ, IsRightContinuous (M · ω))
    (hui : ∀ T, UniformIntegrable (fun ρ : {ρ : BoundedStoppingTime ℱ T //
      (Set.range ρ.val).Countable} ↦ stoppedValue M ρ.val.val) 1 μ) : IsClassDL M ℱ μ := by
  intro T
  choose ρ hc hlim using fun τ : BoundedStoppingTime ℱ T ↦
    τ.exists_seq_countable_range_ae_tendsto hcont
  exact ((hui T).uniformIntegrable_of_ae_tendsto atTop).comp fun τ : BoundedStoppingTime ℱ T ↦
    ⟨stoppedValue M τ.val, fun n ↦ ⟨ρ τ n, hc τ n⟩, hlim τ⟩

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

variable [IsFiniteMeasure μ]

section Banach

variable [NormedSpace ℝ E] [CompleteSpace E]

/-- A martingale with almost surely right-continuous paths is of class DL: at countable-range
stopping times bounded by `T` its values are conditional expectations of `M_T`, and its values at
the other stopping times bounded by `T` are almost sure limits of these. -/
theorem _root_.MeasureTheory.Martingale.isClassDL_of_ae_isRightContinuous (hM : Martingale M ℱ μ)
    (hcont : ∀ᵐ ω ∂μ, IsRightContinuous (fun t ↦ M t ω)) : IsClassDL M ℱ μ :=
  isClassDL_of_uniformIntegrable_countable_range hcont fun T ↦
    hM.uniformIntegrable_stoppedValue_of_countable_range
      (ρ := fun ρ : {ρ : BoundedStoppingTime ℱ T // (Set.range ρ.val).Countable} ↦ ρ.val.val)
      (fun ρ ↦ ρ.val.property.1) (fun ρ ↦ ρ.property) (fun ρ ↦ ρ.val.property.2) le_rfl
      ENNReal.one_ne_top (memLp_one_iff_integrable.2 (hM.integrable T))

/-- A martingale with almost surely right-continuous paths is of class D if and only if it is
uniformly integrable. -/
theorem _root_.MeasureTheory.Martingale.isClassD_iff_uniformIntegrable (hM : Martingale M ℱ μ)
    (hcont : ∀ᵐ ω ∂μ, IsRightContinuous (M · ω)) :
    IsClassD M ℱ μ ↔ UniformIntegrable M 1 μ := by
  refine ⟨fun h ↦ h.uniformIntegrable.comp fun t ↦
    (BoundedStoppingTime.const (le_refl t)).toFiniteHorizonStoppingTime, fun h ↦ ?_⟩
  refine isClassD_of_uniformIntegrable_countable_range hcont ?_
  choose T hT using fun ρ : {ρ : FiniteHorizonStoppingTime ℱ // (Set.range ρ.val).Countable} ↦
    ρ.val.property.2
  -- At a countable-range time `ρ ≤ T ρ`, the value of `M` is `E[M_{T ρ} | ℱ_ρ]`.
  exact ((h.comp T).condExp le_rfl ENNReal.one_ne_top fun ρ ↦
    ρ.val.property.1.measurableSpace).ae_eq fun ρ ↦
      (hM.stoppedValue_ae_eq_condExp_of_le_const_of_countable_range ρ.val.property.1 (hT ρ)
        ρ.property).symm

/-- A process with almost surely right-continuous paths that is, at each time, almost surely the
conditional expectation `M_t = E[ξ | ℱ_t]` of one integrable variable `ξ` is of class D. The process
itself need not be adapted. -/
theorem isClassD_of_ae_eq_condExp
    (hcont : ∀ᵐ ω ∂μ, IsRightContinuous (fun t ↦ M t ω)) {ξ : Ω → E}
    (hξ : Integrable ξ μ) (hMξ : ∀ t, M t =ᵐ[μ] μ[ξ | ℱ t]) : IsClassD M ℱ μ := by
  refine isClassD_of_uniformIntegrable_countable_range hcont ?_
  refine ((memLp_one_iff_integrable.2 hξ).uniformIntegrable_condExp le_rfl ENNReal.one_ne_top
    (fun ρ ↦ ρ.val.property.1.measurableSpace_le)).ae_eq fun ρ ↦ ?_
  obtain ⟨T, hT⟩ := ρ.val.property.2
  -- At a countable-range time, `M` takes the value of the martingale `t ↦ E[ξ | ℱ_t]`.
  exact ((stoppedValue_ae_eq_of_countable_range hMξ ρ.property).trans
    (((martingale_condExp ξ ℱ μ).stoppedValue_ae_eq_condExp_of_le_const_of_countable_range
      ρ.val.property.1 hT ρ.property).trans
    (condExp_condExp_of_le (ρ.val.property.1.measurableSpace_le_of_le_const hT)
      (ℱ.le T)))).symm

end Banach

section Submartingale

variable {X : ι → Ω → ℝ} {Z : Ω → ℝ}

/-- A real submartingale with almost surely right-continuous paths which is bounded below by an
integrable function, for instance a nonnegative one, is of class DL. The lower bound cannot be
omitted: the negative of a nonnegative continuous local martingale which is not a martingale is a
submartingale, and it is not of class DL. -/
theorem _root_.MeasureTheory.Submartingale.isClassDL_of_ae_isRightContinuous
    (hX : Submartingale X ℱ μ) (hcont : ∀ᵐ ω ∂μ, IsRightContinuous (X · ω))
    (hZ : Integrable Z μ) (hZX : ∀ t, Z ≤ᵐ[μ] X t) : IsClassDL X ℱ μ :=
  isClassDL_of_uniformIntegrable_countable_range hcont fun _ ↦
    hX.uniformIntegrable_stoppedValue_of_countable_range (fun ρ ↦ ρ.val.property.1)
      (fun ρ ↦ ρ.property) (fun ρ ↦ .of_forall ρ.val.property.2) hZ fun t _ ↦ hZX t

/-- A real submartingale with almost surely right-continuous paths which is bounded below by an
integrable function, for instance a nonnegative one, is of class D if and only if it is uniformly
integrable. -/
theorem _root_.MeasureTheory.Submartingale.isClassD_iff_uniformIntegrable
    (hX : Submartingale X ℱ μ) (hcont : ∀ᵐ ω ∂μ, IsRightContinuous (X · ω))
    (hZ : Integrable Z μ) (hZX : ∀ t, Z ≤ᵐ[μ] X t) :
    IsClassD X ℱ μ ↔ UniformIntegrable X 1 μ := by
  refine ⟨fun h ↦ h.uniformIntegrable.comp fun t ↦
    (BoundedStoppingTime.const (le_refl t)).toFiniteHorizonStoppingTime, fun h ↦ ?_⟩
  refine isClassD_of_uniformIntegrable_countable_range hcont ?_
  choose T hT using fun ρ : {ρ : FiniteHorizonStoppingTime ℱ // (Set.range ρ.val).Countable} ↦
    ρ.val.property.2
  -- At a countable-range time `ρ ≤ T ρ`, `|X_ρ|` is at most `|Z| + |E[X_{T ρ} | ℱ_ρ]|`.
  have hUI := (uniformIntegrable_const (ι := {ρ : FiniteHorizonStoppingTime ℱ //
    (Set.range ρ.val).Countable}) le_rfl ENNReal.one_ne_top
      (memLp_one_iff_integrable.2 hZ.norm)).add
    (((h.comp T).condExp le_rfl ENNReal.one_ne_top fun ρ ↦
      ρ.val.property.1.measurableSpace).ae_mono (V := fun ρ ω ↦
        ‖(μ[X (T ρ) | ρ.val.property.1.measurableSpace]) ω‖)
      (fun _ ↦ integrable_condExp.norm.aestronglyMeasurable)
      fun _ ↦ .of_forall fun _ ↦ (eNorm_norm _).le)
  refine hUI.ae_mono (fun ρ ↦
    ((hX.stronglyAdapted.stronglyMeasurable_stoppedValue_of_countable_range ρ.val.property.1
      ρ.property).mono ρ.val.property.1.measurableSpace_le).aestronglyMeasurable) fun ρ ↦ ?_
  filter_upwards [hX.norm_stoppedValue_ae_le_of_countable_range ρ.val.property.1 ρ.property
    (.of_forall (hT ρ)) fun t _ ↦ hZX t] with ω hω
  exact eNorm_le_iff_norm_le.2 (hω.trans (Real.le_norm_self _))

end Submartingale

end TauCeti

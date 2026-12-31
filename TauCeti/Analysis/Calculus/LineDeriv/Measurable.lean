/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.Analysis.Calculus.LineDeriv.Measurable
public import Mathlib.Topology.EMetricSpace.Lipschitz
import TauCeti.Analysis.Calculus.FDeriv.Measurable

/-!
# Measurability of almost-everywhere line derivatives

Let `μ` be a translation-invariant measure on a module `E` over a nontrivially normed field `𝕜`,
with continuous translations and scalar multiplication, measurable translations, and measurable
open sets. Let `u : E → F` be a.e.-strongly measurable on a set `s` that is a neighbourhood of
almost every point of a set `t`. If `u` has a line derivative `u' x` in a fixed direction `v` at
almost every point of `t`, then `u'` is a.e.-strongly measurable on `t`
(`MeasureTheory.AEStronglyMeasurable.of_ae_hasLineDerivAt_of_mem_nhds`). Neither set needs to be
open or measurable. The proof extends `u` from `interior s` by zero, uses translation invariance
to make every translated slice a.e.-strongly measurable, and applies the parameter-derivative
measurability theorem.

The open-set result `MeasureTheory.AEStronglyMeasurable.of_ae_hasLineDerivAt` is the special case
`t = s` with `s` open. If `u` is moreover locally Lipschitz on `s` and `E` is seminormed, then
`u'` is essentially locally bounded there (near each point it is bounded almost everywhere by
`C * ‖v‖` for a local Lipschitz constant `C`), hence locally integrable provided `μ` is locally
finite and `SecondCountableTopologyEither E F` holds
(`LocallyLipschitzOn.locallyIntegrableOn_of_ae_hasLineDerivAt`).

Mathlib's `aestronglyMeasurable_lineDeriv` covers `lineDeriv` of a globally continuous function.
The results here only ask for measurability on `s` and for a line derivative almost everywhere, with
an arbitrary candidate `u'`; this is the form in which a.e. derivatives of locally Lipschitz
functions (Rademacher's theorem) enter the theory of weak derivatives.

Finally, over a locally compact field `𝕜`, multiplying an integrable function by the line
derivative of a Lipschitz function `E → 𝕜` keeps it integrable
(`LipschitzWith.integrable_lineDeriv_smul`), and the norm of the integral of the product is at most
`K * ‖v‖ * ∫ ‖g‖` for the Lipschitz constant `K`
(`LipschitzWith.norm_integral_lineDeriv_smul_le`).
-/

public section

open MeasureTheory Metric Set Filter
open scoped Topology NNReal

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [MeasurableSpace E] {μ : Measure E}
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {s t : Set E} {v : E} {u u' : E → F}

variable [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [ContinuousConstVAdd E E]
  [ContinuousSMul 𝕜 E] [OpensMeasurableSpace E] [MeasurableAdd E] [μ.IsAddRightInvariant] in
/-- An almost-everywhere line derivative on `t` is almost-everywhere strongly measurable if the
source is almost-everywhere strongly measurable on a set that is a neighbourhood of almost
every point of `t`. Neither set needs to be open or measurable. -/
theorem MeasureTheory.AEStronglyMeasurable.of_ae_hasLineDerivAt_of_mem_nhds
    (hu : AEStronglyMeasurable u (μ.restrict s))
    (hst : ∀ᵐ x ∂μ.restrict t, s ∈ 𝓝 x)
    (h : ∀ᵐ x ∂μ.restrict t, HasLineDerivAt 𝕜 u (u' x) x v) :
    AEStronglyMeasurable u' (μ.restrict t) := by
  have hw : AEStronglyMeasurable ((interior s).indicator u) μ :=
    (aestronglyMeasurable_indicator_iff isOpen_interior.measurableSet).2
      (hu.mono_set interior_subset)
  have hD : ∀ᵐ x ∂μ.restrict t,
      HasDerivAt (fun r : 𝕜 ↦ (interior s).indicator u (x + r • v)) (u' x) 0 := by
    filter_upwards [h, hst] with x hx hxs
    apply HasDerivAt.congr_of_eventuallyEq hx
    have hlim : Tendsto (fun r : 𝕜 ↦ x + r • v) (𝓝 0) (𝓝 x) :=
      ((continuous_id.smul continuous_const).const_vadd x).tendsto' 0 x (by simp)
    exact (hlim.eventually (isOpen_interior.mem_nhds
      (mem_interior_iff_mem_nhds.2 hxs))).mono fun r hr ↦ indicator_of_mem hr u
  refine (TauCeti.aestronglyMeasurable_deriv_of_ae_differentiableAt
    (.of_forall fun r ↦ (hw.comp_quasiMeasurePreserving
      (measurePreserving_add_right μ (r • v)).quasiMeasurePreserving).restrict)
    (hD.mono fun _ hx ↦ hx.differentiableAt)).congr (hD.mono fun _ hx ↦ hx.deriv)

variable [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [ContinuousConstVAdd E E]
  [ContinuousSMul 𝕜 E] [OpensMeasurableSpace E] [MeasurableAdd E] in
/-- For a translation-invariant measure `μ`, an almost-everywhere line derivative of a function
a.e.-strongly measurable on an open set `s` is a.e.-strongly measurable on `s`. -/
theorem MeasureTheory.AEStronglyMeasurable.of_ae_hasLineDerivAt [μ.IsAddRightInvariant]
    (hu : AEStronglyMeasurable u (μ.restrict s)) (hs : IsOpen s)
    (h : ∀ᵐ x ∂μ, x ∈ s → HasLineDerivAt 𝕜 u (u' x) x v) :
    AEStronglyMeasurable u' (μ.restrict s) := by
  exact hu.of_ae_hasLineDerivAt_of_mem_nhds
    ((ae_restrict_mem hs.measurableSet).mono fun x hx ↦ hs.mem_nhds hx)
    ((ae_restrict_iff' hs.measurableSet).2 h)

variable [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [OpensMeasurableSpace E] [MeasurableAdd E] in
/-- For a locally finite, translation-invariant measure `μ`, assuming
`SecondCountableTopologyEither E F`, an almost-everywhere line derivative of a function locally
Lipschitz on an open set `s` is locally integrable on `s`: it is measurable, and near each point it
is bounded almost everywhere by `C * ‖v‖` for a local Lipschitz constant `C`. -/
theorem LocallyLipschitzOn.locallyIntegrableOn_of_ae_hasLineDerivAt
    [SecondCountableTopologyEither E F] [μ.IsAddRightInvariant] [IsLocallyFiniteMeasure μ]
    (hu : LocallyLipschitzOn s u) (hs : IsOpen s)
    (h : ∀ᵐ x ∂μ, x ∈ s → HasLineDerivAt 𝕜 u (u' x) x v) :
    LocallyIntegrableOn u' s μ := by
  have hm := (hu.continuousOn.aestronglyMeasurable hs.measurableSet).of_ae_hasLineDerivAt hs h
  intro x hx
  obtain ⟨C, l, hl, hC⟩ := hu hx
  rw [hs.nhdsWithin_eq hx] at hl
  obtain ⟨m, hm', hμm⟩ := μ.finiteAt_nhds x
  obtain ⟨r, hr, hrl⟩ := Metric.mem_nhds_iff.1 (inter_mem (inter_mem hl hm') (hs.mem_nhds hx))
  refine ⟨ball x r, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hr),
    hm.mono_set fun y hy => (hrl hy).2, .restrict_of_bounded (C := C * ‖v‖)
      ((measure_mono fun y hy => (hrl hy).1.2).trans_lt hμm) ?_⟩
  filter_upwards [ae_restrict_of_ae h, ae_restrict_mem measurableSet_ball] with y hy hyB
  -- Estimate the derivative along the line directly, allowing a seminormed domain.
  have hd := hy (hrl hyB).2
  rw [HasLineDerivAt] at hd
  apply hd.le_of_lip' (by positivity)
  have hlim : Tendsto (fun t : 𝕜 => y + t • v) (𝓝 0) (𝓝 y) :=
    (by fun_prop : Continuous fun t : 𝕜 => y + t • v).tendsto' 0 y (by simp)
  filter_upwards [hlim.eventually (isOpen_ball.mem_nhds hyB)] with t ht
  have hb := hC.norm_sub_le (hrl ht).1.1 (hrl hyB).1.1
  simpa [norm_smul, mul_assoc, mul_comm, mul_left_comm] using hb

variable [LocallyCompactSpace 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [OpensMeasurableSpace E]
  {g : E → F} {ψ : E → 𝕜} {K : ℝ≥0} in
/-- Over a locally compact field `𝕜`, multiplying an integrable function by the line derivative of
a Lipschitz function `ψ : E → 𝕜` keeps it integrable. -/
theorem LipschitzWith.integrable_lineDeriv_smul
    (hψ : LipschitzWith K ψ) (hg : Integrable g μ) :
    Integrable (fun x => lineDeriv 𝕜 ψ x v • g x) μ := by
  -- A locally compact normed field is proper, hence complete and second countable, as Mathlib's
  -- measurability of `lineDeriv` requires.
  have : ProperSpace 𝕜 := .of_locallyCompactSpace 𝕜
  exact hg.bdd_smul (K * ‖v‖) (aestronglyMeasurable_lineDeriv hψ.continuous μ)
    (Eventually.of_forall fun _ => norm_lineDeriv_le_of_lipschitz 𝕜 hψ)

variable [NormedSpace ℝ F] [NormedAddCommGroup E] [NormedSpace 𝕜 E] {g : E → F} {ψ : E → 𝕜}
  {K : ℝ≥0} in
/-- The integral of the line derivative of a `K`-Lipschitz function `ψ : E → 𝕜` in the direction `v`
against an integrable function `g` is at most `K * ‖v‖ * ∫ ‖g‖`. -/
theorem LipschitzWith.norm_integral_lineDeriv_smul_le (hψ : LipschitzWith K ψ) (v : E)
    (hg : Integrable g μ) :
    ‖∫ x, lineDeriv 𝕜 ψ x v • g x ∂μ‖ ≤ K * ‖v‖ * ∫ x, ‖g x‖ ∂μ := by
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le (hg.norm.const_mul _) (.of_forall fun x ↦ ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (norm_lineDeriv_le_of_lipschitz 𝕜 hψ) (norm_nonneg _)

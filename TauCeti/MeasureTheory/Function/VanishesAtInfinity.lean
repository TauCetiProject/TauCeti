/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Functions vanishing at infinity almost everywhere

Let `μ` be a measure on a space `E` with a bornology. A function `f` from `E` to a topological space
with a zero *vanishes at infinity* for `μ` when it tends to `0` along the filter
`cobounded E ⊓ ae μ`. For a normed codomain this says that for every `ε > 0` there is a bounded set
outside which `‖f‖ ≤ ε` almost everywhere. In a normed space `E` the bounded set can be taken to be
a ball. The condition only depends on the class
of `f` modulo null sets; for a continuous function and a measure positive on nonempty open sets
it says that `f x → 0` as `‖x‖ → ∞`.

This is an `L^∞` condition, not an integrability condition: an essentially bounded function
vanishes at infinity exactly when its truncations to balls converge to it in `L^∞`, and an
integrable bounded function need not vanish at infinity.

## Main definitions

* `MeasureTheory.VanishesAtInfinity f μ`: the function `f` tends to zero along
  `cobounded E ⊓ ae μ`.

## Main results

* `MeasureTheory.vanishesAtInfinity_iff_forall_exists_ae_norm_le`: the description by balls.
* `MeasureTheory.VanishesAtInfinity.add`, `.neg`, `.sub`, `.const_smul`: the linear structure.
* `MeasureTheory.VanishesAtInfinity.star`: the star of a function vanishing at infinity.
* `MeasureTheory.vanishesAtInfinity_of_isBounded`: functions with bounded support.
* `MeasureTheory.VanishesAtInfinity.smul_isBoundedUnder`,
  `MeasureTheory.VanishesAtInfinity.isBoundedUnder_smul`: products with essentially bounded
  functions.
* `Continuous.vanishesAtInfinity_iff_tendsto`: the case of a continuous function.
* `MeasureTheory.memLp_toLp_indicator_closedBall`: the truncation of an `L^∞` class to a ball
  lies in every `L^p`, for a measure finite on compact sets of a proper space.
* `MeasureTheory.vanishesAtInfinity_iff_tendsto_toLp_indicator_closedBall`: an `L^∞` class vanishes
  at infinity exactly when its truncations to balls converge to it in `L^∞`.

## References

* G. Teschl, *Mathematical Methods in Quantum Mechanics*, Lemma 7.11.
-/

public section

open Bornology Filter Metric Set
open scoped ENNReal Topology

namespace MeasureTheory

section Bornology

variable {E F G 𝕜 : Type*} [Bornology E] [MeasurableSpace E] {f g : E → F} {μ : Measure E}

section Topology

variable [TopologicalSpace F]

section Zero

variable [Zero F]

/-- A function `f` **vanishes at infinity** for the measure `μ` when for every neighbourhood `U` of
`0` there is a bounded set outside which `f x ∈ U` for almost every `x`. For a normed codomain, this
says that for every `ε > 0` there is a bounded set outside which `‖f‖ < ε` almost everywhere. -/
def VanishesAtInfinity (f : E → F) (μ : Measure E) : Prop :=
  Tendsto f (cobounded E ⊓ ae μ) (𝓝 0)

theorem vanishesAtInfinity_def : VanishesAtInfinity f μ ↔ Tendsto f (cobounded E ⊓ ae μ) (𝓝 0) :=
  Iff.rfl

/-- Vanishing at infinity only depends on the function modulo null sets. -/
theorem VanishesAtInfinity.congr_ae (hf : VanishesAtInfinity f μ) (h : f =ᵐ[μ] g) :
    VanishesAtInfinity g μ :=
  Tendsto.congr' (h.filter_mono inf_le_right) hf

/-- Vanishing at infinity only depends on the function modulo null sets. -/
theorem vanishesAtInfinity_congr_ae (h : f =ᵐ[μ] g) :
    VanishesAtInfinity f μ ↔ VanishesAtInfinity g μ :=
  ⟨fun hf ↦ hf.congr_ae h, fun hg ↦ hg.congr_ae h.symm⟩

@[simp]
theorem vanishesAtInfinity_zero : VanishesAtInfinity (0 : E → F) μ :=
  tendsto_const_nhds

/-- A function that tends to zero at infinity everywhere vanishes at infinity for every measure. -/
theorem vanishesAtInfinity_of_tendsto (hf : Tendsto f (cobounded E) (𝓝 0)) :
    VanishesAtInfinity f μ :=
  hf.mono_left inf_le_left

/-- **A function with bounded support vanishes at infinity.** -/
theorem vanishesAtInfinity_of_isBounded {s : Set E} (hs : IsBounded s)
    (hf : ∀ᵐ x ∂μ, x ∉ s → f x = 0) : VanishesAtInfinity f μ := by
  refine Tendsto.congr' ?_ tendsto_const_nhds
  filter_upwards [mem_inf_of_left (isBounded_def.1 hs), mem_inf_of_right hf] with x hx h
  exact (h hx).symm

theorem VanishesAtInfinity.const_smul [SMulZeroClass 𝕜 F] [ContinuousConstSMul 𝕜 F]
    (hf : VanishesAtInfinity f μ) (c : 𝕜) : VanishesAtInfinity (c • f) μ := by
  rw [vanishesAtInfinity_def] at hf ⊢
  simpa [Pi.smul_def] using hf.const_smul c

end Zero

theorem VanishesAtInfinity.add [AddMonoid F] [ContinuousAdd F] (hf : VanishesAtInfinity f μ)
    (hg : VanishesAtInfinity g μ) : VanishesAtInfinity (f + g) μ := by
  rw [vanishesAtInfinity_def] at hf hg ⊢
  simpa [Pi.add_def] using hf.add hg

section AddGroup

variable [AddGroup F]

theorem VanishesAtInfinity.neg [ContinuousNeg F] (hf : VanishesAtInfinity f μ) :
    VanishesAtInfinity (-f) μ := by
  rw [vanishesAtInfinity_def] at hf ⊢
  simpa [Pi.neg_def] using hf.neg

@[simp]
theorem vanishesAtInfinity_neg_iff [ContinuousNeg F] :
    VanishesAtInfinity (-f) μ ↔ VanishesAtInfinity f μ :=
  ⟨fun h ↦ neg_neg f ▸ h.neg, .neg⟩

theorem VanishesAtInfinity.sub [ContinuousSub F] (hf : VanishesAtInfinity f μ)
    (hg : VanishesAtInfinity g μ) : VanishesAtInfinity (f - g) μ := by
  rw [vanishesAtInfinity_def] at hf hg ⊢
  simpa [Pi.sub_def] using hf.sub hg

end AddGroup

section Star

variable [AddMonoid F] [StarAddMonoid F] [ContinuousStar F]

theorem VanishesAtInfinity.star (hf : VanishesAtInfinity f μ) :
    VanishesAtInfinity (star f) μ := by
  rw [vanishesAtInfinity_def] at hf ⊢
  simpa [Pi.star_def] using hf.star

@[simp]
theorem vanishesAtInfinity_star_iff : VanishesAtInfinity (star f) μ ↔ VanishesAtInfinity f μ :=
  ⟨fun h ↦ star_star f ▸ h.star, .star⟩

end Star

end Topology

variable [SeminormedAddCommGroup F] [SeminormedAddCommGroup G]

/-- A function dominated in norm by one that vanishes at infinity vanishes at infinity. -/
theorem VanishesAtInfinity.mono {g : E → G} (hf : VanishesAtInfinity f μ)
    (h : ∀ᵐ x ∂μ, ‖g x‖ ≤ ‖f x‖) : VanishesAtInfinity g μ :=
  squeeze_zero_norm' (h.filter_mono inf_le_right) (tendsto_zero_iff_norm_tendsto_zero.1 hf)

/-- Two functions of the same norm vanish at infinity together. -/
theorem vanishesAtInfinity_congr_norm {g : E → G} (h : ∀ᵐ x ∂μ, ‖f x‖ = ‖g x‖) :
    VanishesAtInfinity f μ ↔ VanishesAtInfinity g μ :=
  ⟨fun hf ↦ hf.mono (h.mono fun _ hx ↦ hx.ge), fun hg ↦ hg.mono (h.mono fun _ hx ↦ hx.le)⟩

section Smul

variable [NormedField 𝕜] [NormedSpace 𝕜 F] {a : E → 𝕜}

/-- The product of a scalar function vanishing at infinity with an essentially bounded function
vanishes at infinity. -/
theorem VanishesAtInfinity.smul_isBoundedUnder (ha : VanishesAtInfinity a μ)
    (hf : IsBoundedUnder (· ≤ ·) (ae μ) fun x ↦ ‖f x‖) : VanishesAtInfinity (a • f) μ :=
  Tendsto.zero_smul_isBoundedUnder_le ha (hf.mono inf_le_right)

/-- The product of an essentially bounded scalar function with a function vanishing at infinity
vanishes at infinity. -/
theorem VanishesAtInfinity.isBoundedUnder_smul (hf : VanishesAtInfinity f μ)
    (ha : IsBoundedUnder (· ≤ ·) (ae μ) fun x ↦ ‖a x‖) : VanishesAtInfinity (a • f) μ :=
  IsBoundedUnder.smul_tendsto_zero (ha.mono inf_le_right) hf

end Smul

end Bornology

section Normed

variable {E F : Type*} [SeminormedAddCommGroup E] [MeasurableSpace E] {μ : Measure E}

section Seminormed

variable [SeminormedAddCommGroup F] {f : E → F}

/-- **Vanishing at infinity in terms of balls**: for every `ε > 0` there is an `R` with `‖f‖ ≤ ε`
almost everywhere outside the ball of radius `R`. -/
theorem vanishesAtInfinity_iff_forall_exists_ae_norm_le :
    VanishesAtInfinity f μ ↔ ∀ ε > 0, ∃ R : ℝ, ∀ᵐ x ∂μ, R < ‖x‖ → ‖f x‖ ≤ ε := by
  rw [vanishesAtInfinity_def, NormedAddGroup.tendsto_nhds_zero]
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · obtain ⟨s, hs, t, ht, hst⟩ := mem_inf_iff_superset.1 (h ε hε)
    obtain ⟨R, -, hR⟩ := hasBasis_cobounded_norm.mem_iff.1 hs
    refine ⟨R, ?_⟩
    filter_upwards [ht] with x hx hRx
    exact (hst ⟨hR hRx.le, hx⟩ : ‖f x‖ < ε).le
  · obtain ⟨R, hR⟩ := h (ε / 2) (half_pos hε)
    filter_upwards [mem_inf_of_left (tendsto_norm_cobounded_atTop.eventually_gt_atTop R),
      mem_inf_of_right hR] with x hRx hx
    exact (hx hRx).trans_lt (half_lt_self hε)

/-- **A continuous function vanishes at infinity exactly when it tends to zero at infinity**, for a
measure that is positive on nonempty open sets. -/
theorem _root_.Continuous.vanishesAtInfinity_iff_tendsto [μ.IsOpenPosMeasure] (hf : Continuous f) :
    VanishesAtInfinity f μ ↔ Tendsto f (cobounded E) (𝓝 0) := by
  refine ⟨fun h ↦ NormedAddGroup.tendsto_nhds_zero.2 fun ε hε ↦ ?_,
    vanishesAtInfinity_of_tendsto⟩
  obtain ⟨R, hR⟩ := vanishesAtInfinity_iff_forall_exists_ae_norm_le.1 h (ε / 2) (half_pos hε)
  -- The open set where the bound fails is null, hence empty.
  have hopen : IsOpen {x | R < ‖x‖ ∧ ε / 2 < ‖f x‖} :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_const hf.norm)
  have hempty : {x | R < ‖x‖ ∧ ε / 2 < ‖f x‖} = ∅ := by
    refine hopen.eq_empty_of_measure_zero (μ := μ) (measure_mono_null (fun x hx ↦ ?_) (ae_iff.1 hR))
    exact fun h ↦ (h hx.1).not_gt hx.2
  filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop R] with x hx
  refine lt_of_le_of_lt (not_lt.1 fun h ↦ ?_) (half_lt_self hε)
  exact (hempty ▸ (⟨hx, h⟩ : x ∈ {x | R < ‖x‖ ∧ ε / 2 < ‖f x‖}) : x ∈ (∅ : Set E))

end Seminormed

variable [NormedAddCommGroup F]

/-- **The truncation of an `L^∞` class to a ball lies in `L^p` for every exponent `p`**, for a
measure finite on compact sets of a proper space. -/
theorem memLp_toLp_indicator_closedBall [OpensMeasurableSpace E] [ProperSpace E]
    [IsFiniteMeasureOnCompacts μ] (a : Lp F ∞ μ) (R : ℝ) (p : ℝ≥0∞) :
    MemLp (((Lp.memLp a).indicator
      (measurableSet_closedBall (x := (0 : E)) (ε := R)).nullMeasurableSet).toLp _) p μ :=
  (memLp_indicator_of_memLp_top (Lp.memLp a) measurableSet_closedBall.nullMeasurableSet
    measure_closedBall_lt_top.ne p).ae_eq
      ((Lp.memLp a).indicator measurableSet_closedBall.nullMeasurableSet).coeFn_toLp.symm

/-- **The truncations of an `L^∞` class vanishing at infinity to balls converge to it in `L^∞`.** -/
theorem VanishesAtInfinity.tendsto_toLp_indicator_closedBall [OpensMeasurableSpace E]
    {a : Lp F ∞ μ} (ha : VanishesAtInfinity a μ) :
    Tendsto (fun R : ℝ ↦ ((Lp.memLp a).indicator
      (measurableSet_closedBall (x := (0 : E)) (ε := R)).nullMeasurableSet).toLp _)
      atTop (𝓝 a) := by
  refine Metric.tendsto_atTop.2 fun ε hε ↦ ?_
  obtain ⟨R, hR⟩ := vanishesAtInfinity_iff_forall_exists_ae_norm_le.1 ha (ε / 2) (half_pos hε)
  refine ⟨R, fun r hr ↦
    (Lp.dist_le_of_ae_dist_le_top (half_pos hε).le ?_).trans_lt (half_lt_self hε)⟩
  have hmem := (Lp.memLp a).indicator
    (measurableSet_closedBall (x := (0 : E)) (ε := r)).nullMeasurableSet
  filter_upwards [hmem.coeFn_toLp, hR] with x h₁ h₂
  rw [h₁]
  by_cases hx : x ∈ closedBall (0 : E) r
  · rw [indicator_of_mem hx, dist_self]
    exact (half_pos hε).le
  · rw [indicator_of_notMem hx, dist_zero_left]
    exact h₂ (hr.trans_lt (not_le.1 (mem_closedBall_zero_iff.not.1 hx)))

/-- **An `L^∞` class vanishes at infinity exactly when its truncations to balls converge to it in
`L^∞`.** -/
theorem vanishesAtInfinity_iff_tendsto_toLp_indicator_closedBall [OpensMeasurableSpace E]
    {a : Lp F ∞ μ} : VanishesAtInfinity a μ ↔
      Tendsto (fun R : ℝ ↦ ((Lp.memLp a).indicator
        (measurableSet_closedBall (x := (0 : E)) (ε := R)).nullMeasurableSet).toLp _)
          atTop (𝓝 a) := by
  refine ⟨VanishesAtInfinity.tendsto_toLp_indicator_closedBall, fun h ↦
    vanishesAtInfinity_iff_forall_exists_ae_norm_le.2 fun ε hε ↦ ?_⟩
  obtain ⟨R, hR⟩ := (Metric.tendsto_nhds.1 h ε hε).exists
  have hmem := (Lp.memLp a).indicator
    (measurableSet_closedBall (x := (0 : E)) (ε := R)).nullMeasurableSet
  refine ⟨R, ?_⟩
  filter_upwards [hmem.coeFn_toLp, Lp.ae_dist_le_dist_top (hmem.toLp _) a] with x h₁ h₂ hx
  rw [h₁, indicator_of_notMem (mem_closedBall_zero_iff.not.2 hx.not_ge), dist_zero_left] at h₂
  exact h₂.trans hR.le

end Normed

end MeasureTheory

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.Analysis.Normed.Module.Ball
import TauCeti.Data.ENNReal.Operations
import TauCeti.MeasureTheory.Function.Lp.Dilation
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Function.Lp.Translation
import TauCeti.MeasureTheory.Function.LpSeminorm.AddMeasure
import TauCeti.MeasureTheory.Measure.InterBall

/-!
# Concentration radii of `Lᵖ` functions

Let `f` be a function on a metric measure space, `p` an exponent and `η` a threshold. This file
measures at which scales the `Lᵖ` mass of `f` concentrates.

* The **inner concentration radius** of `f` on a set `s` is the supremum of the radii `r > 0` such
  that `‖f‖_{Lᵖ(B(x, r) ∩ s)} ≤ η` for every centre `x ∈ s`
  (`MeasureTheory.innerConcentrationRadius`). It is `∞` when the whole `Lᵖ(s)` norm of `f` is at
  most `η`, and `0` when no radius works.
* The **outer concentration radius** of `f` is the infimum of the radii `r > 0` such that
  `‖f‖_{Lᵖ(X ∖ B(x, r))} ≤ η` for some centre `x` (`MeasureTheory.outerConcentrationRadius`).

A real radius `r` is at most the inner radius exactly when every ball of radius `r` centred in `s`
carries at most `η` (`MeasureTheory.ofReal_le_innerConcentrationRadius_iff`), because the open ball
is the increasing union of the smaller concentric balls
(`MeasureTheory.eLpNorm_restrict_iUnion_of_directed`). So the supremum defining the inner radius is
attained when it is positive and finite.

For a finite exponent and a measure vanishing on points, the `Lᵖ` mass of `f ∈ Lᵖ(s)` does not
concentrate at points: the finite measure with density `‖f‖ ^ p` on `s` is uniformly small on balls
of small radius, so the inner radius is positive for every threshold `η > 0`
(`MeasureTheory.innerConcentrationRadius_pos`). Dually, `f ∈ Lᵖ` has small `Lᵖ` mass outside large
balls, so the outer radius is finite (`MeasureTheory.outerConcentrationRadius_lt_top`). For an
additive Haar measure in dimension `n` and an exponent `p`, the dilation `x ↦ a f (c x)` with
`c ≠ 0` and `|a| = |c| ^ (n / p)` preserves the `Lᵖ` mass of corresponding balls, so it divides both
radii by `|c|` (`MeasureTheory.Measure.innerConcentrationRadius_smul_comp_smul`,
`MeasureTheory.Measure.outerConcentrationRadius_smul_comp_smul`). For a translation-invariant
measure, translations preserve both radii (`MeasureTheory.innerConcentrationRadius_comp_add_right`,
`MeasureTheory.outerConcentrationRadius_comp_add_right`).

For the curvature `F` of a connection on `ℝ^d` with the critical exponent `p = d / 2` these are the
concentration radii of Oh and Tataru, which fix the scale of Uhlenbeck's gauges on balls and of the
good global gauge.

## References

* S.-J. Oh and D. Tataru, *The hyperbolic Yang–Mills equation for connections in an arbitrary
  topological class*, Comm. Math. Phys. 365 (2019), arXiv:1709.08604, Section 1.
-/

public section

noncomputable section

open Filter Metric Module Set Topology
open scoped ENNReal

namespace MeasureTheory

section Definitions

variable {α ε : Type*} [PseudoMetricSpace α] {m : MeasurableSpace α} [TopologicalSpace ε]
  [ENorm ε] {f g : α → ε} {p η η' : ℝ≥0∞} {s : Set α} {μ : Measure α}

/-- The **inner concentration radius** of `f` in `Lᵖ` at the threshold `η` on the set `s`: the
supremum of the radii `r > 0` such that `‖f‖_{Lᵖ(B(x, r) ∩ s)} ≤ η` for every `x ∈ s`. It is `0`
when no radius works and `∞` when every radius works. When it is positive and finite, the supremum
is attained (`MeasureTheory.ofReal_le_innerConcentrationRadius_iff`). -/
def innerConcentrationRadius (f : α → ε) (p η : ℝ≥0∞) (s : Set α)
    (μ : Measure α := by volume_tac) : ℝ≥0∞ :=
  ⨆ (r : ℝ) (_ : 0 < r) (_ : ∀ x ∈ s, eLpNorm f p (μ.restrict (ball x r ∩ s)) ≤ η),
    ENNReal.ofReal r

/-- The **outer concentration radius** of `f` in `Lᵖ` at the threshold `η`: the infimum of the
radii `r > 0` such that `‖f‖_{Lᵖ(X ∖ B(x, r))} ≤ η` for some centre `x`. It is `∞` when no radius
works. -/
def outerConcentrationRadius (f : α → ε) (p η : ℝ≥0∞) (μ : Measure α := by volume_tac) :
    ℝ≥0∞ :=
  ⨅ (r : ℝ) (_ : 0 < r) (_ : ∃ x, eLpNorm f p (μ.restrict (ball x r)ᶜ) ≤ η), ENNReal.ofReal r

/-- The inner concentration radius as a supremum of radii. -/
theorem innerConcentrationRadius_def : innerConcentrationRadius f p η s μ =
    ⨆ (r : ℝ) (_ : 0 < r) (_ : ∀ x ∈ s, eLpNorm f p (μ.restrict (ball x r ∩ s)) ≤ η),
      ENNReal.ofReal r := by
  rfl

/-- The outer concentration radius as an infimum of radii. -/
theorem outerConcentrationRadius_def : outerConcentrationRadius f p η μ =
    ⨅ (r : ℝ) (_ : 0 < r) (_ : ∃ x, eLpNorm f p (μ.restrict (ball x r)ᶜ) ≤ η),
      ENNReal.ofReal r := by
  rfl

/-- A radius at which every ball centred in `s` carries at most `η` is at most the inner
concentration radius. -/
theorem ofReal_le_innerConcentrationRadius {r : ℝ}
    (h : ∀ x ∈ s, eLpNorm f p (μ.restrict (ball x r ∩ s)) ≤ η) :
    ENNReal.ofReal r ≤ innerConcentrationRadius f p η s μ := by
  rcases le_or_gt r 0 with hr | hr
  · simp [ENNReal.ofReal_of_nonpos hr]
  · exact le_iSup₂_of_le r hr (le_iSup_of_le h le_rfl)

/-- Below the inner concentration radius every ball centred in `s` carries at most `η`. A finite
inner concentration radius is itself allowed, by
`MeasureTheory.ofReal_le_innerConcentrationRadius_iff`. -/
theorem eLpNorm_restrict_ball_inter_le_of_lt_innerConcentrationRadius {r : ℝ}
    (h : ENNReal.ofReal r < innerConcentrationRadius f p η s μ) {x : α} (hx : x ∈ s) :
    eLpNorm f p (μ.restrict (ball x r ∩ s)) ≤ η := by
  simp only [innerConcentrationRadius, lt_iSup_iff] at h
  obtain ⟨ρ, -, hρ, hlt⟩ := h
  refine (eLpNorm_mono_measure f (Measure.restrict_mono_set μ ?_)).trans (hρ x hx)
  exact inter_subset_inter_left s (ball_subset_ball ((ENNReal.ofReal_lt_ofReal_iff'.1 hlt).1.le))

/-- A radius at which the complement of some ball carries at most `η` bounds the outer
concentration radius. -/
theorem outerConcentrationRadius_le_ofReal {r : ℝ} (x : α)
    (h : eLpNorm f p (μ.restrict (ball x r)ᶜ) ≤ η) :
    outerConcentrationRadius f p η μ ≤ ENNReal.ofReal r := by
  rcases lt_or_ge 0 r with hr | hr
  · exact iInf₂_le_of_le r hr (iInf_le_of_le ⟨x, h⟩ le_rfl)
  -- For `r ≤ 0` the ball is empty, so every positive radius works.
  rw [ball_eq_empty.2 hr, compl_empty] at h
  rw [ENNReal.ofReal_of_nonpos hr]
  refine le_of_forall_gt fun a ha ↦ ?_
  obtain ⟨ρ, -, hρ, hρa⟩ := ENNReal.lt_iff_exists_real_btwn.1 ha
  refine (iInf₂_le_of_le ρ (ENNReal.ofReal_pos.1 (zero_le.trans_lt hρ))
    (iInf_le_of_le ⟨x, ?_⟩ le_rfl)).trans_lt hρa
  exact (eLpNorm_mono_measure f (Measure.restrict_mono_set μ (subset_univ _))).trans h

/-- Above the outer concentration radius the complement of some ball carries at most `η`. -/
theorem exists_eLpNorm_restrict_compl_ball_le_of_outerConcentrationRadius_lt {r : ℝ}
    (h : outerConcentrationRadius f p η μ < ENNReal.ofReal r) :
    ∃ x, eLpNorm f p (μ.restrict (ball x r)ᶜ) ≤ η := by
  simp only [outerConcentrationRadius, iInf_lt_iff] at h
  obtain ⟨ρ, hρ, ⟨x, hx⟩, hlt⟩ := h
  refine ⟨x, (eLpNorm_mono_measure f (Measure.restrict_mono_set μ ?_)).trans hx⟩
  exact compl_subset_compl.2 (ball_subset_ball (ENNReal.ofReal_lt_ofReal_iff_of_nonneg
    hρ.le |>.1 hlt).le)

/-- The inner concentration radius increases with the threshold. -/
theorem monotone_innerConcentrationRadius :
    Monotone fun η ↦ innerConcentrationRadius f p η s μ :=
  fun _ _ hη ↦ iSup₂_mono fun _ _ ↦ iSup_le fun h ↦
    le_iSup_of_le (fun x hx ↦ (h x hx).trans hη) le_rfl

/-- The outer concentration radius decreases as the threshold increases. -/
theorem antitone_outerConcentrationRadius :
    Antitone fun η ↦ outerConcentrationRadius f p η μ :=
  fun _ _ hη ↦ iInf₂_mono fun _ _ ↦ le_iInf fun ⟨x, h⟩ ↦
    iInf_le_of_le ⟨x, h.trans hη⟩ le_rfl

/-- The inner concentration radius only depends on `f` almost everywhere on `s`. -/
theorem innerConcentrationRadius_congr_ae (h : f =ᵐ[μ.restrict s] g) :
    innerConcentrationRadius f p η s μ = innerConcentrationRadius g p η s μ := by
  have hfg (x : α) (r : ℝ) :
      eLpNorm f p (μ.restrict (ball x r ∩ s)) = eLpNorm g p (μ.restrict (ball x r ∩ s)) :=
    eLpNorm_congr_ae (ae_restrict_of_ae_restrict_of_subset inter_subset_right h)
  simp only [innerConcentrationRadius, hfg]

/-- The outer concentration radius only depends on `f` almost everywhere. -/
theorem outerConcentrationRadius_congr_ae (h : f =ᵐ[μ] g) :
    outerConcentrationRadius f p η μ = outerConcentrationRadius g p η μ := by
  have hfg (x : α) (r : ℝ) :
      eLpNorm f p (μ.restrict (ball x r)ᶜ) = eLpNorm g p (μ.restrict (ball x r)ᶜ) :=
    eLpNorm_congr_ae (ae_restrict_of_ae h)
  simp only [outerConcentrationRadius, hfg]

/-- The inner concentration radius on a smaller set is larger. -/
theorem innerConcentrationRadius_anti_set {t : Set α} (hst : s ⊆ t) :
    innerConcentrationRadius f p η t μ ≤ innerConcentrationRadius f p η s μ :=
  iSup₂_mono fun _ _ ↦ iSup_le fun h ↦ le_iSup_of_le (fun x hx ↦ (eLpNorm_mono_measure f
    (Measure.restrict_mono_set μ (inter_subset_inter_right _ hst))).trans (h x (hst hx))) le_rfl

/-- The outer concentration radius for a smaller measure is smaller. -/
theorem outerConcentrationRadius_mono_measure {ν : Measure α} (h : μ ≤ ν) :
    outerConcentrationRadius f p η μ ≤ outerConcentrationRadius f p η ν :=
  iInf₂_mono fun _ _ ↦ le_iInf fun ⟨x, hx⟩ ↦
    iInf_le_of_le ⟨x, (eLpNorm_mono_measure f (Measure.restrict_mono_measure h _)).trans hx⟩ le_rfl

/-- If the whole `Lᵖ(s)` norm of `f` is at most `η`, every radius works, and the inner
concentration radius is `∞`. -/
theorem innerConcentrationRadius_eq_top (h : eLpNorm f p (μ.restrict s) ≤ η) :
    innerConcentrationRadius f p η s μ = ⊤ := by
  refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_
  rw [← ENNReal.ofReal_coe_nnreal]
  exact ofReal_le_innerConcentrationRadius fun x _ ↦
    (eLpNorm_mono_measure f (Measure.restrict_mono_set μ inter_subset_right)).trans h

/-- If the whole `Lᵖ` norm of `f` is at most `η`, every radius works, and the outer concentration
radius is `0`. -/
theorem outerConcentrationRadius_eq_zero [Nonempty α] (h : eLpNorm f p μ ≤ η) :
    outerConcentrationRadius f p η μ = 0 :=
  nonpos_iff_eq_zero.1 <| (outerConcentrationRadius_le_ofReal (r := 0) (Classical.arbitrary α)
    ((eLpNorm_mono_measure f Measure.restrict_le_self).trans h)).trans_eq ENNReal.ofReal_zero

/-- **`Lᵖ` mass does not escape to infinity.** For `p < ∞`, a function in `Lᵖ` on a nonempty space
has a finite outer concentration radius at every threshold `η > 0`. -/
theorem outerConcentrationRadius_lt_top [OpensMeasurableSpace α] [Nonempty α] (hp : p ≠ ∞)
    (hf : MemLp f p μ) (hη : 0 < η) : outerConcentrationRadius f p η μ < ⊤ := by
  have hlim := TauCeti.tendsto_eLpNorm_restrict_compl_ball hp hf (Classical.arbitrary α)
  obtain ⟨r, hr⟩ := (hlim.eventually (gt_mem_nhds hη)).exists
  exact (outerConcentrationRadius_le_ofReal _ hr.le).trans_lt ENNReal.ofReal_lt_top

end Definitions

section Indicator

variable {α ε : Type*} [PseudoMetricSpace α] {m : MeasurableSpace α} [TopologicalSpace ε]
  [ESeminormedAddMonoid ε] {p η : ℝ≥0∞} {s : Set α} {μ : Measure α}

/-- The outer concentration radius for the restriction of the measure to `s` is that of the
extension of `f` by zero outside `s`. -/
theorem outerConcentrationRadius_restrict (f : α → ε) (hs : NullMeasurableSet s μ) :
    outerConcentrationRadius f p η (μ.restrict s) =
      outerConcentrationRadius (s.indicator f) p η μ := by
  have h (x : α) (r : ℝ) : eLpNorm f p ((μ.restrict s).restrict (ball x r)ᶜ) =
      eLpNorm (s.indicator f) p (μ.restrict (ball x r)ᶜ) := by
    have hs' : NullMeasurableSet s (μ.restrict (ball x r)ᶜ) :=
      hs.mono_ac Measure.restrict_le_self.absolutelyContinuous
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hs', Measure.restrict_restrict₀ hs',
      Measure.restrict_restrict₀' hs, inter_comm]
  simp_rw [outerConcentrationRadius_def, h]

end Indicator

section Attainment

variable {α ε : Type*} [PseudoMetricSpace α] {m : MeasurableSpace α} [TopologicalSpace ε]
  [ENorm ε] [TopologicalSpace.PseudoMetrizableSpace ε] {f : α → ε} {p η : ℝ≥0∞}
  {s : Set α} {μ : Measure α}

/-- A real radius `r` is at most the inner concentration radius exactly when
`‖f‖_{Lᵖ(B(x, r) ∩ s)} ≤ η` for every `x ∈ s`. In particular the supremum defining the inner
concentration radius is attained when it is positive and finite. -/
theorem ofReal_le_innerConcentrationRadius_iff {r : ℝ} :
    ENNReal.ofReal r ≤ innerConcentrationRadius f p η s μ ↔
      ∀ x ∈ s, eLpNorm f p (μ.restrict (ball x r ∩ s)) ≤ η := by
  refine ⟨fun h x hx ↦ ?_, ofReal_le_innerConcentrationRadius⟩
  rcases le_or_gt r 0 with hr | hr
  · simp [ball_eq_empty.2 hr]
  -- The ball `B(x, r)` is the increasing union of the balls `B(x, u n)` with `u n ↗ r`.
  obtain ⟨u, hu, hu0, hur⟩ := exists_seq_strictMono_tendsto' hr
  have hball : ball x r ∩ s = ⋃ n, ball x (u n) ∩ s := by
    rw [← iUnion_inter]
    congr 1
    refine (iUnion_subset fun n ↦ ball_subset_ball (hu0 n).2.le).antisymm' fun y hy ↦ ?_
    obtain ⟨n, hn⟩ := (hur.eventually (lt_mem_nhds (mem_ball.1 hy))).exists
    exact mem_iUnion.2 ⟨n, mem_ball.2 hn⟩
  have hdir : Directed (· ⊆ ·) fun n ↦ ball x (u n) ∩ s :=
    Monotone.directed_le fun _ _ hmn ↦ inter_subset_inter_left s
      (ball_subset_ball (hu.monotone hmn))
  rw [hball, eLpNorm_restrict_iUnion_of_directed f hdir]
  refine iSup_le fun n ↦ eLpNorm_restrict_ball_inter_le_of_lt_innerConcentrationRadius
    (lt_of_lt_of_le ?_ h) hx
  exact (ENNReal.ofReal_lt_ofReal_iff hr).2 (hu0 n).2

end Attainment

section Positivity

variable {α ε : Type*} [MetricSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
  [TopologicalSpace ε] [ENorm ε] {f : α → ε} {p η : ℝ≥0∞} {s : Set α} {μ : Measure α}

/-- **`Lᵖ` mass does not concentrate at points.** For a measure vanishing on points, a function in
`Lᵖ(s)` with `p < ∞` has a positive inner concentration radius at every threshold `η > 0`: the
finite measure with density `‖f‖ ^ p` on `s` also vanishes on points, so small balls have uniformly
small measure (`TauCeti.exists_pos_forall_measure_ball_lt`). -/
theorem innerConcentrationRadius_pos [NullSingletonClass μ] (hp : p ≠ ∞)
    (hf : MemLp f p (μ.restrict s)) (hη : 0 < η) : 0 < innerConcentrationRadius f p η s μ := by
  have hmeas (x : α) (r : ℝ) : AEStronglyMeasurable f (μ.restrict (ball x r ∩ s)) :=
    hf.aestronglyMeasurable.mono_measure (Measure.restrict_mono_set μ inter_subset_right)
  rcases eq_or_ne p 0 with rfl | hp0
  · exact (ENNReal.ofReal_pos.2 one_pos).trans_le (ofReal_le_innerConcentrationRadius (r := 1)
      fun x _ ↦ (eLpNorm_exponent_zero (hmeas x 1)).trans_le zero_le)
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hfin : ∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂μ.restrict s ≠ ∞ :=
    ((eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hp0 hp hf.aestronglyMeasurable).1
      hf.eLpNorm_lt_top).ne
  have := isFiniteMeasure_withDensity hfin
  obtain ⟨r, hr, hball⟩ := TauCeti.exists_pos_forall_measure_ball_lt
    (μ := (μ.restrict s).withDensity fun x ↦ ‖f x‖ₑ ^ p.toReal)
    (ENNReal.rpow_pos_of_nonneg hη hq.le)
  refine (ENNReal.ofReal_pos.2 hr).trans_le (ofReal_le_innerConcentrationRadius fun x _ ↦ ?_)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp (hmeas x r), one_div,
    ENNReal.rpow_inv_le_iff hq, ← Measure.restrict_restrict measurableSet_ball,
    ← withDensity_apply _ measurableSet_ball]
  exact (hball x).le

end Positivity

section Translation

variable {α ε : Type*} [SeminormedAddCommGroup α] [MeasurableSpace α] [MeasurableAdd α]
  [TopologicalSpace ε] [ContinuousENorm ε] {p : ℝ≥0∞} (μ : Measure α) [μ.IsAddRightInvariant]

/-- **Translation invariance of the inner concentration radius.** For a right-invariant measure,
the translate `x ↦ f (x + b)` on `s - b` has the inner concentration radius of `f` on `s`. -/
theorem innerConcentrationRadius_comp_add_right (f : α → ε) (b : α) (η : ℝ≥0∞) (s : Set α) :
    innerConcentrationRadius (fun x ↦ f (x + b)) p η ((· + b) ⁻¹' s) μ =
      innerConcentrationRadius f p η s μ := by
  have hset (x : α) (r : ℝ) : ball x r ∩ (· + b) ⁻¹' s = (· + b) ⁻¹' (ball (x + b) r ∩ s) := by
    ext y
    simp
  simp_rw [innerConcentrationRadius_def, hset, eLpNorm_comp_add_right_restrict_preimage]
  refine iSup_congr fun r ↦ iSup_congr fun _ ↦ iSup_congr_Prop ⟨fun h y hy ↦ ?_,
    fun h x hx ↦ h _ hx⟩ fun _ ↦ rfl
  simpa using h (y - b) (by simpa using hy)

/-- **Translation invariance of the outer concentration radius.** For a right-invariant measure,
the translate `x ↦ f (x + b)` has the outer concentration radius of `f`. -/
theorem outerConcentrationRadius_comp_add_right (f : α → ε) (b : α) (η : ℝ≥0∞) :
    outerConcentrationRadius (fun x ↦ f (x + b)) p η μ = outerConcentrationRadius f p η μ := by
  have hball (x : α) (r : ℝ) : eLpNorm (fun y ↦ f (y + b)) p (μ.restrict (ball x r)ᶜ) =
      eLpNorm f p (μ.restrict (ball (x + b) r)ᶜ) := by
    rw [← eLpNorm_comp_add_right_restrict_preimage (mu := μ) f b]
    congr 3
    ext y
    simp
  simp_rw [outerConcentrationRadius_def, hball]
  refine iInf_congr fun r ↦ iInf_congr fun _ ↦ iInf_congr_Prop ⟨fun ⟨x, hx⟩ ↦ ⟨_, hx⟩,
    fun ⟨y, hy⟩ ↦ ⟨y - b, by simpa using hy⟩⟩ fun _ ↦ rfl

end Translation

end MeasureTheory

namespace MeasureTheory.Measure

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {p : ℝ≥0∞} {a c : ℝ}

/-- **Dilation of the inner concentration radius.** In dimension `n`, for `c ≠ 0` and
`|a| = |c| ^ (n / p)`, the dilate `x ↦ a f (c x)` on `c⁻¹ s` has inner concentration radius `|c|⁻¹`
times that of `f` on `s`. -/
theorem innerConcentrationRadius_smul_comp_smul (f : E → F) (hc : c ≠ 0)
    (ha : |a| = |c| ^ ((finrank ℝ E : ℝ) / p.toReal)) (η : ℝ≥0∞) (s : Set E) :
    innerConcentrationRadius (fun x ↦ a • f (c • x)) p η ((c • ·) ⁻¹' s) μ =
      ENNReal.ofReal |c|⁻¹ * innerConcentrationRadius f p η s μ := by
  rw [innerConcentrationRadius_def, innerConcentrationRadius_def]
  refine ENNReal.iSup_ofReal_eq_ofReal_inv_mul (abs_pos.2 hc) fun r _ ↦ ?_
  have hball (x : E) : (c • ·) ⁻¹' ball (c • x) (|c| * r) = ball x r := by
    simpa using TauCeti.preimage_smul_ball_smul_norm x (norm_pos_iff.2 hc) r
  have hset (x : E) : ball x r ∩ (c • ·) ⁻¹' s = (c • ·) ⁻¹' (ball (c • x) (|c| * r) ∩ s) := by
    rw [preimage_inter, hball]
  simp_rw [hset, eLpNorm_smul_comp_smul_restrict_preimage μ f hc ha]
  exact ((MulAction.surjective₀ hc).forall
    (p := fun y : E ↦ y ∈ s → eLpNorm f p (μ.restrict (ball y (|c| * r) ∩ s)) ≤ η)).symm

/-- **Dilation of the outer concentration radius.** In dimension `n`, for `c ≠ 0` and
`|a| = |c| ^ (n / p)`, the dilate `x ↦ a f (c x)` has outer concentration radius `|c|⁻¹` times that
of `f`. -/
theorem outerConcentrationRadius_smul_comp_smul (f : E → F) (hc : c ≠ 0)
    (ha : |a| = |c| ^ ((finrank ℝ E : ℝ) / p.toReal)) (η : ℝ≥0∞) :
    outerConcentrationRadius (fun x ↦ a • f (c • x)) p η μ =
      ENNReal.ofReal |c|⁻¹ * outerConcentrationRadius f p η μ := by
  rw [outerConcentrationRadius_def, outerConcentrationRadius_def]
  refine ENNReal.iInf_ofReal_eq_ofReal_inv_mul (abs_pos.2 hc) fun r _ ↦ ?_
  have hball (x : E) : (c • ·) ⁻¹' ball (c • x) (|c| * r) = ball x r := by
    simpa using TauCeti.preimage_smul_ball_smul_norm x (norm_pos_iff.2 hc) r
  have hset (x : E) : (ball x r)ᶜ = (c • ·) ⁻¹' (ball (c • x) (|c| * r))ᶜ := by
    rw [preimage_compl, hball]
  simp_rw [hset, eLpNorm_smul_comp_smul_restrict_preimage μ f hc ha]
  exact ((MulAction.surjective₀ hc).exists
    (p := fun y : E ↦ eLpNorm f p (μ.restrict (ball y (|c| * r))ᶜ) ≤ η)).symm

end MeasureTheory.Measure

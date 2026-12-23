/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Function.Lp.Dilation
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Function.LpSeminorm.AddMeasure
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral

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

The supremum defining the inner radius is attained: `r` is at most the inner radius exactly when
every ball of radius `r` centred in `s` carries at most `η`
(`MeasureTheory.ofReal_le_innerConcentrationRadius_iff`), because the open ball is the increasing
union of the smaller concentric balls (`MeasureTheory.eLpNorm_restrict_iUnion_of_directed`).

On a nontrivial finite-dimensional real normed space with an additive Haar measure, and for a
finite exponent, the `Lᵖ` mass of `f ∈ Lᵖ(s)` does not concentrate at points: balls of small radius
have uniformly small measure, so the inner radius is positive for every threshold `η > 0`
(`MeasureTheory.innerConcentrationRadius_pos`). Dually, `f ∈ Lᵖ` has small `Lᵖ` mass outside large
balls, so the outer radius is finite (`MeasureTheory.outerConcentrationRadius_lt_top`). For an
exponent `p` and dimension `n`, the dilation `x ↦ a f (c x)` with `|a| = c ^ (n / p)` preserves
the `Lᵖ` mass of corresponding balls, so it divides both radii by `c`
(`MeasureTheory.innerConcentrationRadius_smul_comp_smul`,
`MeasureTheory.outerConcentrationRadius_smul_comp_smul`).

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

section Union

variable {α ε : Type*} {m : MeasurableSpace α} [TopologicalSpace ε] [ContinuousENorm ε]
  [TopologicalSpace.PseudoMetrizableSpace ε] {p : ℝ≥0∞} {μ : Measure α}

/-- **The `Lᵖ` seminorm over a directed countable union** of sets is the supremum of the `Lᵖ`
seminorms over the pieces, for every exponent `p`. The sets need not be measurable. -/
theorem eLpNorm_restrict_iUnion_of_directed {ι : Type*} [Countable ι] (f : α → ε)
    {s : ι → Set α} (hs : Directed (· ⊆ ·) s) :
    eLpNorm f p (μ.restrict (⋃ i, s i)) = ⨆ i, eLpNorm f p (μ.restrict (s i)) := by
  refine le_antisymm ?_ (iSup_le fun i ↦ eLpNorm_mono_measure f
    (Measure.restrict_mono_set μ (subset_iUnion s i)))
  by_cases hf : AEStronglyMeasurable f (μ.restrict (⋃ i, s i))
  swap
  · obtain ⟨i, hi⟩ := not_forall.1 (mt aestronglyMeasurable_iUnion_iff.2 hf)
    rw [eLpNorm_of_not_aestronglyMeasurable hf]
    exact le_iSup_of_le i (eLpNorm_of_not_aestronglyMeasurable hi).ge
  rcases eq_or_ne p 0 with rfl | hp0
  · rw [eLpNorm_exponent_zero hf]
    exact zero_le
  rcases eq_or_ne p ∞ with rfl | hp
  · exact (eLpNorm_exponent_top_restrict_iUnion f s).le
  have hq : 0 < 1 / p.toReal := one_div_pos.2 (ENNReal.toReal_pos hp0 hp)
  rw [eLpNorm_eq_eLpNorm' hp0 hp hf, eLpNorm'_eq_lintegral_eNorm,
    setLIntegral_iUnion_of_directed _ hs, ENNReal.iSup_rpow_of_pos hq]
  refine iSup_mono fun i ↦ ?_
  rw [eLpNorm_eq_eLpNorm' hp0 hp (aestronglyMeasurable_iUnion_iff.1 hf i),
    eLpNorm'_eq_lintegral_eNorm]

end Union

section Definitions

variable {α ε : Type*} [PseudoMetricSpace α] {m : MeasurableSpace α} [TopologicalSpace ε]
  [ENorm ε] {f g : α → ε} {p η η' : ℝ≥0∞} {s : Set α} {μ : Measure α}

/-- The **inner concentration radius** of `f` in `Lᵖ` at the threshold `η` on the set `s`: the
supremum of the radii `r > 0` such that `‖f‖_{Lᵖ(B(x, r) ∩ s)} ≤ η` for every `x ∈ s`. It is `0`
when no radius works and `∞` when every radius works. The supremum is attained
(`MeasureTheory.ofReal_le_innerConcentrationRadius_iff`). -/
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

/-- A radius at which every ball centred in `s` carries at most `η` is at most the inner
concentration radius. -/
theorem ofReal_le_innerConcentrationRadius {r : ℝ}
    (h : ∀ x ∈ s, eLpNorm f p (μ.restrict (ball x r ∩ s)) ≤ η) :
    ENNReal.ofReal r ≤ innerConcentrationRadius f p η s μ := by
  rcases le_or_gt r 0 with hr | hr
  · simp [ENNReal.ofReal_of_nonpos hr]
  · exact le_iSup₂_of_le r hr (le_iSup_of_le h le_rfl)

/-- Below the inner concentration radius every ball centred in `s` carries at most `η`. The
radius itself is allowed by `MeasureTheory.ofReal_le_innerConcentrationRadius_iff`. -/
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

section Attainment

variable {α ε : Type*} [PseudoMetricSpace α] {m : MeasurableSpace α} [TopologicalSpace ε]
  [ContinuousENorm ε] [TopologicalSpace.PseudoMetrizableSpace ε] {f : α → ε} {p η : ℝ≥0∞}
  {s : Set α} {μ : Measure α}

/-- **The inner concentration radius is attained.** A radius `r` is at most the inner
concentration radius exactly when `‖f‖_{Lᵖ(B(x, r) ∩ s)} ≤ η` for every `x ∈ s`. -/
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

section NormedSpace

variable {E ε : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [TopologicalSpace ε] [ContinuousENorm ε] {p η : ℝ≥0∞} {s : Set E}
  {μ : Measure E}

/-- On a nontrivial finite-dimensional space, the balls of small radius have uniformly small Haar
measure. -/
private theorem exists_pos_forall_measure_ball_lt [FiniteDimensional ℝ E] [Nontrivial E]
    [μ.IsAddHaarMeasure] {δ : ℝ≥0∞} (hδ : 0 < δ) : ∃ r : ℝ, 0 < r ∧ ∀ x, μ (ball x r) < δ := by
  have hlim : Tendsto (fun r : ℝ ↦ ENNReal.ofReal (r ^ finrank ℝ E) * μ (ball (0 : E) 1))
      (𝓝[>] 0) (𝓝 0) := by
    have hpow : Tendsto (fun r : ℝ ↦ r ^ finrank ℝ E) (𝓝[>] 0) (𝓝 0) := by
      simpa [zero_pow (finrank_pos (R := ℝ) (M := E)).ne'] using
        ((continuous_pow (finrank ℝ E)).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    simpa using ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal hpow)
      (Or.inr measure_ball_lt_top.ne)
  obtain ⟨r, hr, hr0⟩ := ((hlim.eventually (gt_mem_nhds hδ)).and self_mem_nhdsWithin).exists
  exact ⟨r, hr0, fun x ↦ by rwa [Measure.addHaar_ball μ x (le_of_lt hr0)]⟩

/-- **`Lᵖ` mass does not concentrate at points.** On a nontrivial finite-dimensional real normed
space with an additive Haar measure, a function in `Lᵖ(s)` with `p < ∞` has a positive inner
concentration radius at every threshold `η > 0`: the `p`-th power of its norm is uniformly
absolutely continuous, and small balls have uniformly small measure. -/
theorem innerConcentrationRadius_pos [FiniteDimensional ℝ E] [Nontrivial E] [μ.IsAddHaarMeasure]
    {f : E → ε} (hp : p ≠ ∞) (hf : MemLp f p (μ.restrict s)) (hη : 0 < η) :
    0 < innerConcentrationRadius f p η s μ := by
  have hmeas (x : E) (r : ℝ) : AEStronglyMeasurable f (μ.restrict (ball x r ∩ s)) := by
    rw [← Measure.restrict_restrict measurableSet_ball]
    exact hf.aestronglyMeasurable.restrict
  rcases eq_or_ne p 0 with rfl | hp0
  · exact (ENNReal.ofReal_pos.2 one_pos).trans_le (ofReal_le_innerConcentrationRadius (r := 1)
      fun x _ ↦ (eLpNorm_exponent_zero (hmeas x 1)).trans_le zero_le)
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  -- Uniform absolute continuity of `‖f‖ₑ ^ p` on `s`.
  have hfin : ∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂μ.restrict s ≠ ∞ := by
    rw [lintegral_rpow_enorm_eq_eLpNorm_rpow hp0 hp hf.aestronglyMeasurable]
    exact ENNReal.rpow_ne_top_of_nonneg hq.le hf.eLpNorm_ne_top
  obtain ⟨δ, hδ, hδf⟩ := exists_pos_setLIntegral_lt_of_measure_lt hfin
    (ENNReal.rpow_pos_of_nonneg hη hq.le).ne'
  obtain ⟨r, hr, hball⟩ := exists_pos_forall_measure_ball_lt (μ := μ) hδ
  refine (ENNReal.ofReal_pos.2 hr).trans_le (ofReal_le_innerConcentrationRadius fun x _ ↦ ?_)
  refine eLpNorm_le_of_lintegral_rpow_le hp0 hp (hmeas x r) ?_
  rw [← Measure.restrict_restrict measurableSet_ball]
  exact (hδf _ ((Measure.restrict_apply_le _ _).trans_lt (hball x))).le

end NormedSpace

section Dilation

/-- Rescaling the radii by `c > 0` in a supremum of radii. -/
private theorem iSup_ofReal_eq_ofReal_inv_mul {P Q : ℝ → Prop} {c : ℝ} (hc : 0 < c)
    (h : ∀ r, 0 < r → (P r ↔ Q (c * r))) :
    ⨆ (r : ℝ) (_ : 0 < r) (_ : P r), ENNReal.ofReal r =
      ENNReal.ofReal c⁻¹ * ⨆ (ρ : ℝ) (_ : 0 < ρ) (_ : Q ρ), ENNReal.ofReal ρ := by
  simp_rw [ENNReal.mul_iSup, ← ENNReal.ofReal_mul (inv_nonneg.2 hc.le)]
  refine le_antisymm (iSup₂_le fun r hr ↦ iSup_le fun hP ↦ ?_)
    (iSup₂_le fun ρ hρ ↦ iSup_le fun hQ ↦ ?_)
  · refine le_iSup₂_of_le (c * r) (mul_pos hc hr) (le_iSup_of_le ((h r hr).1 hP) ?_)
    rw [inv_mul_cancel_left₀ hc.ne']
  · have hr : 0 < c⁻¹ * ρ := by positivity
    exact le_iSup₂_of_le (c⁻¹ * ρ) hr
      (le_iSup_of_le ((h _ hr).2 (by rwa [mul_inv_cancel_left₀ hc.ne'])) le_rfl)

/-- Rescaling the radii by `c > 0` in an infimum of radii. -/
private theorem iInf_ofReal_eq_ofReal_inv_mul {P Q : ℝ → Prop} {c : ℝ} (hc : 0 < c)
    (h : ∀ r, 0 < r → (P r ↔ Q (c * r))) :
    ⨅ (r : ℝ) (_ : 0 < r) (_ : P r), ENNReal.ofReal r =
      ENNReal.ofReal c⁻¹ * ⨅ (ρ : ℝ) (_ : 0 < ρ) (_ : Q ρ), ENNReal.ofReal ρ := by
  have h0 : ENNReal.ofReal c⁻¹ ≠ 0 := by simpa using hc
  simp_rw [ENNReal.mul_iInf_of_ne h0 ENNReal.ofReal_ne_top,
    ← ENNReal.ofReal_mul (inv_nonneg.2 hc.le)]
  refine le_antisymm (le_iInf₂ fun ρ hρ ↦ le_iInf fun hQ ↦ ?_)
    (le_iInf₂ fun r hr ↦ le_iInf fun hP ↦ ?_)
  · have hr : 0 < c⁻¹ * ρ := by positivity
    exact iInf₂_le_of_le (c⁻¹ * ρ) hr
      (iInf_le_of_le ((h _ hr).2 (by rwa [mul_inv_cancel_left₀ hc.ne'])) le_rfl)
  · refine iInf₂_le_of_le (c * r) (mul_pos hc hr) (iInf_le_of_le ((h r hr).1 hP) ?_)
    rw [inv_mul_cancel_left₀ hc.ne']

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {p : ℝ≥0∞} {a c : ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The ball `B(x, r)` is the preimage of `B(c x, c r)` under the dilation by `c > 0`. -/
private theorem preimage_smul_ball_smul (hc : 0 < c) (x : E) (r : ℝ) :
    (c • ·) ⁻¹' ball (c • x) (c * r) = ball x r := by
  ext y
  simp only [mem_preimage, mem_ball, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
    abs_of_pos hc, mul_lt_mul_iff_right₀ hc]

/-- The `Lᵖ` seminorm of the dilate `x ↦ a f (c x)`, with `|a| = c ^ (n / p)`, on the preimage of a
set under the dilation, is the `Lᵖ` seminorm of `f` on the set. -/
private theorem eLpNorm_smul_comp_smul_restrict_preimage (f : E → F) (hc : 0 < c)
    (ha : |a| = c ^ ((finrank ℝ E : ℝ) / p.toReal)) (t : Set E) :
    eLpNorm (fun x ↦ a • f (c • x)) p (μ.restrict ((c • ·) ⁻¹' t)) =
      eLpNorm f p (μ.restrict t) := by
  have hsmul : (fun x ↦ a • f (c • x)) = a • fun x ↦ f (c • x) := rfl
  rw [hsmul, eLpNorm_const_smul, Measure.eLpNorm_comp_smul_restrict_preimage μ f hc.ne',
    ← mul_assoc, Real.eNorm_eq_ofReal_abs, ha, ← ENNReal.ofReal_mul (by positivity), abs_of_pos hc,
    mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one, one_mul]

/-- **Dilation of the inner concentration radius.** In dimension `n`, for `c > 0` and
`|a| = c ^ (n / p)`, the dilate `x ↦ a f (c x)` on `c⁻¹ s` has inner concentration radius `c⁻¹`
times that of `f` on `s`. -/
theorem innerConcentrationRadius_smul_comp_smul (f : E → F) (hc : 0 < c)
    (ha : |a| = c ^ ((finrank ℝ E : ℝ) / p.toReal)) (η : ℝ≥0∞) (s : Set E) :
    innerConcentrationRadius (fun x ↦ a • f (c • x)) p η ((c • ·) ⁻¹' s) μ =
      ENNReal.ofReal c⁻¹ * innerConcentrationRadius f p η s μ := by
  refine iSup_ofReal_eq_ofReal_inv_mul hc fun r _ ↦ ?_
  have hset (x : E) : ball x r ∩ (c • ·) ⁻¹' s = (c • ·) ⁻¹' (ball (c • x) (c * r) ∩ s) := by
    rw [preimage_inter, preimage_smul_ball_smul hc]
  simp_rw [hset, eLpNorm_smul_comp_smul_restrict_preimage μ f hc ha]
  refine ⟨fun h y hy ↦ ?_, fun h x hx ↦ h _ hx⟩
  simpa [smul_smul, hc.ne'] using h (c⁻¹ • y) (by simpa [smul_smul, hc.ne'] using hy)

/-- **Dilation of the outer concentration radius.** In dimension `n`, for `c > 0` and
`|a| = c ^ (n / p)`, the dilate `x ↦ a f (c x)` has outer concentration radius `c⁻¹` times that of
`f`. -/
theorem outerConcentrationRadius_smul_comp_smul (f : E → F) (hc : 0 < c)
    (ha : |a| = c ^ ((finrank ℝ E : ℝ) / p.toReal)) (η : ℝ≥0∞) :
    outerConcentrationRadius (fun x ↦ a • f (c • x)) p η μ =
      ENNReal.ofReal c⁻¹ * outerConcentrationRadius f p η μ := by
  refine iInf_ofReal_eq_ofReal_inv_mul hc fun r _ ↦ ?_
  have hset (x : E) : (ball x r)ᶜ = (c • ·) ⁻¹' (ball (c • x) (c * r))ᶜ := by
    rw [preimage_compl, preimage_smul_ball_smul hc]
  simp_rw [hset, eLpNorm_smul_comp_smul_restrict_preimage μ f hc ha]
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨c • x, hx⟩, fun ⟨y, hy⟩ ↦ ⟨c⁻¹ • y, ?_⟩⟩
  simpa [smul_smul, hc.ne'] using hy

end Dilation

end MeasureTheory

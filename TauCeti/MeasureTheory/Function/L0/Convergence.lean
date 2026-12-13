/-
Copyright (c) 2026 Tau Ceti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti
-/
module

public import TauCeti.MeasureTheory.Function.L0.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure

/-!
# The bounded integral pseudometric and convergence in measure

The pseudometric on `TauCeti.L0 E μ` induces exactly native convergence in measure, and its
Cauchy families are exactly the families that are Cauchy in measure. The two
quantitative estimates retain the total mass of an arbitrary finite measure; no probability
normalization is imposed. Almost-everywhere sequential convergence implies convergence in `L0`,
and every sequence converging in `L0` admits an almost-everywhere convergent subsequence. The
inclusion `TauCeti.L0.ofLp` preserves the native almost-everywhere class without requiring
measure finiteness. On finite measure spaces, `TauCeti.L0.continuous_ofLp` proves its continuity
for every `1 ≤ p`, including infinity. Continuous unary and binary transformations lift to
continuous maps on `L0`, and the constant-function inclusion is continuous.
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TauCeti.L0

variable {E Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

section Lp

variable [NormedAddCommGroup E]

/-- The natural inclusion of an `Lp` space into random variables. It preserves
the underlying almost-everywhere class and does not require finiteness of the measure. -/
def ofLp {p : ℝ≥0∞} (f : Lp E p μ) : L0 E μ := ⟨f⟩

/-- The `Lp` inclusion preserves the native almost-everywhere equivalence class. -/
@[simp]
theorem toAEEqFun_ofLp {p : ℝ≥0∞} (f : Lp E p μ) :
    (ofLp f).toAEEqFun = (f : Ω →ₘ[μ] E) := (rfl)

/-- The `Lp` inclusion uses the same representative as the native `Lp` carrier. -/
theorem coeFn_ofLp {p : ℝ≥0∞} (f : Lp E p μ) : (ofLp f : Ω → E) = f := (rfl)

/-- The native `Lp` inclusion is injective. -/
theorem ofLp_injective {p : ℝ≥0∞} : Function.Injective (ofLp : Lp E p μ → L0 E μ) := by
  intro f g h
  exact Subtype.ext (congrArg toAEEqFun h)

/-- Equality after the `Lp` inclusion is equality in `Lp`. -/
@[simp]
theorem ofLp_inj {p : ℝ≥0∞} {f g : Lp E p μ} : ofLp f = ofLp g ↔ f = g :=
  ofLp_injective.eq_iff

/-- Including a function constructed in `Lp` gives its almost-everywhere class in `L0`. -/
@[simp]
theorem ofLp_toLp {p : ℝ≥0∞} (f : Ω → E) (hf : MemLp f p μ) :
    ofLp (hf.toLp f) = ofFun f hf.aestronglyMeasurable := by
  apply toAEEqFun_injective
  simpa only [toAEEqFun_ofLp, toAEEqFun_ofFun] using hf.toLp_val

end Lp

section FiniteMeasure

variable [PseudoMetricSpace E] [IsFiniteMeasure μ]

/-- Markov's inequality for the bounded integral pseudometric, including the threshold itself. -/
theorem measureReal_ge_le_mul_dist (f g : L0 E μ) {ε : ℝ} (hε : 0 < ε) :
    μ.real {x | ε ≤ dist (f x) (g x)} ≤ ((1 + ε) / ε) * dist f g := by
  have hp : 0 < ε / (1 + ε) := by positivity
  have hs : {x | ε ≤ dist (f x) (g x)} ⊆
      {x | ε / (1 + ε) ≤ dist (f x) (g x) / (1 + dist (f x) (g x))} := by
    intro x hx
    simp only [mem_ofPred_eq] at hx ⊢
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    nlinarith [dist_nonneg (x := f x) (y := g x)]
  have hm := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all μ fun x ↦ by positivity) (integrable_dist_div_one_add_dist f g) (ε / (1 + ε))
  calc
    μ.real {x | ε ≤ dist (f x) (g x)} ≤
        μ.real {x | ε / (1 + ε) ≤ dist (f x) (g x) / (1 + dist (f x) (g x))} :=
      measureReal_mono hs
    _ ≤ dist f g / (ε / (1 + ε)) := (le_div_iff₀ hp).2 (by
      simpa only [dist_def, mul_comm] using hm)
    _ = ((1 + ε) / ε) * dist f g := by field_simp

/-- Strict-tail variant of `measureReal_ge_le_mul_dist`. -/
theorem measureReal_gt_le_mul_dist (f g : L0 E μ) {ε : ℝ} (hε : 0 < ε) :
    μ.real {x | ε < dist (f x) (g x)} ≤ ((1 + ε) / ε) * dist f g :=
  (measureReal_mono (μ := μ) (fun _ hx ↦ by rw [Set.mem_ofPred_eq] at hx ⊢; exact hx.le)
    (measure_ne_top μ _)).trans (measureReal_ge_le_mul_dist f g hε)

/-- `ℝ≥0∞`-valued form of Markov's inequality for the `L⁰` metric. -/
theorem measure_ge_le_ofReal_mul_dist (f g : L0 E μ) {ε : ℝ} (hε : 0 < ε) :
    μ {x | ε ≤ dist (f x) (g x)} ≤ ENNReal.ofReal (((1 + ε) / ε) * dist f g) := by
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ _), ← measureReal_def]
  exact ENNReal.ofReal_le_ofReal (measureReal_ge_le_mul_dist f g hε)

/-- For `0 ≤ ε`, the distance is at most `ε * μ.real univ` plus the real measure of
`{x | ε < dist (f x) (g x)}`. The total-mass factor allows arbitrary finite measures. -/
theorem dist_le_mul_measureReal_univ_add_measureReal_gt (f g : L0 E μ) {ε : ℝ}
    (hε : 0 ≤ ε) :
    dist f g ≤ ε * μ.real univ + μ.real {x | ε < dist (f x) (g x)} := by
  classical
  let s : Set Ω := {x | ε < dist (f x) (g x)}
  have hs : MeasurableSet s :=
    measurableSet_lt measurable_const (f.stronglyMeasurable.dist g.stronglyMeasurable).measurable
  have hi : Integrable (s.indicator (fun _ ↦ (1 : ℝ))) μ :=
    (integrable_const _).indicator hs
  have hb : ∀ x, dist (f x) (g x) / (1 + dist (f x) (g x)) ≤
      ε + s.indicator (fun _ ↦ (1 : ℝ)) x := by
    intro x
    by_cases hx : x ∈ s
    · rw [indicator_of_mem hx]
      have : dist (f x) (g x) / (1 + dist (f x) (g x)) ≤ 1 :=
        (div_le_one (by positivity)).2 (by linarith [dist_nonneg (x := f x) (y := g x)])
      linarith
    · rw [indicator_of_notMem hx, add_zero]
      have hx' : dist (f x) (g x) ≤ ε := le_of_not_gt hx
      exact (div_le_self dist_nonneg (by linarith [dist_nonneg (x := f x) (y := g x)])).trans hx'
  calc
    dist f g ≤ ∫ x, ε + s.indicator (fun _ ↦ (1 : ℝ)) x ∂μ :=
      integral_mono (integrable_dist_div_one_add_dist f g) ((integrable_const ε).add hi) hb
    _ = ε * μ.real univ + μ.real {x | ε < dist (f x) (g x)} := by
      rw [integral_add (integrable_const ε) hi, integral_const, integral_indicator hs,
        setIntegral_const]
      simp [s, smul_eq_mul, mul_comm]

/-- Non-strict tail variant of `dist_le_mul_measureReal_univ_add_measureReal_gt`. -/
theorem dist_le_mul_measureReal_univ_add_measureReal_ge (f g : L0 E μ) {ε : ℝ} (hε : 0 ≤ ε) :
    dist f g ≤ ε * μ.real univ + μ.real {x | ε ≤ dist (f x) (g x)} := by
  have hsub : μ.real {x | ε < dist (f x) (g x)} ≤ μ.real {x | ε ≤ dist (f x) (g x)} :=
    measureReal_mono (fun _ hx ↦ by rw [Set.mem_ofPred_eq] at hx ⊢; exact hx.le)
      (measure_ne_top μ _)
  linarith [dist_le_mul_measureReal_univ_add_measureReal_gt f g hε]

/-- On a probability space, `dist f g ≤ ε + μ.real {x | ε < dist (f x) (g x)}` for `ε ≥ 0`. -/
theorem dist_le_add_measureReal_gt [IsProbabilityMeasure μ] (f g : L0 E μ) {ε : ℝ} (hε : 0 ≤ ε) :
    dist f g ≤ ε + μ.real {x | ε < dist (f x) (g x)} := by
  simpa using dist_le_mul_measureReal_univ_add_measureReal_gt f g hε

/-- Two families of random variables approach each other in the bounded integral pseudometric
exactly when the measures of the sets where their representatives are at least `ε` apart tend
to zero, for every `ε > 0` and an arbitrary index filter. -/
theorem tendsto_dist_iff_tendsto_measure {ι : Type*} {l : Filter ι} {f g : ι → L0 E μ} :
    Tendsto (fun i ↦ dist (f i) (g i)) l (𝓝 0) ↔
      ∀ ε, 0 < ε → Tendsto (fun i ↦ μ {x | ε ≤ dist (f i x) (g i x)}) l (𝓝 0) := by
  constructor
  · intro h ε hε
    have hbound : Tendsto (fun i ↦ ENNReal.ofReal (((1 + ε) / ε) * dist (f i) (g i))) l
        (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal (h.const_mul ((1 + ε) / ε))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound
      (fun i ↦ zero_le) (fun i ↦ measure_ge_le_ofReal_mul_dist (f i) (g i) hε)
  · intro h
    apply Metric.tendsto_nhds.mpr
    intro δ hδ
    let ε : ℝ := δ / (2 * (μ.real univ + 1))
    have hε : 0 < ε := by dsimp [ε]; positivity
    have he : ε * μ.real univ < δ / 2 := by
      dsimp [ε]
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    have hreal : Tendsto (fun i ↦ μ.real {x | ε ≤ dist (f i x) (g i x)}) l (𝓝 0) := by
      simpa [measureReal_def, Function.comp_def] using
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (h ε hε)
    filter_upwards [hreal.eventually (gt_mem_nhds (half_pos hδ))] with i hi
    have hb := dist_le_mul_measureReal_univ_add_measureReal_ge (f i) (g i) hε.le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
    linarith

/-- Convergence for the bounded integral pseudometric is exactly convergence in measure of
the chosen representatives, for an arbitrary index filter. -/
theorem tendsto_iff_tendstoInMeasure {ι : Type*} {l : Filter ι} {f : ι → L0 E μ}
    {g : L0 E μ} :
    Tendsto f l (𝓝 g) ↔ TendstoInMeasure μ (fun i ↦ (f i : Ω → E)) l g := by
  rw [tendsto_iff_dist_tendsto_zero, tendstoInMeasure_iff_dist]
  exact tendsto_dist_iff_tendsto_measure (g := fun _ ↦ g)

/-- A family of random variables is Cauchy for the bounded integral pseudometric exactly when it
is Cauchy in measure: for every `ε > 0`, the measures of the sets where two members are at
least `ε` apart tend to zero as both indices tend to infinity. -/
theorem cauchySeq_iff_tendsto_measure {ι : Type*} [Nonempty ι] [SemilatticeSup ι]
    {f : ι → L0 E μ} :
    CauchySeq f ↔
      ∀ ε, 0 < ε → Tendsto (fun n : ι × ι ↦ μ {x | ε ≤ dist (f n.1 x) (f n.2 x)}) atTop
        (𝓝 0) := by
  rw [cauchySeq_iff_tendsto_dist_atTop_0]
  exact tendsto_dist_iff_tendsto_measure

/-- Convergence to a constructed random variable is convergence in measure to its supplied
representative. -/
theorem tendsto_nhds_ofFun_iff_tendstoInMeasure {ι : Type*} {l : Filter ι} {f : ι → L0 E μ}
    {g : Ω → E} (hg : AEStronglyMeasurable g μ) :
    Tendsto f l (𝓝 (ofFun g hg)) ↔ TendstoInMeasure μ (fun i ↦ (f i : Ω → E)) l g := by
  rw [tendsto_iff_tendstoInMeasure]
  exact ⟨fun h ↦ h.congr_right (coeFn_ofFun g hg),
    fun h ↦ h.congr_right (coeFn_ofFun g hg).symm⟩

/-- Convergence of constructed random variables to an existing random variable is convergence
in measure of the supplied functions to its representative. -/
theorem tendsto_ofFun_nhds_iff_tendstoInMeasure {ι : Type*} {l : Filter ι}
    {f : ι → Ω → E} {g : L0 E μ} (hf : ∀ i, AEStronglyMeasurable (f i) μ) :
    Tendsto (fun i ↦ ofFun (f i) (hf i)) l (𝓝 g) ↔ TendstoInMeasure μ f l g := by
  rw [tendsto_iff_tendstoInMeasure]
  exact ⟨fun h ↦ h.congr_left (fun i ↦ coeFn_ofFun (f i) (hf i)),
    fun h ↦ h.congr_left (fun i ↦ (coeFn_ofFun (f i) (hf i)).symm)⟩

/-- Constructed random variables converge exactly when the supplied functions converge in
measure, for an arbitrary index filter. -/
theorem tendsto_ofFun_iff_tendstoInMeasure {ι : Type*} {l : Filter ι}
    {f : ι → Ω → E} {g : Ω → E} (hf : ∀ i, AEStronglyMeasurable (f i) μ)
    (hg : AEStronglyMeasurable g μ) :
    Tendsto (fun i ↦ ofFun (f i) (hf i)) l (𝓝 (ofFun g hg)) ↔ TendstoInMeasure μ f l g := by
  rw [tendsto_nhds_ofFun_iff_tendstoInMeasure hg]
  exact ⟨fun h ↦ h.congr_left (fun i ↦ coeFn_ofFun (f i) (hf i)),
    fun h ↦ h.congr_left (fun i ↦ (coeFn_ofFun (f i) (hf i)).symm)⟩

/-- Almost-everywhere sequential convergence on a finite measure space implies convergence in
`L0 E μ`. -/
theorem tendsto_of_tendsto_ae {u : ℕ → L0 E μ} {f : L0 E μ}
    (h : ∀ᵐ x ∂μ, Tendsto (fun n ↦ u n x) atTop (𝓝 (f x))) :
    Tendsto u atTop (𝓝 f) :=
  tendsto_iff_tendstoInMeasure.mpr
    (tendstoInMeasure_of_tendsto_ae (fun n ↦ (u n).aestronglyMeasurable) h)

/-- Every sequence converging in `L0 E μ` admits a subsequence whose representatives converge
almost everywhere. -/
theorem exists_seq_tendsto_ae_of_tendsto {u : ℕ → L0 E μ} {f : L0 E μ}
    (hu : Tendsto u atTop (𝓝 f)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ x ∂μ, Tendsto (fun k ↦ u (ns k) x) atTop (𝓝 (f x)) :=
  (tendsto_iff_tendstoInMeasure.mp hu).exists_seq_tendsto_ae

/-- Continuous post-composition is continuous for convergence in measure. -/
@[fun_prop]
theorem continuous_comp {F : Type*} [PseudoMetricSpace F] (φ : E → F)
    (hφ : Continuous φ) : Continuous (comp (μ := μ) φ hφ) := by
  apply continuous_iff_continuousAt.2
  intro g
  apply tendsto_iff_tendstoInMeasure.2
  have hid : Tendsto (fun f : L0 E μ ↦ f) (𝓝 g) (𝓝 g) := tendsto_id
  have h := (tendsto_iff_tendstoInMeasure.1 hid).continuous_comp hφ
    (Eventually.of_forall fun f ↦ hφ.comp_aestronglyMeasurable f.aestronglyMeasurable)
  exact h.congr (fun f ↦ (coeFn_comp φ hφ f).symm) (coeFn_comp φ hφ g).symm

/-- A continuous binary map induces a jointly continuous map on random variables. -/
@[fun_prop]
theorem continuous_comp₂ {F G : Type*} [PseudoMetricSpace F] [PseudoMetricSpace G]
    (φ : E → F → G) (hφ : Continuous (Function.uncurry φ)) :
    Continuous (Function.uncurry (comp₂ (μ := μ) φ hφ)) := by
  apply continuous_iff_continuousAt.2
  intro g
  apply tendsto_iff_tendstoInMeasure.2
  have h₁ := tendsto_iff_tendstoInMeasure.1 (continuous_fst.tendsto g)
  have h₂ := tendsto_iff_tendstoInMeasure.1 (continuous_snd.tendsto g)
  have h := h₁.continuous_comp₂ h₂ hφ
    (Eventually.of_forall fun f ↦ (hφ.comp_stronglyMeasurable
      (f.1.stronglyMeasurable.prodMk f.2.stronglyMeasurable)).aestronglyMeasurable)
  exact h.congr (fun f ↦ (coeFn_comp₂ φ hφ f.1 f.2).symm)
    (coeFn_comp₂ φ hφ g.1 g.2).symm

/-- The inclusion of constant functions into random variables is continuous. -/
@[fun_prop]
theorem continuous_const : Continuous (const μ : E → L0 E μ) :=
  lipschitzWith_const.continuous

end FiniteMeasure

section Lp

variable [NormedAddCommGroup E] [IsFiniteMeasure μ]

/-- Convergence in the native `Lp` norm implies convergence in the bounded integral pseudometric. -/
@[fun_prop]
theorem continuous_ofLp {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    Continuous (ofLp : Lp E p μ → L0 E μ) := by
  apply continuous_iff_continuousAt.mpr
  intro f
  apply tendsto_iff_tendstoInMeasure.mpr
  simpa only [coeFn_ofLp, id_eq] using tendstoInMeasure_of_tendsto_Lp
    (f := id) (g := f) (l := 𝓝 f) tendsto_id

end Lp

end TauCeti.L0

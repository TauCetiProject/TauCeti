/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Count
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import TauCeti.MeasureTheory.Function.LpSeminorm.Cauchy
import TauCeti.MeasureTheory.Function.LpSeminorm.TriangleInequality
import TauCeti.Topology.Algebra.Order.Field

/-!
# The deviation of an `Lᵖ` function from a constant

On a finite measure space the `Lᵖ` seminorm of `fun x => f x - a`, for a constant `a`, is the
`Lᵖ` distance from `f` to the constant class `MeasureTheory.Lp.const`.  The identity holds for
every exponent `p`.  It is the bridge between the seminorm form of an estimate on the deviation
from a constant and its norm form; for `1 ≤ p`, where `Lᵖ` is a normed group, both sides of the
norm form are continuous functions of the `Lᵖ` class and so pass to limits.

Fatou's lemma bounds the deviation from a constant along an exhaustion: the `Lᵖ` seminorm of
`f - b` on `Ω` is at most the `liminf` of the seminorms of `f - aₙ` on measurable sets `Vₙ ↑ Ω`,
when `aₙ → b`.

Over a Dirac measure `Measure.dirac x₀`, every element of `Lp E p (Measure.dirac x₀)` equals a
constant class `Lp.const p (Measure.dirac x₀) c`, with no singleton-measurability assumption on
the domain.

A function vanishing almost everywhere on a part `S ⊆ B` with `μ(B) ≤ 2 μ(S)` is controlled by its
deviation from any constant `c`: `‖f‖_{Lᵖ(B)} ≤ 3 ‖f - c‖_{Lᵖ(B)}` for `1 ≤ p`. On `S` the constant
is the deviation itself, which bounds `‖c‖_{Lᵖ(S)}`, and the measure condition bounds
`‖c‖_{Lᵖ(B)}` by `2 ‖c‖_{Lᵖ(S)}`. This turns a Poincaré inequality for the deviation from the mean
into one for the function itself, for functions vanishing on a fixed proportion of a ball, as
Sobolev functions with zero boundary values on a flat boundary portion do on the lower half-ball.

On a finite nonzero measure space, constant functions converge in `Lᵖ`, `p ≠ 0`, exactly when their
values converge. So on a finite measure space `uᵢ → c` in `Lᵖ` as soon as `uᵢ - mᵢ → 0` in `Lᵖ` for
constants `mᵢ → c`. On a nonzero measure space, constant functions whose values are uniformly
separated have no subsequence converging in `Lᵖ`, `p ≠ 0`, since their `Lᵖ` distances are bounded
below.

It also records that the constant class `t / (1 - t)` has `Lᵖ` norm tending to infinity as
`t → 1⁻`, for every finite nonzero measure. This is the check that the family of real
Cauchy–Riemann operators `\bar∂ + t / (1 - t)` has unbounded zeroth-order term, so it does not
extend continuously to `t = 1`.

## Main declarations

* `MeasureTheory.Lp.coeFn_sub_const`: subtracting a constant class `Lp.const p μ c` agrees almost
  everywhere with subtracting `c` pointwise.
* `MeasureTheory.Lp.coeFn_add_smul_const`: adding a multiple `c • Lp.const p μ a` of a constant
  class agrees almost everywhere with adding `c • a` pointwise.
* `MeasureTheory.Lp.coeFn_add_smul_const_of_ae_eq`: the same for a representative `g` of `f`,
  so that `f + c • Lp.const p μ a` is represented by `g + c • a`.
* `MeasureTheory.Lp.norm_const_two_sq`: the squared `L²` norm of a constant class.
* `MeasureTheory.Lp.const_smul`: the constant class of `c • d` is `c` times the constant class
  of `d`.
* `MeasureTheory.Lp.range_constₗ_eq_span_const_one`: the scalar constant classes are the line
  spanned by the constant class `1`.
* `MeasureTheory.Lp.const_eq_zero_iff`: for a nonzero measure, the constant class of `c` vanishes
  exactly when `c = 0`.
* `MeasureTheory.Lp.compMeasurePreserving_const`: composition with a measure-preserving map fixes
  the constant classes.
* `TauCeti.eLpNorm_sub_const_eq_enorm`: the deviation from a constant as a distance in `Lᵖ`.
* `TauCeti.eLpNorm_sub_const_restrict_le_liminf`: Fatou along an exhaustion for the deviation from
  a constant.
* `MeasureTheory.Lp.exists_eq_const_dirac`: over a Dirac measure, every `Lᵖ` class is a constant
  class `Lp.const`.
* `MeasureTheory.Lp.eLpNorm_dirac_eq_eNorm`: over a Dirac measure all the `Lᵖ` seminorms of an
  `L^q` class agree with its norm.
* `MeasureTheory.Lp.norm_const_of_isProbabilityMeasure`,
  `MeasureTheory.Lp.eNorm_const_of_isProbabilityMeasure`: over a probability measure the constant
  class `c` has norm `‖c‖`.
* `TauCeti.eLpNorm_restrict_le_three_mul_eLpNorm_sub_const_of_ae_eq_zero`: a function vanishing
  on a part carrying half the measure is controlled by its deviation from any constant.
* `TauCeti.tendsto_eLpNorm_const_sub_iff`: constants converge in `Lᵖ` exactly when they converge.
* `TauCeti.tendsto_eLpNorm_sub_const_of_tendsto`: functions asymptotic in `Lᵖ` to constants that
  tend to `c` converge to `c` in `Lᵖ`.
* `TauCeti.not_exists_tendsto_eLpNorm_const_sub`: uniformly separated constants have no
  subsequence converging in `Lᵖ`.
* `MeasureTheory.Measure.tendsto_norm_lpConst_div_one_sub`: the constant class `t / (1 - t)` is
  unbounded in `Lᵖ` as `t → 1⁻`.
-/

public section

namespace MeasureTheory.Lp

open scoped ENNReal

variable {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F] {μ : Measure α}
  [IsFiniteMeasure μ] {p : ℝ≥0∞}

/-- On a finite measure space, subtracting a constant element `Lp.const p μ c` agrees almost
everywhere with subtracting `c` pointwise. -/
theorem coeFn_sub_const (f : Lp F p μ) (c : F) :
    ⇑(f - Lp.const p μ c) =ᵐ[μ] fun x ↦ f x - c := by
  filter_upwards [Lp.coeFn_sub f (Lp.const p μ c), Lp.coeFn_const p μ c] with x hx hc
  rw [hx, Pi.sub_apply, hc, Function.const_apply]

/-- On a finite measure space, adding a scalar multiple `c • Lp.const p μ a` of a constant element
agrees almost everywhere with adding `c • a` pointwise. -/
theorem coeFn_add_smul_const {𝕜 : Type*} [NormedRing 𝕜] [Module 𝕜 F] [IsBoundedSMul 𝕜 F]
    (f : Lp F p μ) (c : 𝕜) (a : F) :
    ⇑(f + c • Lp.const p μ a) =ᵐ[μ] fun x ↦ f x + c • a := by
  filter_upwards [Lp.coeFn_add f (c • Lp.const p μ a), Lp.coeFn_smul c (Lp.const p μ a),
    Lp.coeFn_const p μ a] with x h₁ h₂ h₃
  rw [h₁, Pi.add_apply, h₂, Pi.smul_apply, h₃, Function.const_apply]

/-- On a finite measure space, if `f` is represented by `g`, then `f + c • Lp.const p μ a` is
represented by `g + c • a`. -/
theorem coeFn_add_smul_const_of_ae_eq {𝕜 : Type*} [NormedRing 𝕜] [Module 𝕜 F] [IsBoundedSMul 𝕜 F]
    {f : Lp F p μ} {g : α → F} (hf : f =ᵐ[μ] g) (c : 𝕜) (a : F) :
    ⇑(f + c • Lp.const p μ a) =ᵐ[μ] fun x ↦ g x + c • a :=
  (coeFn_add_smul_const f c a).trans <| hf.mono fun _ h ↦ by simp only [h]

/-- On a finite measure space, the squared `L²` norm of the constant class `c` is
`‖c‖ ^ 2 * μ.real univ`. -/
theorem norm_const_two_sq (c : F) : ‖Lp.const 2 μ c‖ ^ 2 = ‖c‖ ^ 2 * μ.real Set.univ := by
  rw [Lp.norm_const' _ _ _ two_ne_zero ENNReal.ofNat_ne_top, mul_pow, ENNReal.toReal_ofNat,
    ← Real.sqrt_eq_rpow, Real.sq_sqrt measureReal_nonneg]

/-- The constant class of `c • d` is `c • Lp.const p μ d`. -/
theorem const_smul {𝕜 : Type*} [NormedRing 𝕜] [Module 𝕜 F] [IsBoundedSMul 𝕜 F] (c : 𝕜) (d : F) :
    Lp.const p μ (c • d) = c • Lp.const p μ d :=
  (Lp.constₗ p μ 𝕜).map_smul c d

/-- The constant classes of scalar functions form the line spanned by the constant class `1`. -/
theorem range_constₗ_eq_span_const_one {𝕜 : Type*} [NormedRing 𝕜] :
    LinearMap.range (Lp.constₗ p μ 𝕜 : 𝕜 →ₗ[𝕜] Lp 𝕜 p μ) = 𝕜 ∙ Lp.const p μ (1 : 𝕜) := by
  ext f
  simp only [LinearMap.mem_range, Lp.constₗ_apply, Submodule.mem_span_singleton]
  refine exists_congr fun c ↦ ?_
  rw [← const_smul, smul_eq_mul, mul_one]

/-- For a finite nonzero measure, the constant class of `c` vanishes exactly when `c = 0`. -/
@[simp]
theorem const_eq_zero_iff [NeZero μ] {c : F} : Lp.const p μ c = 0 ↔ c = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, map_zero]⟩
  have hc := Lp.coeFn_const p μ c
  rw [h] at hc
  obtain ⟨x, hx, hx0⟩ := (hc.and (Lp.coeFn_zero F p μ)).exists
  exact hx.symm.trans hx0

/-- Composition with a measure-preserving map fixes the constant classes. -/
@[simp]
theorem compMeasurePreserving_const {β : Type*} [MeasurableSpace β] {ν : Measure β}
    [IsFiniteMeasure ν] {T : α → β} (hT : MeasurePreserving T μ ν) (c : F) :
    compMeasurePreserving T hT (Lp.const p ν c) = Lp.const p μ c :=
  Lp.ext <| (coeFn_compMeasurePreserving _ hT).trans <|
    (hT.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_const p ν c)).trans (Lp.coeFn_const p μ c).symm

end MeasureTheory.Lp

namespace TauCeti

open Filter MeasureTheory
open scoped ENNReal Topology

variable {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F] {μ : Measure α}
  [IsFiniteMeasure μ] {p : ℝ≥0∞}

/-- **The deviation from a constant, as a distance in `Lᵖ`.**  The `Lᵖ` seminorm of
`fun x => f x - a` is the distance from `f` to the constant class `a`. -/
theorem eLpNorm_sub_const_eq_enorm (a : F) (f : Lp F p μ) :
    eLpNorm (fun x => f x - a) p μ = ‖f - Lp.const p μ a‖ₑ := by
  rw [Lp.eNorm_def]
  exact eLpNorm_congr_ae (Lp.coeFn_sub_const f a).symm

omit [IsFiniteMeasure μ] in
/-- The `Lᵖ` seminorm of `f - b` on `Ω` is at most the `liminf` of the `Lᵖ` seminorms of `f - aₙ`
on an exhaustion `Vₙ ↑ Ω` by measurable sets, when `aₙ → b` (Fatou). -/
theorem eLpNorm_sub_const_restrict_le_liminf {Ω : Set α} {f : α → F}
    (hf : AEStronglyMeasurable f (μ.restrict Ω))
    {V : ℕ → Set α} (hV : ∀ n, MeasurableSet (V n))
    (hVmono : Monotone V) (hVunion : ⋃ n, V n = Ω) {a : ℕ → F} {b : F}
    (ha : Tendsto a atTop (𝓝 b)) :
    eLpNorm (fun x ↦ f x - b) p (μ.restrict Ω) ≤
      atTop.liminf fun n ↦ eLpNorm (fun x ↦ f x - a n) p (μ.restrict (V n)) := by
  have hΩ : MeasurableSet Ω := hVunion ▸ MeasurableSet.iUnion hV
  set g : ℕ → α → F := fun n ↦ (V n).indicator fun x ↦ f x - a n with hgdef
  have hVsub : ∀ n, V n ⊆ Ω := fun n ↦ hVunion ▸ Set.subset_iUnion V n
  have hgmeas : ∀ n, AEStronglyMeasurable (g n) μ := fun n ↦
    (aestronglyMeasurable_indicator_iff (hV n)).2
      ((hf.mono_measure (Measure.restrict_mono (hVsub n) le_rfl)).sub aestronglyMeasurable_const)
  have hgval : ∀ n x, x ∈ V n → g n x = f x - a n := fun n x hx ↦ by
    simp only [hgdef]
    exact Set.indicator_of_mem hx _
  have hgzero : ∀ n x, x ∉ V n → g n x = 0 := fun n x hx ↦ by
    simp only [hgdef]
    exact Set.indicator_of_notMem hx _
  have hptw : ∀ x, Tendsto (fun n ↦ g n x) atTop (𝓝 (Ω.indicator (fun x ↦ f x - b) x)) := by
    intro x
    by_cases hx : x ∈ Ω
    · obtain ⟨n₀, hn₀⟩ := Set.mem_iUnion.1 (hVunion ▸ hx)
      rw [Set.indicator_of_mem hx]
      refine Tendsto.congr' (Filter.eventually_atTop.2 ⟨n₀, fun n hn ↦ ?_⟩)
        (tendsto_const_nhds.sub ha)
      exact (hgval n x (hVmono hn hn₀)).symm
    · rw [Set.indicator_of_notMem hx]
      exact tendsto_const_nhds.congr fun n ↦
        (hgzero n x fun hmem ↦ hx (hVunion ▸ Set.mem_iUnion.2 ⟨n, hmem⟩)).symm
  rw [← eLpNorm_indicator_eq_eLpNorm_restrict hΩ.nullMeasurableSet]
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm hgmeas (Ω.indicator fun x ↦ f x - b)
    ((aestronglyMeasurable_indicator_iff hΩ).2 (hf.sub aestronglyMeasurable_const))
    (ae_of_all _ hptw)).trans_eq ?_
  simp only [hgdef, eLpNorm_indicator_eq_eLpNorm_restrict (hV _).nullMeasurableSet]

omit [IsFiniteMeasure μ] in
/-- **A function vanishing on a large part is controlled by its deviation from a constant.** Let
`1 ≤ p`, let `S ⊆ B` with `μ(B) ≤ 2 μ(S)`, and let `f = 0` almost everywhere on `S`. Then for every
constant `c`, `‖f‖_{Lᵖ(B)} ≤ 3 ‖f - c‖_{Lᵖ(B)}`. -/
theorem eLpNorm_restrict_le_three_mul_eLpNorm_sub_const_of_ae_eq_zero (hp : 1 ≤ p) {B S : Set α}
    (hSB : S ⊆ B) (hμ : μ B ≤ 2 * μ S) {f : α → F} (hf0 : ∀ᵐ x ∂μ.restrict S, f x = 0) (c : F) :
    eLpNorm f p (μ.restrict B) ≤ 3 * eLpNorm (fun x ↦ f x - c) p (μ.restrict B) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hc : eLpNorm (fun _ : α ↦ c) p (μ.restrict B) ≤
      2 * eLpNorm (fun x ↦ f x - c) p (μ.restrict B) := by
    rcases eq_or_ne (μ S) 0 with hS0 | hS0
    · have hB : μ.restrict B = 0 := by
        rw [Measure.restrict_eq_zero]
        exact le_antisymm (hμ.trans (by simp [hS0])) zero_le
      simp [hB]
    -- On `S`, where `f = 0`, the constant is the deviation `f - c` up to sign.
    have hSc : eLpNorm (fun _ : α ↦ c) p (μ.restrict S) ≤
        eLpNorm (fun x ↦ f x - c) p (μ.restrict B) := by
      calc eLpNorm (fun _ : α ↦ c) p (μ.restrict S)
          = eLpNorm (fun x ↦ f x - c) p (μ.restrict S) := by
            rw [← eLpNorm_neg]
            refine eLpNorm_congr_ae ?_
            filter_upwards [hf0] with x hx
            simp [hx]
        _ ≤ _ := eLpNorm_mono_measure _ (Measure.restrict_mono hSB le_rfl)
    have hp1 : 1 / p.toReal ≤ 1 := by
      rcases eq_or_ne p ⊤ with h | h
      · simp [h]
      · exact div_le_one_of_le₀ (by simpa using ENNReal.toReal_mono h hp) ENNReal.toReal_nonneg
    refine le_trans ?_ (mul_le_mul_right hSc 2)
    rw [eLpNorm_const c hp0 (Measure.restrict_eq_zero.not.2 hS0),
      eLpNorm_const c hp0 (Measure.restrict_eq_zero.not.2 fun h ↦ hS0 (measure_mono_null hSB h)),
      Measure.restrict_apply_univ, Measure.restrict_apply_univ]
    calc ‖c‖ₑ * μ B ^ (1 / p.toReal) ≤ ‖c‖ₑ * (2 * μ S) ^ (1 / p.toReal) := by gcongr
      _ = ‖c‖ₑ * (2 ^ (1 / p.toReal) * μ S ^ (1 / p.toReal)) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
      _ ≤ ‖c‖ₑ * (2 * μ S ^ (1 / p.toReal)) := by
        gcongr
        exact (ENNReal.rpow_le_rpow_of_exponent_le one_le_two hp1).trans_eq (ENNReal.rpow_one 2)
      _ = 2 * (‖c‖ₑ * μ S ^ (1 / p.toReal)) := by ring
  calc eLpNorm f p (μ.restrict B)
      = eLpNorm ((fun x ↦ f x - c) + fun _ ↦ c) p (μ.restrict B) := by
        congr 1; ext x; simp
    _ ≤ eLpNorm (fun x ↦ f x - c) p (μ.restrict B) + eLpNorm (fun _ : α ↦ c) p (μ.restrict B) :=
        eLpNorm_add_le hp
    _ ≤ eLpNorm (fun x ↦ f x - c) p (μ.restrict B) +
          2 * eLpNorm (fun x ↦ f x - c) p (μ.restrict B) := by gcongr
    _ = 3 * eLpNorm (fun x ↦ f x - c) p (μ.restrict B) := by ring

/-- For a finite nonzero measure and `p ≠ 0`, constant functions converge in `Lᵖ` to a constant
exactly when their values converge. -/
theorem tendsto_eLpNorm_const_sub_iff [NeZero μ] (hp : p ≠ 0) {ι : Type*} {l : Filter ι}
    {a : ι → F} {c : F} :
    Tendsto (fun i ↦ eLpNorm (fun _ : α ↦ a i - c) p μ) l (𝓝 0) ↔ Tendsto a l (𝓝 c) := by
  have hm : μ Set.univ ^ (1 / p.toReal) ≠ 0 := by simp [ENNReal.rpow_eq_zero_iff, NeZero.ne μ]
  have hm' : μ Set.univ ^ (1 / p.toReal) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top μ _)
  simp only [eLpNorm_const _ hp (NeZero.ne μ), tendsto_iff_edist_tendsto_0, eDist_eq_eNorm_sub]
  generalize μ Set.univ ^ (1 / p.toReal) = m at hm hm'
  refine ⟨fun h ↦ ?_, fun h ↦ by simpa using ENNReal.Tendsto.mul_const h (.inr hm')⟩
  simpa [mul_assoc, ENNReal.mul_inv_cancel hm hm'] using
    ENNReal.Tendsto.mul_const h (.inr (ENNReal.inv_ne_top.2 hm))

/-- For a finite measure, if `u i - m i → 0` in `Lᵖ` and the constants `m i` tend to `c`, then
`u i → c` in `Lᵖ`. -/
theorem tendsto_eLpNorm_sub_const_of_tendsto {ι : Type*} {l : Filter ι} {u : ι → α → F}
    {m : ι → F} {c : F} (h : Tendsto (fun i ↦ eLpNorm (fun x ↦ u i x - m i) p μ) l (𝓝 0))
    (hm : Tendsto m l (𝓝 c)) :
    Tendsto (fun i ↦ eLpNorm (fun x ↦ u i x - c) p μ) l (𝓝 0) := by
  have hc : Tendsto (fun i ↦ eLpNorm (fun _ : α ↦ m i - c) p μ) l (𝓝 0) := by
    rcases eq_or_ne p 0 with rfl | hp
    · simp [aestronglyMeasurable_const, tendsto_const_nhds]
    rcases eq_zero_or_neZero μ with rfl | _
    · simp [tendsto_const_nhds]
    exact (tendsto_eLpNorm_const_sub_iff hp).2 hm
  simpa only [Pi.add_def, sub_add_sub_cancel] using tendsto_eLpNorm_add_of_tendsto h hc

omit [IsFiniteMeasure μ] in
/-- If the points `x n` are pairwise at distance at least `δ > 0`, no subsequence of the constant
functions `t ↦ x n` converges in `Lᵖ(μ)`, for any nonzero measure `μ` and `p ≠ 0`. -/
theorem not_exists_tendsto_eLpNorm_const_sub [NeZero μ] (hp : p ≠ 0) {δ : ℝ} (hδ : 0 < δ)
    {x : ℕ → F} (hx : Pairwise fun m n ↦ δ ≤ ‖x m - x n‖) :
    ¬ ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : α → F,
      Tendsto (fun n ↦ eLpNorm (fun t ↦ x (φ n) - g t) p μ) atTop (𝓝 0) := by
  rintro ⟨φ, hφ, g, hg⟩
  -- Consecutive terms of the subsequence stay `δ * μ univ ^ (1 / p)` apart in `Lᵖ`.
  have hc : ENNReal.ofReal δ * μ Set.univ ^ (1 / p.toReal) ≠ 0 := by
    simp [ENNReal.rpow_eq_zero_iff, NeZero.ne μ, hδ]
  have hle (n : ℕ) : ENNReal.ofReal δ * μ Set.univ ^ (1 / p.toReal) ≤
      eLpNorm (fun _ : α ↦ x (φ n) - x (φ (n + 1))) p μ := by
    rw [eLpNorm_const _ hp (NeZero.ne μ), ← ofReal_norm]
    gcongr
    exact hx (hφ.injective.ne (Nat.lt_succ_self n).ne)
  have hlim : Tendsto (fun n ↦ eLpNorm (fun _ : α ↦ x (φ n) - x (φ (n + 1))) p μ) atTop
      (𝓝 0) :=
    (tendsto_eLpNorm_sub_prod_of_tendsto_eLpNorm_sub (f := fun n _ ↦ x (φ n)) hg).comp
      (tendsto_id.prodMk (tendsto_add_atTop_nat 1))
  exact hc (nonpos_iff_eq_zero.1 (ge_of_tendsto hlim (Eventually.of_forall hle)))

end TauCeti

namespace MeasureTheory.Measure

open Filter Set Topology
open scoped ENNReal

/-- **Check: the family `\bar∂ + t / (1 - t)` is not continuous at `t = 1`.** For a finite nonzero
measure `μ` and `p ≠ 0`, the `L^p(μ)` norm of the constant zeroth-order term `t / (1 - t)` tends
to infinity as `t → 1⁻`; applied to Lebesgue measure on the unit disc, the multiplication
operators have unbounded norm, so the deformation invariance of the index does not apply. -/
theorem tendsto_norm_lpConst_div_one_sub {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] [NeZero μ] {p : ℝ≥0∞} (hp : p ≠ 0) :
    Tendsto (fun t : ℝ ↦ ‖Lp.const p μ (((t / (1 - t) : ℝ)) : ℂ)‖) (𝓝[<] 1) atTop := by
  simp only [Lp.norm_const _ _ _ hp, Complex.norm_real, Real.norm_eq_abs]
  have hμ : 0 < μ.real univ ^ (1 / p.toReal) :=
    Real.rpow_pos_of_pos (measureReal_univ_pos) _
  exact (tendsto_abs_atTop_atTop.comp
    (TauCeti.tendsto_div_sub_nhdsLT_iff.2 one_pos)).atTop_mul_const hμ

end MeasureTheory.Measure

namespace MeasureTheory.Lp

open scoped ENNReal

/-- Over a Dirac measure `Measure.dirac x₀`, every element of `Lp E p (Measure.dirac x₀)` equals a
constant class `Lp.const p (Measure.dirac x₀) c` (with no singleton-measurability assumption on
`α`). -/
theorem exists_eq_const_dirac {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {p : ℝ≥0∞} {x₀ : α} (a : Lp E p (Measure.dirac x₀)) :
    ∃ c : E, a = Lp.const p (Measure.dirac x₀) c := by
  borelize E
  exact ⟨a x₀, Lp.ext <| (ae_eq_dirac' (Lp.stronglyMeasurable a).measurable).trans
    (Lp.coeFn_const p (Measure.dirac x₀) (a x₀)).symm⟩

/-- Over a Dirac measure, every `Lᵖ` seminorm of an element of `L^q`, `p, q ≠ 0`, is its norm:
both are the norm of its value at the atom. -/
theorem eLpNorm_dirac_eq_eNorm {α E : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    [NormedAddCommGroup E] {p q : ℝ≥0∞} {x₀ : α} (g : Lp E q (Measure.dirac x₀)) (hp : p ≠ 0)
    (hq : q ≠ 0) : eLpNorm g p (Measure.dirac x₀) = ‖g‖ₑ := by
  rw [Lp.eNorm_def, eLpNorm_dirac _ _ hp, eLpNorm_dirac _ _ hq]

/-- Over a probability measure, the constant class `c` in `Lᵖ`, `p ≠ 0`, has norm `‖c‖`. -/
@[simp]
theorem norm_const_of_isProbabilityMeasure {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} [IsProbabilityMeasure μ] {p : ℝ≥0∞} (hp : p ≠ 0)
    (c : E) : ‖Lp.const p μ c‖ = ‖c‖ := by
  simp [Lp.norm_const _ _ _ hp]

/-- Over a probability measure, the constant class `c` in `Lᵖ`, `p ≠ 0`, has extended norm
`‖c‖ₑ`. -/
@[simp]
theorem eNorm_const_of_isProbabilityMeasure {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} [IsProbabilityMeasure μ] {p : ℝ≥0∞} (hp : p ≠ 0)
    (c : E) : ‖Lp.const p μ c‖ₑ = ‖c‖ₑ := by
  simp [eNorm_eq_nnNorm, ← NNReal.coe_inj, hp]

end MeasureTheory.Lp

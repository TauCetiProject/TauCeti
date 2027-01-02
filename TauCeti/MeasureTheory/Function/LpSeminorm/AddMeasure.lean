/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import TauCeti.Data.ENNReal.Inv

/-!
# Monotonicity and subadditivity of `eLpNorm` in the measure

For `1 ≤ p`, the `Lᵖ` seminorm is subadditive in the measure:
`eLpNorm f p (μ + ν) ≤ eLpNorm f p μ + eLpNorm f p ν`
(`MeasureTheory.eLpNorm_add_measure_le`). For `p < ∞` this is the inequality
`(a + b) ^ (1 / p) ≤ a ^ (1 / p) + b ^ (1 / p)`, and for `p = ∞` the essential supremum for
`μ + ν` is the maximum of the two essential suprema. Mathlib has the equality for `p = 1`
(`MeasureTheory.eLpNorm_one_add_measure`); for `p < 1` the inequality fails, but at every exponent
the `ρ`-th power with `ρ = min 1 p` is subadditive in the measure
(`MeasureTheory.eLpNorm_add_measure_rpow_min_le`), and so over a union of two sets
(`MeasureTheory.eLpNorm_restrict_union_rpow_min_le`). Convergence to `0` in
`Lᵖ(μ)` and in `Lᵖ(ν)` still gives convergence to `0` in `Lᵖ(μ + ν)` for every exponent `p`
(`MeasureTheory.tendsto_eLpNorm_add_measure_of_tendsto`).

Restricting to a finite union of sets gives the form used to pass from local estimates to an
estimate on a set covered by finitely many pieces
(`MeasureTheory.eLpNorm_restrict_biUnion_finset_le`):
`eLpNorm f p (μ.restrict (⋃ i ∈ t, s i)) ≤ ∑ i ∈ t, eLpNorm f p (μ.restrict (s i))`.
No measurability of the sets is needed. The same bound holds on any set covered by finitely many
pieces (`MeasureTheory.eLpNorm_restrict_le_sum_of_subset_iUnion`), so a function in `Lᵖ` on each
piece is in `Lᵖ` on the covered set (`MeasureTheory.MemLp.restrict_of_subset_iUnion`). By
compactness, a function in `Lᵖ` on a neighbourhood within a compact set of each of its points is
in `Lᵖ` on the compact set (`IsCompact.memLp_restrict_of_forall_nhdsWithin`), and local estimates
`lpNorm f p (μ.restrict (s ∩ V)) ≤ C * N` near each point of a compact set containing `s` glue to
one estimate on `s` (`IsCompact.exists_forall_lpNorm_restrict_le_mul`), and likewise for `eLpNorm`
(`IsCompact.exists_forall_eLpNorm_restrict_le_mul`).
For a function in `Lᵖ` on each piece, the same subadditivity holds for the real-valued norm
`lpNorm` (`MeasureTheory.lpNorm_restrict_le_sum_of_subset_biUnion`).
On a countable union of sets the `L^∞` seminorm is the supremum of the `L^∞` seminorms on the
pieces (`MeasureTheory.eLpNorm_exponent_top_restrict_iUnion`); for a directed union this holds for
the `Lᵖ` seminorm at every exponent (`MeasureTheory.eLpNorm_restrict_iUnion_of_directed`).

Comparisons between two functions on each summand also pass to a countable sum of measures
(`MeasureTheory.eLpNorm_sum_measure_le_mul_of_forall_le`). Unlike subadditivity, this keeps the
constant unchanged and works at every exponent, including `∞`; it therefore glues estimates
on disjoint measurable pieces without a loss depending on the number of pieces.
If the measure is σ-finite on a sub-σ-algebra, a comparison on every finite-measure set
in that sub-σ-algebra holds globally with the same constant
(`MeasureTheory.eLpNorm_le_mul_of_forall_restrict_le`).

For the real-valued norm `lpNorm`, monotonicity in the measure needs `f ∈ Lᵖ(μ)`, since
`lpNorm` is `0` off `Lᵖ` (`MeasureTheory.lpNorm_mono_measure`). In particular, on the subsets of
a set on which `f ∈ Lᵖ`, it is monotone in the subset (`MeasureTheory.lpNorm_restrict_mono_set`),
and if `ψ = 1` on `t`, the `Lᵖ` norm of `f` on `t` is at most that of `ψ • f`
(`MeasureTheory.lpNorm_restrict_le_lpNorm_smul`).

## Main declarations

* `MeasureTheory.eLpNorm_sum_measure_le_mul_of_forall_le`: scaled comparisons pass to a countable
  sum of measures, with no loss in the constant.
* `MeasureTheory.eLpNorm_le_mul_of_forall_restrict_le`: scaled comparisons on finite-measure
  restrictions in a σ-finite sub-σ-algebra pass to the whole space.
* `MeasureTheory.lpNorm_mono_measure`: monotonicity of `lpNorm` in the measure.
* `MeasureTheory.lpNorm_restrict_mono_set`: monotonicity of `lpNorm` in the set.
* `MeasureTheory.lpNorm_restrict_le_lpNorm_smul`: comparing `lpNorm` across a cutoff.
* `MeasureTheory.eLpNorm_add_measure_le`: subadditivity in the measure.
* `MeasureTheory.eLpNorm_add_measure_rpow_le`: the `p`-th power of the `Lᵖ` seminorm is
  subadditive in the measure, at every `p : ℝ≥0∞` (a pseudometrizable codomain with an extended
  norm suffices).
* `MeasureTheory.eLpNorm_add_measure_rpow_min_le`,
  `MeasureTheory.eLpNorm_restrict_union_rpow_min_le`: the `ρ`-th power, `ρ = min 1 p`, is
  subadditive in the measure and over a union of two sets, at every exponent.
* `MeasureTheory.tendsto_eLpNorm_add_measure_of_tendsto`: convergence to `0` in `Lᵖ` passes to the
  sum of two measures, at every `p : ℝ≥0∞`.
* `MeasureTheory.eLpNorm_restrict_biUnion_finset_le`: subadditivity over a finite union.
* `MeasureTheory.eLpNorm_restrict_le_sum_of_subset_iUnion`: subadditivity over a finite cover.
* `MeasureTheory.eLpNorm_exponent_top_restrict_iUnion`: the `L^∞` seminorm over a countable union.
* `MeasureTheory.eLpNorm_restrict_iUnion_of_directed`: the `Lᵖ` seminorm over a directed countable
  union.
* `MeasureTheory.MemLp.restrict_of_subset_iUnion`: `Lᵖ` on each piece of a finite cover gives
  `Lᵖ` on the covered set.
* `MeasureTheory.lpNorm_restrict_le_sum_of_subset_biUnion`: subadditivity of `lpNorm` over a
  finite cover.
* `IsCompact.memLp_restrict_of_forall_nhdsWithin`: `Lᵖ` on a neighbourhood within a compact set
  of each of its points gives `Lᵖ` on the compact set.
* `IsCompact.exists_forall_lpNorm_restrict_le_mul`: local `Lᵖ` estimates near each point of a
  compact set glue to one estimate on any subset.
* `IsCompact.exists_forall_eLpNorm_restrict_le_mul`: the same for `eLpNorm`, without `Lᵖ`
  membership.
-/

public section

open Filter
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-- Scaled comparisons of `Lᵖ` seminorms on each summand pass to a countable sum of measures,
for every exponent, including `0` and `∞`. The functions may have different codomains with
extended norms, and no measurability assumptions are needed. -/
theorem eLpNorm_sum_measure_le_mul_of_forall_le {α ι E F : Type*} [MeasurableSpace α]
    [Countable ι] [TopologicalSpace E] [ENorm E]
    [TopologicalSpace.PseudoMetrizableSpace E] [TopologicalSpace F] [ENorm F]
    {f : α → E} {g : α → F} {p c : ℝ≥0∞} (μ : ι → Measure α)
    (h : ∀ i, eLpNorm f p (μ i) ≤ c * eLpNorm g p (μ i)) :
    eLpNorm f p (Measure.sum μ) ≤ c * eLpNorm g p (Measure.sum μ) := by
  by_cases hg : c * eLpNorm g p (Measure.sum μ) = ∞
  · simp [hg]
  have hfm : ∀ i, AEStronglyMeasurable f (μ i) := fun i ↦
    aestronglyMeasurable_of_eLpNorm_ne_top <| ne_top_of_le_ne_top hg <|
      (h i).trans (mul_le_mul_right (eLpNorm_mono_measure g (Measure.le_sum μ i)) c)
  have hf := aestronglyMeasurable_sum_measure_iff.2 hfm
  rcases eq_or_ne p 0 with rfl | hp0
  · simp [eLpNorm_exponent_zero hf]
  rcases eq_or_ne p ∞ with rfl | hp
  · rw [eLpNorm_exponent_top hf]
    apply eLpNormEssSup_le_of_ae_eNorm_bound
    exact Measure.ae_sum_iff.2 fun i ↦
      (eNorm_ae_le_eLpNormEssSup f (μ i)).mono fun x hx ↦
        hx.trans <| eLpNormEssSup_le_eLpNorm_top.trans <|
          (h i).trans (mul_le_mul_right (eLpNorm_mono_measure g (Measure.le_sum μ i)) c)
  have hr := ENNReal.toReal_pos hp0 hp
  have hpow {v : α → E} {ν : Measure α} (hv : AEStronglyMeasurable v ν) :
      eLpNorm v p ν ^ p.toReal = ∫⁻ x, ‖v x‖ₑ ^ p.toReal ∂ν := by
    rw [eLpNorm_eq_eLpNorm' hp0 hp hv, lintegral_rpow_eNorm_eq_rpow_eLpNorm' hr]
  rw [← ENNReal.rpow_le_rpow_iff hr, hpow hf, lintegral_sum_measure]
  by_cases hc : c = 0
  · simp only [hc, zero_mul, ENNReal.zero_rpow_of_pos hr] at h ⊢
    exact le_of_eq <| tsum_eq_zero_iff.2 fun i ↦ by
      rw [← hpow (hfm i), nonpos_iff_eq_zero.1 (h i), ENNReal.zero_rpow_of_pos hr]
  have hgm : AEStronglyMeasurable g (Measure.sum μ) :=
    aestronglyMeasurable_of_eLpNorm_ne_top (p := p) fun htop ↦ hg (by simp [htop, hc])
  rw [ENNReal.mul_rpow_of_nonneg _ _ hr.le, eLpNorm_eq_eLpNorm' hp0 hp hgm,
    ← lintegral_rpow_eNorm_eq_rpow_eLpNorm' hr, lintegral_sum_measure, ← ENNReal.tsum_mul_left]
  exact tsum_le_tsum fun i ↦ by
    rw [← hpow (hfm i), lintegral_rpow_eNorm_eq_rpow_eLpNorm' hr,
      ← eLpNorm_eq_eLpNorm' hp0 hp (hgm.mono_measure (Measure.le_sum μ i)),
      ← ENNReal.mul_rpow_of_nonneg _ _ hr.le]
    exact ENNReal.rpow_le_rpow (h i) hr.le

/-- The `p`-th power of the `Lᵖ` seminorm is subadditive under adding measures. For `p = 0` or
`p = ∞`, `p.toReal = 0` and the bound reduces to `1 ≤ 1 + 1`. No measurability is assumed: if the
function is not almost everywhere strongly measurable for one of the measures, its seminorm there
is `∞`. The codomain needs a pseudometrizable topology and an extended norm. -/
theorem eLpNorm_add_measure_rpow_le {α ε : Type*} [MeasurableSpace α] [TopologicalSpace ε]
    [ENorm ε] [TopologicalSpace.PseudoMetrizableSpace ε] {p : ℝ≥0∞} (f : α → ε)
    (μ ν : Measure α) :
    eLpNorm f p (μ + ν) ^ p.toReal ≤ eLpNorm f p μ ^ p.toReal + eLpNorm f p ν ^ p.toReal := by
  by_cases hp0 : p = 0
  · simp [hp0]
  by_cases hp : p = ∞
  · simp [hp]
  have hr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hpow {m : Measure α} (h : AEStronglyMeasurable f m) :
      eLpNorm f p m ^ p.toReal = ∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂m := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp h, ← ENNReal.rpow_mul, one_div,
      inv_mul_cancel₀ hr.ne', ENNReal.rpow_one]
  by_cases hm : AEStronglyMeasurable f μ ∧ AEStronglyMeasurable f ν
  · rw [hpow (hm.1.add_measure hm.2), lintegral_add_measure, hpow hm.1, hpow hm.2]
  · rcases not_and_or.1 hm with h | h
    · simp [eLpNorm_of_not_aestronglyMeasurable h, hr]
    · simp [eLpNorm_of_not_aestronglyMeasurable h, hr]

variable {α ε : Type*} {m : MeasurableSpace α} [TopologicalSpace ε] [ContinuousENorm ε]
  [TopologicalSpace.PseudoMetrizableSpace ε] {p : ℝ≥0∞} {μ ν : Measure α}

/-- **Monotonicity of `lpNorm` in the measure.** If `f ∈ Lᵖ(μ)` and `ν ≤ μ`, then
`lpNorm f p ν ≤ lpNorm f p μ`. -/
theorem lpNorm_mono_measure {E : Type*} [NormedAddCommGroup E] {f : α → E} (hf : MemLp f p μ)
    (hνμ : ν ≤ μ) :
    lpNorm f p ν ≤ lpNorm f p μ :=
  ENNReal.toReal_mono hf.eLpNorm_ne_top (eLpNorm_mono_measure f hνμ)

/-- **Monotonicity of `lpNorm` in the set.** If `f ∈ Lᵖ(μ|_Ω)` and `s ⊆ t ⊆ Ω`, then the `Lᵖ`
norm of `f` on `s` is at most its `Lᵖ` norm on `t`. -/
theorem lpNorm_restrict_mono_set {E : Type*} [NormedAddCommGroup E] {f : α → E} {s t Ω : Set α}
    (hf : MemLp f p (μ.restrict Ω)) (htΩ : t ⊆ Ω) (hst : s ⊆ t) :
    lpNorm f p (μ.restrict s) ≤ lpNorm f p (μ.restrict t) :=
  lpNorm_mono_measure (hf.mono_measure (μ.restrict_mono_set htΩ)) (μ.restrict_mono_set hst)

/-- **Comparing `lpNorm` across a cutoff.** If `ψ = 1` on a measurable set `t` and
`ψ • f ∈ Lᵖ(μ)`, then the `Lᵖ` norm of `f` on `t` is at most that of `ψ • f`. -/
theorem lpNorm_restrict_le_lpNorm_smul {R E : Type*} [Monoid R] [NormedAddCommGroup E]
    [MulAction R E] {t : Set α} (ht : MeasurableSet t) {ψ : α → R} (hψ : ∀ x ∈ t, ψ x = 1)
    {f : α → E} (hf : MemLp (fun x => ψ x • f x) p μ) :
    lpNorm f p (μ.restrict t) ≤ lpNorm (fun x => ψ x • f x) p μ := by
  have h : f =ᵐ[μ.restrict t] fun x => ψ x • f x := by
    filter_upwards [ae_restrict_mem ht] with x hx
    rw [hψ x hx, one_smul]
  exact ENNReal.toReal_mono hf.eLpNorm_ne_top ((eLpNorm_congr_ae h).trans_le
    (eLpNorm_mono_measure _ Measure.restrict_le_self))

/-- **Subadditivity of `eLpNorm` in the measure.** For `1 ≤ p`,
`eLpNorm f p (μ + ν) ≤ eLpNorm f p μ + eLpNorm f p ν`. -/
theorem eLpNorm_add_measure_le (f : α → ε) (hp : 1 ≤ p) :
    eLpNorm f p (μ + ν) ≤ eLpNorm f p μ + eLpNorm f p ν := by
  by_cases hadd : AEStronglyMeasurable f (μ + ν)
  · have hfμ : AEStronglyMeasurable f μ := hadd.mono_measure (Measure.le_add_right le_rfl)
    have hfν : AEStronglyMeasurable f ν := hadd.mono_measure (Measure.le_add_left le_rfl)
    by_cases hp_top : p = ∞
    · subst hp_top
      rw [eLpNorm_exponent_top hadd, eLpNorm_exponent_top hfμ, eLpNorm_exponent_top hfν,
        eLpNormEssSup_add_measure]
      exact max_le_add_of_nonneg (by simp) (by simp)
    · have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hadd,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hfμ,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hfν, lintegral_add_measure]
      exact ENNReal.rpow_add_le_add_rpow _ _ (by positivity)
        (sub_nonneg.1 (ENNReal.one_sub_one_div_toReal_nonneg hp))
  · by_cases hfμ : AEStronglyMeasurable f μ
    · have hfν : ¬ AEStronglyMeasurable f ν := fun hfν => hadd (hfμ.add_measure hfν)
      simp [eLpNorm_of_not_aestronglyMeasurable, hadd, hfν]
    · simp [eLpNorm_of_not_aestronglyMeasurable, hadd, hfμ]

/-- If a family `f i` tends to `0` in `Lᵖ(μ)` and in `Lᵖ(ν)`, then it tends to `0` in `Lᵖ(μ + ν)`,
for every exponent `p`. For `p < 1` the `Lᵖ` seminorm is not subadditive in the measure, but its
`p`-th power is. -/
theorem tendsto_eLpNorm_add_measure_of_tendsto {ι : Type*} {l : Filter ι} {f : ι → α → ε}
    (hμ : Tendsto (fun i ↦ eLpNorm (f i) p μ) l (𝓝 0))
    (hν : Tendsto (fun i ↦ eLpNorm (f i) p ν) l (𝓝 0)) :
    Tendsto (fun i ↦ eLpNorm (f i) p (μ + ν)) l (𝓝 0) := by
  rcases le_total 1 p with hp | hp
  · have h := hμ.add hν
    rw [add_zero] at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ zero_le)
      fun i ↦ eLpNorm_add_measure_le (f i) hp
  rcases eq_or_ne p 0 with rfl | hp0
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hμ.eventually_ne ENNReal.zero_ne_top, hν.eventually_ne ENNReal.zero_ne_top]
      with i hi hi'
    exact (eLpNorm_exponent_zero ((aestronglyMeasurable_of_eLpNorm_ne_top hi).add_measure
      (aestronglyMeasurable_of_eLpNorm_ne_top hi'))).symm
  have hr : 0 < p.toReal := ENNReal.toReal_pos hp0 (hp.trans_lt ENNReal.one_lt_top).ne
  have h := (hμ.ennrpow_const p.toReal).add (hν.ennrpow_const p.toReal)
  rw [ENNReal.zero_rpow_of_pos hr, add_zero] at h
  have h' := (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ zero_le)
    fun i ↦ eLpNorm_add_measure_rpow_le (f i) μ ν).ennrpow_const p.toReal⁻¹
  simpa only [ENNReal.rpow_rpow_inv hr.ne', ENNReal.zero_rpow_of_pos (inv_pos.2 hr)] using h'

/-- **`ρ`-subadditivity of `eLpNorm` in the measure**, `ρ = min 1 p`: for every exponent `p`,
`eLpNorm f p (μ + ν) ^ ρ ≤ eLpNorm f p μ ^ ρ + eLpNorm f p ν ^ ρ`. For `1 ≤ p` this is
`MeasureTheory.eLpNorm_add_measure_le`, and for `p ≤ 1` it is
`MeasureTheory.eLpNorm_add_measure_rpow_le`. -/
theorem eLpNorm_add_measure_rpow_min_le (f : α → ε) (μ ν : Measure α) :
    eLpNorm f p (μ + ν) ^ (min 1 p).toReal ≤
      eLpNorm f p μ ^ (min 1 p).toReal + eLpNorm f p ν ^ (min 1 p).toReal := by
  rcases le_total 1 p with hp | hp
  · simpa [min_eq_left hp] using eLpNorm_add_measure_le f hp
  · simpa [min_eq_right hp] using eLpNorm_add_measure_rpow_le f μ ν

/-- **`ρ`-subadditivity of `eLpNorm` over a union of two sets**, `ρ = min 1 p`: for every exponent
`p`, `‖f‖_{Lᵖ(s ∪ t)} ^ ρ ≤ ‖f‖_{Lᵖ(s)} ^ ρ + ‖f‖_{Lᵖ(t)} ^ ρ`. The sets need not be measurable or
disjoint. -/
theorem eLpNorm_restrict_union_rpow_min_le (f : α → ε) (s t : Set α) :
    eLpNorm f p (μ.restrict (s ∪ t)) ^ (min 1 p).toReal ≤
      eLpNorm f p (μ.restrict s) ^ (min 1 p).toReal +
        eLpNorm f p (μ.restrict t) ^ (min 1 p).toReal :=
  (ENNReal.rpow_le_rpow (eLpNorm_mono_measure f (Measure.restrict_union_le s t))
    ENNReal.toReal_nonneg).trans (eLpNorm_add_measure_rpow_min_le f _ _)

/-- **Subadditivity of `eLpNorm` over a finite union.** For `1 ≤ p`, the `Lᵖ` seminorm of `f`
on a finite union of sets is at most the sum of its `Lᵖ` seminorms on the pieces. The sets need
not be measurable or disjoint. -/
theorem eLpNorm_restrict_biUnion_finset_le {ι : Type*} (f : α → ε) (hp : 1 ≤ p) (t : Finset ι)
    (s : ι → Set α) :
    eLpNorm f p (μ.restrict (⋃ i ∈ t, s i)) ≤ ∑ i ∈ t, eLpNorm f p (μ.restrict (s i)) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    calc eLpNorm f p (μ.restrict (s a ∪ ⋃ i ∈ t, s i))
        ≤ eLpNorm f p (μ.restrict (s a) + μ.restrict (⋃ i ∈ t, s i)) :=
          eLpNorm_mono_measure _ (Measure.restrict_union_le _ _)
      _ ≤ eLpNorm f p (μ.restrict (s a)) + eLpNorm f p (μ.restrict (⋃ i ∈ t, s i)) :=
          eLpNorm_add_measure_le f hp
      _ ≤ _ := by gcongr

/-- **Subadditivity of `eLpNorm` over a finite cover.** For `1 ≤ p`, the `Lᵖ` seminorm of `f`
on a set covered by finitely many sets is at most the sum of its `Lᵖ` seminorms on the pieces. -/
theorem eLpNorm_restrict_le_sum_of_subset_iUnion {ι : Type*} [Fintype ι] (f : α → ε)
    (hp : 1 ≤ p) {s : Set α} {t : ι → Set α} (hs : s ⊆ ⋃ i, t i) :
    eLpNorm f p (μ.restrict s) ≤ ∑ i, eLpNorm f p (μ.restrict (t i)) := by
  refine (eLpNorm_mono_measure f (Measure.restrict_mono_set μ hs)).trans ?_
  simpa only [Finset.mem_univ, Set.iUnion_true] using
    eLpNorm_restrict_biUnion_finset_le (μ := μ) f hp Finset.univ t

/-- **The `L^∞` seminorm over a countable union.** The `L^∞` seminorm of `f` on a countable union
of sets is the supremum of its `L^∞` seminorms on the pieces. The sets need not be measurable. -/
theorem eLpNorm_exponent_top_restrict_iUnion {ι ε' : Type*} [Countable ι] [TopologicalSpace ε']
    [ENorm ε'] [TopologicalSpace.PseudoMetrizableSpace ε'] (f : α → ε') (s : ι → Set α) :
    eLpNorm f ∞ (μ.restrict (⋃ i, s i)) = ⨆ i, eLpNorm f ∞ (μ.restrict (s i)) := by
  refine le_antisymm ?_ (iSup_le fun i ↦ eLpNorm_mono_measure f
    (Measure.restrict_mono_set μ (Set.subset_iUnion s i)))
  by_cases hf : AEStronglyMeasurable f (μ.restrict (⋃ i, s i))
  · rw [eLpNorm_exponent_top hf]
    refine eLpNormEssSup_le_of_ae_eNorm_bound ((ae_restrict_iUnion_iff s _).2 fun i ↦ ?_)
    filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := μ.restrict (s i))] with x hx
    rw [← eLpNorm_exponent_top (aestronglyMeasurable_iUnion_iff.1 hf i)] at hx
    exact hx.trans (le_iSup (fun i ↦ eLpNorm f ∞ (μ.restrict (s i))) i)
  · obtain ⟨i, hi⟩ := not_forall.1 (mt aestronglyMeasurable_iUnion_iff.2 hf)
    rw [eLpNorm_of_not_aestronglyMeasurable hf]
    exact le_iSup_of_le i (eLpNorm_of_not_aestronglyMeasurable hi).ge

/-- **The `Lᵖ` seminorm over a directed countable union** of sets is the supremum of the `Lᵖ`
seminorms over the pieces, for every exponent `p`. The sets need not be measurable. For `p = ∞` the
union need not be directed (`MeasureTheory.eLpNorm_exponent_top_restrict_iUnion`). -/
theorem eLpNorm_restrict_iUnion_of_directed {ι ε' : Type*} [Countable ι] [TopologicalSpace ε']
    [ENorm ε'] [TopologicalSpace.PseudoMetrizableSpace ε'] (f : α → ε') {s : ι → Set α}
    (hs : Directed (· ⊆ ·) s) :
    eLpNorm f p (μ.restrict (⋃ i, s i)) = ⨆ i, eLpNorm f p (μ.restrict (s i)) := by
  refine le_antisymm ?_ (iSup_le fun i ↦ eLpNorm_mono_measure f
    (Measure.restrict_mono_set μ (Set.subset_iUnion s i)))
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

/-- A scaled comparison of Lᵖ seminorms on every finite-measure set measurable in a
sub-σ-algebra holds globally if the measure is σ-finite on that sub-σ-algebra. -/
theorem eLpNorm_le_mul_of_forall_restrict_le {m' : MeasurableSpace α} (hm : m' ≤ m)
    [SigmaFinite (μ.trim hm)] {E F : Type*} [TopologicalSpace E] [ENorm E]
    [TopologicalSpace.PseudoMetrizableSpace E] [TopologicalSpace F] [ENorm F]
    {f : α → E} {g : α → F} {c : ℝ≥0∞}
    (h : ∀ s, MeasurableSet[m'] s → μ s ≠ ∞ →
      eLpNorm f p (μ.restrict s) ≤ c * eLpNorm g p (μ.restrict s)) :
    eLpNorm f p μ ≤ c * eLpNorm g p μ := by
  have he := eLpNorm_restrict_iUnion_of_directed (μ := μ) (p := p) f
    (monotone_spanningSets (μ.trim hm)).directed_le
  rw [iUnion_spanningSets, Measure.restrict_univ] at he
  rw [he]
  exact iSup_le fun i ↦ (h _ (measurableSet_spanningSets _ i)
    (measure_spanningSets_trim_lt_top hm μ i).ne).trans
      (mul_le_mul_right (eLpNorm_mono_measure g Measure.restrict_le_self) c)

/-- **Subadditivity of `lpNorm` over a finite cover.** For `1 ≤ p`, the `Lᵖ` norm of `f` on a set
covered by the sets `s i`, `i ∈ t`, is at most the sum of its `Lᵖ` norms on the pieces, provided
`f` is in `Lᵖ` on each piece. -/
theorem lpNorm_restrict_le_sum_of_subset_biUnion {E ι : Type*} [NormedAddCommGroup E]
    {f : α → E} (hp : 1 ≤ p) {u : Set α} {t : Finset ι} {s : ι → Set α}
    (hu : u ⊆ ⋃ i ∈ t, s i) (hf : ∀ i ∈ t, MemLp f p (μ.restrict (s i))) :
    lpNorm f p (μ.restrict u) ≤ ∑ i ∈ t, lpNorm f p (μ.restrict (s i)) := by
  have hfin : ∀ i ∈ t, eLpNorm f p (μ.restrict (s i)) ≠ ∞ := fun i hi => (hf i hi).eLpNorm_ne_top
  calc lpNorm f p (μ.restrict u) ≤ (∑ i ∈ t, eLpNorm f p (μ.restrict (s i))).toReal :=
        ENNReal.toReal_mono (ENNReal.sum_ne_top.2 hfin)
          ((eLpNorm_mono_measure f (Measure.restrict_mono_set μ hu)).trans
            (eLpNorm_restrict_biUnion_finset_le f hp t s))
    _ = ∑ i ∈ t, lpNorm f p (μ.restrict (s i)) := ENNReal.toReal_sum hfin

/-- A function in `Lᵖ` on each of finitely many sets is in `Lᵖ` on every set they cover. -/
theorem MemLp.restrict_of_subset_iUnion {ι : Type*} [Finite ι] {f : α → ε} {s : Set α}
    {t : ι → Set α} (hs : s ⊆ ⋃ i, t i) (hf : ∀ i, MemLp f p (μ.restrict (t i))) :
    MemLp f p (μ.restrict s) := by
  have := Fintype.ofFinite ι
  refine MemLp.mono_measure (Measure.restrict_mono_set μ hs) ?_
  -- For `1 ≤ p` this is subadditivity of `eLpNorm`; below `1`, that of `∫⁻ ‖f‖ₑ ^ p`.
  rcases le_or_gt 1 p with hp | hp
  · exact (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le hp).ne').2
      ((eLpNorm_restrict_le_sum_of_subset_iUnion f hp subset_rfl).trans_lt
        (ENNReal.sum_lt_top.2 fun i _ => (hf i).eLpNorm_lt_top))
  have hm : AEStronglyMeasurable f (μ.restrict (⋃ i, t i)) :=
    aestronglyMeasurable_iUnion_iff.2 fun i => (hf i).aestronglyMeasurable
  rcases eq_or_ne p 0 with rfl | hp0
  · refine memLp_zero_iff.2 ⟨hm, ?_⟩
    calc _ ≤ Measure.sum (fun i => μ.restrict (t i)) _ := 
        Measure.le_iff'.1 Measure.restrict_iUnion_le _
      _ = ∑ i, μ.restrict (t i) _ := by rw [Measure.sum_apply_of_countable, tsum_fintype]
      _ < ∞ := ENNReal.sum_lt_top.2 fun i _ => (memLp_zero_iff.1 (hf i)).2
  have hint := fun {ν : Measure α} (hν : AEStronglyMeasurable f ν) =>
    eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hp0 hp.ne_top hν
  refine (memLp_iff_eLpNorm_of_ne_zero hp0).2 ((hint hm).2 ((lintegral_iUnion_le t _).trans_lt ?_))
  rw [tsum_fintype]
  exact ENNReal.sum_lt_top.2 fun i _ =>
    (hint (hf i).aestronglyMeasurable).1 (hf i).eLpNorm_lt_top


/-- **`Lᵖ` membership on a compact set from neighbourhoods within it.** If every point of a compact
set `K` has a neighbourhood within `K` on which `f` is in `Lᵖ`, then `f` is in `Lᵖ` on `K`. -/
theorem _root_.IsCompact.memLp_restrict_of_forall_nhdsWithin [TopologicalSpace α] {f : α → ε}
    {K : Set α} (hK : IsCompact K)
    (h : ∀ x ∈ K, ∃ t ∈ 𝓝[K] x, MemLp f p (μ.restrict t)) :
    MemLp f p (μ.restrict K) :=
  hK.induction_on (p := fun s => MemLp f p (μ.restrict s)) (by simp)
    (fun _ _ hst ht => ht.mono_measure (Measure.restrict_mono hst le_rfl))
    (fun s t hs ht => MemLp.restrict_of_subset_iUnion (t := fun b => cond b s t)
      Set.union_eq_iUnion.subset (Bool.forall_bool.2 ⟨ht, hs⟩)) h

/-- **Gluing local `Lᵖ` estimates over a compact set.** Let `1 ≤ p` and let `s` be contained in a
compact set `K`. Suppose that every point `x ∈ K` has a neighbourhood `V` and a constant `C` such
that `lpNorm (f i) p (μ.restrict (s ∩ V)) ≤ C * N i` for every index `i` satisfying `P i`. If
`f i` is in `Lᵖ` on `s` whenever `P i` holds, then a single constant bounds the `Lᵖ` norms on all
of `s`: finitely many of the neighbourhoods cover `K`, and the norm on `s` is at most the sum of
those on the pieces (`MeasureTheory.lpNorm_restrict_le_sum_of_subset_biUnion`). -/
theorem _root_.IsCompact.exists_forall_lpNorm_restrict_le_mul [TopologicalSpace α] {E ι : Type*}
    [NormedAddCommGroup E] {K s : Set α} (hK : IsCompact K) (hsK : s ⊆ K) (hp : 1 ≤ p)
    {P : ι → Prop} {f : ι → α → E} {N : ι → ℝ} (hf : ∀ i, P i → MemLp (f i) p (μ.restrict s))
    (h : ∀ x ∈ K, ∃ V ∈ 𝓝 x, ∃ C : ℝ, ∀ i, P i →
      lpNorm (f i) p (μ.restrict (s ∩ V)) ≤ C * N i) :
    ∃ C : ℝ, ∀ i, P i → lpNorm (f i) p (μ.restrict s) ≤ C * N i := by
  choose! V hV C hC using h
  obtain ⟨t, htK, hcover⟩ := hK.elim_nhds_subcover V hV
  refine ⟨∑ x ∈ t, C x, fun i hi => ?_⟩
  have hcover' : s ⊆ ⋃ x ∈ t, s ∩ V x := fun y hy => by
    obtain ⟨x, hxt, hyx⟩ := Set.mem_iUnion₂.1 (hcover (hsK hy))
    exact Set.mem_iUnion₂.2 ⟨x, hxt, hy, hyx⟩
  calc lpNorm (f i) p (μ.restrict s) ≤ ∑ x ∈ t, lpNorm (f i) p (μ.restrict (s ∩ V x)) :=
        lpNorm_restrict_le_sum_of_subset_biUnion hp hcover' fun x _ =>
          (hf i hi).mono_measure (Measure.restrict_mono Set.inter_subset_left le_rfl)
    _ ≤ ∑ x ∈ t, C x * N i := Finset.sum_le_sum fun x hxt => hC x (htK x hxt) i hi
    _ = (∑ x ∈ t, C x) * N i := (Finset.sum_mul _ _ _).symm

/-- **Gluing local `eLpNorm` estimates over a compact set.** Let `1 ≤ p` and let `s` be contained
in a compact set `K`. Suppose that every point `x ∈ K` has a neighbourhood `V` and a constant
`C : ℝ≥0` such that `eLpNorm (f i) p (μ.restrict (s ∩ V)) ≤ C * N i` for every index `i`
satisfying `P i`. Then a single constant bounds the `Lᵖ` seminorms on all of `s`: finitely many of
the neighbourhoods cover `K`, and the seminorm on `s` is at most the sum of those on the pieces
(`MeasureTheory.eLpNorm_restrict_biUnion_finset_le`). Unlike
`IsCompact.exists_forall_lpNorm_restrict_le_mul`, no `Lᵖ` membership on `s` is assumed. -/
theorem _root_.IsCompact.exists_forall_eLpNorm_restrict_le_mul [TopologicalSpace α] {ι : Type*}
    {K s : Set α} (hK : IsCompact K) (hsK : s ⊆ K) (hp : 1 ≤ p) {P : ι → Prop} {f : ι → α → ε}
    {N : ι → ℝ≥0∞}
    (h : ∀ x ∈ K, ∃ V ∈ 𝓝 x, ∃ C : ℝ≥0, ∀ i, P i →
      eLpNorm (f i) p (μ.restrict (s ∩ V)) ≤ C * N i) :
    ∃ C : ℝ≥0, ∀ i, P i → eLpNorm (f i) p (μ.restrict s) ≤ C * N i := by
  choose! V hV C hC using h
  obtain ⟨t, htK, hcover⟩ := hK.elim_nhds_subcover V hV
  refine ⟨∑ x ∈ t, C x, fun i hi => ?_⟩
  have hcover' : s ⊆ ⋃ x ∈ t, s ∩ V x := fun y hy => by
    obtain ⟨x, hxt, hyx⟩ := Set.mem_iUnion₂.1 (hcover (hsK hy))
    exact Set.mem_iUnion₂.2 ⟨x, hxt, hy, hyx⟩
  calc eLpNorm (f i) p (μ.restrict s)
      ≤ eLpNorm (f i) p (μ.restrict (⋃ x ∈ t, s ∩ V x)) :=
        eLpNorm_mono_measure _ (Measure.restrict_mono_set μ hcover')
    _ ≤ ∑ x ∈ t, eLpNorm (f i) p (μ.restrict (s ∩ V x)) :=
        eLpNorm_restrict_biUnion_finset_le _ hp t _
    _ ≤ ∑ x ∈ t, (C x : ℝ≥0∞) * N i := Finset.sum_le_sum fun x hxt => hC x (htK x hxt) i hi
    _ = ↑(∑ x ∈ t, C x) * N i := by push_cast; exact (Finset.sum_mul _ _ _).symm

end MeasureTheory

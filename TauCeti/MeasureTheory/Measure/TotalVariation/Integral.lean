/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Sub
public import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.Algebra.Order.Group.Bounds
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Total variation controls integrals of bounded functions

For finite measures `μ` and `ν` and a function `f` with `‖f‖ ≤ C` almost everywhere, the integrals
of `f` differ by at most `C * tvDist μ ν`:

```text
‖∫ f dμ - ∫ f dν‖ ≤ C * tvDist μ ν.
```

With Mathlib's normalization `tvDist` is the total mass of `|μ - ν|`, so the constant is `C` and not
`2 C`. The proof splits the space along a Hahn decomposition: on each side one measure dominates the
other, and the integrals against the two differ by the integral against their difference, whose
mass is the excess of the larger one.

## Main results

* `MeasureTheory.norm_integral_sub_integral_le_of_le`: for finite measures `μ ≤ ν`, the integrals of
  a function bounded by `C` differ by at most `C` times the mass of `ν` not carried by `μ`;
* `MeasureTheory.norm_integral_sub_integral_le_mul_tvDist`: the total variation bound above;
* `MeasureTheory.abs_integral_sub_integral_le_mul_tvDist_div_two`: for measures of the same finite
  mass and a real function with values in `[a, b]`, the integrals differ by at most
  `(b - a) * (tvDist μ ν / 2)`, the length of the interval times the total variation distance in
  the probabilists' normalization `tvDist μ ν / 2`;
* `MeasureTheory.abs_integral_sub_integral_le_mul_tvDist_div_two_of_sub_le` gives the same bound
  with `c` in place of `b - a` on any measurable space when `g` is a.e. strongly measurable for
  both measures and `g x - g y ≤ c` for all `x, y`.
* `MeasureTheory.abs_integral_sub_integral_le_mul_tvDist_div_two_of_abs_sub_le` is the special
  case for a finite space with measurable singletons and `|g x - g y| ≤ c` for all `x, y`.
* `MeasureTheory.FiniteMeasure.tendsto_of_tendsto_tvDist` and
  `MeasureTheory.ProbabilityMeasure.tendsto_of_tendsto_tvDist`: convergence in total variation
  implies weak convergence of finite and probability measures.
* `MeasureTheory.abs_integral_sub_le_of_forall_abs_measureReal_sub_le`: If two probability measures
  differ by at most `ε` on every measurable set, then the integrals of a measurable function with
  values in `[0, M]` differ by at most `M * ε`.

## References

* A. B. Tsybakov, *Introduction to Nonparametric Estimation*, Springer, 2009, Lemma 2.1.
* D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov Chains and Mixing Times*,
  second edition, American Mathematical Society, 2017, §4.1.
-/

public section

open Set

namespace MeasureTheory

variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {μ ν : Measure α} {f : α → E} {C : ℝ}

/-- If `μ ≤ ν` are finite measures, the integrals against them of a function bounded in norm by `C`
`ν`-almost everywhere differ by at most `C` times the mass `ν univ - μ univ` of the difference. -/
theorem norm_integral_sub_integral_le_of_le [IsFiniteMeasure ν] (hμν : μ ≤ ν)
    (hf : AEStronglyMeasurable f ν) (hC : ∀ᵐ x ∂ν, ‖f x‖ ≤ C) :
    ‖∫ x, f x ∂ν - ∫ x, f x ∂μ‖ ≤ C * (ν.real univ - μ.real univ) := by
  have : IsFiniteMeasure μ := isFiniteMeasure_of_le ν hμν
  have hCD : ∀ᵐ x ∂(ν - μ), ‖f x‖ ≤ C := ae_mono Measure.sub_le hC
  have hμ : Integrable f μ := .of_bound (hf.mono_measure hμν) C (ae_mono hμν hC)
  have hD : Integrable f (ν - μ) := .of_bound (hf.mono_measure Measure.sub_le) C hCD
  calc ‖∫ x, f x ∂ν - ∫ x, f x ∂μ‖ = ‖∫ x, f x ∂(ν - μ)‖ := by
        conv_lhs => rw [← Measure.sub_add_cancel_of_le hμν, integral_add_measure hD hμ,
          add_sub_cancel_right]
    _ ≤ C * (ν - μ).real univ := norm_integral_le_of_norm_le_const hCD
    _ = C * (ν.real univ - μ.real univ) := by
        rw [measureReal_def, Measure.sub_apply MeasurableSet.univ hμν,
          ENNReal.toReal_sub_of_le (hμν univ) (measure_ne_top ν univ), measureReal_def,
          measureReal_def]

/-- **Total variation controls integrals.** For finite measures `μ` and `ν` and a function bounded
in norm by `C` almost everywhere for both, the integrals differ by at most `C * tvDist μ ν`. -/
theorem norm_integral_sub_integral_le_mul_tvDist [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hfμ : AEStronglyMeasurable f μ) (hfν : AEStronglyMeasurable f ν)
    (hCμ : ∀ᵐ x ∂μ, ‖f x‖ ≤ C) (hCν : ∀ᵐ x ∂ν, ‖f x‖ ≤ C) :
    ‖∫ x, f x ∂μ - ∫ x, f x ∂ν‖ ≤ C * tvDist μ ν := by
  obtain ⟨s, hs⟩ := exists_isHahnDecomposition μ ν
  have h₁ := norm_integral_sub_integral_le_of_le hs.le_on hfν.restrict (ae_restrict_of_ae hCν)
  have h₂ := norm_integral_sub_integral_le_of_le hs.ge_on_compl hfμ.restrict
    (ae_restrict_of_ae hCμ)
  simp only [measureReal_restrict_apply_univ] at h₁ h₂
  rw [hs.tvDist_eq, ← integral_add_compl hs.measurableSet (.of_bound hfμ C hCμ),
    ← integral_add_compl hs.measurableSet (.of_bound hfν C hCν)]
  calc ‖∫ x in s, f x ∂μ + ∫ x in sᶜ, f x ∂μ - (∫ x in s, f x ∂ν + ∫ x in sᶜ, f x ∂ν)‖
      = ‖(∫ x in sᶜ, f x ∂μ - ∫ x in sᶜ, f x ∂ν) - (∫ x in s, f x ∂ν - ∫ x in s, f x ∂μ)‖ := by
        congr 1; abel
    _ ≤ ‖∫ x in sᶜ, f x ∂μ - ∫ x in sᶜ, f x ∂ν‖ + ‖∫ x in s, f x ∂ν - ∫ x in s, f x ∂μ‖ :=
        norm_sub_le _ _
    _ ≤ C * (μ.real sᶜ - ν.real sᶜ) + C * (ν.real s - μ.real s) := add_le_add h₂ h₁
    _ = C * (ν.real s - μ.real s + (μ.real sᶜ - ν.real sᶜ)) := by ring

/-- **Total variation controls integrals of functions with values in an interval.** For a finite
measure `μ` and a measure `ν` of the same total mass (e.g. two probability measures), and a real
function with values in `[a, b]` almost everywhere for both, the integrals differ by at most
`(b - a) * (tvDist μ ν / 2)`. -/
theorem abs_integral_sub_integral_le_mul_tvDist_div_two [IsFiniteMeasure μ]
    (h : μ univ = ν univ) {g : α → ℝ} {a b : ℝ} (hgμ : AEStronglyMeasurable g μ)
    (hgν : AEStronglyMeasurable g ν) (habμ : ∀ᵐ x ∂μ, g x ∈ Icc a b)
    (habν : ∀ᵐ x ∂ν, g x ∈ Icc a b) :
    |∫ x, g x ∂μ - ∫ x, g x ∂ν| ≤ (b - a) * (tvDist μ ν / 2) := by
  have : IsFiniteMeasure ν := ⟨h ▸ measure_lt_top μ univ⟩
  -- Centred at the midpoint of `[a, b]`, the function is bounded by half the length.
  have hc (x : α) (hx : g x ∈ Icc a b) : ‖g x - (a + b) / 2‖ ≤ (b - a) / 2 := by
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hx.1, hx.2]
  have hb := norm_integral_sub_integral_le_mul_tvDist (f := fun x => g x - (a + b) / 2)
    (hgμ.sub aestronglyMeasurable_const)
    (hgν.sub aestronglyMeasurable_const) (habμ.mono hc) (habν.mono hc)
  rw [integral_sub (.of_mem_Icc a b hgμ.aemeasurable habμ) (integrable_const _),
    integral_sub (.of_mem_Icc a b hgν.aemeasurable habν) (integrable_const _), integral_const,
    integral_const, measureReal_def, measureReal_def, h, sub_sub_sub_cancel_right,
    Real.norm_eq_abs] at hb
  calc |∫ x, g x ∂μ - ∫ x, g x ∂ν| ≤ (b - a) / 2 * tvDist μ ν := hb
    _ = (b - a) * (tvDist μ ν / 2) := by ring

/-- If a function is almost everywhere strongly measurable for both measures and its values
differ by at most `c`, its integrals against measures of equal finite mass differ by at most
`c` times half their total variation distance. -/
theorem abs_integral_sub_integral_le_mul_tvDist_div_two_of_sub_le [IsFiniteMeasure μ]
    (h : μ univ = ν univ) {g : α → ℝ} (hgμ : AEStronglyMeasurable g μ)
    (hgν : AEStronglyMeasurable g ν) {c : ℝ} (hc : ∀ x y, g x - g y ≤ c) :
    |∫ x, g x ∂μ - ∫ x, g x ∂ν| ≤ c * (tvDist μ ν / 2) := by
  have hmem := TauCeti.mem_Icc_iInf_of_forall_le_add fun x y ↦ sub_le_iff_le_add'.1 (hc x y)
  simpa only [add_sub_cancel_left] using abs_integral_sub_integral_le_mul_tvDist_div_two h
    hgμ hgν (.of_forall hmem) (.of_forall hmem)

/-- **Total variation controls means of functions of bounded oscillation.** On a finite space
with measurable singletons, if `|g x - g y| ≤ c` for all points, the integrals of `g` against a
finite measure `μ` and a measure `ν` of the same total mass (e.g. two probability measures) differ
by at most `c * (tvDist μ ν / 2)`. -/
theorem abs_integral_sub_integral_le_mul_tvDist_div_two_of_abs_sub_le [Finite α]
    [MeasurableSingletonClass α] [IsFiniteMeasure μ] (h : μ univ = ν univ) {g : α → ℝ} {c : ℝ}
    (hg : ∀ x y, |g x - g y| ≤ c) : |∫ x, g x ∂μ - ∫ x, g x ∂ν| ≤ c * (tvDist μ ν / 2) :=
  abs_integral_sub_integral_le_mul_tvDist_div_two_of_sub_le h
    Measurable.of_discrete.aestronglyMeasurable Measurable.of_discrete.aestronglyMeasurable
    fun x y ↦ (le_abs_self _).trans (hg x y)

/-- Convergence in total variation implies weak convergence of finite measures. -/
theorem FiniteMeasure.tendsto_of_tendsto_tvDist {α ι : Type*} [MeasurableSpace α]
    [TopologicalSpace α] [OpensMeasurableSpace α] {μ : FiniteMeasure α} {l : Filter ι}
    {ν : ι → FiniteMeasure α}
    (htv : Filter.Tendsto (fun i ↦ tvDist (ν i : Measure α) μ) l (nhds 0)) :
    Filter.Tendsto ν l (nhds μ) := by
  rw [FiniteMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦ ?_) (by simpa using htv.const_mul ‖f‖)
  exact norm_integral_sub_integral_le_mul_tvDist f.continuous.aestronglyMeasurable
    f.continuous.aestronglyMeasurable (.of_forall fun x ↦ f.norm_coe_le_norm x)
    (.of_forall fun x ↦ f.norm_coe_le_norm x)

/-- Convergence in total variation implies weak convergence of probability measures. -/
theorem ProbabilityMeasure.tendsto_of_tendsto_tvDist {α ι : Type*} [MeasurableSpace α]
    [TopologicalSpace α] [OpensMeasurableSpace α] {μ : ProbabilityMeasure α} {l : Filter ι}
    {ν : ι → ProbabilityMeasure α}
    (htv : Filter.Tendsto (fun i ↦ tvDist (ν i : Measure α) μ) l (nhds 0)) :
    Filter.Tendsto ν l (nhds μ) :=
  (ProbabilityMeasure.toFiniteMeasure_isEmbedding α).tendsto_nhds_iff.mpr <|
    FiniteMeasure.tendsto_of_tendsto_tvDist htv

end MeasureTheory

section
open MeasureTheory Set Filter Topology
open scoped ENNReal

public section

namespace MeasureTheory

variable {E : Type*} [MeasurableSpace E]

/-- If two probability measures differ by at most `ε` on every measurable set, then the integrals
of a measurable function with values in `[0, M]` differ by at most `M * ε`. -/
theorem abs_integral_sub_le_of_forall_abs_measureReal_sub_le {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {ε M : ℝ} (hM : 0 ≤ M)
    (h : ∀ A, MeasurableSet A → |μ.real A - ν.real A| ≤ ε) {f : E → ℝ} (hf : Measurable f)
    (hf0 : ∀ x, 0 ≤ f x) (hfM : ∀ x, f x ≤ M) :
    |∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤ M * ε := by
  have hmass : μ univ = ν univ := by simp
  have htv : tvDist μ ν ≤ 2 * ε :=
    (tvDist_le_two_mul_iff hmass).2 fun A hA ↦ by linarith [(abs_le.1 (h A hA)).2]
  have hmem : ∀ x, f x ∈ Icc 0 M := fun x ↦ ⟨hf0 x, hfM x⟩
  refine (abs_integral_sub_integral_le_mul_tvDist_div_two hmass hf.aestronglyMeasurable
    hf.aestronglyMeasurable (ae_of_all _ hmem) (ae_of_all _ hmem)).trans ?_
  rw [sub_zero]
  exact mul_le_mul_of_nonneg_left (by linarith) hM

end MeasureTheory

end

end

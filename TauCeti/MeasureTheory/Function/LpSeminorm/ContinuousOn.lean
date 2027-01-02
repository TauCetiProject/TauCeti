/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.IntegrableOn
import TauCeti.Analysis.Normed.Group.Bounded
import TauCeti.MeasureTheory.Function.EssSup.Basic
import TauCeti.MeasureTheory.Function.LpSeminorm.Multiplier
import TauCeti.MeasureTheory.Function.LpSeminorm.TriangleInequality
import TauCeti.MeasureTheory.Measure.Support

/-!
# Continuous functions and the `L^∞` seminorm

A function continuous on a compact set `K` is bounded there, so it lies in `L^∞(μ.restrict s)` for
every measurable `s ⊆ K` (`ContinuousOn.memLp_top_restrict_of_subset_isCompact`). Allowing `s ⊊ K`
covers the usual case of an open interval `(a, b)` inside the compact interval `[a, b]`. This is the
continuous counterpart of Mathlib's `MonotoneOn.memLp_top`, and the restricted-measure counterpart
of `Continuous.memLp_top_of_hasCompactSupport`.

Without compactness, a function continuous on a measurable set `s` and bounded there lies in
`L^∞(μ.restrict s)` (`ContinuousOn.memLp_top_restrict_of_bound`); so does one continuous on `s`
that agrees off a compact `K ⊆ s` with a function in `L^∞(μ.restrict s)`
(`ContinuousOn.memLp_top_restrict_of_eqOn_diff`). A function continuous and bounded off a point lies
in `L^∞(μ)` (`ContinuousOn.memLp_top_of_bound_compl_singleton`). When `s` is null-measurable of
finite measure, extending a function continuous and bounded on `s` by zero outside `s` lies in every
`Lᵖ` (`TauCeti.memLp_indicator_of_continuousOn_of_norm_le`). Multiplication by such a function
`φ`, with `‖φ‖ ≤ C` on `s`, scales the `Lᵖ(s)` seminorm by at most `C`
(`ContinuousOn.eLpNorm_smul_restrict_le_of_norm_le`, the restricted form of
`MeasureTheory.eLpNorm_smul_le_of_ae_norm_le`). Hence, on a measurable compact set `s`, if
`a i → 0` and `b i → 0` in `Lᵖ(s)`, then `r • a i + r' ⊗ b i → 0` in `Lᵖ(s)` for `r` and `r'`
continuous on `s`
(`MeasureTheory.tendsto_eLpNorm_smul_add_smulRight_zero`). With `r' = Dr` this is the limit of the
product rule for `r • w i`.

The same bound controls a pointwise composition `x ↦ A x ∘L B x` of operator families with `A`
continuous on `K`: `A ∘L B` lies in `Lᵖ(s)` whenever `B` does
(`MeasureTheory.MemLp.clm_comp_of_continuousOn`, Hölder's inequality
`ContinuousLinearMap.memLp_of_bilin` for `ContinuousLinearMap.compL` with exponents `(∞, p, p)`).

On a compact space with a measure that is finite on compact sets, every continuous function lies in
every `Lᵖ`, so for a finite exponent `p ≠ 0` its `Lᵖ` seminorm is the integral
`(∫ ‖f‖ ^ p dμ) ^ (1 / p)` (`Continuous.eLpNorm_eq_integral_rpow_norm`). Along continuous functions
`gᵢ` with `∑ᵢ gᵢ² = 1`, Minkowski's inequality in `L^{P/2}` then gives `‖u‖²_P ≤ ∑ᵢ ‖gᵢ u‖²_P`
for every continuous real `u` and `P ≥ 2`
(`TauCeti.integral_abs_rpow_rpow_le_sum_of_sum_sq_eq_one`). On `ℝ`, a continuous function with
limits at `±∞` is bounded, so it lies in `L^∞` for every measure
(`Continuous.memLp_top_of_tendsto`).

In the other direction, for a measure that charges every nonempty open set
(`MeasureTheory.Measure.IsOpenPosMeasure`), the `L^∞` seminorm bounds the value of `f` at every
point where `f` is continuous (`ContinuousAt.eNorm_le_eLpNorm_top`). More generally, for such a
measure, `‖f x‖ₑ ≤ ‖f‖_{L^∞(μ.restrict s)}` whenever `f` is continuous at `x` within a set `s` and
`x` lies in the closure of the interior of `s`, for instance at a boundary point of a closed
half-disc (`ContinuousWithinAt.eNorm_le_eLpNorm_top_restrict_of_mem_closure_interior`); its case
of a neighbourhood `s` of `x` is `ContinuousWithinAt.eNorm_le_eLpNorm_top_restrict`, and the
statement for `ContinuousAt` is its case `s = univ`. In particular, on a nonempty open interval
`(a, b) ⊆ ℝ`, the `L^∞` seminorm of the identity function equals `max |a| |b|`
(`MeasureTheory.Measure.eLpNorm_id_exponent_top_restrict_Ioo`, and
`MeasureTheory.Measure.lpNorm_id_exponent_top_restrict_Ioo` for the real-valued norm).
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

variable {X E : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [SeminormedAddGroup E]

/-- A function continuous on a compact set `K` is essentially bounded on every measurable
`s ⊆ K`. -/
theorem ContinuousOn.memLp_top_restrict_of_subset_isCompact {f : X → E} {K s : Set X}
    {μ : Measure X}
    (hf : ContinuousOn f K) (hK : IsCompact K) (hs : MeasurableSet s) (hsK : s ⊆ K) :
    MemLp f ∞ (μ.restrict s) := by
  obtain ⟨C, hC⟩ := (hK.image_of_continuousOn (continuous_nnNorm.comp_continuousOn hf)).bddAbove
  refine memLp_top_of_bound_eNorm (hf.aestronglyMeasurable_of_subset_isCompact hK hs hsK) C ?_
  filter_upwards [ae_restrict_mem hs] with x hx using eNorm_le_coe.2 <| hC ⟨x, hsK hx, rfl⟩

/-- A function continuous and bounded on a measurable set `s` is essentially bounded on `s`. -/
theorem ContinuousOn.memLp_top_restrict_of_bound [SecondCountableTopologyEither X E] {f : X → E}
    {s : Set X} {μ : Measure X} (hf : ContinuousOn f s) (hs : MeasurableSet s) (C : ℝ)
    (hC : ∀ x ∈ s, ‖f x‖ ≤ C) : MemLp f ∞ (μ.restrict s) :=
  memLp_top_of_bound_eNorm (hf.aestronglyMeasurable hs) C.toNNReal <| (ae_restrict_iff' hs).2 <|
    .of_forall fun x hx ↦ (ofReal_norm (f x)).symm.trans_le (ENNReal.ofReal_le_ofReal (hC x hx))

/-- A function continuous and bounded off a point `a` is essentially bounded, for every measure,
even one with an atom at `a`. For example, a Fourier multiplier symbol that is singular only at the
origin, such as a symbol satisfying Mihlin's condition, defines an element of `L^∞`. -/
theorem ContinuousOn.memLp_top_of_bound_compl_singleton [T1Space X]
    [SecondCountableTopologyEither X E] {f : X → E} {a : X} {μ : Measure X}
    (hf : ContinuousOn f {a}ᶜ) (C : ℝ) (hC : ∀ x ≠ a, ‖f x‖ ≤ C) : MemLp f ∞ μ := by
  have ha : AEStronglyMeasurable f (μ.restrict {a}) :=
    (aestronglyMeasurable_const (b := f a)).congr <|
      (ae_restrict_mem (measurableSet_singleton a)).mono fun x hx ↦ congrArg f hx.symm
  have hmeas : AEStronglyMeasurable f μ := by
    simpa using aestronglyMeasurable_union_iff.2
      ⟨ha, hf.aestronglyMeasurable (measurableSet_singleton a).compl⟩
  refine memLp_top_of_bound_eNorm hmeas (max C.toNNReal ‖f a‖₊) (.of_forall fun x ↦ ?_)
  rcases eq_or_ne x a with rfl | hx
  · exact eNorm_le_coe.2 (le_max_right _ _)
  · exact eNorm_le_coe.2 ((NNReal.le_toNNReal_of_coe_le (hC x hx)).trans (le_max_left _ _))

/-- **Changing an essentially bounded function over a compact set.** A function `f` continuous on a
measurable set `s` that agrees off a compact set `K ⊆ s` with a function `g` essentially bounded
on `s` is essentially bounded on `s`: it is bounded on `K` by continuity. -/
theorem ContinuousOn.memLp_top_restrict_of_eqOn_diff [SecondCountableTopologyEither X E]
    {f g : X → E} {s K : Set X} {μ : Measure X} (hf : ContinuousOn f s) (hs : MeasurableSet s)
    (hK : IsCompact K) (hKs : K ⊆ s) (hg : MemLp g ∞ (μ.restrict s)) (h : EqOn g f (s \ K)) :
    MemLp f ∞ (μ.restrict s) := by
  obtain ⟨C, hC⟩ :=
    (hK.image_of_continuousOn (continuous_nnNorm.comp_continuousOn (hf.mono hKs))).bddAbove
  have hg' : eLpNormEssSup g (μ.restrict s) ≠ ∞ := by
    rw [← eLpNorm_exponent_top hg.aestronglyMeasurable]
    exact hg.eLpNorm_ne_top
  refine memLp_top_of_bound_eNorm (hf.aestronglyMeasurable hs)
    (max C (eLpNormEssSup g (μ.restrict s)).toNNReal) ?_
  filter_upwards [eNorm_ae_le_eLpNormEssSup g (μ.restrict s), ae_restrict_mem hs] with x hgx hx
  by_cases hxK : x ∈ K
  · exact (eNorm_le_coe.2 (hC ⟨x, hxK, rfl⟩)).trans (ENNReal.coe_le_coe.2 (le_max_left _ _))
  · rw [← h ⟨hx, hxK⟩]
    exact hgx.trans ((ENNReal.coe_toNNReal hg').symm.trans_le
      (ENNReal.coe_le_coe.2 (le_max_right _ _)))

/-- A function that is continuous and bounded on a null-measurable set of finite measure, extended
by zero outside it, lies in every `Lᵖ` space. -/
theorem TauCeti.memLp_indicator_of_continuousOn_of_norm_le [SecondCountableTopologyEither X E]
    {μ : Measure X} {p : ℝ≥0∞} {s : Set X} (hs : NullMeasurableSet s μ) (hμs : μ s ≠ ∞)
    {g : X → E} (hg : ContinuousOn g s) {M : ℝ} (hM : ∀ x ∈ s, ‖g x‖ ≤ M) :
    MemLp (s.indicator g) p μ := by
  obtain ⟨t, hts, ht, hst⟩ := hs.exists_measurable_subset_ae_eq
  have : IsFiniteMeasure (μ.restrict t) :=
    isFiniteMeasure_restrict.2 (ne_top_of_le_ne_top hμs (measure_mono hts))
  rw [memLp_indicator_iff_restrict hs, Measure.restrict_congr_set hst.symm]
  exact MemLp.of_eNorm_bound ((hg.mono hts).aestronglyMeasurable ht) ENNReal.ofReal_ne_top
    ((ae_restrict_iff' ht).2 (ae_of_all _ fun x hx ↦
      ofReal_norm (g x) ▸ ENNReal.ofReal_le_ofReal (hM x (hts hx))))

/-- **Multiplication by a bounded continuous factor on `Lᵖ(s)`.** Multiplying by a factor `φ`
continuous on a measurable set `s` with `‖φ‖ ≤ C` on `s` scales the `Lᵖ(s)` seminorm by at
most `C`. -/
theorem ContinuousOn.eLpNorm_smul_restrict_le_of_norm_le {𝕜 F : Type*} [SeminormedAddGroup 𝕜]
    [SecondCountableTopologyEither X 𝕜] [SeminormedAddGroup F] [SMulZeroClass 𝕜 F]
    [IsBoundedSMul 𝕜 F] {φ : X → 𝕜} {s : Set X} (hφ : ContinuousOn φ s) (hs : MeasurableSet s)
    {C : ℝ} (hC : ∀ x ∈ s, ‖φ x‖ ≤ C) (f : X → F) (p : ℝ≥0∞) (μ : Measure X) :
    eLpNorm (fun x ↦ φ x • f x) p (μ.restrict s) ≤
      ENNReal.ofReal C * eLpNorm f p (μ.restrict s) :=
  eLpNorm_smul_le_of_ae_norm_le (hφ.aestronglyMeasurable hs) ((ae_restrict_mem hs).mono hC) f p

section ProductRule

open Filter Topology

variable {𝕜 V F ι : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {μ : Measure X} {p : ℝ≥0∞} {s : Set X} {l : Filter ι}

/-- **The product rule in the limit.** If `a i → 0` and `b i → 0` in `Lᵖ(s)` for a measurable
compact set `s`, and `r`, `r'` are continuous on `s`, then `r • a i + r' ⊗ b i → 0` in `Lᵖ(s)`. -/
theorem MeasureTheory.tendsto_eLpNorm_smul_add_smulRight_zero
    (hs : IsCompact s) (hsm : MeasurableSet s) {r : X → 𝕜} {r' : X → V →L[𝕜] 𝕜}
    (hr : ContinuousOn r s) (hr' : ContinuousOn r' s) {a : ι → X → V →L[𝕜] F} {b : ι → X → F}
    (ha : Tendsto (fun i ↦ eLpNorm (a i) p (μ.restrict s)) l (𝓝 0))
    (hb : Tendsto (fun i ↦ eLpNorm (b i) p (μ.restrict s)) l (𝓝 0)) :
    Tendsto (fun i ↦ eLpNorm (fun x ↦ r x • a i x + (r' x).smulRight (b i x)) p (μ.restrict s))
      l (𝓝 0) := by
  obtain ⟨C, hC⟩ := hs.exists_bound_of_continuousOn hr
  obtain ⟨C', hC'⟩ := hs.exists_bound_of_continuousOn hr'
  have hra := ENNReal.Tendsto.const_mul ha (.inr (ENNReal.ofReal_ne_top (r := C)))
  have hrb := ENNReal.Tendsto.const_mul hb (.inr (ENNReal.ofReal_ne_top (r := C')))
  rw [mul_zero] at hra hrb
  refine TauCeti.tendsto_eLpNorm_add_of_tendsto (f := fun i x ↦ r x • a i x)
    (g := fun i x ↦ (r' x).smulRight (b i x))
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hra (fun _ ↦ zero_le) fun i ↦
      eLpNorm_smul_le_of_ae_norm_le (hr.aestronglyMeasurable_of_isCompact hs hsm)
        ((ae_restrict_mem hsm).mono hC) (a i) p)
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrb
      (.of_forall fun _ ↦ zero_le) ?_)
  filter_upwards [hb.eventually_ne ENNReal.zero_ne_top] with i hi
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    ((StrongDual.smulRightL 𝕜 V F).aestronglyMeasurable_comp₂
      (hr'.aestronglyMeasurable_of_isCompact hs hsm)
      (aestronglyMeasurable_of_eLpNorm_ne_top hi)) ?_ p
  filter_upwards [ae_restrict_mem hsm] with x hx
  refine (ContinuousLinearMap.norm_smulRight_apply _ _).trans_le ?_
  gcongr
  exact hC' x hx

end ProductRule

omit [OpensMeasurableSpace X] in
/-- **The essential supremum on a set dominates a value up to its boundary.** If `x` lies in the
closure of the interior of `s`, `f` is continuous at `x` within `s`, and the measure charges every
nonempty open set, then `‖f x‖ₑ ≤ ‖f‖_{L^∞(μ.restrict s)}`. -/
theorem ContinuousWithinAt.eNorm_le_eLpNorm_top_restrict_of_mem_closure_interior
    {μ : Measure X} [μ.IsOpenPosMeasure] {f : X → E} {s : Set X} {x : X}
    (hf : ContinuousWithinAt f s x) (hx : x ∈ closure (interior s)) :
    ‖f x‖ₑ ≤ eLpNorm f ∞ (μ.restrict s) := by
  by_cases hm : AEStronglyMeasurable f (μ.restrict s)
  swap
  · rw [eLpNorm_of_not_aestronglyMeasurable hm]
    exact le_top
  by_contra h
  push Not at h
  -- An open `t ∋ x` on whose trace on `s` the value `‖f‖ₑ` exceeds the essential supremum.
  obtain ⟨t, ht, hxt, hts⟩ := mem_nhdsWithin.1 (hf.eNorm.eventually_const_lt h)
  have hae : ∀ᵐ y ∂μ.restrict s, ‖f y‖ₑ ≤ eLpNorm f ∞ (μ.restrict s) := by
    rw [eLpNorm_exponent_top hm]
    exact eNorm_ae_le_eLpNormEssSup f _
  have h0 : μ.restrict s {y | eLpNorm f ∞ (μ.restrict s) < ‖f y‖ₑ} = 0 := by
    simpa only [ae_iff, not_le] using hae
  -- The open set `t ∩ interior s` is nonempty, so it has positive measure.
  refine ((ht.inter isOpen_interior).measure_pos μ (mem_closure_iff.1 hx t ht hxt)).ne'
    (le_antisymm ?_ zero_le)
  calc μ (t ∩ interior s) ≤ μ ({y | eLpNorm f ∞ (μ.restrict s) < ‖f y‖ₑ} ∩ s) :=
        measure_mono fun y hy => ⟨hts ⟨hy.1, interior_subset hy.2⟩, interior_subset hy.2⟩
    _ ≤ μ.restrict s {y | eLpNorm f ∞ (μ.restrict s) < ‖f y‖ₑ} := Measure.le_restrict_apply _ _
    _ = 0 := h0

omit [OpensMeasurableSpace X] in
/-- **The essential supremum on a neighbourhood dominates a value at a point of continuity.** If
`s` is a neighbourhood of `x`, `f` is continuous at `x` within `s`, and the measure charges every
nonempty open set, then `‖f x‖ₑ ≤ ‖f‖_{L^∞(μ.restrict s)}`. -/
theorem ContinuousWithinAt.eNorm_le_eLpNorm_top_restrict {μ : Measure X} [μ.IsOpenPosMeasure]
    {f : X → E} {s : Set X} {x : X} (hf : ContinuousWithinAt f s x) (hs : s ∈ nhds x) :
    ‖f x‖ₑ ≤ eLpNorm f ∞ (μ.restrict s) :=
  hf.eNorm_le_eLpNorm_top_restrict_of_mem_closure_interior
    (subset_closure (mem_interior_iff_mem_nhds.2 hs))

omit [OpensMeasurableSpace X] in
/-- **The essential supremum dominates a value at a point of continuity.** If `f` is continuous
at `x` and the measure charges every nonempty open set, then `‖f x‖ₑ ≤ ‖f‖_{L^∞}`. -/
theorem ContinuousAt.eNorm_le_eLpNorm_top {μ : Measure X} [μ.IsOpenPosMeasure] {f : X → E}
    {x : X} (hf : ContinuousAt f x) : ‖f x‖ₑ ≤ eLpNorm f ∞ μ := by
  simpa using hf.continuousWithinAt.eNorm_le_eLpNorm_top_restrict_of_mem_closure_interior (μ := μ)
    (s := univ) (by simp)

section CLMComp

variable {𝕜 F G H : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G] [NormedAddCommGroup H] [NormedSpace 𝕜 H]
  {A : X → G →L[𝕜] H} {B : X → F →L[𝕜] G} {K s : Set X} {μ : Measure X}

/-- **Composing an `Lᵖ` operator family with a continuous one.** If `A` is continuous on a compact
set `K` and `B` is in `Lᵖ` on a measurable `s ⊆ K`, then so is `A ∘L B`. -/
theorem MeasureTheory.MemLp.clm_comp_of_continuousOn {p : ℝ≥0∞} (hB : MemLp B p (μ.restrict s))
    (hA : ContinuousOn A K) (hK : IsCompact K) (hs : MeasurableSet s) (hsK : s ⊆ K) :
    MemLp (fun x => (A x).comp (B x)) p (μ.restrict s) :=
  (ContinuousLinearMap.compL 𝕜 F G H).memLp_of_bilin p
    (hA.memLp_top_restrict_of_subset_isCompact hK hs hsK) hB

end CLMComp

/-- The `Lᵖ` seminorm of a continuous function on a compact space, for a finite exponent `p ≠ 0`
and a measure finite on compact sets, as an integral: `‖f‖_{Lᵖ} = (∫ ‖f‖ ^ p dμ) ^ (1 / p)`. -/
theorem Continuous.eLpNorm_eq_integral_rpow_norm {F : Type*} [NormedAddCommGroup F]
    [CompactSpace X] {μ : Measure X} [IsFiniteMeasureOnCompacts μ] {f : X → F} (hf : Continuous f)
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hpt : p ≠ ∞) :
    eLpNorm f p μ = ENNReal.ofReal ((∫ x, ‖f x‖ ^ p.toReal ∂μ) ^ p.toReal⁻¹) :=
  (hf.memLp_of_hasCompactSupport (.of_compactSpace f)).eLpNorm_eq_integral_rpow_norm hp0 hpt

/-- A continuous function `ℝ → F` with limits at `±∞` is essentially bounded for every measure. -/
theorem Continuous.memLp_top_of_tendsto {F : Type*} [NormedAddCommGroup F] {f : ℝ → F}
    {a b : F} (hf : Continuous f) (hbot : Filter.Tendsto f Filter.atBot (nhds a))
    (htop : Filter.Tendsto f Filter.atTop (nhds b)) (μ : Measure ℝ) : MemLp f ∞ μ :=
  have ⟨M, hM⟩ := hf.exists_forall_norm_le_of_tendsto hbot htop
  memLp_top_of_bound hf.aestronglyMeasurable M (.of_forall hM)

/-- **Minkowski's inequality along a partition of unity by squares.** On a compact space with a
measure finite on compact sets, if continuous functions `gᵢ` satisfy `∑ᵢ gᵢ² = 1` and `P ≥ 2`,
then `‖u‖²_P ≤ ∑ᵢ ‖gᵢ u‖²_P` for every continuous `u`, by the triangle inequality for
`u² = ∑ᵢ (gᵢ u)²` in `L^{P/2}`. -/
theorem TauCeti.integral_abs_rpow_rpow_le_sum_of_sum_sq_eq_one [CompactSpace X] {μ : Measure X}
    [IsFiniteMeasureOnCompacts μ] {ι : Type*} [Fintype ι] {P : ℝ} (hP : 2 ≤ P) {g : ι → X → ℝ}
    (hg : ∀ i, Continuous (g i)) (hsum : ∀ x, ∑ i, g i x ^ 2 = 1) {u : X → ℝ}
    (hu : Continuous u) :
    (∫ x, |u x| ^ P ∂μ) ^ (2 / P) ≤ ∑ i, (∫ x, |g i x * u x| ^ P ∂μ) ^ (2 / P) := by
  set q : ℝ≥0∞ := ENNReal.ofReal (P / 2)
  have hqr : q.toReal = P / 2 := ENNReal.toReal_ofReal (by linarith)
  have hq0 : q ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    linarith
  have hq1 : 1 ≤ q := ENNReal.one_le_ofReal.2 (by linarith)
  have hpow (r : ℝ) : ‖r ^ 2‖ ^ (P / 2) = |r| ^ P := by
    rw [Real.norm_eq_abs, abs_pow, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg r)]
    congr 1
    push_cast
    ring
  have hnorm (f : X → ℝ) (hf : Continuous f) :
      eLpNorm (fun x ↦ f x ^ 2) q μ = ENNReal.ofReal ((∫ x, |f x| ^ P ∂μ) ^ (2 / P)) := by
    rw [Continuous.eLpNorm_eq_integral_rpow_norm (f := fun x ↦ f x ^ 2) (hf.pow 2) hq0
      ENNReal.ofReal_ne_top]
    simp only [hqr, hpow, inv_div]
  have hsplit : (fun x ↦ u x ^ 2) = ∑ i, fun x ↦ (g i x * u x) ^ 2 := by
    ext x
    simp [Finset.sum_apply, mul_pow, ← Finset.sum_mul, hsum x]
  have h := (eLpNorm_sum_le (s := Finset.univ) (μ := μ)
    (f := fun i x ↦ (g i x * u x) ^ 2) hq1).trans_eq
      (Finset.sum_congr rfl fun i _ ↦ hnorm _ ((hg i).mul hu))
  rw [← hsplit, hnorm u hu, ← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ by positivity] at h
  exact (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun i _ ↦ by positivity)).1 h

/-- For an open-positive measure `μ` on `ℝ` and a nonempty open interval `(a, b)`, the `L^∞`
seminorm of the identity function is `max |a| |b|`. -/
@[simp]
theorem MeasureTheory.Measure.eLpNorm_id_exponent_top_restrict_Ioo (μ : Measure ℝ)
    [μ.IsOpenPosMeasure] {a b : ℝ} (hab : a < b) :
    eLpNorm (id : ℝ → ℝ) ∞ (μ.restrict (Set.Ioo a b)) = ENNReal.ofReal (max |a| |b|) := by
  rw [eLpNorm_exponent_top continuous_id.aestronglyMeasurable, eLpNormEssSup_eq_essSup_eNorm]
  simp only [id_eq]
  rw [TauCeti.essSup_eq_iSup_support _ continuous_eNorm.lowerSemicontinuous Measure.support_mem_ae,
    Measure.support_restrict_of_isOpen μ isOpen_Ioo, closure_Ioo hab.ne]
  refine le_antisymm (iSup₂_le fun x hx => ?_) ?_
  · rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (abs_le_max_abs_abs hx.1 hx.2)
  · rw [ENNReal.ofReal_max]
    exact max_le
      (le_iSup₂_of_le a (Set.left_mem_Icc.2 hab.le) (Real.eNorm_eq_ofReal_abs a).ge)
      (le_iSup₂_of_le b (Set.right_mem_Icc.2 hab.le) (Real.eNorm_eq_ofReal_abs b).ge)

/-- For an open-positive measure `μ` on `ℝ` and a nonempty open interval `(a, b)`, the real-valued
`L^∞` norm of the identity function is `max |a| |b|`. -/
@[simp]
theorem MeasureTheory.Measure.lpNorm_id_exponent_top_restrict_Ioo (μ : Measure ℝ)
    [μ.IsOpenPosMeasure] {a b : ℝ} (hab : a < b) :
    lpNorm (id : ℝ → ℝ) ∞ (μ.restrict (Set.Ioo a b)) = max |a| |b| := by
  rw [← toReal_eLpNorm, eLpNorm_id_exponent_top_restrict_Ioo μ hab,
    ENNReal.toReal_ofReal (le_max_of_le_left (abs_nonneg a))]

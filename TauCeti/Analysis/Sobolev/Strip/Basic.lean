/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Strip.Jet
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.MeasureTheory.Function.Lp.AeMem
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.LpSeminorm.Support
import TauCeti.MeasureTheory.Integral.EndpointEstimates
import TauCeti.MeasureTheory.Integral.Prod.Basic
import TauCeti.MeasureTheory.Integral.Rectangle

/-!
# The Sobolev space `W^{1,2}` on the strip with boundary conditions

Holomorphic strips `u : ℝ × [0, 1] → M` with boundary on two Lagrangians `L₀` and `L₁` are the
solutions counted by Lagrangian Floer homology. Their linearized operators `∂s + J ∂t + S` act on
sections `ξ` of a trivial bundle with fibre `V` over the strip `ℝ × [0, 1]` whose boundary values
lie in two subspaces `F₀` and `F₁` of `V`, the tangent spaces of the Lagrangians along the
boundary, in a trivialization along the strip. This file sets up the Sobolev space
`W^{1,2}_F(ℝ × [0, 1], V)` of such sections, with the same conventions as the Sobolev space of the
cylinder in `TauCeti.Analysis.Sobolev.Cylinder`, sharing its jets, strip measure and translation
of `Lᵖ` of the strip from `TauCeti.Analysis.Sobolev.Strip.Jet`.

* **Test sections** (`TauCeti.StripSobolev.testSection F₀ F₁`) are the `C²` maps
  `ξ : ℝ × ℝ → V` that vanish for `|s|` large, with `ξ (s, 0) ∈ F₀` and `ξ (s, 1) ∈ F₁` for every
  `s`. With `F₀ = F₁ = ⊤` there is no boundary condition, and enlarging `F₀` or `F₁` enlarges the
  space (`TauCeti.StripSobolev.H1_mono`).
* `TauCeti.StripSobolev.H1 F₀ F₁` is the closure in `L²(ℝ × [0, 1], V × V × V)` of the jets
  `(ξ, ∂s ξ, ∂t ξ)` of test sections, the completion of the test sections in the `W^{1,2}` norm.
  It is a closed subspace, hence complete, and its elements have a value, an `s`-derivative and a
  `t`-derivative in `L²` (`TauCeti.StripSobolev.valueL`, `TauCeti.StripSobolev.derivSL`,
  `TauCeti.StripSobolev.derivTL`), none of which depend on the boundary conditions it is
  considered with (`TauCeti.StripSobolev.valueL_inclusion`). The three maps are defined on the
  closure of the `Lᵖ` jets of test sections for every `p`. An element is determined by its value
  (`TauCeti.StripSobolev.valueL_injective`): integrating by parts against test functions
  supported in the open strip `ℝ × (0, 1)` shows that the derivatives are the weak derivatives of
  the value. Integration by parts over the strip holds whenever the boundary terms in `t`
  agree (`TauCeti.StripSobolev.integral_smul_fderiv_add_fderiv_smul_eq_zero`), and passes from the
  jets of a space of sections to their closure in every `Lᵖ`
  (`TauCeti.StripSobolev.integral_smul_add_eq_zero_of_mem_jetClosure`). So for every `1 ≤ p` the
  derivative components of an `Lᵖ` jet in that closure are the weak derivatives of its value on
  the open strip (`TauCeti.StripSobolev.hasWeakLineDerivOn_of_mem_jetClosure`; for `ξ_s` and
  `ξ_t`, `TauCeti.StripSobolev.hasWeakLineDerivOn_snd_fst_of_mem_jetClosure` and
  `TauCeti.StripSobolev.hasWeakLineDerivOn_snd_snd_of_mem_jetClosure`;
  `TauCeti.StripSobolev.hasWeakLineDerivOn_derivSL`,
  `TauCeti.StripSobolev.hasWeakLineDerivOn_derivTL` for `H1`). They vanish where the value does
  (`TauCeti.HasWeakLineDerivOn.ae_eq_zero_of_isOpen`), so the value map is injective in every
  exponent, on `W^{1,p}` as on `H1`.
* **Translation invariance.** Translating sections in the `s` direction is a linear isometric
  equivalence of `H1 F₀ F₁` (`TauCeti.StripSobolev.translate`): the norm is translation
  invariant, as the analysis of strips with long necks requires, unlike a norm built from a
  fixed compact chart.
* **Boundary traces.** The restriction of a test section to the two boundary lines
  `ℝ × {0}` and `ℝ × {1}` satisfies `‖ξ(·, 0)‖² + ‖ξ(·, 1)‖² ≤ 4 ‖ξ‖²_{W^{1,2}}`, from the
  one-dimensional trace estimate on each segment `{s} × [0, 1]`
  (`TauCeti.norm_sq_add_norm_sq_le_integral_norm_sq_add_norm_deriv_sq`). It therefore extends to
  a bounded trace map `TauCeti.StripSobolev.traceL : H1 F₀ F₁ → L²(ℝ, V) × L²(ℝ, V)`, and when
  `F₀` and `F₁` are closed the traces of every element of `H1 F₀ F₁` take values in `F₀` and `F₁`
  almost everywhere (`TauCeti.StripSobolev.ae_traceL_fst_mem`,
  `TauCeti.StripSobolev.ae_traceL_snd_mem`). This is the sense in which elements of `H1 F₀ F₁`
  satisfy the boundary conditions. The trace does not depend on the boundary conditions an
  element is considered with (`TauCeti.StripSobolev.traceL_inclusion`), so the boundary
  conditions are faithful: for closed `F₀` and `F₁`, the jet of a `C²` section vanishing for `|s|`
  large lies in `H1 F₀ F₁` exactly when its boundary values lie in `F₀` and `F₁`
  (`TauCeti.StripSobolev.jetLp_mem_H1_iff`).
* **Green's formulas.** For `x`, `y ∈ H1 F₀ F₁`,
  `⟪∂t x, y⟫ + ⟪x, ∂t y⟫ = ⟪x(·, 1), y(·, 1)⟫ - ⟪x(·, 0), y(·, 0)⟫` in `L²`, the boundary values
  being the traces (`TauCeti.StripSobolev.inner_derivTL_add_inner_derivTL`), while
  `⟪∂s x, y⟫ + ⟪x, ∂s y⟫ = 0` (`TauCeti.StripSobolev.inner_derivSL_add_inner_derivSL`). They are
  the integrations by parts from which the formal adjoint of `∂s + J ∂t + S` and its boundary
  terms are computed.

The Rellich compactness of the restriction to `[-T, T] × [0, 1]` is
`TauCeti.StripSobolev.isCompactOperator_restrictValue_comp_subtypeL` in
`TauCeti.Analysis.Sobolev.Strip.Rellich`, and Peetre's argument for first-order operators on the
strip with boundary conditions is in `TauCeti.Analysis.Sobolev.Strip.Fredholm`.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Appendix B,
  on Sobolev spaces and the trace theorem, and §3.1, on the linearized operator with totally real
  boundary conditions.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 2.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace TauCeti.StripSobolev

/-- An almost everywhere statement about the first coordinate `s` holds almost everywhere on the
strip. -/
theorem ae_stripMeasure_of_ae_fst {p : ℝ → Prop} (h : ∀ᵐ s, p s) :
    ∀ᵐ z ∂stripMeasure, p z.1 := by
  rw [stripMeasure_eq_prod]
  exact ae_of_ae_fst h

/-- A statement holding almost everywhere on the strip holds, for almost every `s`, at almost every
point of the segment `{s} × (0, 1]`. -/
theorem ae_ae_of_ae_stripMeasure {p : ℝ × ℝ → Prop} (h : ∀ᵐ z ∂stripMeasure, p z) :
    ∀ᵐ s, ∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) 1)), p (s, t) := by
  rw [stripMeasure_eq_prod_Ioc] at h
  exact Measure.ae_ae_of_ae_prod h

/-- The integral over the strip of a function of `s` alone is its integral over the line. -/
theorem lintegral_comp_fst_stripMeasure {h : ℝ → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ z, h z.1 ∂stripMeasure = ∫⁻ s, h s := by
  rw [stripMeasure_eq_prod, lintegral_prod (fun z : ℝ × ℝ ↦ h z.1)
    (hh.comp measurable_fst).aemeasurable]
  simp

/-- **A pointwise bound in `s` bounds the `Lᵖ` norm on the strip.** If `‖f (s, t)‖ ≤ g s` for
every `s` and every `t ∈ [0, 1]`, then the `Lᵖ` norm of `f` on the strip `ℝ × [0, 1]` is at most
the `Lᵖ` norm of `g` on the line, since `[0, 1]` has length one. -/
theorem eLpNorm_le_eLpNorm_of_norm_le {E : Type*} [NormedAddCommGroup E] {f : ℝ × ℝ → E}
    {g : ℝ → ℝ} (p : ℝ≥0∞) (hf : AEStronglyMeasurable f stripMeasure)
    (hfg : ∀ s, ∀ t ∈ Icc (0 : ℝ) 1, ‖f (s, t)‖ ≤ g s) :
    eLpNorm f p stripMeasure ≤ eLpNorm g p volume := by
  -- A function that is not almost everywhere strongly measurable has infinite `Lᵖ` norm.
  by_cases hg : AEStronglyMeasurable g volume
  swap
  · rw [eLpNorm_of_not_aestronglyMeasurable hg]
    exact le_top
  have : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) := ⟨by simp⟩
  have hfst : MeasurePreserving Prod.fst stripMeasure volume := by
    rw [stripMeasure_eq_prod]
    exact measurePreserving_fst
  rw [← eLpNorm_comp_measurePreserving hg hfst]
  refine eLpNorm_mono_ae_real hf ?_
  filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Icc)] with z hz
  exact hfg z.1 z.2 hz.2

/-- On a window `s × [0, 1]`, the strip measure is the product of Lebesgue measure on `s` and on
`[0, 1]`. -/
theorem stripMeasure_restrict_prod_Icc (s : Set ℝ) :
    stripMeasure.restrict (s ×ˢ Icc (0 : ℝ) 1) =
      (volume.restrict s).prod (volume.restrict (Icc (0 : ℝ) 1)) := by
  rw [stripMeasure_eq_prod, ← Measure.prod_restrict, Measure.restrict_restrict measurableSet_Icc,
    inter_self]

/-- The window `[a, b] × [0, 1]` has strip measure `b - a`. -/
theorem stripMeasure_Icc_prod_Icc (a b : ℝ) :
    stripMeasure (Icc a b ×ˢ Icc (0 : ℝ) 1) = ENNReal.ofReal (b - a) := by
  rw [Measure.restrict_apply (measurableSet_Icc.prod measurableSet_Icc),
    inter_eq_left.2 (prod_mono (subset_univ _) le_rfl), Measure.volume_eq_prod, Measure.prod_prod,
    Real.volume_Icc, Real.volume_Icc]
  simp

/-- The part `|s| ≤ R` of the strip has strip measure `2 R`. -/
theorem stripMeasure_abs_fst_le (R : ℝ) :
    stripMeasure {z : ℝ × ℝ | |z.1| ≤ R} = ENNReal.ofReal (2 * R) := by
  have h : {z : ℝ × ℝ | |z.1| ≤ R} = Icc (-R) R ×ˢ univ := by
    ext z
    simp [abs_le]
  rw [h, stripMeasure_eq_prod, Measure.prod_prod]
  simp [two_mul]

/-- A function in `Lᵖ` on the strip lies in `L^q` on `{|s| < R}` for `q ≤ p`, since this set has
finite measure. -/
theorem memLp_indicator_abs_fst_lt {E : Type*} [NormedAddCommGroup E] {p q : ℝ≥0∞}
    (hqp : q ≤ p) {f : ℝ × ℝ → E} (hf : MemLp f p stripMeasure) (R : ℝ) :
    MemLp ({z : ℝ × ℝ | R ≤ |z.1|}ᶜ.indicator f) q stripMeasure := by
  have hA : MeasurableSet {z : ℝ × ℝ | R ≤ |z.1|}ᶜ := (measurableSet_le measurable_const
    (continuous_abs.measurable.comp measurable_fst)).compl
  have hA_fin : stripMeasure {z : ℝ × ℝ | R ≤ |z.1|}ᶜ ≠ ∞ := by
    rw [Measure.restrict_apply hA]
    refine ((measure_mono (t := Icc (-R) R ×ˢ Icc (0 : ℝ) 1) fun z hz ↦ ?_).trans_lt
      (isCompact_Icc.prod isCompact_Icc).measure_lt_top).ne
    have h : |z.1| < R := not_le.1 hz.1
    exact ⟨abs_le.1 h.le, hz.2.2⟩
  exact (hf.indicator hA.nullMeasurableSet).mono_exponent_of_measure_support_ne_top
    (fun z hz ↦ indicator_of_notMem hz _) hA_fin hqp

/-- **A function supported in a window of width `2` has `Lᵖ` norm at most `2 c`.** If `f` vanishes
almost everywhere on the strip outside the window `[a - 1, a + 1] × [0, 1]`, of area `2`, and is
bounded by `c` almost everywhere, then its `Lᵖ` norm on the strip is at most `2 c` for every
`p ≥ 1`, as `2 ^ (1 / p) ≤ 2`. -/
theorem eLpNorm_le_of_ae_bound_of_ae_eq_zero_off_window {E : Type*} [NormedAddCommGroup E]
    {f : ℝ × ℝ → E} {a c : ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hf : AEStronglyMeasurable f stripMeasure)
    (hf0 : ∀ᵐ z ∂stripMeasure, z ∉ Icc (a - 1) (a + 1) ×ˢ Icc (0 : ℝ) 1 → f z = 0)
    (hfc : ∀ᵐ z ∂stripMeasure, ‖f z‖ ≤ c) :
    eLpNorm f p stripMeasure ≤ 2 * ENNReal.ofReal c := by
  have hvol : stripMeasure (Icc (a - 1) (a + 1) ×ˢ Icc (0 : ℝ) 1) = 2 := by
    rw [stripMeasure_Icc_prod_Icc]
    norm_num
  -- The exponent `1 / p` is at most `1`, so `2 ^ (1 / p) ≤ 2`.
  have hexp : p.toReal⁻¹ ≤ 1 := by
    rcases eq_or_ne p ⊤ with rfl | hpt
    · simp
    exact inv_le_one_of_one_le₀ (by simpa using ENNReal.toReal_mono hpt hp)
  refine (eLpNorm_le_of_ae_bound_of_ae_compl_eq_zero hf hf0 hfc).trans ?_
  rw [hvol]
  gcongr
  simpa using ENNReal.rpow_le_rpow_of_exponent_le (x := 2) (by norm_num) hexp

/-- On a window `[a, a + 1] × [0, 1]`, of measure one, the integral of `‖f‖` is at most the `Lᵖ`
norm of `f` on the strip, for every `p ≥ 1`. -/
theorem setIntegral_norm_Icc_prod_Icc_le_toReal_eLpNorm {E : Type*} [NormedAddCommGroup E]
    {f : ℝ × ℝ → E} {p : ℝ≥0∞} (hp : 1 ≤ p) (hf : MemLp f p stripMeasure) (a : ℝ) :
    ∫ z in Icc a (a + 1) ×ˢ Icc (0 : ℝ) 1, ‖f z‖ ∂stripMeasure ≤
      (eLpNorm f p stripMeasure).toReal := by
  have : IsProbabilityMeasure (stripMeasure.restrict (Icc a (a + 1) ×ˢ Icc (0 : ℝ) 1)) := ⟨by
    rw [stripMeasure_restrict_prod_Icc, ← univ_prod_univ, Measure.prod_prod]
    simp [Real.volume_Icc]⟩
  rw [integral_norm_eq_lintegral_eNorm hf.aestronglyMeasurable.restrict,
    ← eLpNorm_one_eq_lintegral_eNorm]
  · exact ENNReal.toReal_mono hf.eLpNorm_ne_top ((eLpNorm_le_eLpNorm_of_exponent_le hp).trans
      (eLpNorm_mono_measure _ Measure.restrict_le_self))
  · exact hf.aestronglyMeasurable.restrict

/-- A locally integrable section on the strip is integrable on every window `[a, b] × [0, 1]`, for
the product of the restricted Lebesgue measures. -/
theorem integrable_prod_Icc_of_locallyIntegrable {E : Type*} [NormedAddCommGroup E]
    {f : ℝ × ℝ → E} (hf : LocallyIntegrable f stripMeasure) (a b : ℝ) :
    Integrable f ((volume.restrict (Icc a b)).prod (volume.restrict (Icc (0 : ℝ) 1))) := by
  rw [← stripMeasure_restrict_prod_Icc]
  exact hf.integrableOn_isCompact (isCompact_Icc.prod isCompact_Icc)

/-- Almost every slice `t ↦ f (s, t)` of a locally integrable section on the strip is integrable
on `[0, 1]`. -/
theorem ae_integrable_slice {E : Type*} [NormedAddCommGroup E] {f : ℝ × ℝ → E}
    (hf : LocallyIntegrable f stripMeasure) :
    ∀ᵐ s, Integrable (fun t ↦ f (s, t)) (volume.restrict (Icc (0 : ℝ) 1)) := by
  -- On each window `[n, n + 1] × [0, 1]`, `f` is integrable for a product measure.
  have hn (n : ℤ) : ∀ᵐ s, s ∈ Icc (n : ℝ) (n + 1) →
      Integrable (fun t ↦ f (s, t)) (volume.restrict (Icc (0 : ℝ) 1)) := by
    exact (ae_restrict_iff' measurableSet_Icc).1
      (integrable_prod_Icc_of_locallyIntegrable hf n (n + 1)).prod_right_ae
  filter_upwards [ae_all_iff.2 hn] with s hs
  exact hs ⌊s⌋ ⟨Int.floor_le s, (Int.lt_floor_add_one s).le⟩

/-- Almost every slice `t ↦ f (s, t)` of a locally integrable section on the strip is interval
integrable on `[0, 1]`. -/
theorem ae_intervalIntegrable_slice {E : Type*} [NormedAddCommGroup E] {f : ℝ × ℝ → E}
    (hf : LocallyIntegrable f stripMeasure) :
    ∀ᵐ s, IntervalIntegrable (fun t ↦ f (s, t)) volume 0 1 := by
  filter_upwards [ae_integrable_slice hf] with s hs
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).2 hs

/-- **Fubini for the zero set.** A section of the strip that vanishes almost everywhere on almost
every segment `{s} × [0, 1]` vanishes almost everywhere on the strip. -/
theorem ae_eq_zero_of_ae_ae_eq_zero {E : Type*} [NormedAddCommGroup E] {η : ℝ × ℝ → E}
    (hη : AEStronglyMeasurable η stripMeasure)
    (h : ∀ᵐ s, ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), η (s, t) = 0) :
    η =ᵐ[stripMeasure] 0 := by
  rw [stripMeasure_eq_prod] at hη ⊢
  -- Pass to a strongly measurable representative to apply Fubini's theorem to the zero set.
  have h' : ∀ᵐ s, ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), hη.mk η (s, t) = 0 := by
    filter_upwards [Measure.ae_ae_of_ae_prod hη.ae_eq_mk, h] with s h1 h2
    filter_upwards [h1, h2] with t ht1 ht2
    rw [← ht1, ht2]
  have hmeas : MeasurableSet {z : ℝ × ℝ | hη.mk η z = 0} :=
    hη.stronglyMeasurable_mk.measurableSet_eq_fun stronglyMeasurable_const
  filter_upwards [hη.ae_eq_mk, (Measure.ae_prod_mem_iff_ae_ae_mem hmeas).2 h'] with z h1 h2
  rw [h1]
  exact h2

section NormedSpace

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-! ### Test sections and the space `H1` -/

/-- The test sections of the trivial bundle with fibre `V` over the strip `ℝ × [0, 1]` with
boundary values in `F₀` and `F₁`: the `C²` maps `ξ : ℝ × ℝ → V` that vanish for `|s|` large, with
`ξ (s, 0) ∈ F₀` and `ξ (s, 1) ∈ F₁` for every `s`. -/
def testSection (F₀ F₁ : Submodule ℝ V) : Submodule ℝ (ℝ × ℝ → V) where
  carrier := {ξ | ContDiff ℝ 2 ξ ∧ (∀ s, ξ (s, 0) ∈ F₀) ∧ (∀ s, ξ (s, 1) ∈ F₁) ∧
    ∃ R, ∀ s t, R ≤ |s| → ξ (s, t) = 0}
  zero_mem' := ⟨contDiff_const, fun _ ↦ F₀.zero_mem, fun _ ↦ F₁.zero_mem, 0, fun _ _ _ ↦ rfl⟩
  add_mem' := by
    rintro ξ η ⟨hξ, hξ₀, hξ₁, R, hR⟩ ⟨hη, hη₀, hη₁, R', hR'⟩
    refine ⟨hξ.add hη, fun s ↦ F₀.add_mem (hξ₀ s) (hη₀ s), fun s ↦ F₁.add_mem (hξ₁ s) (hη₁ s),
      max R R', fun s t hs ↦ ?_⟩
    simp [hR s t ((le_max_left _ _).trans hs), hR' s t ((le_max_right _ _).trans hs)]
  smul_mem' := by
    rintro c ξ ⟨hξ, hξ₀, hξ₁, R, hR⟩
    exact ⟨contDiff_const.smul hξ, fun s ↦ F₀.smul_mem c (hξ₀ s), fun s ↦ F₁.smul_mem c (hξ₁ s),
      R, fun s t hs ↦ by simp [hR s t hs]⟩

variable {F₀ F₁ F₀' F₁' : Submodule ℝ V} {ξ : ℝ × ℝ → V}

/-- Membership in the test sections. -/
theorem mem_testSection_iff : ξ ∈ testSection F₀ F₁ ↔ ContDiff ℝ 2 ξ ∧ (∀ s, ξ (s, 0) ∈ F₀) ∧
    (∀ s, ξ (s, 1) ∈ F₁) ∧ ∃ R, ∀ s t, R ≤ |s| → ξ (s, t) = 0 :=
  Iff.rfl

/-- Weakening the boundary conditions enlarges the test sections. -/
theorem testSection_mono (h₀ : F₀ ≤ F₀') (h₁ : F₁ ≤ F₁') :
    testSection F₀ F₁ ≤ testSection F₀' F₁' := fun _ ⟨hξ, hξ₀, hξ₁, hR⟩ ↦
  ⟨hξ, fun s ↦ h₀ (hξ₀ s), fun s ↦ h₁ (hξ₁ s), hR⟩

/-- **Maps supported in the open strip are test sections.** A `C²` map `ξ` with compact support in
the open strip `ℝ × (0, 1)` is a test section for all boundary conditions `F₀`, `F₁`: it vanishes on
the two boundary lines and for `|s|` large. -/
theorem mem_testSection_of_tsupport_subset (hξ : ContDiff ℝ 2 ξ) (hξc : HasCompactSupport ξ)
    (hξS : tsupport ξ ⊆ univ ×ˢ Ioo (0 : ℝ) 1) : ξ ∈ testSection F₀ F₁ := by
  have h0 {z : ℝ × ℝ} (hz : z.2 ∉ Ioo (0 : ℝ) 1) : ξ z = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦ hz (hξS h).2
  obtain ⟨R, -, hR⟩ := hξc.exists_pos_le_norm
  refine mem_testSection_iff.2 ⟨hξ, fun s ↦ ?_, fun s ↦ ?_, R, fun s t hs ↦ hR _ ?_⟩
  · simp [h0 (z := (s, 0)) (by simp)]
  · simp [h0 (z := (s, 1)) (by simp)]
  · rw [Prod.norm_def, Real.norm_eq_abs]
    exact hs.trans (le_max_left _ _)

/-- A test section is `C¹`. -/
theorem contDiff_one_of_mem_testSection (hξ : ξ ∈ testSection F₀ F₁) : ContDiff ℝ 1 ξ :=
  (mem_testSection_iff.1 hξ).1.of_le (by norm_num)

/-- The jet of a test section lies in every `Lᵖ` of the strip. -/
theorem memLp_jet (hξ : ξ ∈ testSection F₀ F₁) (p : ℝ≥0∞) : MemLp (jet ξ) p stripMeasure := by
  obtain ⟨-, -, -, R, hR⟩ := mem_testSection_iff.1 hξ
  exact memLp_jet_of_contDiff (contDiff_one_of_mem_testSection hξ) hR

/-- The test sections are differentiable with jets in every `Lᵖ`. -/
instance (p : ℝ≥0∞) : HasLpJets p (testSection F₀ F₁) :=
  ⟨fun _ hξ ↦ (contDiff_one_of_mem_testSection hξ).differentiable one_ne_zero,
    fun _ hξ ↦ memLp_jet hξ p⟩

variable (F₀ F₁) in
/-- The Sobolev space `W^{1,2}_F(ℝ × [0, 1], V)` of sections with boundary values in `F₀` and
`F₁`: the closure in `L²(ℝ × [0, 1], V × V × V)` of the jets of test sections, that is, the
completion of the test sections in the `W^{1,2}` norm. An element is an `L²` jet
`(ξ, ξ_s, ξ_t)`. It is the closure `TauCeti.StripSobolev.jetClosure` of the jets of the test
sections, the construction shared with the cylinder. -/
abbrev H1 : Submodule ℝ (Lp (V × V × V) 2 stripMeasure) :=
  jetClosure 2 (testSection F₀ F₁)

variable (F₀ F₁) in
/-- The jet of a test section, as an element of `H1`: the map
`TauCeti.StripSobolev.toJetClosure` for the test sections, whose coercion, density, induction
and translation lemmas (`TauCeti.StripSobolev.coe_toJetClosure`,
`TauCeti.StripSobolev.denseRange_toJetClosure`, `TauCeti.StripSobolev.jetClosure_induction`,
`TauCeti.StripSobolev.translate_toJetClosure`) apply to it. -/
abbrev jetH1 : testSection F₀ F₁ →ₗ[ℝ] H1 F₀ F₁ :=
  toJetClosure 2 (testSection F₀ F₁)

/-- Weakening the boundary conditions enlarges `H1`. -/
theorem H1_mono (h₀ : F₀ ≤ F₀') (h₁ : F₁ ≤ F₁') : H1 F₀ F₁ ≤ H1 F₀' F₁' := by
  rw [H1, H1, jetClosure_def 2, jetClosure_def 2]
  refine Submodule.topologicalClosure_mono ?_
  rintro _ ⟨ξ, rfl⟩
  exact ⟨Submodule.inclusion (testSection_mono h₀ h₁) ξ, jetLp_inclusion _ ξ⟩

/-- The jet in `H1` of a test section does not depend on the boundary conditions it is
considered with. -/
@[simp]
theorem inclusion_jetH1 (h₀ : F₀ ≤ F₀') (h₁ : F₁ ≤ F₁') (ξ : testSection F₀ F₁) :
    Submodule.inclusion (H1_mono h₀ h₁) (jetH1 F₀ F₁ ξ) =
      jetH1 F₀' F₁' (Submodule.inclusion (testSection_mono h₀ h₁) ξ) := by
  ext1
  rw [Submodule.coe_inclusion, coe_toJetClosure, coe_toJetClosure, jetLp_inclusion]

/-! ### The components of an element of `H1` -/

variable (F₀ F₁) in
/-- The value `(ξ, ξ_s, ξ_t) ↦ ξ` of an `Lᵖ` jet in the closure of the jets of test sections, in
`Lᵖ(ℝ × [0, 1], V)`: for `p = 2` the value of an element of `H1 F₀ F₁`, and in general of an
element of the Sobolev space `TauCeti.StripSobolev.W1p F₀ F₁ p`. -/
def valueL (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    jetClosure p (testSection F₀ F₁) →L[ℝ] Lp V p stripMeasure :=
  ((ContinuousLinearMap.fst ℝ V (V × V)).compLpL p stripMeasure).comp
    (jetClosure p (testSection F₀ F₁)).subtypeL

variable (F₀ F₁) in
/-- The `s`-derivative `(ξ, ξ_s, ξ_t) ↦ ξ_s` of an `Lᵖ` jet in the closure of the jets of test
sections, in `Lᵖ(ℝ × [0, 1], V)`: for `p = 2` the `s`-derivative of an element of `H1 F₀ F₁`, and
in general of an element of the Sobolev space `TauCeti.StripSobolev.W1p F₀ F₁ p`. -/
def derivSL (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    jetClosure p (testSection F₀ F₁) →L[ℝ] Lp V p stripMeasure :=
  (((ContinuousLinearMap.fst ℝ V V).comp (ContinuousLinearMap.snd ℝ V (V × V))).compLpL p
    stripMeasure).comp (jetClosure p (testSection F₀ F₁)).subtypeL

variable (F₀ F₁) in
/-- The `t`-derivative `(ξ, ξ_s, ξ_t) ↦ ξ_t` of an `Lᵖ` jet in the closure of the jets of test
sections, in `Lᵖ(ℝ × [0, 1], V)`: for `p = 2` the `t`-derivative of an element of `H1 F₀ F₁`, and
in general of an element of the Sobolev space `TauCeti.StripSobolev.W1p F₀ F₁ p`. -/
def derivTL (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    jetClosure p (testSection F₀ F₁) →L[ℝ] Lp V p stripMeasure :=
  (((ContinuousLinearMap.snd ℝ V V).comp (ContinuousLinearMap.snd ℝ V (V × V))).compLpL p
    stripMeasure).comp (jetClosure p (testSection F₀ F₁)).subtypeL

/-- The value of an `Lᵖ` jet in the closure of the jets of test sections is represented by its
first component. -/
theorem coeFn_valueL {p : ℝ≥0∞} [Fact (1 ≤ p)] (x : jetClosure p (testSection F₀ F₁)) :
    valueL F₀ F₁ p x =ᵐ[stripMeasure] fun z ↦ ((x : Lp (V × V × V) p stripMeasure) z).1 :=
  ContinuousLinearMap.coeFn_compLpL _ _

/-- The value of an `Lᵖ` jet in the closure of the jets of test sections is the first projection
applied pointwise to it. -/
theorem valueL_eq_compLpL {p : ℝ≥0∞} [Fact (1 ≤ p)] (x : jetClosure p (testSection F₀ F₁)) :
    valueL F₀ F₁ p x = (ContinuousLinearMap.fst ℝ V (V × V)).compLpL p stripMeasure x :=
  (rfl)

/-- The `s`-derivative of an `Lᵖ` jet in the closure of the jets of test sections is represented
by its second component. -/
theorem coeFn_derivSL {p : ℝ≥0∞} [Fact (1 ≤ p)] (x : jetClosure p (testSection F₀ F₁)) :
    derivSL F₀ F₁ p x =ᵐ[stripMeasure] fun z ↦ ((x : Lp (V × V × V) p stripMeasure) z).2.1 :=
  ContinuousLinearMap.coeFn_compLpL _ _

/-- The `s`-derivative of an `Lᵖ` jet in the closure of the jets of test sections is the
projection to the second component applied pointwise to it. -/
theorem derivSL_eq_compLpL {p : ℝ≥0∞} [Fact (1 ≤ p)] (x : jetClosure p (testSection F₀ F₁)) :
    derivSL F₀ F₁ p x = ((ContinuousLinearMap.fst ℝ V V).comp
      (ContinuousLinearMap.snd ℝ V (V × V))).compLpL p stripMeasure x :=
  (rfl)

/-- The `t`-derivative of an `Lᵖ` jet in the closure of the jets of test sections is represented
by its third component. -/
theorem coeFn_derivTL {p : ℝ≥0∞} [Fact (1 ≤ p)] (x : jetClosure p (testSection F₀ F₁)) :
    derivTL F₀ F₁ p x =ᵐ[stripMeasure] fun z ↦ ((x : Lp (V × V × V) p stripMeasure) z).2.2 :=
  ContinuousLinearMap.coeFn_compLpL _ _

/-- The `t`-derivative of an `Lᵖ` jet in the closure of the jets of test sections is the
projection to the third component applied pointwise to it. -/
theorem derivTL_eq_compLpL {p : ℝ≥0∞} [Fact (1 ≤ p)] (x : jetClosure p (testSection F₀ F₁)) :
    derivTL F₀ F₁ p x = ((ContinuousLinearMap.snd ℝ V V).comp
      (ContinuousLinearMap.snd ℝ V (V × V))).compLpL p stripMeasure x :=
  (rfl)

/-- The value of an element of `H1` does not depend on the boundary conditions it is considered
with. -/
@[simp]
theorem valueL_inclusion (h₀ : F₀ ≤ F₀') (h₁ : F₁ ≤ F₁') (x : H1 F₀ F₁) :
    valueL F₀' F₁' 2 (Submodule.inclusion (H1_mono h₀ h₁) x) = valueL F₀ F₁ 2 x :=
  (rfl)

/-- The `s`-derivative of an element of `H1` does not depend on the boundary conditions it is
considered with. -/
@[simp]
theorem derivSL_inclusion (h₀ : F₀ ≤ F₀') (h₁ : F₁ ≤ F₁') (x : H1 F₀ F₁) :
    derivSL F₀' F₁' 2 (Submodule.inclusion (H1_mono h₀ h₁) x) = derivSL F₀ F₁ 2 x :=
  (rfl)

/-- The `t`-derivative of an element of `H1` does not depend on the boundary conditions it is
considered with. -/
@[simp]
theorem derivTL_inclusion (h₀ : F₀ ≤ F₀') (h₁ : F₁ ≤ F₁') (x : H1 F₀ F₁) :
    derivTL F₀' F₁' 2 (Submodule.inclusion (H1_mono h₀ h₁) x) = derivTL F₀ F₁ 2 x :=
  (rfl)

/-- The value of the `Lᵖ` jet of a test section is the section. -/
theorem valueL_toJetClosure {p : ℝ≥0∞} [Fact (1 ≤ p)] (ξ : testSection F₀ F₁) :
    valueL F₀ F₁ p (toJetClosure p (testSection F₀ F₁) ξ) =ᵐ[stripMeasure] (ξ : ℝ × ℝ → V) := by
  filter_upwards [coeFn_valueL (toJetClosure p (testSection F₀ F₁) ξ), coeFn_jetLp p ξ]
    with z h₁ h₂
  rw [h₁, coe_toJetClosure, h₂, jet_apply]

/-- The `s`-derivative of the `Lᵖ` jet of a test section is `∂s ξ`. -/
theorem derivSL_toJetClosure {p : ℝ≥0∞} [Fact (1 ≤ p)] (ξ : testSection F₀ F₁) :
    derivSL F₀ F₁ p (toJetClosure p (testSection F₀ F₁) ξ) =ᵐ[stripMeasure]
      fun z ↦ fderiv ℝ (ξ : ℝ × ℝ → V) z (1, 0) := by
  filter_upwards [coeFn_derivSL (toJetClosure p (testSection F₀ F₁) ξ), coeFn_jetLp p ξ]
    with z h₁ h₂
  rw [h₁, coe_toJetClosure, h₂, jet_apply]

/-- The `t`-derivative of the `Lᵖ` jet of a test section is `∂t ξ`. -/
theorem derivTL_toJetClosure {p : ℝ≥0∞} [Fact (1 ≤ p)] (ξ : testSection F₀ F₁) :
    derivTL F₀ F₁ p (toJetClosure p (testSection F₀ F₁) ξ) =ᵐ[stripMeasure]
      fun z ↦ fderiv ℝ (ξ : ℝ × ℝ → V) z (0, 1) := by
  filter_upwards [coeFn_derivTL (toJetClosure p (testSection F₀ F₁) ξ), coeFn_jetLp p ξ]
    with z h₁ h₂
  rw [h₁, coe_toJetClosure, h₂, jet_apply]

/-! ### Elements of `H1` are determined by their values -/

section Value

/-- The open strip `ℝ × (0, 1)`, of full measure in the closed strip. -/
theorem ae_mem_openStrip : ∀ᵐ z ∂stripMeasure, z ∈ (univ : Set ℝ) ×ˢ Ioo (0 : ℝ) 1 := by
  rw [ae_restrict_iff' (MeasurableSet.univ.prod measurableSet_Icc)]
  have h : (volume : Measure (ℝ × ℝ)) ((univ : Set ℝ) ×ˢ ({0, 1} : Set ℝ)) = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    simp [(Set.toFinite ({0, 1} : Set ℝ)).measure_zero]
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h] with z hz hzS
  refine ⟨mem_univ _, lt_of_le_of_ne hzS.2.1 fun h0 ↦ hz ⟨mem_univ _, ?_⟩,
    lt_of_le_of_ne hzS.2.2 fun h1 ↦ hz ⟨mem_univ _, ?_⟩⟩
  · simp [← h0]
  · simp [h1]

/-- An almost-everywhere property on the strip holds almost everywhere on the open strip
`ℝ × (0, 1)` for Lebesgue measure. -/
theorem ae_restrict_openStrip_of_ae_stripMeasure {P : ℝ × ℝ → Prop}
    (h : ∀ᵐ z ∂stripMeasure, P z) :
    ∀ᵐ z ∂(volume : Measure (ℝ × ℝ)).restrict ((univ : Set ℝ) ×ˢ Ioo (0 : ℝ) 1), P z :=
  ae_restrict_of_ae_restrict_of_subset (prod_mono subset_rfl Ioo_subset_Icc_self) h

/-- **Integration by parts on the strip.** Let `φ` be a `C¹` function and `ξ` a `C¹` section
vanishing for `|s|` large, such that `φ ξ` takes the same values on the two boundary lines `t = 0`
and `t = 1`: for instance `φ` vanishes near them, or `φ` and `ξ` have period one in `t`. Then the
integral over the strip of `φ ∂ₑξ + (∂ₑφ) ξ` vanishes in each of the two coordinate directions
`e`. -/
theorem integral_smul_fderiv_add_fderiv_smul_eq_zero {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    {ξ : ℝ × ℝ → V} (hξ : ContDiff ℝ 1 ξ) {R : ℝ} (hR : ∀ s t, R ≤ |s| → ξ (s, t) = 0)
    (hbd : ∀ s, φ (s, 1) • ξ (s, 1) = φ (s, 0) • ξ (s, 0)) {e : ℝ × ℝ}
    (he : e = (1, 0) ∨ e = (0, 1)) :
    ∫ z, (φ z • fderiv ℝ ξ z e + fderiv ℝ φ z e • ξ z) ∂stripMeasure = 0 := by
  set F : ℝ × ℝ → V := fun z ↦ φ z • fderiv ℝ ξ z e + fderiv ℝ φ z e • ξ z
  have hξd := hξ.differentiable one_ne_zero
  have hφd := hφ.differentiable one_ne_zero
  have hFc : Continuous F :=
    ((hφ.continuous.smul ((hξ.continuous_fderiv one_ne_zero).clm_apply continuous_const)).add
      (((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const).smul hξ.continuous))
  have hΦ : ∀ z, HasFDerivAt (fun w ↦ φ w • ξ w)
      (φ z • fderiv ℝ ξ z + (fderiv ℝ φ z).smulRight (ξ z)) z := fun z ↦
    (hφd z).hasFDerivAt.smul (hξd z).hasFDerivAt
  have hF : ∀ z, jet ξ z = 0 → F z = 0 := fun z h ↦ by
    simp only [jet_apply, Prod.mk_eq_zero] at h
    have hd : fderiv ℝ ξ z e = 0 := by
      rcases he with rfl | rfl
      exacts [h.2.1, h.2.2]
    simp [F, hd, h.1]
  rw [integral_strip_eq_setIntegral_of_jet_eq_zero hR hF]
  rcases he with rfl | rfl
  · -- In the direction `s` the boundary terms vanish because `ξ` vanishes at `s = ± R`.
    refine setIntegral_rect_eq_zero_of_hasDerivAt_fst (Φ := fun w ↦ φ w • ξ w) hFc
      (fun s t ↦ ?_) fun t ↦ ?_
    · have := (hΦ (s, t)).comp_hasDerivAt (f := fun x : ℝ ↦ (x, t)) s
        (HasDerivAt.prodMk (hasDerivAt_id' s) (hasDerivAt_const s t))
      simpa [F, Function.comp_def] using this
    · simp [hR R t (le_abs_self R), hR (-R) t (by rw [abs_neg]; exact le_abs_self R)]
  · -- In the direction `t` the boundary terms agree by hypothesis.
    refine setIntegral_rect_eq_zero_of_hasDerivAt_snd (Φ := fun w ↦ φ w • ξ w) hFc
      (fun s t ↦ ?_) hbd
    have := (hΦ (s, t)).comp_hasDerivAt (f := fun x : ℝ ↦ (s, x)) t
      (HasDerivAt.prodMk (hasDerivAt_const t s) (hasDerivAt_id' t))
    simpa [F, Function.comp_def] using this

variable [CompleteSpace V]

/-- **Weak derivative identities pass to the closure of the jets.** Let `S` be a space of sections
with jets in `Lᵖ` of the strip, let `φ` and its partial derivative `∂ₑφ` in a coordinate direction
`e` lie in `L^q` for the Hölder conjugate exponent `q` of `p`, and let `P` be the component of the
jet recording the derivative in the direction `e`. If `∫ φ ∂ₑξ + (∂ₑφ) ξ = 0` over the strip for
every `ξ ∈ S`, then `∫ φ P(x) + ∫ (∂ₑφ) x₁ = 0` for every `x` in the closure `jetClosure p S` of
their `Lᵖ` jets. -/
theorem integral_smul_add_eq_zero_of_mem_jetClosure {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {S : Submodule ℝ (ℝ × ℝ → V)} [HasLpJets p S] {φ : ℝ × ℝ → ℝ} {e : ℝ × ℝ}
    (hφ : MemLp φ p.conjExponent stripMeasure)
    (hφe : MemLp (fun z ↦ fderiv ℝ φ z e) p.conjExponent stripMeasure) {P : V × V × V →L[ℝ] V}
    (hP : ∀ (ξ : ℝ × ℝ → V) z, P (jet ξ z) = fderiv ℝ ξ z e)
    (h : ∀ ξ ∈ S, ∫ z, (φ z • fderiv ℝ ξ z e + fderiv ℝ φ z e • ξ z) ∂stripMeasure = 0)
    {x : Lp (V × V × V) p stripMeasure} (hx : x ∈ jetClosure p S) :
    ∫ z, φ z • P (x z) ∂stripMeasure + ∫ z, fderiv ℝ φ z e • (x z).1 ∂stripMeasure = 0 := by
  -- Pair against `φ` and `∂ₑφ` in the Hölder conjugate exponent `q` of `p`.
  set q := p.conjExponent
  have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  set B : ℝ →L[ℝ] V →L[ℝ] V := ContinuousLinearMap.lsmul ℝ ℝ
  set Λ : Lp (V × V × V) p stripMeasure →L[ℝ] V :=
    (B.lpPairing stripMeasure q p (hφ.toLp φ)).comp (P.compLpL p stripMeasure) +
      (B.lpPairing stripMeasure q p (hφe.toLp _)).comp
        ((ContinuousLinearMap.fst ℝ V (V × V)).compLpL p stripMeasure)
  have hΛ : ∀ f : Lp (V × V × V) p stripMeasure, Λ f =
      ∫ z, φ z • P (f z) ∂stripMeasure + ∫ z, fderiv ℝ φ z e • (f z).1 ∂stripMeasure := by
    intro f
    simp only [Λ, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.lpPairing_eq_integral]
    congr 1 <;> refine integral_congr_ae ?_
    · filter_upwards [hφ.coeFn_toLp, P.coeFn_compLp f] with z h₁ h₂
      simp [B, h₁, h₂]
    · filter_upwards [hφe.coeFn_toLp,
        (ContinuousLinearMap.fst ℝ V (V × V)).coeFn_compLp f] with z h₁ h₂
      simp [B, h₁, h₂]
  -- `Λ` vanishes on the jets of the elements of `S`, hence on their closure.
  have hrange : Set.range (jetLp p S) ⊆ {f | Λ f = 0} := by
    rintro _ ⟨ξ, rfl⟩
    rw [mem_ofPred_eq, hΛ]
    have hj := coeFn_jetLp p ξ
    have hξj : MemLp (jet (ξ : ℝ × ℝ → V)) p stripMeasure := HasLpJets.memLp_jet _ ξ.property
    have hξ1 : MemLp (ξ : ℝ × ℝ → V) p stripMeasure := by simpa only [jet_apply] using hξj.fst
    have hξe : MemLp (fun z ↦ fderiv ℝ (ξ : ℝ × ℝ → V) z e) p stripMeasure :=
      hξj.fderiv_apply_of_jet e
    have e₁ : ∫ z, φ z • P (jetLp p S ξ z) ∂stripMeasure =
        ∫ z, φ z • fderiv ℝ (ξ : ℝ × ℝ → V) z e ∂stripMeasure :=
      integral_congr_ae (hj.mono fun z hz ↦ by simp only [hz, hP])
    have e₂ : ∫ z, fderiv ℝ φ z e • (jetLp p S ξ z).1 ∂stripMeasure =
        ∫ z, fderiv ℝ φ z e • (ξ : ℝ × ℝ → V) z ∂stripMeasure :=
      integral_congr_ae (hj.mono fun z hz ↦ by simp only [hz, jet_apply])
    have hint₁ : Integrable (fun z ↦ φ z • fderiv ℝ (ξ : ℝ × ℝ → V) z e) stripMeasure :=
      memLp_one_iff_integrable.1 (hφ.smul (r := 1) hξe)
    have hint₂ : Integrable (fun z ↦ fderiv ℝ φ z e • (ξ : ℝ × ℝ → V) z) stripMeasure :=
      memLp_one_iff_integrable.1 (hφe.smul (r := 1) hξ1)
    rw [e₁, e₂, ← integral_add hint₁ hint₂]
    exact h ξ ξ.property
  have hker : (jetClosure p S : Set (Lp (V × V × V) p stripMeasure)) ⊆ {f | Λ f = 0} :=
    jetClosure_subset_of_isClosed (isClosed_eq Λ.continuous continuous_const) hrange
  rw [← hΛ]
  exact hker hx

/-- **Weak derivatives on the open strip.** On the open strip `ℝ × (0, 1)`, for `1 ≤ p` and an
`Lᵖ` jet `x = (ξ, ξ_s, ξ_t)` in the closure of the jets of test sections, the derivative component
`P x` in the coordinate direction `e` is the weak derivative of the value `ξ` in the direction
`e`. -/
theorem hasWeakLineDerivOn_of_mem_jetClosure {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {x : Lp (V × V × V) p stripMeasure} (hx : x ∈ jetClosure p (testSection F₀ F₁))
    {e : ℝ × ℝ} (he : e = (1, 0) ∨ e = (0, 1)) {P : V × V × V →L[ℝ] V}
    (hP : ∀ (ξ : ℝ × ℝ → V) z, P (jet ξ z) = fderiv ℝ ξ z e) :
    HasWeakLineDerivOn stripMeasure ⟨univ ×ˢ Ioo 0 1, isOpen_univ.prod isOpen_Ioo⟩
      (fun z ↦ (x z).1) (fun z ↦ P (x z)) e := by
  have hloc : ∀ Q : V × V × V →L[ℝ] V, LocallyIntegrableOn (fun z ↦ Q (x z))
      (univ ×ˢ Ioo 0 1) stripMeasure := fun Q ↦
    (((memLp_congr_ae (Q.coeFn_compLpL x)).1 (Lp.memLp _)).locallyIntegrable
      Fact.out).locallyIntegrableOn _
  refine hasWeakLineDerivOn_iff_testFunction.2
    ⟨inferInstance, hloc (ContinuousLinearMap.fst ℝ V (V × V)), hloc P, fun φ ↦ ?_⟩
  have hl : ∀ z, lineDeriv ℝ (φ : ℝ × ℝ → ℝ) z e = fderiv ℝ φ z e := fun z ↦
    ((φ.contDiff.differentiable (by simp)) z).lineDeriv_eq_fderiv
  simp_rw [hl]
  refine eq_neg_of_add_eq_zero_left ?_
  rw [add_comm]
  -- `φ` and its derivatives are continuous with compact support, so they lie in every `Lᵖ`.
  have hφ : ContDiff ℝ 1 (φ : ℝ × ℝ → ℝ) := φ.contDiff.of_le (by simp)
  refine integral_smul_add_eq_zero_of_mem_jetClosure
    (hφ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport)
    (((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const).memLp_of_hasCompactSupport
      (φ.hasCompactSupport.fderiv_apply (𝕜 := ℝ) e)) hP (fun ξ hξ ↦ ?_) hx
  -- The boundary terms vanish because `φ` is supported in the open strip.
  obtain ⟨hξ2, -, -, R, hR⟩ := mem_testSection_iff.1 hξ
  refine integral_smul_fderiv_add_fderiv_smul_eq_zero hφ (hξ2.of_le one_le_two) hR (fun s ↦ ?_) he
  have h₀ : (φ : ℝ × ℝ → ℝ) (s, 0) = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦ (φ.tsupport_subset h).2.1.false
  have h₁ : (φ : ℝ × ℝ → ℝ) (s, 1) = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦ (φ.tsupport_subset h).2.2.false
  simp [h₀, h₁]

/-- **The weak `s`-derivative on the open strip.** On the open strip `ℝ × (0, 1)`, for `1 ≤ p` and
an `Lᵖ` jet `x = (ξ, ξ_s, ξ_t)` in the closure of the jets of test sections, `ξ_s` is the weak
derivative of `ξ` in the direction `(1, 0)`. -/
theorem hasWeakLineDerivOn_snd_fst_of_mem_jetClosure {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {x : Lp (V × V × V) p stripMeasure} (hx : x ∈ jetClosure p (testSection F₀ F₁)) :
    HasWeakLineDerivOn stripMeasure ⟨univ ×ˢ Ioo 0 1, isOpen_univ.prod isOpen_Ioo⟩
      (fun z ↦ (x z).1) (fun z ↦ (x z).2.1) (1, 0) :=
  hasWeakLineDerivOn_of_mem_jetClosure hx (Or.inl rfl)
    (P := (ContinuousLinearMap.fst ℝ V V).comp (ContinuousLinearMap.snd ℝ V (V × V)))
    fun _ _ ↦ by simp [jet_apply]

/-- **The weak `t`-derivative on the open strip.** On the open strip `ℝ × (0, 1)`, for `1 ≤ p` and
an `Lᵖ` jet `x = (ξ, ξ_s, ξ_t)` in the closure of the jets of test sections, `ξ_t` is the weak
derivative of `ξ` in the direction `(0, 1)`. -/
theorem hasWeakLineDerivOn_snd_snd_of_mem_jetClosure {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {x : Lp (V × V × V) p stripMeasure} (hx : x ∈ jetClosure p (testSection F₀ F₁)) :
    HasWeakLineDerivOn stripMeasure ⟨univ ×ˢ Ioo 0 1, isOpen_univ.prod isOpen_Ioo⟩
      (fun z ↦ (x z).1) (fun z ↦ (x z).2.2) (0, 1) :=
  hasWeakLineDerivOn_of_mem_jetClosure hx (Or.inr rfl)
    (P := (ContinuousLinearMap.snd ℝ V V).comp (ContinuousLinearMap.snd ℝ V (V × V)))
    fun _ _ ↦ by simp [jet_apply]

/-- On the open strip `ℝ × (0, 1)`, the `s`-derivative of an element of `H1` is the weak
derivative of its value in the direction `(1, 0)`. -/
theorem hasWeakLineDerivOn_derivSL (x : H1 F₀ F₁) :
    HasWeakLineDerivOn stripMeasure ⟨univ ×ˢ Ioo 0 1, isOpen_univ.prod isOpen_Ioo⟩
      (valueL F₀ F₁ 2 x) (derivSL F₀ F₁ 2 x) (1, 0) :=
  ((hasWeakLineDerivOn_snd_fst_of_mem_jetClosure x.property).congr_ae
      (ae_restrict_of_ae (coeFn_valueL x).symm)).congr_ae_deriv
    (ae_restrict_of_ae (coeFn_derivSL x).symm)

/-- On the open strip `ℝ × (0, 1)`, the `t`-derivative of an element of `H1` is the weak
derivative of its value in the direction `(0, 1)`. -/
theorem hasWeakLineDerivOn_derivTL (x : H1 F₀ F₁) :
    HasWeakLineDerivOn stripMeasure ⟨univ ×ˢ Ioo 0 1, isOpen_univ.prod isOpen_Ioo⟩
      (valueL F₀ F₁ 2 x) (derivTL F₀ F₁ 2 x) (0, 1) :=
  ((hasWeakLineDerivOn_snd_snd_of_mem_jetClosure x.property).congr_ae
      (ae_restrict_of_ae (coeFn_valueL x).symm)).congr_ae_deriv
    (ae_restrict_of_ae (coeFn_derivTL x).symm)

/-- **An element of `W^{1,p}` is determined by its value.** For `1 ≤ p`, the value map
`(ξ, ξ_s, ξ_t) ↦ ξ` is injective on the closure of the `Lᵖ` jets of test sections, `H1` for
`p = 2`: if the value of an element vanishes, so do its derivatives, as they are its weak
derivatives. Thus these spaces are spaces of sections of the strip. -/
theorem valueL_injective {p : ℝ≥0∞} [Fact (1 ≤ p)] : Function.Injective (valueL F₀ F₁ p) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  set y : Lp (V × V × V) p stripMeasure := x.val
  have hv : ∀ᵐ z ∂stripMeasure, (y z).1 = 0 := by
    have h0 : valueL F₀ F₁ p x =ᵐ[stripMeasure] 0 := by
      rw [hx]
      exact Lp.coeFn_zero V p stripMeasure
    filter_upwards [coeFn_valueL x, h0] with z h₁ h₂
    rw [← h₁, h₂, Pi.zero_apply]
  have hΩ : stripMeasure.restrict ((univ : Set ℝ) ×ˢ Ioo (0 : ℝ) 1) = stripMeasure :=
    Measure.restrict_eq_self_of_ae_mem ae_mem_openStrip
  -- Each derivative vanishes almost everywhere, as the weak derivative of `0`.
  have hderiv : ∀ {D : ℝ × ℝ → V} {e : ℝ × ℝ},
      HasWeakLineDerivOn stripMeasure ⟨univ ×ˢ Ioo 0 1, isOpen_univ.prod isOpen_Ioo⟩
        (fun z ↦ (y z).1) D e → ∀ᵐ z ∂stripMeasure, D z = 0 := fun h ↦ by
    have h' := h.ae_eq_zero_of_isOpen isOpen_univ (ae_restrict_of_ae (hv.mono fun z hz _ ↦ hz))
    simp only [TopologicalSpace.Opens.coe_mk, hΩ] at h'
    exact h'.mono fun z hz ↦ hz (mem_univ z)
  have hs := hderiv (hasWeakLineDerivOn_snd_fst_of_mem_jetClosure x.property)
  have ht := hderiv (hasWeakLineDerivOn_snd_snd_of_mem_jetClosure x.property)
  refine Subtype.ext ((Lp.eq_zero_iff_ae_eq_zero).2 ?_)
  filter_upwards [hv, hs, ht] with z h₁ h₂ h₃
  exact Prod.ext h₁ (Prod.ext h₂ h₃)

end Value

/-! ### Translation in the `s` direction -/

section Translate

/-- The translate `z ↦ ξ (z + (a, 0))` of a test section is a test section. -/
theorem comp_add_mem_testSection (hξ : ξ ∈ testSection F₀ F₁) (a : ℝ) :
    (fun z ↦ ξ (z + (a, 0))) ∈ testSection F₀ F₁ := by
  obtain ⟨h2, h0, h1, R, hR⟩ := mem_testSection_iff.1 hξ
  refine ⟨h2.comp (contDiff_id.add contDiff_const), fun s ↦ by simpa using h0 (s + a),
    fun s ↦ by simpa using h1 (s + a), R + |a|, fun s t hs ↦ ?_⟩
  have h := abs_add_le (s + a) (-a)
  rw [add_neg_cancel_right, abs_neg] at h
  simpa using hR (s + a) t (by linarith)

/-- The test sections are invariant under translation in the `s` direction, so translation by
`a`, `TauCeti.StripSobolev.translate 2 (testSection F₀ F₁) a`, is a linear isometric equivalence of
`H1 F₀ F₁`. -/
instance : IsTranslationInvariant (testSection F₀ F₁) :=
  ⟨fun _ hξ a ↦ comp_add_mem_testSection hξ a⟩

/-- Translation by `0` is the identity. -/
@[simp]
theorem translate_zero (x : H1 F₀ F₁) : translate 2 (testSection F₀ F₁) 0 x = x :=
  Subtype.ext <| by rw [coe_translate, translateLp_zero]

/-- Translations compose by adding the translation lengths. -/
@[simp]
theorem translate_translate (a b : ℝ) (x : H1 F₀ F₁) :
    translate 2 (testSection F₀ F₁) a (translate 2 (testSection F₀ F₁) b x) =
      translate 2 (testSection F₀ F₁) (a + b) x :=
  Subtype.ext <| by rw [coe_translate, coe_translate, coe_translate, translateLp_translateLp]

end Translate

/-! ### Boundary traces -/

/-- The restriction of a test section to a horizontal line `ℝ × {t}` is in `Lᵖ` for every
`p`. -/
theorem memLp_slice (hξ : ξ ∈ testSection F₀ F₁) (t : ℝ) {p : ℝ≥0∞} :
    MemLp (fun s ↦ ξ (s, t)) p volume := by
  obtain ⟨h2, -, -, R, hR⟩ := mem_testSection_iff.1 hξ
  refine (h2.continuous.comp (continuous_id.prodMk continuous_const)).memLp_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_Icc (a := -R) (b := R)) fun s hs ↦ hR s t ?_)
  rw [mem_Icc, ← abs_le, not_le] at hs
  exact hs.le

variable (F₀ F₁) in
/-- The boundary values `(ξ (·, 0), ξ (·, 1))` of a test section, in `L²(ℝ, V) × L²(ℝ, V)`. -/
def traceₗ : testSection F₀ F₁ →ₗ[ℝ] Lp V 2 (volume : Measure ℝ) × Lp V 2 (volume : Measure ℝ)
    where
  toFun ξ := ((memLp_slice ξ.property 0).toLp _, (memLp_slice ξ.property 1).toLp _)
  map_add' ξ η := by
    refine Prod.ext ?_ ?_ <;>
    · simp only [Submodule.coe_add, Prod.fst_add, Prod.snd_add, ← MemLp.toLp_add]
      exact MemLp.toLp_congr _ _ (Eventually.of_forall fun s ↦ rfl)
  map_smul' c ξ := by
    refine Prod.ext ?_ ?_ <;>
    · simp only [SetLike.val_smul, RingHom.id_apply, Prod.smul_fst, Prod.smul_snd,
        ← MemLp.toLp_const_smul]
      exact MemLp.toLp_congr _ _ (Eventually.of_forall fun s ↦ rfl)

/-- The boundary values of a test section are the classes of its restrictions to the boundary
lines `ℝ × {0}` and `ℝ × {1}`. -/
theorem traceₗ_apply (ξ : testSection F₀ F₁) :
    traceₗ F₀ F₁ ξ = ((memLp_slice ξ.property 0).toLp _, (memLp_slice ξ.property 1).toLp _) :=
  (rfl)

/-- The boundary values of a test section do not depend on the boundary conditions it is
considered with. -/
@[simp]
theorem traceₗ_inclusion (h₀ : F₀ ≤ F₀') (h₁ : F₁ ≤ F₁') (ξ : testSection F₀ F₁) :
    traceₗ F₀' F₁' (Submodule.inclusion (testSection_mono h₀ h₁) ξ) = traceₗ F₀ F₁ ξ :=
  (rfl)

/-- The first boundary value of a test section is represented by `s ↦ ξ (s, 0)`. -/
theorem coeFn_traceₗ_fst (ξ : testSection F₀ F₁) :
    (traceₗ F₀ F₁ ξ).1 =ᵐ[volume] fun s ↦ (ξ : ℝ × ℝ → V) (s, 0) :=
  MemLp.coeFn_toLp (memLp_slice ξ.property 0)

/-- The second boundary value of a test section is represented by `s ↦ ξ (s, 1)`. -/
theorem coeFn_traceₗ_snd (ξ : testSection F₀ F₁) :
    (traceₗ F₀ F₁ ξ).2 =ᵐ[volume] fun s ↦ (ξ : ℝ × ℝ → V) (s, 1) :=
  MemLp.coeFn_toLp (memLp_slice ξ.property 1)

end NormedSpace

section Trace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {F₀ F₁ F₀' F₁' : Submodule ℝ V} {ξ : ℝ × ℝ → V}

/-- **The trace estimate on a segment.** For a `C¹` map `ξ` and every `s`, the values of `ξ` at
the two ends of the segment `{s} × [0, 1]` are controlled by the jet of `ξ` along the segment:
`‖ξ (s, 0)‖² + ‖ξ (s, 1)‖² ≤ 4 ∫₀¹ ‖jet ξ (s, t)‖² dt`. -/
theorem norm_sq_add_norm_sq_le_integral_jet (hξ : ContDiff ℝ 1 ξ) (s : ℝ) :
    ‖ξ (s, 0)‖ ^ 2 + ‖ξ (s, 1)‖ ^ 2 ≤ ∫ t in Icc (0 : ℝ) 1, 4 * ‖jet ξ (s, t)‖ ^ 2 := by
  have hderiv : ∀ t, deriv (fun t ↦ ξ (s, t)) t = fderiv ℝ ξ (s, t) (0, 1) := fun t ↦
    (hasDerivAt_slice_right ((hξ.differentiable one_ne_zero) (s, t))).deriv
  have h := norm_sq_add_norm_sq_le_integral_norm_sq_add_norm_deriv_sq
    (g := fun t ↦ ξ (s, t)) (hξ.comp (contDiff_const.prodMk contDiff_id)).contDiffOn
    zero_lt_one
  simp only [hderiv] at h
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc] at h
  have := hξ.continuous_fderiv one_ne_zero
  have := continuous_jet hξ
  have := hξ.continuous
  refine h.trans (setIntegral_mono_on ?_ ?_ measurableSet_Icc fun t _ ↦ ?_)
  · exact Continuous.integrableOn_Icc (by fun_prop)
  · exact Continuous.integrableOn_Icc (by fun_prop)
  · nlinarith [norm_nonneg (ξ (s, t)), norm_nonneg (fderiv ℝ ξ (s, t) (0, 1)),
      norm_le_norm_jet ξ (s, t), norm_fderiv_zero_one_le_norm_jet ξ (s, t)]

/-- **The trace estimate on the strip.** The boundary values of a test section are bounded in
`L²` by twice its `W^{1,2}` norm. -/
theorem norm_traceₗ_le (ξ : testSection F₀ F₁) :
    ‖traceₗ F₀ F₁ ξ‖ ≤ 2 * ‖jetH1 F₀ F₁ ξ‖ := by
  have hj := memLp_jet ξ.property 2
  have h0 := memLp_slice ξ.property 0 (p := 2)
  have h1 := memLp_slice ξ.property 1 (p := 2)
  have hμ := stripMeasure_eq_prod
  have hint : Integrable (fun z ↦ 4 * ‖jet (ξ : ℝ × ℝ → V) z‖ ^ 2) stripMeasure :=
    (hj.integrable_norm_pow two_ne_zero).const_mul 4
  -- Integrate the trace estimate on the segments `{s} × [0, 1]` over `s`.
  have hsq : ‖h0.toLp _‖ ^ 2 + ‖h1.toLp _‖ ^ 2 ≤ 4 * ‖jetH1 F₀ F₁ ξ‖ ^ 2 := by
    rw [h0.norm_toLp_sq, h1.norm_toLp_sq, ← Submodule.norm_coe, coe_toJetClosure, jetLp_apply 2,
      hj.norm_toLp_sq, ← integral_add (h0.integrable_norm_pow two_ne_zero)
        (h1.integrable_norm_pow two_ne_zero), ← integral_const_mul]
    rw [hμ] at hint ⊢
    rw [integral_prod _ hint]
    exact integral_mono ((h0.integrable_norm_pow two_ne_zero).add
      (h1.integrable_norm_pow two_ne_zero)) hint.integral_prod_left
      fun s ↦ norm_sq_add_norm_sq_le_integral_jet (contDiff_one_of_mem_testSection ξ.property) s
  have hle : ∀ a : ℝ, 0 ≤ a → a ^ 2 ≤ 4 * ‖jetH1 F₀ F₁ ξ‖ ^ 2 → a ≤ 2 * ‖jetH1 F₀ F₁ ξ‖ :=
    fun a ha h ↦ (pow_le_pow_iff_left₀ ha (by positivity) two_ne_zero).1 (by nlinarith)
  rw [traceₗ_apply, Prod.norm_def]
  exact max_le (hle _ (norm_nonneg _) (by nlinarith [sq_nonneg ‖h1.toLp _‖]))
    (hle _ (norm_nonneg _) (by nlinarith [sq_nonneg ‖h0.toLp _‖]))

variable [CompleteSpace V]

variable (F₀ F₁) in
/-- The **trace** of an element of `H1`: the continuous extension of the boundary values
`(ξ (·, 0), ξ (·, 1))` of test sections to `H1 F₀ F₁ → L²(ℝ, V) × L²(ℝ, V)`. -/
def traceL : H1 F₀ F₁ →L[ℝ] Lp V 2 (volume : Measure ℝ) × Lp V 2 (volume : Measure ℝ) :=
  (traceₗ F₀ F₁).extendOfNorm (jetH1 F₀ F₁)

/-- The trace of the jet of a test section is its boundary values. -/
@[simp]
theorem traceL_jetH1 (ξ : testSection F₀ F₁) : traceL F₀ F₁ (jetH1 F₀ F₁ ξ) = traceₗ F₀ F₁ ξ :=
  LinearMap.extendOfNorm_eq (f := traceₗ F₀ F₁) (e := jetH1 F₀ F₁) (denseRange_toJetClosure 2 _)
    ⟨2, norm_traceₗ_le⟩ ξ

/-- The trace is bounded by twice the `W^{1,2}` norm. -/
theorem norm_traceL_le (x : H1 F₀ F₁) : ‖traceL F₀ F₁ x‖ ≤ 2 * ‖x‖ :=
  LinearMap.norm_extendOfNorm_apply_le (f := traceₗ F₀ F₁) (e := jetH1 F₀ F₁)
    (denseRange_toJetClosure 2 _) 2 norm_traceₗ_le x

/-- **Boundary condition at `t = 0`.** If `F₀` is closed, the trace on `ℝ × {0}` of every
element of `H1 F₀ F₁` takes values in `F₀` almost everywhere. -/
theorem ae_traceL_fst_mem (hF₀ : IsClosed (F₀ : Set V)) (x : H1 F₀ F₁) :
    ∀ᵐ s, (traceL F₀ F₁ x).1 s ∈ F₀ := by
  refine jetClosure_induction (P := fun x ↦ ∀ᵐ s, (traceL F₀ F₁ x).1 s ∈ F₀)
    ((Lp.isClosed_setOf_ae_mem hF₀).preimage (continuous_fst.comp (traceL F₀ F₁).continuous))
    (fun ξ ↦ ?_) x
  rw [traceL_jetH1]
  filter_upwards [coeFn_traceₗ_fst ξ] with s hs
  rw [hs]
  exact (mem_testSection_iff.1 ξ.property).2.1 s

/-- **Boundary condition at `t = 1`.** If `F₁` is closed, the trace on `ℝ × {1}` of every
element of `H1 F₀ F₁` takes values in `F₁` almost everywhere. -/
theorem ae_traceL_snd_mem (hF₁ : IsClosed (F₁ : Set V)) (x : H1 F₀ F₁) :
    ∀ᵐ s, (traceL F₀ F₁ x).2 s ∈ F₁ := by
  refine jetClosure_induction (P := fun x ↦ ∀ᵐ s, (traceL F₀ F₁ x).2 s ∈ F₁)
    ((Lp.isClosed_setOf_ae_mem hF₁).preimage (continuous_snd.comp (traceL F₀ F₁).continuous))
    (fun ξ ↦ ?_) x
  rw [traceL_jetH1]
  filter_upwards [coeFn_traceₗ_snd ξ] with s hs
  rw [hs]
  exact (mem_testSection_iff.1 ξ.property).2.2.1 s

/-- The trace of an element of `H1` does not depend on the boundary conditions it is considered
with. -/
@[simp]
theorem traceL_inclusion (h₀ : F₀ ≤ F₀') (h₁ : F₁ ≤ F₁') (x : H1 F₀ F₁) :
    traceL F₀' F₁' (Submodule.inclusion (H1_mono h₀ h₁) x) = traceL F₀ F₁ x := by
  refine jetClosure_induction
    (P := fun x ↦ traceL F₀' F₁' (Submodule.inclusion (H1_mono h₀ h₁) x) = traceL F₀ F₁ x)
    (isClosed_eq ((traceL F₀' F₁').continuous.comp (continuous_subtypeVal.subtype_mk _))
      (traceL F₀ F₁).continuous) (fun ξ ↦ ?_) x
  rw [inclusion_jetH1 h₀ h₁, traceL_jetH1, traceL_jetH1, traceₗ_inclusion h₀ h₁]

/-- **The boundary conditions are faithful.** If `F₀` and `F₁` are closed, the jet of a `C²`
section vanishing for `|s|` large lies in `H1 F₀ F₁` exactly when the boundary values of the
section lie in `F₀` and `F₁`, that is, when it is a test section for these boundary
conditions. -/
theorem jetLp_mem_H1_iff (hF₀ : IsClosed (F₀ : Set V)) (hF₁ : IsClosed (F₁ : Set V))
    (ξ : testSection (⊤ : Submodule ℝ V) ⊤) :
    jetLp 2 (testSection ⊤ ⊤) ξ ∈ H1 F₀ F₁ ↔ (ξ : ℝ × ℝ → V) ∈ testSection F₀ F₁ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  swap
  · have := jetLp_mem_jetClosure (p := 2) (S := testSection F₀ F₁) ⟨ξ, h⟩
    rwa [← jetLp_inclusion (testSection_mono le_top le_top)] at this
  have htr : traceL F₀ F₁ ⟨_, h⟩ = traceₗ ⊤ ⊤ ξ := by
    rw [← traceL_inclusion le_top le_top, ← traceL_jetH1]
    exact congrArg _ (Subtype.ext (by rw [Submodule.coe_inclusion, coe_toJetClosure]))
  obtain ⟨hξ, -, -, hR⟩ := mem_testSection_iff.1 ξ.property
  have hall {F : Submodule ℝ V} (hF : IsClosed (F : Set V)) (t : ℝ)
      (h : ∀ᵐ s, (ξ : ℝ × ℝ → V) (s, t) ∈ F) (s : ℝ) : (ξ : ℝ × ℝ → V) (s, t) ∈ F :=
    Set.eq_univ_iff_forall.1 ((hF.preimage (hξ.continuous.comp
      (continuous_id.prodMk continuous_const))).dense_iff.1 (Measure.dense_of_ae h)) s
  refine mem_testSection_iff.2 ⟨hξ, hall hF₀ 0 ?_, hall hF₁ 1 ?_, hR⟩
  · filter_upwards [ae_traceL_fst_mem hF₀ ⟨_, h⟩, coeFn_traceₗ_fst ξ] with s h₁ h₂
    rwa [htr, h₂] at h₁
  · filter_upwards [ae_traceL_snd_mem hF₁ ⟨_, h⟩, coeFn_traceₗ_snd ξ] with s h₁ h₂
    rwa [htr, h₂] at h₁

end Trace

/-! ### Green's formulas -/

section Green

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {F₀ F₁ : Submodule ℝ V} {ξ η : ℝ × ℝ → V}

open scoped InnerProductSpace

/-- The fundamental theorem of calculus on a segment `{s} × [0, 1]` for the inner product of two
`C¹` maps. -/
theorem integral_inner_fderiv_add_inner_fderiv (hξ : ContDiff ℝ 1 ξ) (hη : ContDiff ℝ 1 η)
    (s : ℝ) :
    ∫ t in Icc (0 : ℝ) 1, (⟪fderiv ℝ ξ (s, t) (0, 1), η (s, t)⟫_ℝ +
        ⟪ξ (s, t), fderiv ℝ η (s, t) (0, 1)⟫_ℝ) =
      ⟪ξ (s, 1), η (s, 1)⟫_ℝ - ⟪ξ (s, 0), η (s, 0)⟫_ℝ := by
  have hd : ∀ t, HasDerivAt (fun t ↦ ⟪ξ (s, t), η (s, t)⟫_ℝ)
      (⟪fderiv ℝ ξ (s, t) (0, 1), η (s, t)⟫_ℝ + ⟪ξ (s, t), fderiv ℝ η (s, t) (0, 1)⟫_ℝ) t :=
    fun t ↦ by
      rw [add_comm]
      exact (hasDerivAt_slice_right (hξ.differentiable one_ne_zero (s, t))).inner ℝ
        (hasDerivAt_slice_right (hη.differentiable one_ne_zero (s, t)))
  have := hξ.continuous_fderiv one_ne_zero
  have := hη.continuous_fderiv one_ne_zero
  have := hξ.continuous
  have := hη.continuous
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t)
    (Continuous.intervalIntegrable (by fun_prop) _ _)

/-- The integral over a line `ℝ × {t}` of the `s`-derivative of the inner product of two `C¹`
maps, one of which vanishes for `|s|` large, is zero. -/
theorem integral_inner_fderiv_add_inner_fderiv_eq_zero (hξ : ContDiff ℝ 1 ξ)
    (hη : ContDiff ℝ 1 η) {R : ℝ} (hR : ∀ s t, R ≤ |s| → ξ (s, t) = 0) (t : ℝ) :
    ∫ s, (⟪fderiv ℝ ξ (s, t) (1, 0), η (s, t)⟫_ℝ + ⟪ξ (s, t), fderiv ℝ η (s, t) (1, 0)⟫_ℝ) =
      0 := by
  have hd : ∀ s, HasDerivAt (fun s ↦ ⟪ξ (s, t), η (s, t)⟫_ℝ)
      (⟪fderiv ℝ ξ (s, t) (1, 0), η (s, t)⟫_ℝ + ⟪ξ (s, t), fderiv ℝ η (s, t) (1, 0)⟫_ℝ) s :=
    fun s ↦ by
      rw [add_comm]
      exact (hasDerivAt_slice_left (hξ.differentiable one_ne_zero (s, t))).inner ℝ
        (hasDerivAt_slice_left (hη.differentiable one_ne_zero (s, t)))
  -- Outside `[-R, R]` the section `ξ` and its `s`-derivative vanish.
  have hK : ∀ s, s ∉ Icc (-R) R → ξ (s, t) = 0 ∧ fderiv ℝ ξ (s, t) (1, 0) = 0 := by
    intro s hs
    rw [mem_Icc, ← abs_le, not_le] at hs
    have h := jet_eq_zero_of_lt_abs hR (z := (s, t)) hs
    rw [jet_apply] at h
    exact ⟨congrArg Prod.fst h, congrArg (Prod.fst ∘ Prod.snd) h⟩
  have := hξ.continuous_fderiv one_ne_zero
  have := hη.continuous_fderiv one_ne_zero
  have := hξ.continuous
  have := hη.continuous
  refine integral_eq_zero_of_hasDerivAt_of_integrable hd ?_ ?_
  · refine Continuous.integrable_of_hasCompactSupport (by fun_prop)
      (HasCompactSupport.intro (isCompact_Icc (a := -R) (b := R)) fun s hs ↦ ?_)
    obtain ⟨h₁, h₂⟩ := hK s hs
    simp [h₁, h₂]
  · refine Continuous.integrable_of_hasCompactSupport (by fun_prop)
      (HasCompactSupport.intro (isCompact_Icc (a := -R) (b := R)) fun s hs ↦ ?_)
    simp [(hK s hs).1]

/-- For test sections `ξ`, `η` and an operator `D` on `H1` acting on jets as the derivative in a
direction `v`, `⟪D ξ, η⟫ + ⟪ξ, D η⟫` in `L²` is the integral over the strip of the integrable
function `⟪∂_v ξ, η⟫ + ⟪ξ, ∂_v η⟫`. -/
private theorem inner_add_inner_jetH1_eq_integral {D : H1 F₀ F₁ →L[ℝ] Lp V 2 stripMeasure}
    {v : ℝ × ℝ} (hD : ∀ ξ : testSection F₀ F₁,
      D (jetH1 F₀ F₁ ξ) =ᵐ[stripMeasure] fun z ↦ fderiv ℝ (ξ : ℝ × ℝ → V) z v)
    (ξ η : testSection F₀ F₁) :
    Integrable (fun z ↦ ⟪fderiv ℝ (ξ : ℝ × ℝ → V) z v, (η : ℝ × ℝ → V) z⟫_ℝ +
        ⟪(ξ : ℝ × ℝ → V) z, fderiv ℝ (η : ℝ × ℝ → V) z v⟫_ℝ) stripMeasure ∧
      ⟪D (jetH1 F₀ F₁ ξ), valueL F₀ F₁ 2 (jetH1 F₀ F₁ η)⟫_ℝ +
          ⟪valueL F₀ F₁ 2 (jetH1 F₀ F₁ ξ), D (jetH1 F₀ F₁ η)⟫_ℝ =
        ∫ z, (⟪fderiv ℝ (ξ : ℝ × ℝ → V) z v, (η : ℝ × ℝ → V) z⟫_ℝ +
          ⟪(ξ : ℝ × ℝ → V) z, fderiv ℝ (η : ℝ × ℝ → V) z v⟫_ℝ) ∂stripMeasure := by
  have hae : (fun z ↦ ⟪D (jetH1 F₀ F₁ ξ) z, valueL F₀ F₁ 2 (jetH1 F₀ F₁ η) z⟫_ℝ +
      ⟪valueL F₀ F₁ 2 (jetH1 F₀ F₁ ξ) z, D (jetH1 F₀ F₁ η) z⟫_ℝ) =ᵐ[stripMeasure]
        fun z ↦ ⟪fderiv ℝ (ξ : ℝ × ℝ → V) z v, (η : ℝ × ℝ → V) z⟫_ℝ +
          ⟪(ξ : ℝ × ℝ → V) z, fderiv ℝ (η : ℝ × ℝ → V) z v⟫_ℝ := by
    filter_upwards [hD ξ, valueL_toJetClosure (p := 2) η, valueL_toJetClosure (p := 2) ξ, hD η]
      with z h₁ h₂ h₃ h₄
    rw [h₁, h₂, h₃, h₄]
  refine ⟨((L2.integrable_inner (𝕜 := ℝ) _ _).add (L2.integrable_inner _ _)).congr hae, ?_⟩
  rw [L2.inner_def, L2.inner_def, ← integral_add (L2.integrable_inner _ _)
    (L2.integrable_inner _ _), integral_congr_ae hae]

/-- Green's formula in the `s` direction for test sections. -/
private theorem inner_derivSL_add_inner_derivSL_jetH1 (ξ η : testSection F₀ F₁) :
    ⟪derivSL F₀ F₁ 2 (jetH1 F₀ F₁ ξ), valueL F₀ F₁ 2 (jetH1 F₀ F₁ η)⟫_ℝ +
        ⟪valueL F₀ F₁ 2 (jetH1 F₀ F₁ ξ), derivSL F₀ F₁ 2 (jetH1 F₀ F₁ η)⟫_ℝ = 0 := by
  obtain ⟨hint, heq⟩ := inner_add_inner_jetH1_eq_integral (derivSL_toJetClosure (p := 2)) ξ η
  rw [heq]
  -- Integrate over each line `ℝ × {t}` first.
  rw [stripMeasure_eq_prod] at hint ⊢
  rw [integral_prod_symm _ hint]
  obtain ⟨-, -, -, R, hR⟩ := mem_testSection_iff.1 ξ.property
  refine (integral_congr_ae (Eventually.of_forall fun t ↦ ?_)).trans (integral_zero _ ℝ)
  exact integral_inner_fderiv_add_inner_fderiv_eq_zero (contDiff_one_of_mem_testSection ξ.property)
    (contDiff_one_of_mem_testSection η.property) hR t

/-- **Green's formula in the `s` direction.** For `x`, `y ∈ H1 F₀ F₁`,
`⟪∂s x, y⟫ + ⟪x, ∂s y⟫ = 0` in `L²`: the strip has no boundary in the `s` direction. -/
theorem inner_derivSL_add_inner_derivSL (x y : H1 F₀ F₁) :
    ⟪derivSL F₀ F₁ 2 x, valueL F₀ F₁ 2 y⟫_ℝ + ⟪valueL F₀ F₁ 2 x, derivSL F₀ F₁ 2 y⟫_ℝ = 0 := by
  induction x, y using jetClosure_induction₂ with
  | hP => exact isClosed_eq (by fun_prop) (by fun_prop)
  | h ξ η => exact inner_derivSL_add_inner_derivSL_jetH1 ξ η

variable [CompleteSpace V]

/-- Green's formula in the `t` direction for test sections. -/
private theorem inner_derivTL_add_inner_derivTL_jetH1 (ξ η : testSection F₀ F₁) :
    ⟪derivTL F₀ F₁ 2 (jetH1 F₀ F₁ ξ), valueL F₀ F₁ 2 (jetH1 F₀ F₁ η)⟫_ℝ +
        ⟪valueL F₀ F₁ 2 (jetH1 F₀ F₁ ξ), derivTL F₀ F₁ 2 (jetH1 F₀ F₁ η)⟫_ℝ =
      ⟪(traceL F₀ F₁ (jetH1 F₀ F₁ ξ)).2, (traceL F₀ F₁ (jetH1 F₀ F₁ η)).2⟫_ℝ -
        ⟪(traceL F₀ F₁ (jetH1 F₀ F₁ ξ)).1, (traceL F₀ F₁ (jetH1 F₀ F₁ η)).1⟫_ℝ := by
  obtain ⟨hint, heq⟩ := inner_add_inner_jetH1_eq_integral (derivTL_toJetClosure (p := 2)) ξ η
  rw [heq, L2.inner_def, L2.inner_def,
    ← integral_sub (L2.integrable_inner _ _) (L2.integrable_inner _ _), traceL_jetH1,
    traceL_jetH1]
  -- Integrate the fundamental theorem of calculus on the segments `{s} × [0, 1]` over `s`.
  rw [stripMeasure_eq_prod] at hint ⊢
  rw [integral_prod _ hint]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_traceₗ_fst ξ, coeFn_traceₗ_snd ξ, coeFn_traceₗ_fst η,
    coeFn_traceₗ_snd η] with s h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄]
  exact integral_inner_fderiv_add_inner_fderiv (contDiff_one_of_mem_testSection ξ.property)
    (contDiff_one_of_mem_testSection η.property) s

/-- **Green's formula in the `t` direction.** For `x`, `y ∈ H1 F₀ F₁`,
`⟪∂t x, y⟫ + ⟪x, ∂t y⟫ = ⟪x(·, 1), y(·, 1)⟫ - ⟪x(·, 0), y(·, 0)⟫` in `L²`, the boundary values
being the traces. This is the boundary term in the formal adjoint of `∂s + J ∂t`. -/
theorem inner_derivTL_add_inner_derivTL (x y : H1 F₀ F₁) :
    ⟪derivTL F₀ F₁ 2 x, valueL F₀ F₁ 2 y⟫_ℝ + ⟪valueL F₀ F₁ 2 x, derivTL F₀ F₁ 2 y⟫_ℝ =
      ⟪(traceL F₀ F₁ x).2, (traceL F₀ F₁ y).2⟫_ℝ - ⟪(traceL F₀ F₁ x).1, (traceL F₀ F₁ y).1⟫_ℝ := by
  induction x, y using jetClosure_induction₂ with
  | hP => exact isClosed_eq (by fun_prop) (by fun_prop)
  | h ξ η => exact inner_derivTL_add_inner_derivTL_jetH1 ξ η

end Green

end TauCeti.StripSobolev

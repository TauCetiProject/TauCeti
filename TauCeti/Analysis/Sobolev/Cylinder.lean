/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.Sobolev.Strip.Basic
public import TauCeti.Analysis.Sobolev.Strip.Cutoff
public import TauCeti.Analysis.Sobolev.Strip.Operator
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Analysis.Normed.Operator.Prod
import TauCeti.Analysis.Calculus.ContDiff.Periodization
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Analysis.Sobolev.Strip.Rellich
import TauCeti.Topology.Compactness.Normed

/-!
# The Sobolev space `W^{1,2}` on the cylinder and Peetre's argument

Let `V` be a finite-dimensional real normed space. Sections of the trivial bundle with fibre `V`
over the cylinder `ℝ × S¹` are maps `ξ : ℝ × ℝ → V` of period one in the second variable `t`, and
the fundamental domain of the cylinder is the strip `ℝ × [0, 1]` with its Lebesgue measure
`TauCeti.StripSobolev.stripMeasure`. This file sets up the Sobolev space `W^{1,2}(ℝ × S¹, V)`
and the functional analysis that turns an elliptic estimate for a first-order operator with
bounded coefficients on the cylinder into finite-dimensional kernel and closed range. It is the
setting of the linearized operators of Floer theory along Floer cylinders.

* The strip measure is the product of Lebesgue measure and Lebesgue measure on `[0, 1]`
  (`TauCeti.StripSobolev.stripMeasure_eq_prod`). A section that is bounded on a box
  `[-R, R] × [0, 1]` and vanishes outside it lies in every `Lᵖ` of the strip
  (`TauCeti.StripSobolev.memLp_stripMeasure_of_bound_of_eq_zero`), in particular a continuous
  section vanishing for `|s|` large (`TauCeti.StripSobolev.memLp_stripMeasure_of_continuous`)
  and a product section `φ(s) ψ(t)` with `φ` compactly supported
  (`TauCeti.StripSobolev.memLp_smul_of_hasCompactSupport`). A section depending continuously
  on `t` alone is essentially bounded (`TauCeti.CylinderSobolev.memLp_top_comp_snd`,
  `TauCeti.CylinderSobolev.memLp_top_of_eq_comp_snd`), and multiplication by a continuous family
  of invertible maps depending on `t` alone is an isomorphism of `Lᵖ`
  (`TauCeti.CylinderSobolev.isInvertible_operatorMultiplication_comp_snd`), in particular onto
  `Lᵖ` (`TauCeti.CylinderSobolev.surjective_operatorMultiplication_comp_snd`).
* **Test sections** (`TauCeti.CylinderSobolev.testSection`) are the `C²` maps of period one in
  `t` that vanish for `|s|` large.
* The **jet** of a section is `jet ξ = (ξ, ∂s ξ, ∂t ξ)` (`TauCeti.StripSobolev.jet`). The jet of
  a test section lies in every `Lᵖ` of the strip (`TauCeti.CylinderSobolev.memLp_jet`), which
  gives the linear map `TauCeti.StripSobolev.jetLp 2 (testSection V)` into
  `L²(ℝ × [0, 1], V × V × V)`. Its norm is the `W^{1,2}` norm up to a factor between `1` and `√3`.
  The `L²` jets and their closure are the constructions `TauCeti.StripSobolev.jetLp` and
  `TauCeti.StripSobolev.jetClosure` of `TauCeti.Analysis.Sobolev.Strip.Jet`, shared with the strip
  with boundary conditions. The test sections are invariant under translation in `s`
  (`TauCeti.CylinderSobolev.comp_add_right_mem_testSection`), so the translation
  `TauCeti.StripSobolev.translate 2 (testSection V) a` of that file is a linear isometric
  equivalence of `H1 V`. They are also invariant under multiplication by `C²` functions of `s`
  (`TauCeti.CylinderSobolev.smul_fst_mem_testSection`), so the cutoffs
  `TauCeti.StripSobolev.cutoffL` act on `W1p V p`.
* `TauCeti.CylinderSobolev.H1` is the closure of the jets of test sections: the completion of the
  test sections in the `W^{1,2}` norm, realized inside `L²` as a closed subspace, hence complete.
  It is the case `p = 2` of the closure `TauCeti.CylinderSobolev.W1p V p` of the `Lᵖ` jets, for
  `1 ≤ p < ∞` the Sobolev space `W^{1,p}(ℝ × S¹, V)`, whose value map is
  `TauCeti.CylinderSobolev.valueL p` and whose derivative maps are
  `TauCeti.CylinderSobolev.derivSL p` and `TauCeti.CylinderSobolev.derivTL p`.
  An element is an `L²` jet `(ξ, ξ_s, ξ_t)`, and it is determined by its value `ξ`
  (`TauCeti.CylinderSobolev.valueL_injective`): `H1` lies in the Sobolev space of the strip with
  no boundary conditions (`TauCeti.CylinderSobolev.H1_le_strip`), whose elements are determined
  by their values (`TauCeti.StripSobolev.valueL_injective`).
* **Rellich's theorem on the cylinder.** For `1 ≤ p < ∞`, the value on a compact piece
  `[-T, T] × [0, 1]` (`TauCeti.StripSobolev.restrictValue`) is a compact operator from
  `W^{1,p}(ℝ × S¹, V)` to `Lᵖ`, in particular on `H1`
  (`TauCeti.CylinderSobolev.isCompactOperator_restrictValue_comp_subtypeL`). It is the case
  of test sections of Rellich's theorem for spaces of `C¹` sections over the strip
  (`TauCeti.StripSobolev.isCompactOperator_restrictValue_comp_subtypeL`).
* A first-order operator `D ξ = M (ξ, ∂s ξ, ∂t ξ)` with an essentially bounded coefficient field
  `M` acts on `L²` jets by `TauCeti.jetOperator 2 stripMeasure M`; the steps of Peetre's argument
  shared with the strip with boundary conditions are in
  `TauCeti.Analysis.Sobolev.Strip.Operator`. **Peetre's argument**: if `D` satisfies the
  semi-Fredholm estimate

  `∫ (‖∂s ξ‖² + ‖∂t ξ‖² + ‖ξ‖²) ≤ C (∫ ‖D ξ‖² + ∫_{[-T, T] × [0, 1]} ‖ξ‖²)`

  (`TauCeti.CylinderSobolev.HasSemiFredholmEstimate`) for all test sections, then its extension
  to `H1` has finite-dimensional kernel
  (`TauCeti.CylinderSobolev.finiteDimensional_ker_jetOperator_comp_subtypeL`) and closed range
  (`TauCeti.CylinderSobolev.isClosed_range_jetOperator_comp_subtypeL`), by Rellich's theorem and
  `TauCeti.StripSobolev.finiteDimensional_ker_jetOperator_comp_subtypeL_of_forall_norm_jetLp_le`.
  The estimate is stated in the form proved for the linearized Floer operator in
  `TauCeti.Geometry.Symplectic.Floer.SemiFredholm`.
* **Periodization.** A `C²` map with compact support in the open strip `ℝ × (0, 1)`, read through
  the fractional part of `t`, is a test section
  (`TauCeti.CylinderSobolev.comp_fract_mem_testSection`) that agrees with the map near every point
  of the open strip (`TauCeti.apply_fract_snd_eventuallyEq_self`). The open strip carries the
  strip measure (`TauCeti.StripSobolev.stripMeasure_eq_restrict_univ_prod_Ioo`).
* **An estimate from below.** If `D` moreover bounds every test section in `L²` over the whole
  strip, `∫ ‖ξ‖² ≤ C' ∫ ‖D ξ‖²`, the compact error term disappears: the extension satisfies
  `‖x‖ ≤ K ‖D x‖` on `H1`
  (`TauCeti.CylinderSobolev.exists_forall_norm_le_mul_norm_jetOperator_comp_subtypeL`), so
  it is injective (`TauCeti.CylinderSobolev.ker_jetOperator_comp_subtypeL_eq_bot`).

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 2, on the Fredholm theory of operators `∂s + J ∂t + S` on the
  cylinder.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Appendix B,
  on Sobolev spaces, Rellich's theorem and the semi-Fredholm estimate.
* H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*,
  Theorem 9.16 (Rellich–Kondrachov) and Theorem 4.26 (Fréchet–Kolmogorov).
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace TauCeti.CylinderSobolev

open StripSobolev

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [NormedSpace ℝ V] in
/-- A section depending continuously on `t` alone is essentially bounded on the strip. -/
theorem memLp_top_comp_snd {f : ℝ → V} (hf : Continuous f) :
    MemLp (fun z : ℝ × ℝ ↦ f z.2) ∞ stripMeasure := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1)
    hf.continuousOn
  exact memLp_top_of_bound (hf.comp continuous_snd).aestronglyMeasurable C
    (ae_restrict_of_forall_mem (MeasurableSet.univ.prod measurableSet_Icc) fun z hz ↦ hC z.2 hz.2)

omit [NormedSpace ℝ V] in
/-- A section `f` that depends only on `t`, that is `f (s, t) = f (0, t)`, continuously in `t`, is
essentially bounded on the strip. -/
theorem memLp_top_of_eq_comp_snd {f : ℝ × ℝ → V} (hc : Continuous fun t ↦ f (0, t))
    (hf : ∀ z, f z = f (0, z.2)) : MemLp f ∞ stripMeasure := by
  rw [show f = fun z ↦ f (0, z.2) from funext hf]
  exact memLp_top_comp_snd hc

omit [NormedSpace ℝ V] in
/-- A section `f` that depends only on `t`, continuously in `t`, has the same `L^∞` class as the
section `(s, t) ↦ f (0, t)`. -/
theorem toLp_eq_toLp_comp_snd {f : ℝ × ℝ → V} (hc : Continuous fun t ↦ f (0, t))
    (hf : ∀ z, f z = f (0, z.2)) :
    (memLp_top_of_eq_comp_snd hc hf).toLp f = (memLp_top_comp_snd hc).toLp _ :=
  MemLp.toLp_congr _ _ (ae_of_all _ hf)

variable (V) in
/-- The test sections of the trivial bundle with fibre `V` over the cylinder: `C²` maps
`ξ : ℝ × ℝ → V` of period one in `t` that vanish for `|s|` large. -/
def testSection : Submodule ℝ (ℝ × ℝ → V) where
  carrier := {ξ | ContDiff ℝ 2 ξ ∧ (∀ s t, ξ (s, t + 1) = ξ (s, t)) ∧
    ∃ R, ∀ s t, R ≤ |s| → ξ (s, t) = 0}
  zero_mem' := ⟨contDiff_const, fun _ _ ↦ rfl, 0, fun _ _ _ ↦ rfl⟩
  add_mem' := by
    rintro ξ η ⟨hξ, hξp, R, hR⟩ ⟨hη, hηp, R', hR'⟩
    refine ⟨hξ.add hη, fun s t ↦ by simp [hξp, hηp], max R R', fun s t hs ↦ ?_⟩
    simp [hR s t ((le_max_left _ _).trans hs), hR' s t ((le_max_right _ _).trans hs)]
  smul_mem' := by
    rintro c ξ ⟨hξ, hξp, R, hR⟩
    exact ⟨contDiff_const.smul hξ, fun s t ↦ by simp [hξp], R, fun s t hs ↦ by simp [hR s t hs]⟩

/-- Membership in the test sections. -/
theorem mem_testSection_iff {ξ : ℝ × ℝ → V} : ξ ∈ testSection V ↔ ContDiff ℝ 2 ξ ∧
    (∀ s t, ξ (s, t + 1) = ξ (s, t)) ∧ ∃ R, ∀ s t, R ≤ |s| → ξ (s, t) = 0 :=
  Iff.rfl

variable {ξ η : ℝ × ℝ → V}

/-- The jet of a map of period one in `t` has period one in `t`. -/
theorem jet_add_one_of_periodic (hξp : ∀ s t, ξ (s, t + 1) = ξ (s, t)) (s t : ℝ) :
    jet ξ (s, t + 1) = jet ξ (s, t) := by
  have hper : (fun z ↦ ξ (z + ((0 : ℝ), (1 : ℝ)))) = ξ :=
    funext fun ⟨s, t⟩ ↦ by simpa using hξp s t
  have h := fderiv_comp_add_right (𝕜 := ℝ) (f := ξ) (x := (s, t)) ((0 : ℝ), (1 : ℝ))
  rw [hper] at h
  simp only [Prod.mk_add_mk, add_zero] at h
  simp [jet_apply, ← h, hξp]

/-- The jet of a test section has period one in `t`. -/
theorem jet_add_one (hξ : ξ ∈ testSection V) (s t : ℝ) : jet ξ (s, t + 1) = jet ξ (s, t) :=
  jet_add_one_of_periodic (mem_testSection_iff.1 hξ).2.1 s t

/-- The jet of a test section tends to zero as `|s| → ∞`. -/
theorem tendsto_jet_comap_fst_cocompact (hξ : ξ ∈ testSection V) :
    Tendsto (jet ξ) (comap Prod.fst (cocompact ℝ)) (𝓝 0) := by
  obtain ⟨-, -, R, hR⟩ := mem_testSection_iff.1 hξ
  exact tendsto_comap_fst_cocompact_of_eq_zero fun _ ↦ jet_eq_zero_of_lt_abs hR

/-- The jet of a test section lies in every `Lᵖ` of the strip. -/
theorem memLp_jet (hξ : ξ ∈ testSection V) (p : ℝ≥0∞) : MemLp (jet ξ) p stripMeasure := by
  obtain ⟨hξ2, -, R, hR⟩ := mem_testSection_iff.1 hξ
  exact memLp_jet_of_contDiff (hξ2.of_le (by norm_num)) hR

/-- A test section is square integrable on the strip. -/
theorem memLp_of_mem_testSection (hξ : ξ ∈ testSection V) : MemLp ξ 2 stripMeasure := by
  obtain ⟨hξ2, -, R, hR⟩ := mem_testSection_iff.1 hξ
  exact memLp_stripMeasure_of_continuous hξ2.continuous
    (fun z hz ↦ by simpa using hR z.1 z.2 hz.le) 2

/-- The test sections are differentiable with jets in every `Lᵖ`. -/
instance (p : ℝ≥0∞) : HasLpJets p (testSection V) :=
  ⟨fun _ hξ ↦ (mem_testSection_iff.1 hξ).1.differentiable (by norm_num),
    fun _ hξ ↦ memLp_jet hξ p⟩

/-- The translate `ξ (· + a, ·)` of a test section is a test section. -/
theorem comp_add_right_mem_testSection (hξ : ξ ∈ testSection V) (a : ℝ) :
    (fun z ↦ ξ (z + (a, 0))) ∈ testSection V := by
  obtain ⟨hξ2, hξp, R, hR⟩ := mem_testSection_iff.1 hξ
  refine ⟨hξ2.comp (contDiff_id.add contDiff_const), fun s t ↦ by simpa using hξp (s + a) t,
    R + |a|, fun s t hs ↦ ?_⟩
  have := abs_add_le (s + a) (-a)
  rw [add_neg_cancel_right, abs_neg] at this
  simpa using hR (s + a) t (by linarith)

/-- **Periodizing a map supported in the open strip.** A `C²` map `ξ` with compact support in the
open strip `ℝ × (0, 1)`, read through the fractional part `Int.fract` of `t`, is a test section.
On the open strip it agrees with `ξ` near every point
(`TauCeti.apply_fract_snd_eventuallyEq_self`). -/
theorem comp_fract_mem_testSection (hξ : ContDiff ℝ 2 ξ) (hξc : HasCompactSupport ξ)
    (hξS : tsupport ξ ⊆ univ ×ˢ Ioo (0 : ℝ) 1) :
    (fun z : ℝ × ℝ ↦ ξ (z.1, Int.fract z.2)) ∈ testSection V := by
  obtain ⟨R, -, hR⟩ := hξc.exists_pos_le_norm
  refine ⟨contDiff_comp_fract_snd hξ hξS, fun s t ↦ by simp only [Int.fract_add_one], R,
    fun s t hs ↦ hR _ ?_⟩
  rw [Prod.norm_def, Real.norm_eq_abs]
  exact hs.trans (le_max_left _ _)

/-- The test sections are invariant under translation in the `s` direction. -/
instance : IsTranslationInvariant (testSection V) :=
  ⟨fun _ hξ a ↦ comp_add_right_mem_testSection hξ a⟩

/-- The product `β(s) ξ` of a test section of the cylinder with a `C²` function `β` is a test
section. -/
theorem smul_fst_mem_testSection (hξ : ξ ∈ testSection V) {β : ℝ → ℝ}
    (hβ : ContDiff ℝ 2 β) : (fun z ↦ β z.1 • ξ z) ∈ testSection V := by
  obtain ⟨h2, hp, R, hR⟩ := mem_testSection_iff.1 hξ
  exact mem_testSection_iff.2 ⟨(hβ.comp contDiff_fst).smul h2, fun s t ↦ by simp only [hp],
    R, fun s t hs ↦ by simp [hR s t hs]⟩

/-- The test sections of the cylinder are invariant under cutoffs in `s`, so multiplication by a
`C²` function `β(s)` with `β` and `β'` bounded acts on `W1p V p`
(`TauCeti.StripSobolev.cutoffL`). -/
instance : IsCutoffInvariant (testSection V) :=
  ⟨fun _ hξ _ hβ ↦ smul_fst_mem_testSection hξ hβ⟩

variable (V) in
/-- The closure in `Lᵖ(ℝ × [0, 1], V × V × V)` of the jets of test sections. For `1 ≤ p < ∞` it
is the Sobolev space `W^{1,p}(ℝ × S¹, V)`, the completion of the test sections in the `W^{1,p}`
norm; for `p = ∞` it is only the closure of the test sections, not `W^{1,∞}`. An element is an
`Lᵖ` jet `(ξ, ξ_s, ξ_t)`. For `p = 2` it is `TauCeti.CylinderSobolev.H1`. -/
abbrev W1p (p : ℝ≥0∞) [Fact (1 ≤ p)] : Submodule ℝ (Lp (V × V × V) p stripMeasure) :=
  jetClosure p (testSection V)

variable (V) in
/-- The Sobolev space `W^{1,2}(ℝ × S¹, V)`, the case `p = 2` of `TauCeti.CylinderSobolev.W1p`:
the closure in `L²(ℝ × [0, 1], V × V × V)` of the jets of test sections, that is, the completion
of the test sections in the `W^{1,2}` norm. An element is an `L²` jet `(ξ, ξ_s, ξ_t)`; it is
determined by its value `ξ` (`TauCeti.CylinderSobolev.valueL_injective`). -/
abbrev H1 : Submodule ℝ (Lp (V × V × V) 2 stripMeasure) :=
  W1p V 2

variable (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- The value `(ξ, ξ_s, ξ_t) ↦ ξ` of an element of `W1p V p`, in `Lᵖ(ℝ × [0, 1], V)`. For
`p = 2` it is injective (`TauCeti.CylinderSobolev.valueL_injective`). -/
def valueL : W1p V p →L[ℝ] Lp V p stripMeasure :=
  ((ContinuousLinearMap.fst ℝ V (V × V)).compLpL p stripMeasure).comp (W1p V p).subtypeL

variable {p}

/-- The value of an element of `W1p V p` is represented by the first component of its jet. -/
theorem coeFn_valueL (x : W1p V p) :
    valueL p x =ᵐ[stripMeasure] fun z ↦ ((x : Lp (V × V × V) p stripMeasure) z).1 :=
  (ContinuousLinearMap.fst ℝ V (V × V)).coeFn_compLpL _

/-- The value of an element of `W1p V p` is the first projection applied pointwise to its
jet. -/
theorem valueL_eq_compLpL (x : W1p V p) :
    valueL p x = (ContinuousLinearMap.fst ℝ V (V × V)).compLpL p stripMeasure x :=
  (rfl)

/-- The value of an element of `W1p V p` has `Lᵖ` norm at most the `W^{1,p}` norm of the
element. -/
theorem norm_valueL_le (x : W1p V p) : ‖valueL p x‖ ≤ ‖x‖ :=
  (Lp.norm_le_norm_of_ae_le (by
    filter_upwards [coeFn_valueL x] with z hz
    rw [hz]
    exact norm_fst_le _)).trans_eq (Submodule.norm_coe x)

variable (p) in
/-- The `s`-derivative `(ξ, ξ_s, ξ_t) ↦ ξ_s` of an element of `W1p V p`, in
`Lᵖ(ℝ × [0, 1], V)`. -/
def derivSL : W1p V p →L[ℝ] Lp V p stripMeasure :=
  (((ContinuousLinearMap.fst ℝ V V).comp (ContinuousLinearMap.snd ℝ V (V × V))).compLpL p
    stripMeasure).comp (W1p V p).subtypeL

variable (p) in
/-- The `t`-derivative `(ξ, ξ_s, ξ_t) ↦ ξ_t` of an element of `W1p V p`, in
`Lᵖ(ℝ × [0, 1], V)`. -/
def derivTL : W1p V p →L[ℝ] Lp V p stripMeasure :=
  (((ContinuousLinearMap.snd ℝ V V).comp (ContinuousLinearMap.snd ℝ V (V × V))).compLpL p
    stripMeasure).comp (W1p V p).subtypeL

/-- The `s`-derivative of an element of `W1p V p` is represented by the second component of its
jet. -/
theorem coeFn_derivSL (x : W1p V p) :
    derivSL p x =ᵐ[stripMeasure] fun z ↦ ((x : Lp (V × V × V) p stripMeasure) z).2.1 :=
  ((ContinuousLinearMap.fst ℝ V V).comp (ContinuousLinearMap.snd ℝ V (V × V))).coeFn_compLpL _

/-- The `s`-derivative of an element of `W1p V p` is the projection to the second component
applied pointwise to its jet. -/
theorem derivSL_eq_compLpL (x : W1p V p) :
    derivSL p x = ((ContinuousLinearMap.fst ℝ V V).comp
      (ContinuousLinearMap.snd ℝ V (V × V))).compLpL p stripMeasure x :=
  (rfl)

/-- The `t`-derivative of an element of `W1p V p` is represented by the third component of its
jet. -/
theorem coeFn_derivTL (x : W1p V p) :
    derivTL p x =ᵐ[stripMeasure] fun z ↦ ((x : Lp (V × V × V) p stripMeasure) z).2.2 :=
  ((ContinuousLinearMap.snd ℝ V V).comp (ContinuousLinearMap.snd ℝ V (V × V))).coeFn_compLpL _

/-- The `t`-derivative of an element of `W1p V p` is the projection to the third component
applied pointwise to its jet. -/
theorem derivTL_eq_compLpL (x : W1p V p) :
    derivTL p x = ((ContinuousLinearMap.snd ℝ V V).comp
      (ContinuousLinearMap.snd ℝ V (V × V))).compLpL p stripMeasure x :=
  (rfl)

/-- The `W^{1,p}` norm of an element of `W1p V p` is at most the sum of the `Lᵖ` norms of the
three components `ξ`, `ξ_s`, `ξ_t` of its jet. -/
theorem norm_le_norm_valueL_add_norm_derivSL_add_norm_derivTL (x : W1p V p) :
    ‖x‖ ≤ ‖valueL p x‖ + ‖derivSL p x‖ + ‖derivTL p x‖ := by
  set L₁ : V →L[ℝ] V × V × V := ContinuousLinearMap.inl ℝ V (V × V)
  set L₂ : V →L[ℝ] V × V × V :=
    (ContinuousLinearMap.inr ℝ V (V × V)).comp (ContinuousLinearMap.inl ℝ V V)
  set L₃ : V →L[ℝ] V × V × V :=
    (ContinuousLinearMap.inr ℝ V (V × V)).comp (ContinuousLinearMap.inr ℝ V V)
  have hx : ‖x‖ ≤
      ‖L₁.compLp (valueL p x) + L₂.compLp (derivSL p x) + L₃.compLp (derivTL p x)‖ := by
    rw [← Submodule.norm_coe]
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [Lp.coeFn_add (L₁.compLp (valueL p x) + L₂.compLp (derivSL p x))
        (L₃.compLp (derivTL p x)), Lp.coeFn_add (L₁.compLp (valueL p x)) (L₂.compLp (derivSL p x)),
      L₁.coeFn_compLp (valueL p x), L₂.coeFn_compLp (derivSL p x), L₃.coeFn_compLp (derivTL p x),
      coeFn_valueL x, coeFn_derivSL x, coeFn_derivTL x] with z h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
    simp only [h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, Pi.add_apply]
    simp [L₁, L₂, L₃]
  have hn (L : V →L[ℝ] V × V × V) (hL : ∀ a, ‖L a‖ ≤ ‖a‖) (f : Lp V p stripMeasure) :
      ‖L.compLp f‖ ≤ ‖f‖ :=
    Lp.norm_le_norm_of_ae_le ((L.coeFn_compLp f).mono fun z hz ↦ by rw [hz]; exact hL _)
  refine hx.trans (norm_add₃_le.trans ?_)
  exact (add_le_add_three (hn L₁ (fun a ↦ by simp [L₁, Prod.norm_def]) _)
    (hn L₂ (fun a ↦ by simp [L₂, Prod.norm_def]) _) (hn L₃ (fun a ↦ by simp [L₃, Prod.norm_def]) _))

/-! ### Elements of `H1` are determined by their values -/

/-- A test section of the cylinder is a test section of the strip with no boundary
conditions. -/
theorem testSection_le_strip : testSection V ≤ StripSobolev.testSection (⊤ : Submodule ℝ V) ⊤ :=
  fun _ hξ ↦ by
    obtain ⟨h2, -, hR⟩ := mem_testSection_iff.1 hξ
    exact StripSobolev.mem_testSection_iff.2
      ⟨h2, fun _ ↦ Submodule.mem_top, fun _ ↦ Submodule.mem_top, hR⟩

/-- The jet of a test section of the cylinder is its jet as a test section of the strip. -/
theorem jetLp_eq_strip (ξ : testSection V) :
    jetLp 2 (testSection V) ξ =
      jetLp 2 (StripSobolev.testSection ⊤ ⊤) (Submodule.inclusion testSection_le_strip ξ) := by
  rw [jetLp_apply 2, jetLp_apply 2]
  exact MemLp.toLp_congr _ _ (by rw [Submodule.coe_inclusion])

/-- `H1` of the cylinder lies in `H1` of the strip with no boundary conditions. -/
theorem H1_le_strip : H1 V ≤ StripSobolev.H1 (⊤ : Submodule ℝ V) ⊤ :=
  jetClosure_mono testSection_le_strip

/-- The value of an element of `H1` is its value as an element of `H1` of the strip with no
boundary conditions. -/
theorem valueL_eq_strip (x : H1 V) :
    valueL 2 x = StripSobolev.valueL ⊤ ⊤ 2 (Submodule.inclusion H1_le_strip x) := by
  refine Lp.ext ((coeFn_valueL x).trans ?_)
  filter_upwards [StripSobolev.coeFn_valueL (Submodule.inclusion H1_le_strip x)] with z hz
  rw [hz, Submodule.coe_inclusion]

/-- **An element of `H1` is determined by its value.** The value map `(ξ, ξ_s, ξ_t) ↦ ξ` is
injective on `H1`, as it is on `H1` of the strip (`TauCeti.StripSobolev.valueL_injective`). Thus
`H1` is a space of sections of the cylinder, the Sobolev space `W^{1,2}(ℝ × S¹, V)`. -/
theorem valueL_injective [CompleteSpace V] : Function.Injective (valueL (V := V) 2) := by
  intro x y h
  rw [valueL_eq_strip, valueL_eq_strip] at h
  exact Submodule.inclusion_injective _ (StripSobolev.valueL_injective h)

/-! ### Compactness of the restriction to a compact piece of the cylinder -/

section Rellich

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Rellich's theorem on the cylinder.** For `1 ≤ p < ∞`, the value on the compact piece
`[-T, T] × [0, 1]` is a compact operator from `W^{1,p}(ℝ × S¹, V)` to `Lᵖ`. -/
theorem isCompactOperator_restrictValue_comp_subtypeL [FiniteDimensional ℝ V] (hp : p ≠ ∞)
    (T : ℝ) : IsCompactOperator ((restrictValue (V := V) p T).comp (W1p V p).subtypeL) :=
  StripSobolev.isCompactOperator_restrictValue_comp_subtypeL
    (fun _ hξ ↦ (mem_testSection_iff.1 hξ).1.of_le (by norm_num)) hp T

end Rellich

/-! ### First-order operators with bounded coefficients and Peetre's estimate -/

section Operator

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Multiplication by a continuous family `Φ_t` of invertible maps depending on `t` alone, the
operator `f ↦ (z ↦ Φ_{z.2} (f z))`, is invertible on `Lᵖ` of the strip: multiplication by the
inverses `Φ_t⁻¹` inverts it. -/
theorem isInvertible_operatorMultiplication_comp_snd [CompleteSpace V] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Φ : ℝ → V →L[ℝ] W} (hΦ : Continuous Φ) (hΦi : ∀ t, (Φ t).IsInvertible) :
    (Lp.operatorMultiplication p ((memLp_top_comp_snd hΦ).toLp _)).IsInvertible := by
  have hΦinv := ((contDiff_zero (𝕜 := ℝ).2 hΦ).clm_inverse hΦi).continuous
  exact Lp.isInvertible_operatorMultiplication_of_comp_eq_id _ (memLp_top_comp_snd hΦinv)
    (ae_of_all _ fun z ↦ (hΦi z.2).inverse_comp_self)
    (ae_of_all _ fun z ↦ (hΦi z.2).self_comp_inverse)

/-- Multiplication by a continuous family `Φ_t` of invertible maps depending on `t` alone, the
operator `f ↦ (z ↦ Φ_{z.2} (f z))`, maps `Lᵖ` of the strip onto `Lᵖ`. -/
theorem surjective_operatorMultiplication_comp_snd [CompleteSpace V] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Φ : ℝ → V →L[ℝ] W} (hΦ : Continuous Φ) (hΦi : ∀ t, (Φ t).IsInvertible) :
    Function.Surjective (Lp.operatorMultiplication p ((memLp_top_comp_snd hΦ).toLp _)) :=
  (isInvertible_operatorMultiplication_comp_snd hΦ hΦi).surjective

/-- The **semi-Fredholm estimate** with constants `C` and `T` for the first-order operator
`D ξ = M (ξ, ∂s ξ, ∂t ξ)` on the cylinder: for every `C²` section `ξ` of period one in `t` that
vanishes for `s ∉ (a, b)`,

`∫ (‖∂s ξ‖² + ‖∂t ξ‖² + ‖ξ‖²) ≤ C (∫ ‖D ξ‖² + ∫_{[-T, T] × [0, 1]} ‖ξ‖²)`,

the first two integrals over `[a, b] × [0, 1]`. This is the form proved for the linearized Floer
operator in `TauCeti.Geometry.Symplectic.Floer.SemiFredholm`. -/
def HasSemiFredholmEstimate (M : ℝ × ℝ → V × V × V →L[ℝ] W) (C T : ℝ) : Prop :=
  ∀ ⦃ξ : ℝ × ℝ → V⦄, ContDiff ℝ 2 ξ → (∀ s t, ξ (s, t + 1) = ξ (s, t)) →
    ∀ ⦃a b : ℝ⦄, a ≤ b → (∀ s t, s ∉ Ioo a b → ξ (s, t) = 0) →
      ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, (‖fderiv ℝ ξ z (1, 0)‖ ^ 2 +
          ‖fderiv ℝ ξ z (0, 1)‖ ^ 2 + ‖ξ z‖ ^ 2) ≤
        C * ((∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, ‖M z (jet ξ z)‖ ^ 2) +
          ∫ z in Icc (-T) T ×ˢ Icc (0 : ℝ) 1, ‖ξ z‖ ^ 2)

/-- The defining property of `TauCeti.CylinderSobolev.HasSemiFredholmEstimate`. -/
theorem hasSemiFredholmEstimate_iff {M : ℝ × ℝ → V × V × V →L[ℝ] W} {C T : ℝ} :
    HasSemiFredholmEstimate M C T ↔
      ∀ ⦃ξ : ℝ × ℝ → V⦄, ContDiff ℝ 2 ξ → (∀ s t, ξ (s, t + 1) = ξ (s, t)) →
        ∀ ⦃a b : ℝ⦄, a ≤ b → (∀ s t, s ∉ Ioo a b → ξ (s, t) = 0) →
          ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, (‖fderiv ℝ ξ z (1, 0)‖ ^ 2 +
              ‖fderiv ℝ ξ z (0, 1)‖ ^ 2 + ‖ξ z‖ ^ 2) ≤
            C * ((∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, ‖M z (jet ξ z)‖ ^ 2) +
              ∫ z in Icc (-T) T ×ˢ Icc (0 : ℝ) 1, ‖ξ z‖ ^ 2) :=
  Iff.rfl

/-- A semi-Fredholm estimate for test sections, as for the linearized Floer operator, gives
`‖f‖ ≤ √C (‖D f‖ + ‖f|_{[-T, T] × [0, 1]}‖)` on the jets of test sections. -/
theorem norm_jetLp_le {M : ℝ × ℝ → V × V × V →L[ℝ] W} (hM : MemLp M ∞ stripMeasure)
    {C T : ℝ} (hest : HasSemiFredholmEstimate M C T) (ξ : testSection V) :
    ‖jetLp 2 (testSection V) ξ‖ ≤
      √(max C 0) * (‖jetOperator 2 stripMeasure M (jetLp 2 (testSection V) ξ)‖ +
        ‖restrictValue 2 T (jetLp 2 (testSection V) ξ)‖) := by
  obtain ⟨hξ, hper, R, hR⟩ := mem_testSection_iff.1 ξ.property
  have hR₀ : ∀ s t, max R 0 ≤ |s| → (ξ : ℝ × ℝ → V) (s, t) = 0 := fun s t hs ↦
    hR s t ((le_max_left R 0).trans hs)
  exact norm_jetLp_le_of_setIntegral_le hM (hξ.of_le (by norm_num)) hR₀
    (hest hξ hper (neg_le_self (le_max_right R 0)) fun s t hs ↦
      hR₀ s t (by rwa [mem_Ioo, ← abs_lt, not_lt] at hs))

/-- **Peetre's argument on the cylinder: finite-dimensional kernel.** Let `M` be an essentially
bounded coefficient field on the cylinder, and suppose the first-order operator
`D ξ = M (ξ, ∂s ξ, ∂t ξ)` satisfies the semi-Fredholm estimate
(`TauCeti.CylinderSobolev.HasSemiFredholmEstimate`)

`∫ (‖∂s ξ‖² + ‖∂t ξ‖² + ‖ξ‖²) ≤ C (∫ ‖D ξ‖² + ∫_{[-T, T] × [0, 1]} ‖ξ‖²)`

over `[a, b] × [0, 1]` for every `C²` section `ξ` of period one in `t` vanishing for
`s ∉ (a, b)`. Then the extension of `D` to `W^{1,2}(ℝ × S¹, V)` has finite-dimensional kernel. -/
theorem finiteDimensional_ker_jetOperator_comp_subtypeL [FiniteDimensional ℝ V]
    {M : ℝ × ℝ → V × V × V →L[ℝ] W} (hM : MemLp M ∞ stripMeasure) {C T : ℝ}
    (hest : HasSemiFredholmEstimate M C T) :
    FiniteDimensional ℝ ((jetOperator 2 stripMeasure M).comp (H1 V).subtypeL).ker :=
  finiteDimensional_ker_jetOperator_comp_subtypeL_of_forall_norm_jetLp_le
    (isCompactOperator_restrictValue_comp_subtypeL ENNReal.ofNat_ne_top T) (norm_jetLp_le hM hest)

/-- **Peetre's argument on the cylinder: closed range.** Under the semi-Fredholm estimate of
`finiteDimensional_ker_jetOperator_comp_subtypeL`, the extension of `D` to
`W^{1,2}(ℝ × S¹, V)` has closed range in `L²(ℝ × S¹, W)`. -/
theorem isClosed_range_jetOperator_comp_subtypeL [FiniteDimensional ℝ V]
    {M : ℝ × ℝ → V × V × V →L[ℝ] W} (hM : MemLp M ∞ stripMeasure) {C T : ℝ}
    (hest : HasSemiFredholmEstimate M C T) :
    IsClosed (((jetOperator 2 stripMeasure M).comp (H1 V).subtypeL).range :
      Set (Lp W 2 stripMeasure)) :=
  isClosed_range_jetOperator_comp_subtypeL_of_forall_norm_jetLp_le
    (isCompactOperator_restrictValue_comp_subtypeL ENNReal.ofNat_ne_top T) (norm_jetLp_le hM hest)

/-- **An estimate from below on `W^{1,2}`.** Let `M` be an essentially bounded coefficient field on
the cylinder whose first-order operator `D ξ = M (ξ, ∂s ξ, ∂t ξ)` satisfies the semi-Fredholm
estimate (`TauCeti.CylinderSobolev.HasSemiFredholmEstimate`), and suppose that `D` also bounds the
value of every test section in `L²` over the whole strip: `∫ ‖ξ‖² ≤ C' ∫ ‖D ξ‖²`. Then the
extension of `D` to `W^{1,2}(ℝ × S¹, V)` is bounded below: `‖x‖ ≤ K ‖D x‖` for every `x`. The
global `L²` bound removes the compact error term of the semi-Fredholm estimate. -/
theorem exists_forall_norm_le_mul_norm_jetOperator_comp_subtypeL
    {M : ℝ × ℝ → V × V × V →L[ℝ] W} (hM : MemLp M ∞ stripMeasure) {C T C' : ℝ}
    (hest : HasSemiFredholmEstimate M C T)
    (hL2 : ∀ ξ : testSection V, ∫ z, ‖(ξ : ℝ × ℝ → V) z‖ ^ 2 ∂stripMeasure ≤
      C' * ∫ z, ‖M z (jet (ξ : ℝ × ℝ → V) z)‖ ^ 2 ∂stripMeasure) :
    ∃ K : ℝ≥0, ∀ x : H1 V, ‖x‖ ≤ K * ‖(jetOperator 2 stripMeasure M).comp (H1 V).subtypeL x‖ :=
  ⟨⟨√(max C 0) * (1 + √(max C' 0)), by positivity⟩,
    norm_le_mul_norm_jetOperator_comp_subtypeL_of_forall_norm_jetLp_le (Real.sqrt_nonneg _)
      (norm_jetLp_le hM hest) fun ξ ↦
        have ⟨hξ, _, _, hR⟩ := mem_testSection_iff.1 ξ.property
        norm_restrictValue_jetLp_le hM T hξ.continuous hR (hL2 ξ)⟩

/-- **Injectivity on `W^{1,2}`.** Under the hypotheses of
`TauCeti.CylinderSobolev.exists_forall_norm_le_mul_norm_jetOperator_comp_subtypeL`, a semi-Fredholm
estimate together with a global `L²` bound `∫ ‖ξ‖² ≤ C' ∫ ‖D ξ‖²` on test sections, the extension
of `D` to `W^{1,2}(ℝ × S¹, V)` has trivial kernel. -/
theorem ker_jetOperator_comp_subtypeL_eq_bot {M : ℝ × ℝ → V × V × V →L[ℝ] W}
    (hM : MemLp M ∞ stripMeasure) {C T C' : ℝ} (hest : HasSemiFredholmEstimate M C T)
    (hL2 : ∀ ξ : testSection V, ∫ z, ‖(ξ : ℝ × ℝ → V) z‖ ^ 2 ∂stripMeasure ≤
      C' * ∫ z, ‖M z (jet (ξ : ℝ × ℝ → V) z)‖ ^ 2 ∂stripMeasure) :
    ((jetOperator 2 stripMeasure M).comp (H1 V).subtypeL).ker = ⊥ := by
  obtain ⟨K, hK⟩ := exists_forall_norm_le_mul_norm_jetOperator_comp_subtypeL hM hest hL2
  exact LinearMap.ker_eq_bot.2 ((ContinuousLinearMap.antilipschitz_of_bound _ hK).injective)

end Operator

end TauCeti.CylinderSobolev

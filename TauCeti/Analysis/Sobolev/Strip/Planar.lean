/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Strip.WeakDeriv
public import TauCeti.Analysis.Sobolev.W1p.Extension
public import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
public import TauCeti.Analysis.Sobolev.W1p.Restriction
public import TauCeti.Analysis.Sobolev.Local.Trace.FlatSegment
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Measure.Haar.Prod.Basic
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Dynamics.Ergodic.MeasurePreserving
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex

/-!
# The strip `W^{1,p}` in planar coordinates and half-disc charts

The Sobolev space `W^{1,p}_F(ℝ × [0, 1], V)` of the strip with boundary values in subspaces `F₀`
and `F₁` (`TauCeti.StripSobolev.W1p F₀ F₁ p`) carries a translation-invariant norm: its elements are
`Lᵖ` jets `(ξ, ξ_s, ξ_t)` on the whole strip. The planar and bordered Cauchy–Riemann theory works
instead with the real-valued Sobolev spaces `W^{1,p}(Ω)` of open subsets `Ω` of `ℂ` or of the model
half-disc `TauCeti.halfDisc r`, reading a vector-valued map one continuous linear functional at a
time, and with totally real boundary conditions stated through the trace on the flat segment
(`TauCeti.W1p.halfDiscFlatTraceZeroSubmodule`, `TauCeti.HasRealAxisTraceIn`). This file compares the
two settings in the coordinate `z = s + i t`.

* **Planar readings and norm equivalence.** For a functional `ℓ` on `V`, the reading
  `z ↦ ℓ (ξ (Re z, Im z))` of `x = (ξ, ξ_s, ξ_t)` is an element
  `TauCeti.StripSobolev.planarW1pL F₀ F₁ p ℓ x` of `W^{1,p}` of the open strip
  `TauCeti.StripSobolev.complexOpenStrip = {0 < Im z < 1}`, with weak gradient
  `ℓ ξ_s + i ℓ ξ_t` (`TauCeti.StripSobolev.value_planarW1pL_ae`,
  `TauCeti.StripSobolev.gradient_planarW1pL_ae`), and norm at most `3 ‖ℓ‖ ‖x‖`
  (`TauCeti.StripSobolev.norm_planarW1pL_apply_le`). Conversely, if finitely many functionals
  `ℓ i` control the norm of `V`, `‖v‖ ≤ C ∑ i |ℓ i v|`, then
  `‖x‖ ≤ C ∑ i ‖planarW1pL (ℓ i) x‖` (`TauCeti.StripSobolev.norm_le_mul_sum_norm_planarW1pL`).
  So the translation-invariant norm of the strip is equivalent to the planar norm of its readings.
* **Half-disc charts at the edges.** For a real point `c` and `0 < r ≤ 1`, the readings
  `w ↦ ℓ (ξ (c + w₂, w₁))` and `w ↦ ℓ (ξ (c + w₂, 1 - w₁))` on the model half-disc, whose first
  coordinate is the normal one, are bounded linear maps
  `TauCeti.StripSobolev.halfDiscReadingAtZeroL` and `TauCeti.StripSobolev.halfDiscReadingAtOneL`
  into `W^{1,p}(halfDisc r)`, with the same bound `3 ‖ℓ‖` for every centre `c`. They are the planar
  reading restricted to the upper half-disc of radius `r` about `c`, respectively about `c + i`
  after the reflection `z ↦ conj z + i` exchanging the edges, followed by the chart
  `TauCeti.halfDiscChart c`. A norm built from one fixed compact chart would not be uniform in `c`.
* **Boundary conditions.** For `p < ∞`, if `ℓ` vanishes on `F₀` the readings at the edge `t = 0`
  have zero trace on the flat segment
  (`TauCeti.StripSobolev.halfDiscReadingAtZeroL_mem_halfDiscFlatTraceZeroSubmodule`), and likewise
  for `F₁` and the readings at the edge `t = 1`. This holds for test sections, whose values on the
  edges lie in `F₀` and `F₁`, and passes to their closure since the readings are continuous and
  the zero-trace subspace is closed. In the language of `TauCeti.HasRealAxisTraceIn`, the planar
  reading `z ↦ ξ (Re z, Im z)` has real-axis trace in every closed `L ⊇ F₀`
  (`TauCeti.StripSobolev.hasRealAxisTraceIn_of_mem_W1p`), and `z ↦ ξ (Re z, 1 - Im z)` has
  real-axis trace in every closed `L ⊇ F₁`
  (`TauCeti.StripSobolev.hasRealAxisTraceIn_one_sub_of_mem_W1p`).

* **Sections from functions of zero boundary values.** Conversely, for `e ∈ V` and `u` in
  `W^{1,p}_0` of the open strip of `ℂ`, the section `(s, t) ↦ u (s + i t) e`, with jet
  `(u e, (∂ₛ u) e, (∂ₜ u) e)`, lies in `W^{1,p}_F(ℝ × [0, 1], V)` for all boundary conditions
  (`TauCeti.StripSobolev.ofPlanarW1p0L`). Its planar reading by `ℓ` is `ℓ e • u`
  (`TauCeti.StripSobolev.planarW1pL_ofPlanarW1p0L`) and its norm is at most `‖e‖ ‖u‖`.
  Membership is checked on test functions `φ`, whose sections `(s, t) ↦ φ (s + i t) e` are test
  sections of the strip vanishing on both edges, and passes to `W^{1,p}_0`, their closure.
* **Half-disc functions of zero boundary values come from the strip.** Extending by zero from the
  upper half-disc about `c` (or about `c + i`, after the reflection) to the open strip, every
  `u ∈ W^{1,p}_0(halfDisc r)` is, for each `e ∈ V`, the half-disc reading `ℓ e • u` at either edge
  of a strip section of norm at most `‖e‖ ‖u‖`
  (`TauCeti.StripSobolev.exists_halfDiscReadingAtZeroL_eq_smul_of_mem_w1p0Submodule`,
  `TauCeti.StripSobolev.exists_halfDiscReadingAtOneL_eq_smul_of_mem_w1p0Submodule`). By
  `TauCeti.W1p.mem_w1p0Submodule_of_mem_halfDiscFlatTraceZeroSubmodule` this applies to every
  `u ∈ W^{1,p}(halfDisc r)`, `p < ∞`, with zero trace on the flat segment that vanishes outside a
  smaller closed disc `closedBall 0 ρ`, `ρ < r`
  (`TauCeti.StripSobolev.exists_halfDiscReadingAtZeroL_eq_smul`,
  `TauCeti.StripSobolev.exists_halfDiscReadingAtOneL_eq_smul`). These are the converses of the
  boundary conditions above.

## Main definitions

* `TauCeti.StripSobolev.complexOpenStrip`: the open strip `{0 < Im z < 1}` of `ℂ`.
* `TauCeti.StripSobolev.planarW1pL`: the planar reading of a strip section by a functional.
* `TauCeti.StripSobolev.halfDiscReadingAtZeroL`, `TauCeti.StripSobolev.halfDiscReadingAtOneL`: the
  readings in half-disc charts at the two edges.
* `TauCeti.StripSobolev.ofPlanarW1p0L`: the strip section `(s, t) ↦ u (s + i t) e` of a planar
  function of zero boundary values.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Appendix B.1
  (Sobolev spaces on surfaces) and Appendix B.4 (totally real boundary conditions on the
  half-disc).
-/

public section

open MeasureTheory Set Filter Topology TopologicalSpace Complex Metric
open scoped ENNReal NNReal Distributions Gradient

namespace TauCeti.StripSobolev

/-- The open strip `{z | 0 < Im z < 1}` of the complex plane, the interior of the strip
`ℝ × [0, 1]` in the coordinate `z = s + i t`. -/
def complexOpenStrip : Opens ℂ :=
  ⟨im ⁻¹' Ioo 0 1, isOpen_Ioo.preimage continuous_im⟩

@[simp]
theorem mem_complexOpenStrip {z : ℂ} : z ∈ complexOpenStrip ↔ 0 < z.im ∧ z.im < 1 :=
  Iff.rfl

/-- The coordinates `z ↦ (Re z, Im z)` carry Lebesgue measure on the open strip of `ℂ` to the strip
measure. -/
theorem measurePreserving_equivRealProdCLM_complexOpenStrip :
    MeasurePreserving equivRealProdCLM (volume.restrict (complexOpenStrip : Set ℂ))
      stripMeasure := by
  have h := measurePreserving_equivRealProdCLM.restrict_preimage
    (MeasurableSet.univ.prod (measurableSet_Ioo (a := (0 : ℝ)) (b := 1)))
  have hpre : (equivRealProdCLM : ℂ → ℝ × ℝ) ⁻¹' ((univ : Set ℝ) ×ˢ Ioo (0 : ℝ) 1) =
      (complexOpenStrip : Set ℂ) := by
    ext z
    simp
  rw [hpre, ← stripMeasure_eq_restrict_univ_prod_Ioo] at h
  exact h

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {F₀ F₁ : Submodule ℝ V}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The planar gradient `ℓ ξ_s + i ℓ ξ_t` of a jet `(ξ, ξ_s, ξ_t)` read by a functional `ℓ`. -/
private noncomputable def gradientCoeff (ℓ : V →L[ℝ] ℝ) : V × V × V →L[ℝ] ℂ :=
  equivRealProdCLM.symm.toContinuousLinearMap.comp
    ((ℓ.comp ((ContinuousLinearMap.fst ℝ V V).comp (ContinuousLinearMap.snd ℝ V (V × V)))).prod
      (ℓ.comp ((ContinuousLinearMap.snd ℝ V V).comp (ContinuousLinearMap.snd ℝ V (V × V)))))

private theorem gradientCoeff_apply (ℓ : V →L[ℝ] ℝ) (v : V × V × V) :
    gradientCoeff ℓ v = ⟨ℓ v.2.1, ℓ v.2.2⟩ := by
  apply Complex.ext <;> simp [gradientCoeff, equivRealProdCLM_symm_apply]

private theorem norm_gradientCoeff_apply_le (ℓ : V →L[ℝ] ℝ) (v : V × V × V) :
    ‖gradientCoeff ℓ v‖ ≤ 2 * ‖ℓ‖ * ‖v‖ := by
  rw [gradientCoeff_apply]
  refine (norm_le_abs_re_add_abs_im _).trans ?_
  have h1 : |ℓ v.2.1| ≤ ‖ℓ‖ * ‖v‖ := (ℓ.le_opNorm _).trans <| mul_le_mul_of_nonneg_left
    ((norm_fst_le _).trans (norm_snd_le _)) (norm_nonneg _)
  have h2 : |ℓ v.2.2| ≤ ‖ℓ‖ * ‖v‖ := (ℓ.le_opNorm _).trans <| mul_le_mul_of_nonneg_left
    ((norm_snd_le _).trans (norm_snd_le _)) (norm_nonneg _)
  simp only
  linarith

private theorem norm_gradientCoeff_le (ℓ : V →L[ℝ] ℝ) : ‖gradientCoeff ℓ‖ ≤ 2 * ‖ℓ‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) (norm_gradientCoeff_apply_le ℓ)

variable (F₀ F₁ p) in
/-- The value `ℓ ξ` of the planar reading, in `Lᵖ` of the open strip of `ℂ`. -/
private noncomputable def planarValueL (ℓ : V →L[ℝ] ℝ) :
    W1p F₀ F₁ p →L[ℝ] Lp ℝ p (volume.restrict (complexOpenStrip : Set ℂ)) :=
  (Lp.compMeasurePreservingₗᵢ ℝ _ measurePreserving_equivRealProdCLM_complexOpenStrip
    ).toContinuousLinearMap.comp
    (((ℓ.comp (ContinuousLinearMap.fst ℝ V (V × V))).compLpL p stripMeasure).comp
      (W1p F₀ F₁ p).subtypeL)

variable (F₀ F₁ p) in
/-- The gradient `ℓ ξ_s + i ℓ ξ_t` of the planar reading, in `Lᵖ` of the open strip of `ℂ`. -/
private noncomputable def planarGradientL (ℓ : V →L[ℝ] ℝ) :
    W1p F₀ F₁ p →L[ℝ] Lp ℂ p (volume.restrict (complexOpenStrip : Set ℂ)) :=
  (Lp.compMeasurePreservingₗᵢ ℝ _ measurePreserving_equivRealProdCLM_complexOpenStrip
    ).toContinuousLinearMap.comp
    (((gradientCoeff ℓ).compLpL p stripMeasure).comp (W1p F₀ F₁ p).subtypeL)

private theorem planarValueL_ae (ℓ : V →L[ℝ] ℝ) (x : W1p F₀ F₁ p) :
    planarValueL F₀ F₁ p ℓ x =ᵐ[volume.restrict (complexOpenStrip : Set ℂ)]
      fun z ↦ ℓ ((x : Lp (V × V × V) p stripMeasure) (z.re, z.im)).1 := by
  have hmp := measurePreserving_equivRealProdCLM_complexOpenStrip
  simp only [planarValueL, ContinuousLinearMap.coe_comp, Function.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, Submodule.subtypeL_apply]
  refine (Lp.coeFn_compMeasurePreserving _ hmp).trans ?_
  filter_upwards [hmp.quasiMeasurePreserving.ae
    ((ℓ.comp (ContinuousLinearMap.fst ℝ V (V × V))).coeFn_compLpL
      (x : Lp (V × V × V) p stripMeasure))] with z hz
  simpa using hz

private theorem planarGradientL_ae (ℓ : V →L[ℝ] ℝ) (x : W1p F₀ F₁ p) :
    planarGradientL F₀ F₁ p ℓ x =ᵐ[volume.restrict (complexOpenStrip : Set ℂ)]
      fun z ↦ ⟨ℓ ((x : Lp (V × V × V) p stripMeasure) (z.re, z.im)).2.1,
        ℓ ((x : Lp (V × V × V) p stripMeasure) (z.re, z.im)).2.2⟩ := by
  have hmp := measurePreserving_equivRealProdCLM_complexOpenStrip
  simp only [planarGradientL, ContinuousLinearMap.coe_comp, Function.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, Submodule.subtypeL_apply]
  refine (Lp.coeFn_compMeasurePreserving _ hmp).trans ?_
  filter_upwards [hmp.quasiMeasurePreserving.ae
    ((gradientCoeff ℓ).coeFn_compLpL (x : Lp (V × V × V) p stripMeasure))] with z hz
  simpa [gradientCoeff_apply] using hz

private theorem norm_planarValueL_le (ℓ : V →L[ℝ] ℝ) (x : W1p F₀ F₁ p) :
    ‖planarValueL F₀ F₁ p ℓ x‖ ≤ ‖ℓ‖ * ‖x‖ := by
  simp only [planarValueL, ContinuousLinearMap.coe_comp, Function.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometry.norm_map, Submodule.subtypeL_apply]
  refine ((ℓ.comp (ContinuousLinearMap.fst ℝ V (V × V))).norm_compLp_le _).trans ?_
  rw [Submodule.norm_coe]
  gcongr
  exact (ℓ.opNorm_comp_le _).trans (mul_le_of_le_one_right (norm_nonneg _)
    (ContinuousLinearMap.norm_fst_le ℝ V (V × V)))

private theorem norm_planarGradientL_le (ℓ : V →L[ℝ] ℝ) (x : W1p F₀ F₁ p) :
    ‖planarGradientL F₀ F₁ p ℓ x‖ ≤ 2 * ‖ℓ‖ * ‖x‖ := by
  simp only [planarGradientL, ContinuousLinearMap.coe_comp, Function.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometry.norm_map, Submodule.subtypeL_apply]
  refine ((gradientCoeff ℓ).norm_compLp_le _).trans ?_
  rw [Submodule.norm_coe]
  gcongr
  exact norm_gradientCoeff_le ℓ

/-! ### Strip sections from planar functions of zero boundary values -/

/-- The coordinates `(s, t) ↦ s + i t` carry the strip measure to Lebesgue measure on the open strip
of `ℂ`. -/
theorem measurePreserving_equivRealProdCLM_symm_complexOpenStrip :
    MeasurePreserving equivRealProdCLM.symm stripMeasure
      (volume.restrict (complexOpenStrip : Set ℂ)) :=
  MeasurePreserving.symm equivRealProdCLM.toHomeomorph.toMeasurableEquiv
    measurePreserving_equivRealProdCLM_complexOpenStrip

/-- A planar value-gradient jet `(a, g)` tensored with `e`: the strip jet
`(a e, (Re g) e, (Im g) e)`. -/
private noncomputable def jetSMulRight (e : V) : Sobolev1Jet ℂ →L[ℝ] V × V × V :=
  ((WithLp.fstL 2 ℝ ℝ ℂ).smulRight e).prod
    (((reCLM.comp (WithLp.sndL 2 ℝ ℝ ℂ)).smulRight e).prod
      ((imCLM.comp (WithLp.sndL 2 ℝ ℝ ℂ)).smulRight e))

private theorem jetSMulRight_apply (e : V) (j : Sobolev1Jet ℂ) :
    jetSMulRight e j = (j.fst • e, j.snd.re • e, j.snd.im • e) := by
  simp [jetSMulRight]

private theorem norm_jetSMulRight_le (e : V) : ‖jetSMulRight e‖ ≤ ‖e‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg e) fun j ↦ by
    have h₁ : ‖j.fst‖ ≤ ‖j‖ := WithLp.norm_fst_le (x := j)
    have h₂ : ‖j.snd‖ ≤ ‖j‖ := WithLp.norm_snd_le (x := j)
    have hre : ‖j.snd.re‖ ≤ ‖j‖ := (abs_re_le_norm _).trans h₂
    have him : ‖j.snd.im‖ ≤ ‖j‖ := (abs_im_le_norm _).trans h₂
    simp only [jetSMulRight_apply, Prod.norm_def, norm_smul, mul_comm ‖e‖]
    exact max_le (by gcongr) (max_le (by gcongr) (by gcongr))

variable (p) in
/-- The planar jets on the open strip of `ℂ`, tensored with `e` and read in the coordinates
`(s, t)` of the strip. -/
private noncomputable def planarToStripL (e : V) :
    Sobolev1JetLp volume complexOpenStrip p →L[ℝ] Lp (V × V × V) p stripMeasure :=
  (Lp.compMeasurePreservingₗᵢ ℝ _ measurePreserving_equivRealProdCLM_symm_complexOpenStrip
    ).toContinuousLinearMap.comp ((jetSMulRight e).compLpL p _)

private theorem planarToStripL_ae (e : V) (J : Sobolev1JetLp volume complexOpenStrip p) :
    planarToStripL p e J =ᵐ[stripMeasure]
      fun z ↦ jetSMulRight e (J (equivRealProdCLM.symm z)) := by
  have hmp := measurePreserving_equivRealProdCLM_symm_complexOpenStrip
  simp only [planarToStripL, ContinuousLinearMap.coe_comp, Function.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap]
  refine (Lp.coeFn_compMeasurePreserving _ hmp).trans ?_
  filter_upwards [hmp.quasiMeasurePreserving.ae ((jetSMulRight e).coeFn_compLpL J)] with z hz
  simpa using hz

private theorem norm_planarToStripL_apply_le (e : V) (J : Sobolev1JetLp volume complexOpenStrip p) :
    ‖planarToStripL p e J‖ ≤ ‖e‖ * ‖J‖ := by
  simp only [planarToStripL, ContinuousLinearMap.coe_comp, Function.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometry.norm_map]
  refine ((jetSMulRight e).norm_compLp_le _).trans ?_
  gcongr
  exact norm_jetSMulRight_le e

/-- A test function on the open strip of `ℂ` vanishes off the open strip. -/
private theorem testFunction_apply_eq_zero (φ : 𝓓(complexOpenStrip, ℝ)) {w : ℂ}
    (hw : ¬ (0 < w.im ∧ w.im < 1)) : φ w = 0 :=
  image_eq_zero_of_notMem_tsupport fun h ↦ hw (φ.tsupport_subset h)

/-- The section `(s, t) ↦ φ (s + i t) e` of a test function `φ` on the open strip of `ℂ` is a test
section of the strip for all boundary conditions: it vanishes on both edges. -/
private theorem smul_mem_testSection (φ : 𝓓(complexOpenStrip, ℝ)) (e : V) :
    (fun z : ℝ × ℝ ↦ φ (equivRealProdCLM.symm z) • e) ∈ testSection F₀ F₁ := by
  obtain ⟨R, hR⟩ := φ.hasCompactSupport.isCompact.isBounded.subset_closedBall 0
  refine mem_testSection_iff.2 ⟨((φ.contDiff.of_le (by simp)).comp
      equivRealProdCLM.symm.contDiff).smul contDiff_const,
    fun s ↦ ?_, fun s ↦ ?_, R + 1, fun s t hs ↦ ?_⟩
  · rw [testFunction_apply_eq_zero φ (by simp [equivRealProdCLM_symm_apply]), zero_smul]
    exact F₀.zero_mem
  · rw [testFunction_apply_eq_zero φ (by simp [equivRealProdCLM_symm_apply]), zero_smul]
    exact F₁.zero_mem
  · have hφ : φ (equivRealProdCLM.symm (s, t)) = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ by
      have h' := mem_closedBall_zero_iff.1 (hR h)
      rw [equivRealProdCLM_symm_apply] at h'
      have hre := abs_re_le_norm (equivRealProdCLM.symm (s, t))
      simp [equivRealProdCLM_symm_apply] at hre
      linarith
    rw [hφ, zero_smul]

/-- The planar jet of a test function, tensored with `e`, is the jet of the corresponding test
section of the strip. -/
private theorem planarToStripL_ofTestFunctionₗ (e : V) (φ : 𝓓(complexOpenStrip, ℝ)) :
    planarToStripL p e (TauCeti.W1p.ofTestFunctionₗ volume complexOpenStrip p φ :
        Sobolev1JetLp volume complexOpenStrip p) =
      jetLp p (testSection F₀ F₁) ⟨_, smul_mem_testSection (F₀ := F₀) (F₁ := F₁) φ e⟩ := by
  have hmp := measurePreserving_equivRealProdCLM_symm_complexOpenStrip
  set u := TauCeti.W1p.ofTestFunctionₗ volume complexOpenStrip p φ
  have hJ : ∀ᵐ w ∂volume.restrict (complexOpenStrip : Set ℂ),
      (u : Sobolev1JetLp volume complexOpenStrip p) w = WithLp.toLp 2 (φ w, ∇ (φ : ℂ → ℝ) w) := by
    filter_upwards [TauCeti.W1p.coe_ae_eq_toLp_value_gradient u,
      TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := p) φ,
      gradientTestFunctionLp_apply_ae (mu := volume) p φ] with w hw hv hg
    rw [hw, hv, TauCeti.W1p.gradient_ofTestFunctionₗ, hg]
  refine Lp.ext ((planarToStripL_ae e _).trans ?_)
  filter_upwards [hmp.quasiMeasurePreserving.ae hJ, coeFn_jetLp p
    (⟨_, smul_mem_testSection (F₀ := F₀) (F₁ := F₁) φ e⟩ : testSection F₀ F₁)] with z hz hjet
  rw [hz, hjet, jet_apply, jetSMulRight_apply]
  -- The derivatives of the section are those of `φ` along `1` and `I`.
  have hd : HasFDerivAt (fun z : ℝ × ℝ ↦ φ (equivRealProdCLM.symm z) • e)
      (((fderiv ℝ φ (equivRealProdCLM.symm z)).comp
        (equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ)).smulRight e) z :=
    (((φ.contDiff.differentiable (by simp)).differentiableAt.hasFDerivAt).comp z
      equivRealProdCLM.symm.hasFDerivAt).smul_const e
  rw [hd.fderiv]
  simp [equivRealProdCLM_symm_apply, re_gradient_eq_fderiv_apply_one,
    im_gradient_eq_fderiv_apply_I]

/-- The planar jets of functions of zero boundary values on the open strip of `ℂ`, tensored with
`e`, are elements of the Sobolev space of the strip, for all boundary conditions. -/
private theorem planarToStripL_mem_W1p (e : V) (u : W1p0 volume complexOpenStrip p) :
    planarToStripL p e ((u : TauCeti.W1p volume complexOpenStrip p) :
      Sobolev1JetLp volume complexOpenStrip p) ∈ W1p F₀ F₁ p := by
  have hclosed : IsClosed {v : TauCeti.W1p volume complexOpenStrip p |
      planarToStripL p e (v : Sobolev1JetLp volume complexOpenStrip p) ∈ W1p F₀ F₁ p} :=
    (isClosed_jetClosure p _).preimage
      ((planarToStripL p e).continuous.comp continuous_subtypeVal)
  refine w1p0Submodule_subset_of_isClosed hclosed (fun φ ↦ ?_) u.property
  rw [mem_ofPred_eq, planarToStripL_ofTestFunctionₗ]
  exact jetLp_mem_jetClosure _

variable (F₀ F₁ p) in
/-- **Strip sections from planar functions of zero boundary values.** For `e ∈ V`, the map sending
`u ∈ W^{1,p}_0` of the open strip `{0 < Im z < 1}` of `ℂ` to the section `(s, t) ↦ u (s + i t) e`
of the strip, an element of `W^{1,p}_F(ℝ × [0, 1], V)` for all boundary conditions `F₀` and `F₁`,
with jet `(u e, (∂ₛ u) e, (∂ₜ u) e)` (`TauCeti.StripSobolev.coe_ofPlanarW1p0L_ae`). Its planar
reading by `ℓ` is `ℓ e • u` (`TauCeti.StripSobolev.planarW1pL_ofPlanarW1p0L`), and its operator
norm is at most `‖e‖` (`TauCeti.StripSobolev.norm_ofPlanarW1p0L_apply_le`). -/
noncomputable def ofPlanarW1p0L (e : V) : W1p0 volume complexOpenStrip p →L[ℝ] W1p F₀ F₁ p :=
  ((planarToStripL p e).comp ((w1pSubmodule volume complexOpenStrip p).toSubmodule.subtypeL.comp
    (w1p0Submodule volume complexOpenStrip p).toSubmodule.subtypeL)).codRestrict
    (W1p F₀ F₁ p) fun u ↦ by simpa using planarToStripL_mem_W1p e u

/-- The jet of `TauCeti.StripSobolev.ofPlanarW1p0L F₀ F₁ p e u` is that of `u` tensored with `e`,
in the coordinates of the strip. -/
private theorem coe_ofPlanarW1p0L (e : V) (u : W1p0 volume complexOpenStrip p) :
    ((ofPlanarW1p0L F₀ F₁ p e u : W1p F₀ F₁ p) : Lp (V × V × V) p stripMeasure) =
      planarToStripL p e ((u : TauCeti.W1p volume complexOpenStrip p) :
        Sobolev1JetLp volume complexOpenStrip p) :=
  (rfl)

/-- The jet of `TauCeti.StripSobolev.ofPlanarW1p0L F₀ F₁ p e u` is `(u e, (∂ₛ u) e, (∂ₜ u) e)` at
`s + i t`, the derivatives being the real and imaginary parts of the weak gradient of `u`. -/
theorem coe_ofPlanarW1p0L_ae (e : V) (u : W1p0 volume complexOpenStrip p) :
    ((ofPlanarW1p0L F₀ F₁ p e u : W1p F₀ F₁ p) : Lp (V × V × V) p stripMeasure) =ᵐ[stripMeasure]
      fun z ↦
        (TauCeti.W1p.value (u : TauCeti.W1p volume complexOpenStrip p)
            (equivRealProdCLM.symm z) • e,
          (TauCeti.W1p.gradient (u : TauCeti.W1p volume complexOpenStrip p)
            (equivRealProdCLM.symm z)).re • e,
          (TauCeti.W1p.gradient (u : TauCeti.W1p volume complexOpenStrip p)
            (equivRealProdCLM.symm z)).im • e) := by
  filter_upwards [planarToStripL_ae e ((u : TauCeti.W1p volume complexOpenStrip p) :
      Sobolev1JetLp volume complexOpenStrip p),
    measurePreserving_equivRealProdCLM_symm_complexOpenStrip.quasiMeasurePreserving.ae
      (TauCeti.W1p.coe_ae_eq_toLp_value_gradient (u : TauCeti.W1p volume complexOpenStrip p))]
    with z hz hu
  rw [coe_ofPlanarW1p0L, hz, hu, jetSMulRight_apply, WithLp.toLp_fst, WithLp.toLp_snd]

/-- The section `TauCeti.StripSobolev.ofPlanarW1p0L F₀ F₁ p e u` has norm at most `‖e‖ ‖u‖`. -/
theorem norm_ofPlanarW1p0L_apply_le (e : V) (u : W1p0 volume complexOpenStrip p) :
    ‖ofPlanarW1p0L F₀ F₁ p e u‖ ≤ ‖e‖ * ‖u‖ :=
  norm_planarToStripL_apply_le e _

variable [CompleteSpace V]

/-- The weak derivative identity of the planar reading. -/
private theorem hasWeakFDerivOn_planar (ℓ : V →L[ℝ] ℝ) (x : W1p F₀ F₁ p) :
    HasWeakFDerivOn volume complexOpenStrip (planarValueL F₀ F₁ p ℓ x)
      (fun z ↦ innerSL ℝ (planarGradientL F₀ F₁ p ℓ x z)) := by
  have hmaps : MapsTo equivRealProdCLM (complexOpenStrip : Set ℂ)
      ((univ : Set ℝ) ×ˢ Ioo (0 : ℝ) 1) := fun z hz ↦ by simpa using hz
  have h₁ := (hasWeakFDerivOn_of_mem_W1p x).clm_comp ℓ
  have hl : LocallyLipschitzOn (complexOpenStrip : Set ℂ) (equivRealProdCLM : ℂ → ℝ × ℝ) :=
    (LipschitzWith.locallyLipschitz
      (ContinuousLinearMap.lipschitzWith (equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ))).locallyLipschitzOn
  have h := h₁.comp_measurePreserving (μ := volume) (U := complexOpenStrip)
    measurePreserving_equivRealProdCLM hl hmaps
  refine (h.congr_ae ((planarValueL_ae ℓ x).trans ?_).symm).congr_ae_deriv ?_
  · exact Eventually.of_forall fun z ↦ by simp
  · filter_upwards [planarGradientL_ae ℓ x] with z hz
    ext w
    rw [hz, ContinuousLinearEquiv.fderiv]
    simp [Complex.inner]

variable (F₀ F₁ p) in
/-- **The planar reading of a strip section.** For a continuous linear functional `ℓ` on `V`, the
map sending `x = (ξ, ξ_s, ξ_t) ∈ W^{1,p}_F(ℝ × [0, 1], V)` to `z ↦ ℓ (ξ (Re z, Im z))` on the open
strip `{0 < Im z < 1}` of `ℂ`, an element of the Sobolev space `W^{1,p}` of that planar domain with
weak gradient `ℓ ξ_s + i ℓ ξ_t` (`TauCeti.StripSobolev.value_planarW1pL_ae`,
`TauCeti.StripSobolev.gradient_planarW1pL_ae`). Its norm is at most `3 ‖ℓ‖`
(`TauCeti.StripSobolev.norm_planarW1pL_apply_le`). -/
noncomputable def planarW1pL (ℓ : V →L[ℝ] ℝ) :
    W1p F₀ F₁ p →L[ℝ] TauCeti.W1p volume complexOpenStrip p :=
  LinearMap.mkContinuous
    { toFun x := TauCeti.W1p.mk (planarValueL F₀ F₁ p ℓ x) (planarGradientL F₀ F₁ p ℓ x)
        (hasWeakFDerivOn_planar ℓ x)
      map_add' x y := TauCeti.W1p.ext_value <| by
        rw [map_add TauCeti.W1p.value, TauCeti.W1p.value_mk, TauCeti.W1p.value_mk,
          TauCeti.W1p.value_mk, map_add]
      map_smul' c x := TauCeti.W1p.ext_value <| by
        rw [map_smul TauCeti.W1p.value, TauCeti.W1p.value_mk, TauCeti.W1p.value_mk, map_smul,
          RingHom.id_apply] }
    (3 * ‖ℓ‖) fun x ↦ by
      refine (TauCeti.W1p.norm_le_norm_value_add_norm_gradient _).trans ?_
      simp only [LinearMap.coe_mk, AddHom.coe_mk, TauCeti.W1p.value_mk, TauCeti.W1p.gradient_mk]
      linarith [norm_planarValueL_le ℓ x, norm_planarGradientL_le ℓ x]

/-- The value of the planar reading `TauCeti.StripSobolev.planarW1pL` of
`x = (ξ, ξ_s, ξ_t)` is `z ↦ ℓ (ξ (Re z, Im z))`. -/
theorem value_planarW1pL_ae (ℓ : V →L[ℝ] ℝ) (x : W1p F₀ F₁ p) :
    TauCeti.W1p.value (planarW1pL F₀ F₁ p ℓ x) =ᵐ[volume.restrict (complexOpenStrip : Set ℂ)]
      fun z ↦ ℓ ((x : Lp (V × V × V) p stripMeasure) (z.re, z.im)).1 := by
  simpa [planarW1pL] using planarValueL_ae ℓ x

/-- The weak gradient of the planar reading `TauCeti.StripSobolev.planarW1pL` of
`x = (ξ, ξ_s, ξ_t)` is `z ↦ ℓ ξ_s + i ℓ ξ_t` at `(Re z, Im z)`. -/
theorem gradient_planarW1pL_ae (ℓ : V →L[ℝ] ℝ) (x : W1p F₀ F₁ p) :
    TauCeti.W1p.gradient (planarW1pL F₀ F₁ p ℓ x) =ᵐ[volume.restrict (complexOpenStrip : Set ℂ)]
      fun z ↦ ⟨ℓ ((x : Lp (V × V × V) p stripMeasure) (z.re, z.im)).2.1,
        ℓ ((x : Lp (V × V × V) p stripMeasure) (z.re, z.im)).2.2⟩ := by
  simpa [planarW1pL] using planarGradientL_ae ℓ x

/-- The planar reading by `ℓ` is bounded by `3 ‖ℓ‖`, uniformly along the strip. -/
theorem norm_planarW1pL_apply_le (ℓ : V →L[ℝ] ℝ) (x : W1p F₀ F₁ p) :
    ‖planarW1pL F₀ F₁ p ℓ x‖ ≤ 3 * ‖ℓ‖ * ‖x‖ :=
  (planarW1pL F₀ F₁ p ℓ).le_of_opNorm_le
    (LinearMap.mkContinuous_norm_le _ (by positivity) _) x

/-- Pointwise, the jet of a strip section is controlled by the jets of its planar readings by
functionals controlling the norm of `V`. -/
private theorem ae_norm_le_sum_planarW1pL {ι : Type*} [Fintype ι] (ℓ : ι → V →L[ℝ] ℝ) {C : ℝ≥0}
    (hC : ∀ v, ‖v‖ ≤ C * ∑ i, |ℓ i v|) (x : W1p F₀ F₁ p) :
    ∀ᵐ z ∂volume.restrict (complexOpenStrip : Set ℂ),
      ‖(x : Lp (V × V × V) p stripMeasure) (equivRealProdCLM z)‖ ≤
        ∑ i, (C : ℝ) *
          ‖(planarW1pL F₀ F₁ p (ℓ i) x : Sobolev1JetLp volume complexOpenStrip p) z‖ := by
  have h := ae_all_iff.2 fun i ↦ ((TauCeti.W1p.norm_apply_sq_ae (planarW1pL F₀ F₁ p (ℓ i) x)).and
    ((value_planarW1pL_ae (ℓ i) x).and (gradient_planarW1pL_ae (ℓ i) x)))
  filter_upwards [h] with z hz
  rw [equivRealProdCLM_apply]
  set a := (x : Lp (V × V × V) p stripMeasure) (z.re, z.im)
  set N : ι → ℝ := fun i ↦
    ‖(planarW1pL F₀ F₁ p (ℓ i) x : Sobolev1JetLp volume complexOpenStrip p) z‖
  -- Each component of the jet is read off by the planar jets.
  have hJ : ∀ i, |ℓ i a.1| ≤ N i ∧ |ℓ i a.2.1| ≤ N i ∧ |ℓ i a.2.2| ≤ N i := by
    intro i
    obtain ⟨hsq, hv, hg⟩ := hz i
    have hle : ∀ t : ℝ, t ^ 2 ≤ N i ^ 2 → |t| ≤ N i := fun t ht ↦
      (sq_le_sq₀ (abs_nonneg t) (norm_nonneg _)).1 (by rwa [sq_abs])
    rw [hv, hg, Real.norm_eq_abs, sq_abs] at hsq
    have hre := pow_le_pow_left₀ (abs_nonneg _)
      (abs_re_le_norm (⟨ℓ i a.2.1, ℓ i a.2.2⟩ : ℂ)) 2
    have him := pow_le_pow_left₀ (abs_nonneg _)
      (abs_im_le_norm (⟨ℓ i a.2.1, ℓ i a.2.2⟩ : ℂ)) 2
    simp only [sq_abs] at hre him
    refine ⟨hle _ ?_, hle _ ?_, hle _ ?_⟩ <;>
      nlinarith [sq_nonneg (ℓ i a.1), sq_nonneg ‖(⟨ℓ i a.2.1, ℓ i a.2.2⟩ : ℂ)‖]
  have hsum : ∀ w : V, (∀ i, |ℓ i w| ≤ N i) → ‖w‖ ≤ ∑ i, (C : ℝ) * N i := by
    intro w hw
    rw [← Finset.mul_sum]
    exact (hC w).trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hw i) C.coe_nonneg)
  rw [Prod.norm_def, Prod.norm_def]
  exact max_le (hsum _ fun i ↦ (hJ i).1)
    (max_le (hsum _ fun i ↦ (hJ i).2.1) (hsum _ fun i ↦ (hJ i).2.2))

/-- **The strip norm is controlled by planar readings.** If finitely many functionals `ℓ i`
control the norm of `V`, `‖v‖ ≤ C ∑ i |ℓ i v|` (as the real and imaginary parts of the coordinates
do on `ℂⁿ`), then `‖x‖ ≤ C ∑ i ‖planarW1pL (ℓ i) x‖`. Together with
`TauCeti.StripSobolev.norm_planarW1pL_apply_le` this says that the translation-invariant
`W^{1,p}` norm of the strip is equivalent to the planar `W^{1,p}` norm of the readings on the open
strip of `ℂ`. -/
theorem norm_le_mul_sum_norm_planarW1pL {ι : Type*} [Fintype ι] (ℓ : ι → V →L[ℝ] ℝ)
    {C : ℝ≥0} (hC : ∀ v, ‖v‖ ≤ C * ∑ i, |ℓ i v|) (x : W1p F₀ F₁ p) :
    ‖x‖ ≤ C * ∑ i, ‖planarW1pL F₀ F₁ p (ℓ i) x‖ := by
  have hmp := measurePreserving_equivRealProdCLM_complexOpenStrip
  set μ := volume.restrict (complexOpenStrip : Set ℂ)
  set J : ι → Sobolev1JetLp volume complexOpenStrip p := fun i ↦ planarW1pL F₀ F₁ p (ℓ i) x
  have hbound : eLpNorm ((x : Lp (V × V × V) p stripMeasure) ∘ equivRealProdCLM) p μ ≤
      ∑ i, ENNReal.ofReal (C * ‖J i‖) := by
    refine (eLpNorm_mono_ae_real ((Lp.aestronglyMeasurable _).comp_measurePreserving hmp)
      (ae_norm_le_sum_planarW1pL ℓ hC x)).trans ?_
    have hfun : (fun z ↦ ∑ i, (C : ℝ) * ‖J i z‖) = ∑ i, fun z ↦ (C : ℝ) * ‖J i z‖ := by
      ext z
      simp
    rw [hfun]
    refine (eLpNorm_sum_le (Fact.out : 1 ≤ p)).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    have hsmul : (fun z ↦ (C : ℝ) * ‖J i z‖) = (C : ℝ) • fun z ↦ ‖J i z‖ := by
      ext z
      rw [Pi.smul_apply, smul_eq_mul]
    rw [hsmul, eLpNorm_const_smul, eLpNorm_norm _ (Lp.aestronglyMeasurable _)]
    simp [Lp.eNorm_def, ENNReal.ofReal_mul C.coe_nonneg, Real.eNorm_eq_ofReal C.coe_nonneg]
  rw [← Submodule.norm_coe, Lp.norm_def, ← eLpNorm_comp_measurePreserving
    (Lp.aestronglyMeasurable _) hmp, Finset.mul_sum]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) (hbound.trans_eq ?_)
  rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ by positivity]
  simp only [J, Submodule.norm_coe]

/-! ### Readings in half-disc charts -/

/-- The reflection `z ↦ conj z + i` of `ℂ`, which exchanges the two edges of the strip
`0 ≤ Im z ≤ 1`. -/
private noncomputable def stripReflection : ℂ ≃ᵃⁱ[ℝ] ℂ :=
  conjLIE.toAffineIsometryEquiv.trans (AffineIsometryEquiv.constVAdd ℝ ℂ I)

@[simp]
private theorem re_stripReflection (z : ℂ) : (stripReflection z).re = z.re := by
  simp [stripReflection]

@[simp]
private theorem im_stripReflection (z : ℂ) : (stripReflection z).im = 1 - z.im := by
  simp [stripReflection]
  ring

@[simp]
private theorem stripReflection_stripReflection (z : ℂ) :
    stripReflection (stripReflection z) = z := by
  apply Complex.ext <;> simp

variable {r : ℝ}

/-- The reading of a strip section by `ℓ` along an affine isometry `g` carrying the half-disc of
radius `r` onto an open subset `Y` of the open strip of `ℂ`. -/
private noncomputable def halfDiscReadingL (ℓ : V →L[ℝ] ℝ) (g : WithLp 2 (ℝ × ℝ) ≃ᵃⁱ[ℝ] ℂ)
    {Y : Opens ℂ} (hY : Y ≤ complexOpenStrip)
    (hU : (halfDisc r : Set (WithLp 2 (ℝ × ℝ))) = g ⁻¹' Y) :
    W1p F₀ F₁ p →L[ℝ] TauCeti.W1p volume (halfDisc r) p :=
  (TauCeti.W1p.compAffineIsometryEquivL g hU).comp
    ((TauCeti.W1p.restrictL hY).comp (planarW1pL F₀ F₁ p ℓ))

private theorem halfDiscReadingL_apply (ℓ : V →L[ℝ] ℝ) (g : WithLp 2 (ℝ × ℝ) ≃ᵃⁱ[ℝ] ℂ)
    {Y : Opens ℂ} (hY : Y ≤ complexOpenStrip)
    (hU : (halfDisc r : Set (WithLp 2 (ℝ × ℝ))) = g ⁻¹' Y) (x : W1p F₀ F₁ p) :
    halfDiscReadingL ℓ g hY hU x =
      TauCeti.W1p.compAffineIsometryEquivL g hU
        (TauCeti.W1p.restrictL hY (planarW1pL F₀ F₁ p ℓ x)) :=
  rfl

private theorem value_halfDiscReadingL_ae (ℓ : V →L[ℝ] ℝ) (g : WithLp 2 (ℝ × ℝ) ≃ᵃⁱ[ℝ] ℂ)
    {Y : Opens ℂ} (hY : Y ≤ complexOpenStrip)
    (hU : (halfDisc r : Set (WithLp 2 (ℝ × ℝ))) = g ⁻¹' Y) (x : W1p F₀ F₁ p)
    {f : ℝ × ℝ → V × V × V} (hf : (x : Lp (V × V × V) p stripMeasure) =ᵐ[stripMeasure] f) :
    TauCeti.W1p.value (halfDiscReadingL (F₀ := F₀) (F₁ := F₁) (p := p) ℓ g hY hU x)
      =ᵐ[volume.restrict (halfDisc r : Set (WithLp 2 (ℝ × ℝ)))]
      fun w ↦ ℓ (f ((g w).re, (g w).im)).1 := by
  have hg := g.measurePreserving.restrict_of_preimage_eq Y.isOpen.measurableSet hU
  have hplanar : TauCeti.W1p.value (planarW1pL F₀ F₁ p ℓ x)
      =ᵐ[volume.restrict (complexOpenStrip : Set ℂ)] fun z ↦ ℓ (f (z.re, z.im)).1 := by
    filter_upwards [value_planarW1pL_ae ℓ x,
      measurePreserving_equivRealProdCLM_complexOpenStrip.quasiMeasurePreserving.ae hf] with z h₁ h₂
    rw [h₁]
    simpa using congrArg (fun v ↦ ℓ v.1) h₂
  have hrestrict := (TauCeti.W1p.value_restrictL_ae hY (planarW1pL F₀ F₁ p ℓ x)).trans
    (ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.2 hY) hplanar)
  refine (TauCeti.W1p.value_compAffineIsometryEquivL_ae g hU _).trans ?_
  exact hg.quasiMeasurePreserving.ae hrestrict

private theorem norm_halfDiscReadingL_apply_le (ℓ : V →L[ℝ] ℝ) (g : WithLp 2 (ℝ × ℝ) ≃ᵃⁱ[ℝ] ℂ)
    {Y : Opens ℂ} (hY : Y ≤ complexOpenStrip)
    (hU : (halfDisc r : Set (WithLp 2 (ℝ × ℝ))) = g ⁻¹' Y) (x : W1p F₀ F₁ p) :
    ‖halfDiscReadingL (F₀ := F₀) (F₁ := F₁) (p := p) ℓ g hY hU x‖ ≤ 3 * ‖ℓ‖ * ‖x‖ :=
  (TauCeti.W1p.norm_compAffineIsometryEquivL_le g hU _).trans <|
    (TauCeti.W1p.norm_restrictL_le hY _).trans (norm_planarW1pL_apply_le ℓ x)

/-- A reading in a half-disc chart has zero trace on the flat segment as soon as the readings of
all test sections vanish there. -/
private theorem halfDiscReadingL_mem (hp : p ≠ ∞) (hr : 0 < r) (ℓ : V →L[ℝ] ℝ)
    (g : WithLp 2 (ℝ × ℝ) ≃ᵃⁱ[ℝ] ℂ) {Y : Opens ℂ} (hY : Y ≤ complexOpenStrip)
    (hU : (halfDisc r : Set (WithLp 2 (ℝ × ℝ))) = g ⁻¹' Y)
    (hvan : ∀ ξ ∈ testSection F₀ F₁, ∀ w ∈ halfDiscFlatSegment r, ℓ (ξ ((g w).re, (g w).im)) = 0)
    (x : W1p F₀ F₁ p) :
    halfDiscReadingL ℓ g hY hU x ∈ TauCeti.W1p.halfDiscFlatTraceZeroSubmodule hp r := by
  refine jetClosure_induction (P := fun x ↦ halfDiscReadingL ℓ g hY hU x ∈
    TauCeti.W1p.halfDiscFlatTraceZeroSubmodule hp r)
    ((TauCeti.W1p.isClosed_halfDiscFlatTraceZeroSubmodule hp r).preimage
      (halfDiscReadingL ℓ g hY hU).continuous) (fun ξ ↦ ?_) x
  · have hc : Continuous fun w ↦ ℓ (jet (ξ : ℝ × ℝ → V) ((g w).re, (g w).im)).1 := by
      simp only [jet_apply]
      exact ℓ.continuous.comp ((HasLpJets.differentiable p _ ξ.property).continuous.comp
        ((continuous_re.comp g.continuous).prodMk (continuous_im.comp g.continuous)))
    rw [TauCeti.W1p.mem_halfDiscFlatTraceZeroSubmodule_iff_of_continuousOn hp hr hc.continuousOn
      (value_halfDiscReadingL_ae ℓ g hY hU _ (by rw [coe_toJetClosure]; exact coeFn_jetLp p ξ))]
    intro w hw
    simpa only [jet_apply] using hvan ξ ξ.property w hw

/-- The upper half-disc of radius `r ≤ 1` about a real point lies in the open strip of `ℂ`. -/
private theorem upperHalfDisc_le_complexOpenStrip (c : ℝ) (hr : r ≤ 1) :
    upperHalfDisc c r ≤ complexOpenStrip := fun z hz ↦ by
  obtain ⟨hz, him⟩ : z ∈ ball (c : ℂ) r ∧ 0 < z.im := by
    simpa [upperHalfDisc, Opens.mem_upperHalf] using hz
  refine ⟨him, ?_⟩
  have := (abs_im_le_norm (z - c)).trans_lt (mem_ball_iff_norm.1 hz)
  simp only [sub_im, ofReal_im, sub_zero] at this
  exact (le_abs_self _).trans_lt (this.trans_le hr)

variable (F₀ F₁ p) in
/-- **The reading of a strip section in a half-disc chart at the edge `t = 0`.** For
`x = (ξ, ξ_s, ξ_t) ∈ W^{1,p}_F(ℝ × [0, 1], V)`, a functional `ℓ` on `V`, a real point `c` and
`0 < r ≤ 1`, the function `w ↦ ℓ (ξ (c + w₂, w₁))` on the model half-disc `TauCeti.halfDisc r`,
whose first coordinate is the normal one. This is `ℓ ∘ ξ` read in the chart
`TauCeti.halfDiscChart c` of the upper half-disc of radius `r` about `c`, and it lies in
`W^{1,p}(halfDisc r)` with norm at most `3 ‖ℓ‖ ‖x‖`, uniformly in `c`
(`TauCeti.StripSobolev.norm_halfDiscReadingAtZeroL_apply_le`). -/
noncomputable def halfDiscReadingAtZeroL (ℓ : V →L[ℝ] ℝ) (c : ℝ) (hr : r ≤ 1) :
    W1p F₀ F₁ p →L[ℝ] TauCeti.W1p volume (halfDisc r) p :=
  halfDiscReadingL ℓ (halfDiscChart c).symm (upperHalfDisc_le_complexOpenStrip c hr)
    (halfDiscChart_symm_preimage (by simp) r)

/-- The value of `TauCeti.StripSobolev.halfDiscReadingAtZeroL` is `w ↦ ℓ (ξ (c + w₂, w₁))`. -/
theorem value_halfDiscReadingAtZeroL_ae (ℓ : V →L[ℝ] ℝ) (c : ℝ) (hr : r ≤ 1) (x : W1p F₀ F₁ p) :
    TauCeti.W1p.value (halfDiscReadingAtZeroL F₀ F₁ p ℓ c hr x)
      =ᵐ[volume.restrict (halfDisc r : Set (WithLp 2 (ℝ × ℝ)))]
      fun w ↦ ℓ ((x : Lp (V × V × V) p stripMeasure) (c + w.snd, w.fst)).1 := by
  filter_upwards [value_halfDiscReadingL_ae ℓ _ _ _ x (ae_eq_refl _)] with w hw
  rw [halfDiscReadingAtZeroL, hw]
  simp [add_comm]

/-- The half-disc reading at the edge `t = 0` is bounded by `3 ‖ℓ‖`, uniformly in the centre. -/
theorem norm_halfDiscReadingAtZeroL_apply_le (ℓ : V →L[ℝ] ℝ) (c : ℝ) (hr : r ≤ 1)
    (x : W1p F₀ F₁ p) :
    ‖halfDiscReadingAtZeroL F₀ F₁ p ℓ c hr x‖ ≤ 3 * ‖ℓ‖ * ‖x‖ :=
  norm_halfDiscReadingL_apply_le ℓ _ _ _ x

/-- **The boundary condition at `t = 0` in a half-disc chart.** If `ℓ` vanishes on `F₀`, the
half-disc reading at the edge `t = 0` of every element of `W^{1,p}_F(ℝ × [0, 1], V)`, `p < ∞`,
has zero trace on the flat segment. -/
theorem halfDiscReadingAtZeroL_mem_halfDiscFlatTraceZeroSubmodule (hp : p ≠ ∞) (hr₀ : 0 < r)
    {ℓ : V →L[ℝ] ℝ} (hℓ : ∀ v ∈ F₀, ℓ v = 0) (c : ℝ) (hr : r ≤ 1) (x : W1p F₀ F₁ p) :
    halfDiscReadingAtZeroL F₀ F₁ p ℓ c hr x ∈ TauCeti.W1p.halfDiscFlatTraceZeroSubmodule hp r := by
  refine halfDiscReadingL_mem hp hr₀ ℓ _ _ _ (fun ξ hξ w hw ↦ hℓ _ ?_) x
  have him : ((halfDiscChart (c : ℂ)).symm w).im = 0 := by
    rw [im_halfDiscChart_symm (by simp)]
    exact (mem_halfDiscFlatSegment.1 hw).2
  rw [him]
  exact (mem_testSection_iff.1 hξ).2.1 _

/-- The affine isometry of the half-disc reading at the edge `t = 1`: the chart at `c` followed by
the reflection exchanging the edges of the strip. -/
private noncomputable def halfDiscChartAtOne (c : ℝ) : WithLp 2 (ℝ × ℝ) ≃ᵃⁱ[ℝ] ℂ :=
  (halfDiscChart c).symm.trans stripReflection

/-- The image of the upper half-disc of radius `r` about `c` under the reflection of the strip. -/
private noncomputable def reflectedHalfDisc (c r : ℝ) : Opens ℂ :=
  ⟨stripReflection ⁻¹' upperHalfDisc c r,
    (upperHalfDisc c r).isOpen.preimage stripReflection.continuous⟩

private theorem reflectedHalfDisc_le (c : ℝ) (hr : r ≤ 1) :
    reflectedHalfDisc c r ≤ complexOpenStrip := fun z hz ↦ by
  have h := upperHalfDisc_le_complexOpenStrip c hr hz
  rw [mem_complexOpenStrip, im_stripReflection] at h
  exact ⟨by linarith [h.2], by linarith [h.1]⟩

private theorem halfDiscChartAtOne_preimage (c r : ℝ) :
    (halfDisc r : Set (WithLp 2 (ℝ × ℝ))) = halfDiscChartAtOne c ⁻¹' reflectedHalfDisc c r := by
  rw [halfDiscChart_symm_preimage (x := (c : ℂ)) (by simp) r]
  ext w
  simp [halfDiscChartAtOne, reflectedHalfDisc]

variable (F₀ F₁ p) in
/-- **The reading of a strip section in a half-disc chart at the edge `t = 1`.** For
`x = (ξ, ξ_s, ξ_t) ∈ W^{1,p}_F(ℝ × [0, 1], V)`, a functional `ℓ` on `V`, a real point `c` and
`0 < r ≤ 1`, the function `w ↦ ℓ (ξ (c + w₂, 1 - w₁))` on the model half-disc
`TauCeti.halfDisc r`. This is `ℓ ∘ ξ` read in the chart at `c + i` of the reflected strip
`z ↦ conj z + i`, and it lies in `W^{1,p}(halfDisc r)` with norm at most `3 ‖ℓ‖ ‖x‖`, uniformly
in `c` (`TauCeti.StripSobolev.norm_halfDiscReadingAtOneL_apply_le`). -/
noncomputable def halfDiscReadingAtOneL (ℓ : V →L[ℝ] ℝ) (c : ℝ) (hr : r ≤ 1) :
    W1p F₀ F₁ p →L[ℝ] TauCeti.W1p volume (halfDisc r) p :=
  halfDiscReadingL ℓ (halfDiscChartAtOne c) (reflectedHalfDisc_le c hr)
    (halfDiscChartAtOne_preimage c r)

/-- The value of `TauCeti.StripSobolev.halfDiscReadingAtOneL` is `w ↦ ℓ (ξ (c + w₂, 1 - w₁))`. -/
theorem value_halfDiscReadingAtOneL_ae (ℓ : V →L[ℝ] ℝ) (c : ℝ) (hr : r ≤ 1) (x : W1p F₀ F₁ p) :
    TauCeti.W1p.value (halfDiscReadingAtOneL F₀ F₁ p ℓ c hr x)
      =ᵐ[volume.restrict (halfDisc r : Set (WithLp 2 (ℝ × ℝ)))]
      fun w ↦ ℓ ((x : Lp (V × V × V) p stripMeasure) (c + w.snd, 1 - w.fst)).1 := by
  filter_upwards [value_halfDiscReadingL_ae ℓ _ _ _ x (ae_eq_refl _)] with w hw
  rw [halfDiscReadingAtOneL, hw]
  simp [halfDiscChartAtOne, add_comm]

/-- The half-disc reading at the edge `t = 1` is bounded by `3 ‖ℓ‖`, uniformly in the centre. -/
theorem norm_halfDiscReadingAtOneL_apply_le (ℓ : V →L[ℝ] ℝ) (c : ℝ) (hr : r ≤ 1)
    (x : W1p F₀ F₁ p) :
    ‖halfDiscReadingAtOneL F₀ F₁ p ℓ c hr x‖ ≤ 3 * ‖ℓ‖ * ‖x‖ :=
  norm_halfDiscReadingL_apply_le ℓ _ _ _ x

/-- **The boundary condition at `t = 1` in a half-disc chart.** If `ℓ` vanishes on `F₁`, the
half-disc reading at the edge `t = 1` of every element of `W^{1,p}_F(ℝ × [0, 1], V)`, `p < ∞`,
has zero trace on the flat segment. -/
theorem halfDiscReadingAtOneL_mem_halfDiscFlatTraceZeroSubmodule (hp : p ≠ ∞) (hr₀ : 0 < r)
    {ℓ : V →L[ℝ] ℝ} (hℓ : ∀ v ∈ F₁, ℓ v = 0) (c : ℝ) (hr : r ≤ 1) (x : W1p F₀ F₁ p) :
    halfDiscReadingAtOneL F₀ F₁ p ℓ c hr x ∈ TauCeti.W1p.halfDiscFlatTraceZeroSubmodule hp r := by
  refine halfDiscReadingL_mem hp hr₀ ℓ _ _ _ (fun ξ hξ w hw ↦ hℓ _ ?_) x
  have him : (halfDiscChartAtOne c w).im = 1 := by
    simp [halfDiscChartAtOne, (mem_halfDiscFlatSegment.1 hw).2]
  rw [him]
  exact (mem_testSection_iff.1 hξ).2.2.1 _

/-! ### The boundary conditions in the planar sense -/

/-- A half-disc about a real point inside the strip `0 ≤ Im z < 1` has radius less than `1`. -/
private theorem lt_one_of_closedBall_inter_subset {c : ℂ} (hc : c.im = 0) (hr : 0 < r)
    (hsub : closedBall c r ∩ {z | 0 ≤ z.im} ⊆ im ⁻¹' Ico 0 1) : r < 1 := by
  have hmem : c + r * I ∈ closedBall c r ∩ {z | 0 ≤ z.im} := by
    refine ⟨?_, ?_⟩
    · simp [dist_eq_norm, abs_of_pos hr]
    · simp [hc, hr.le]
  simpa [hc] using (hsub hmem).2

/-- **The lower boundary condition of the strip, in the planar sense.** For `p < ∞` and a closed
subspace `L ⊇ F₀`, the planar reading `z ↦ ξ (Re z, Im z)` of every
`x = (ξ, ξ_s, ξ_t) ∈ W^{1,p}_F(ℝ × [0, 1], V)` has trace on the real axis in `L`, in the sense of
`TauCeti.HasRealAxisTraceIn` on the relatively open part `0 ≤ Im z < 1` of the closed upper
half-plane. The witnesses are the half-disc readings
`TauCeti.StripSobolev.halfDiscReadingAtZeroL`. -/
theorem hasRealAxisTraceIn_of_mem_W1p (hp : p ≠ ∞) {L : ClosedSubmodule ℝ V}
    (hL : ∀ v ∈ F₀, v ∈ L) (x : W1p F₀ F₁ p) :
    HasRealAxisTraceIn hp (im ⁻¹' Ico 0 1) L
      fun z ↦ ((x : Lp (V × V × V) p stripMeasure) (z.re, z.im)).1 := by
  refine (hasRealAxisTraceIn_def _ _ _).2 fun ℓ hℓ ↦ (hasZeroRealAxisTrace_def _ _).2
    fun c hc r hr hsub ↦ ?_
  have hr₁ := (lt_one_of_closedBall_inter_subset hc hr hsub).le
  refine ⟨halfDiscReadingAtZeroL F₀ F₁ p ℓ c.re hr₁ x,
    halfDiscReadingAtZeroL_mem_halfDiscFlatTraceZeroSubmodule hp hr (fun v hv ↦ hℓ v (hL v hv))
      c.re hr₁ x, ?_⟩
  filter_upwards [value_halfDiscReadingAtZeroL_ae ℓ c.re hr₁ x] with w hw
  rw [hw]
  simp [hc, add_comm]

/-- **The upper boundary condition of the strip, in the planar sense.** For `p < ∞` and a closed
subspace `L ⊇ F₁`, the reflected planar reading `z ↦ ξ (Re z, 1 - Im z)` of every
`x = (ξ, ξ_s, ξ_t) ∈ W^{1,p}_F(ℝ × [0, 1], V)` has trace on the real axis in `L`, in the sense of
`TauCeti.HasRealAxisTraceIn` on `0 ≤ Im z < 1`. The witnesses are the half-disc readings
`TauCeti.StripSobolev.halfDiscReadingAtOneL`. -/
theorem hasRealAxisTraceIn_one_sub_of_mem_W1p (hp : p ≠ ∞) {L : ClosedSubmodule ℝ V}
    (hL : ∀ v ∈ F₁, v ∈ L) (x : W1p F₀ F₁ p) :
    HasRealAxisTraceIn hp (im ⁻¹' Ico 0 1) L
      fun z ↦ ((x : Lp (V × V × V) p stripMeasure) (z.re, 1 - z.im)).1 := by
  refine (hasRealAxisTraceIn_def _ _ _).2 fun ℓ hℓ ↦ (hasZeroRealAxisTrace_def _ _).2
    fun c hc r hr hsub ↦ ?_
  have hr₁ := (lt_one_of_closedBall_inter_subset hc hr hsub).le
  refine ⟨halfDiscReadingAtOneL F₀ F₁ p ℓ c.re hr₁ x,
    halfDiscReadingAtOneL_mem_halfDiscFlatTraceZeroSubmodule hp hr (fun v hv ↦ hℓ v (hL v hv))
      c.re hr₁ x, ?_⟩
  filter_upwards [value_halfDiscReadingAtOneL_ae ℓ c.re hr₁ x] with w hw
  rw [hw]
  simp [hc, add_comm]

/-- **The planar reading of `TauCeti.StripSobolev.ofPlanarW1p0L`.** The planar reading by `ℓ` of
the strip section `(s, t) ↦ u (s + i t) e` of `u ∈ W^{1,p}_0` of the open strip of `ℂ` is
`ℓ e • u`. -/
@[simp]
theorem planarW1pL_ofPlanarW1p0L (ℓ : V →L[ℝ] ℝ) (e : V) (u : W1p0 volume complexOpenStrip p) :
    planarW1pL F₀ F₁ p ℓ (ofPlanarW1p0L F₀ F₁ p e u) =
      ℓ e • (u : TauCeti.W1p volume complexOpenStrip p) := by
  refine TauCeti.W1p.ext_value (Lp.ext ?_)
  filter_upwards [value_planarW1pL_ae ℓ (ofPlanarW1p0L F₀ F₁ p e u),
    measurePreserving_equivRealProdCLM_complexOpenStrip.quasiMeasurePreserving.ae
      (coe_ofPlanarW1p0L_ae (F₀ := F₀) (F₁ := F₁) e u),
    TauCeti.W1p.value_smul_ae (ℓ e) (u : TauCeti.W1p volume complexOpenStrip p)] with w hw hu hs
  rw [ContinuousLinearEquiv.symm_apply_apply, equivRealProdCLM_apply] at hu
  rw [hw, hs, hu]
  simp [mul_comm]

/-- A function of `W^{1,p}_0(halfDisc r)`, read through an affine isometry `g` onto an open subset
of the open strip of `ℂ`, is the reading of a strip section `(s, t) ↦ u (g⁻¹ (s + i t)) e`. -/
private theorem exists_halfDiscReadingL_eq_smul (g : WithLp 2 (ℝ × ℝ) ≃ᵃⁱ[ℝ] ℂ) {Y : Opens ℂ}
    (hY : Y ≤ complexOpenStrip) (hU : (halfDisc r : Set (WithLp 2 (ℝ × ℝ))) = g ⁻¹' Y)
    {u : TauCeti.W1p volume (halfDisc r) p} (hu : u ∈ w1p0Submodule volume (halfDisc r) p)
    (e : V) :
    ∃ x : W1p F₀ F₁ p, (∀ ℓ : V →L[ℝ] ℝ, halfDiscReadingL ℓ g hY hU x = ℓ e • u) ∧
      ‖x‖ ≤ ‖e‖ * ‖u‖ := by
  have hYU : (Y : Set ℂ) = g.symm ⁻¹' (halfDisc r : Set (WithLp 2 (ℝ × ℝ))) := by
    rw [hU]
    ext z
    simp
  set v := TauCeti.W1p.compAffineIsometryEquivL g.symm hYU u
  have hv : v ∈ w1p0Submodule volume Y p :=
    TauCeti.W1p.compAffineIsometryEquivL_mem_w1p0Submodule _ _ hu
  refine ⟨ofPlanarW1p0L F₀ F₁ p e (W1p0.extendByZeroL hY ⟨v, hv⟩), fun ℓ ↦ ?_, ?_⟩
  · have hvu : TauCeti.W1p.compAffineIsometryEquivL g hU v = u := by
      simpa using TauCeti.W1p.compAffineIsometryEquivL_symm_compAffineIsometryEquivL g.symm hYU
        (by simpa using hU) u
    simp [halfDiscReadingL_apply, W1p0.restrictL_extendByZeroL, hvu]
  · refine (norm_ofPlanarW1p0L_apply_le e _).trans ?_
    rw [W1p0.norm_extendByZeroL]
    gcongr
    exact TauCeti.W1p.norm_compAffineIsometryEquivL_le _ _ u

/-- **Functions of zero boundary values on a half-disc come from the strip, at the edge `t = 0`.**
For `u ∈ W^{1,p}_0(halfDisc r)`, `r ≤ 1`, a real point `c` and `e ∈ V`, there is a strip
section `x ∈ W^{1,p}_F(ℝ × [0, 1], V)`, for any boundary conditions, whose half-disc readings at
the edge `t = 0` are `ℓ e • u`, with `‖x‖ ≤ ‖e‖ ‖u‖`. It is `(s, t) ↦ u (t, s - c) e`, extended by
zero. -/
theorem exists_halfDiscReadingAtZeroL_eq_smul_of_mem_w1p0Submodule (c : ℝ) (hr : r ≤ 1)
    {u : TauCeti.W1p volume (halfDisc r) p} (hu : u ∈ w1p0Submodule volume (halfDisc r) p)
    (e : V) :
    ∃ x : W1p F₀ F₁ p, (∀ ℓ : V →L[ℝ] ℝ, halfDiscReadingAtZeroL F₀ F₁ p ℓ c hr x = ℓ e • u) ∧
      ‖x‖ ≤ ‖e‖ * ‖u‖ :=
  exists_halfDiscReadingL_eq_smul _ _ _ hu e

/-- **Functions of zero boundary values on a half-disc come from the strip, at the edge `t = 1`.**
For `u ∈ W^{1,p}_0(halfDisc r)`, `r ≤ 1`, a real point `c` and `e ∈ V`, there is a strip
section `x ∈ W^{1,p}_F(ℝ × [0, 1], V)`, for any boundary conditions, whose half-disc readings at
the edge `t = 1` are `ℓ e • u`, with `‖x‖ ≤ ‖e‖ ‖u‖`. It is `(s, t) ↦ u (1 - t, s - c) e`, extended
by zero. -/
theorem exists_halfDiscReadingAtOneL_eq_smul_of_mem_w1p0Submodule (c : ℝ) (hr : r ≤ 1)
    {u : TauCeti.W1p volume (halfDisc r) p} (hu : u ∈ w1p0Submodule volume (halfDisc r) p)
    (e : V) :
    ∃ x : W1p F₀ F₁ p, (∀ ℓ : V →L[ℝ] ℝ, halfDiscReadingAtOneL F₀ F₁ p ℓ c hr x = ℓ e • u) ∧
      ‖x‖ ≤ ‖e‖ * ‖u‖ :=
  exists_halfDiscReadingL_eq_smul _ _ _ hu e

/-- **Compactly supported half-disc functions of zero trace come from the strip, at the edge
`t = 0`.** Let `p < ∞`, `r ≤ 1` and `ρ < r`. A function `u ∈ W^{1,p}(halfDisc r)` with zero
trace on the flat segment that vanishes outside `closedBall 0 ρ` is, for every `e ∈ V`, the
reading at the edge `t = 0` of a strip section: there is `x ∈ W^{1,p}_F(ℝ × [0, 1], V)`, for any
boundary conditions, with `halfDiscReadingAtZeroL F₀ F₁ p ℓ c hr x = ℓ e • u` for every `ℓ` and
`‖x‖ ≤ ‖e‖ ‖u‖`. This is a converse of
`TauCeti.StripSobolev.halfDiscReadingAtZeroL_mem_halfDiscFlatTraceZeroSubmodule`. -/
theorem exists_halfDiscReadingAtZeroL_eq_smul (hp : p ≠ ∞) {ρ : ℝ} (hρr : ρ < r) (c : ℝ)
    (hr : r ≤ 1) {u : TauCeti.W1p volume (halfDisc r) p}
    (hu : u ∈ TauCeti.W1p.halfDiscFlatTraceZeroSubmodule hp r)
    (hρ : TauCeti.W1p.value u =ᵐ[volume.restrict
      ((halfDisc r : Set (WithLp 2 (ℝ × ℝ))) ∩ (closedBall 0 ρ)ᶜ)] 0) (e : V) :
    ∃ x : W1p F₀ F₁ p, (∀ ℓ : V →L[ℝ] ℝ, halfDiscReadingAtZeroL F₀ F₁ p ℓ c hr x = ℓ e • u) ∧
      ‖x‖ ≤ ‖e‖ * ‖u‖ :=
  exists_halfDiscReadingAtZeroL_eq_smul_of_mem_w1p0Submodule c hr
    (TauCeti.W1p.mem_w1p0Submodule_of_mem_halfDiscFlatTraceZeroSubmodule hp hρr hu hρ) e

/-- **Compactly supported half-disc functions of zero trace come from the strip, at the edge
`t = 1`.** Let `p < ∞`, `r ≤ 1` and `ρ < r`. A function `u ∈ W^{1,p}(halfDisc r)` with zero
trace on the flat segment that vanishes outside `closedBall 0 ρ` is, for every `e ∈ V`, the
reading at the edge `t = 1` of a strip section: there is `x ∈ W^{1,p}_F(ℝ × [0, 1], V)`, for any
boundary conditions, with `halfDiscReadingAtOneL F₀ F₁ p ℓ c hr x = ℓ e • u` for every `ℓ` and
`‖x‖ ≤ ‖e‖ ‖u‖`. This is a converse of
`TauCeti.StripSobolev.halfDiscReadingAtOneL_mem_halfDiscFlatTraceZeroSubmodule`. -/
theorem exists_halfDiscReadingAtOneL_eq_smul (hp : p ≠ ∞) {ρ : ℝ} (hρr : ρ < r) (c : ℝ)
    (hr : r ≤ 1) {u : TauCeti.W1p volume (halfDisc r) p}
    (hu : u ∈ TauCeti.W1p.halfDiscFlatTraceZeroSubmodule hp r)
    (hρ : TauCeti.W1p.value u =ᵐ[volume.restrict
      ((halfDisc r : Set (WithLp 2 (ℝ × ℝ))) ∩ (closedBall 0 ρ)ᶜ)] 0) (e : V) :
    ∃ x : W1p F₀ F₁ p, (∀ ℓ : V →L[ℝ] ℝ, halfDiscReadingAtOneL F₀ F₁ p ℓ c hr x = ℓ e • u) ∧
      ‖x‖ ≤ ‖e‖ * ‖u‖ :=
  exists_halfDiscReadingAtOneL_eq_smul_of_mem_w1p0Submodule c hr
    (TauCeti.W1p.mem_w1p0Submodule_of_mem_halfDiscFlatTraceZeroSubmodule hp hρr hu hρ) e

end TauCeti.StripSobolev

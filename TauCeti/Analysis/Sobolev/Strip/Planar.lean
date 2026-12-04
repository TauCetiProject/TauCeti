/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Strip.WeakDeriv
public import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
public import TauCeti.Analysis.Sobolev.W1p.Restriction
public import TauCeti.Analysis.Sobolev.Local.Trace.FlatSegment
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Measure.Haar.Prod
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

The comparison in the other direction, that a compactly supported element of `W^{1,p}` of a
half-disc with zero trace comes from an element of the strip, is not proved here.

## Main definitions

* `TauCeti.StripSobolev.complexOpenStrip`: the open strip `{0 < Im z < 1}` of `ℂ`.
* `TauCeti.StripSobolev.planarW1pL`: the planar reading of a strip section by a functional.
* `TauCeti.StripSobolev.halfDiscReadingAtZeroL`, `TauCeti.StripSobolev.halfDiscReadingAtOneL`: the
  readings in half-disc charts at the two edges.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Appendix B.1
  (Sobolev spaces on surfaces) and Appendix B.4 (totally real boundary conditions on the
  half-disc).
-/

public section

open MeasureTheory Set Filter Topology TopologicalSpace Complex Metric
open scoped ENNReal NNReal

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
        rw [TauCeti.W1p.value_add, TauCeti.W1p.value_mk, TauCeti.W1p.value_mk,
          TauCeti.W1p.value_mk, map_add]
      map_smul' c x := TauCeti.W1p.ext_value <| by
        rw [TauCeti.W1p.value_smul, TauCeti.W1p.value_mk, TauCeti.W1p.value_mk, map_smul,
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
    rw [hsmul, eLpNorm_const_smul, eLpNorm_norm _ (Lp.aestronglyMeasurable _),
      ENNReal.ofReal_mul C.coe_nonneg, ofReal_norm, Lp.eNorm_def, Real.eNorm_eq_ofReal C.coe_nonneg]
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
    simp only [h₁]
    simp_all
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
  halfDiscReadingL ℓ (halfDiscChart c).symm (Y := upperHalfDisc c r) (fun z hz ↦ by
      obtain ⟨hz, him⟩ : z ∈ ball (c : ℂ) r ∧ 0 < z.im := by
        simpa [upperHalfDisc, Opens.mem_upperHalf] using hz
      refine ⟨him, ?_⟩
      have := (abs_im_le_norm (z - c)).trans_lt (mem_ball_iff_norm.1 hz)
      simp only [sub_im, ofReal_im, sub_zero] at this
      exact (le_abs_self _).trans_lt (this.trans_le hr))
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
  obtain ⟨hz, him⟩ : stripReflection z ∈ ball (c : ℂ) r ∧ 0 < (stripReflection z).im := by
    simpa [reflectedHalfDisc, upperHalfDisc, Opens.mem_upperHalf] using hz
  rw [im_stripReflection] at him
  have := (abs_im_le_norm (stripReflection z - c)).trans_lt (mem_ball_iff_norm.1 hz)
  simp only [sub_im, ofReal_im, sub_zero, im_stripReflection] at this
  exact ⟨by linarith [le_abs_self (1 - z.im)], by linarith⟩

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
    rw [halfDiscChartAtOne, AffineIsometryEquiv.coe_trans, Function.comp_apply, im_stripReflection,
      im_halfDiscChart_symm (by simp), (mem_halfDiscFlatSegment.1 hw).2, sub_zero]
  rw [him]
  exact (mem_testSection_iff.1 hξ).2.2.1 _

/-! ### The boundary conditions in the planar sense -/

/-- A half-disc about a real point inside the strip `0 ≤ Im z < 1` has radius less than `1`. -/
private theorem lt_one_of_closedBall_inter_subset {c : ℂ} (hc : c.im = 0) (hr : 0 < r)
    (hsub : closedBall c r ∩ {z | 0 ≤ z.im} ⊆ im ⁻¹' Ico 0 1) : r < 1 := by
  have hmem : c + r * I ∈ closedBall c r ∩ {z | 0 ≤ z.im} := by
    refine ⟨?_, ?_⟩
    · rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_I, mul_one,
        norm_real, Real.norm_of_nonneg hr.le]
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

end TauCeti.StripSobolev

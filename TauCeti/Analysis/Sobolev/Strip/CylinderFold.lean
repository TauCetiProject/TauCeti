/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Cylinder.W1p
public import TauCeti.Analysis.Sobolev.Strip.Frame
public import TauCeti.Analysis.Sobolev.Strip.W1p
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.MeasureTheory.Function.Lp.Precomposition
import TauCeti.MeasureTheory.Measure.Real

/-!
# Folding sections of the cylinder onto the strip

The cylinder `ℝ × S¹` is the double of the strip `ℝ × [0, 1]` along its two edges: up to a
dilation by the factor `2`, the strip is the quotient of the cylinder by the reflection
`(s, t) ↦ (s, -t)`. The fold has the two sheets `(s, t) ↦ (s / 2, t / 2)` and
`(s, t) ↦ (s / 2, 1 - t / 2)`, sections of the quotient map from the strip into the two halves of
the fundamental domain `ℝ × [0, 1]` of the cylinder. They meet over the edges `t = 0` and `t = 1`.

Let `Θ₀ t` and `Θ₁ t` be families of linear maps `F → V`. This file studies the operator

`η ↦ ((s, t) ↦ Θ₀(t) η(s / 2, t / 2) + Θ₁(t) η(s / 2, 1 - t / 2))`

from sections of the cylinder with fibre `F` to sections of the strip with fibre `V`
(`TauCeti.StripSobolev.cylinderFold`). When `Θ₀ 0 + Θ₁ 0` takes values in a subspace `F₀` and
`Θ₀ 1 + Θ₁ 1` in a subspace `F₁`, it takes test sections of the cylinder to test sections of the
strip with boundary values in `F₀` and `F₁`, and extends to the Sobolev spaces `W^{1,p}`. It
transfers solvability of first-order equations from the cylinder, which has no boundary, to the
strip with boundary conditions: the reflection principle for Cauchy--Riemann equations with totally
real boundary conditions is of this form, with `Θ₁` the composition of a frame with the reflection
in the boundary condition.

## Main definitions

* `TauCeti.StripSobolev.cylinderFoldL`: the fold on `Lᵖ`, with essentially bounded coefficients.
* `TauCeti.StripSobolev.cylinderFold`: the fold of a section.
* `TauCeti.StripSobolev.cylinderFoldJetCoeff`: the action of a sheet of the fold on jets.
* `TauCeti.StripSobolev.cylinderFoldW1p`: the fold as an operator from `W^{1,p}(ℝ × S¹, F)` to the
  Sobolev space `W^{1,p}` of the strip with boundary values in `F₀` and `F₁`.

## Main results

* `TauCeti.StripSobolev.surjective_cylinderFoldL`: the fold is onto `Lᵖ` of the strip when its
  first coefficient has a bounded right inverse.
* `TauCeti.StripSobolev.jet_cylinderFold`: the jet of a fold is the fold of the jet.
* `TauCeti.StripSobolev.jetOperator_cylinderFoldL`: the fold intertwines first-order operators whose
  coefficients correspond on the two sheets.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Appendix B, on elliptic estimates for the Cauchy--Riemann
  operator with totally real boundary conditions by reflection.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace TauCeti.StripSobolev

variable {E F V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-! ### The two sheets of the fold -/

/-- A sheet `(s, t) ↦ (s / 2, c t + d)` with `|c| ≥ 1 / 2` which maps `[0, 1]` into itself pushes
the strip measure forward to at most four times itself. -/
private theorem map_sheet_le {c d : ℝ} (hc : 1 / 2 ≤ |c|)
    (hcd : MapsTo (fun t ↦ c * t + d) (Icc 0 1) (Icc 0 1)) :
    stripMeasure.map (fun z : ℝ × ℝ ↦ (2⁻¹ * z.1 + 0, c * z.2 + d)) ≤
      (4 : ℝ≥0∞) • stripMeasure := by
  have hc₀ : c ≠ 0 := fun h ↦ by norm_num [h] at hc
  have hc₂ : |c|⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (abs_pos.2 hc₀) two_pos]
    linarith
  refine (map_restrict_mul_add_prod_mul_add_le (inv_ne_zero two_ne_zero) hc₀ 0 d
    (S := univ ×ˢ Icc 0 1) (T := univ ×ˢ Icc 0 1) (MeasurableSet.univ.prod measurableSet_Icc)
    fun z hz ↦ ⟨mem_univ _, hcd hz.2⟩).trans (IsOrderedSMul.smul_le_smul_right _ _ ?_ _)
  rw [inv_inv, abs_two, abs_inv, ← ENNReal.ofReal_mul zero_le_two,
    show (4 : ℝ≥0∞) = ENNReal.ofReal (2 * 2) by norm_num]
  exact ENNReal.ofReal_le_ofReal (by gcongr)

/-- The first sheet `(s, t) ↦ (s / 2, t / 2)` pushes the strip measure forward to at most four times
itself. -/
private theorem map_half_le :
    stripMeasure.map (fun z : ℝ × ℝ ↦ (z.1 / 2, z.2 / 2)) ≤ (4 : ℝ≥0∞) • stripMeasure := by
  have h : (fun z : ℝ × ℝ ↦ (z.1 / 2, z.2 / 2)) = fun z ↦ (2⁻¹ * z.1 + 0, 2⁻¹ * z.2 + 0) :=
    funext fun z ↦ Prod.ext (by ring) (by ring)
  rw [h]
  exact map_sheet_le (by norm_num) fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- The second sheet `(s, t) ↦ (s / 2, 1 - t / 2)` pushes the strip measure forward to at most four
times itself. -/
private theorem map_one_sub_half_le :
    stripMeasure.map (fun z : ℝ × ℝ ↦ (z.1 / 2, 1 - z.2 / 2)) ≤ (4 : ℝ≥0∞) • stripMeasure := by
  have h : (fun z : ℝ × ℝ ↦ (z.1 / 2, 1 - z.2 / 2)) = fun z ↦ (2⁻¹ * z.1 + 0, -2⁻¹ * z.2 + 1) :=
    funext fun z ↦ Prod.ext (by ring) (by ring)
  rw [h]
  exact map_sheet_le (by norm_num) fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩

/-! ### Folding `Lᵖ` sections -/

section Lp

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {A₀ A₁ : ℝ × ℝ → E →L[ℝ] V}

/-- **Folding `Lᵖ` sections of the cylinder onto the strip.** For essentially bounded fields `A₀`
and `A₁` of linear maps `E → V`, the operator
`(L f)(s, t) = A₀(s, t) f(s / 2, t / 2) + A₁(s, t) f(s / 2, 1 - t / 2)` on `Lᵖ` of the strip
`ℝ × [0, 1]`, the fundamental domain of the cylinder `ℝ × S¹`
(`TauCeti.StripSobolev.coeFn_cylinderFoldL`). -/
def cylinderFoldL (hA₀ : MemLp A₀ ∞ stripMeasure) (hA₁ : MemLp A₁ ∞ stripMeasure) :
    Lp E p stripMeasure →L[ℝ] Lp V p stripMeasure :=
  (Lp.operatorMultiplication p (hA₀.toLp A₀)).comp
      (Lp.compOfMapLeSmul ℝ (by fun_prop) (by norm_num) map_half_le) +
    (Lp.operatorMultiplication p (hA₁.toLp A₁)).comp
      (Lp.compOfMapLeSmul ℝ (by fun_prop) (by norm_num) map_one_sub_half_le)

/-- A property that holds almost everywhere on the strip holds almost everywhere on both sheets
`(s / 2, t / 2)` and `(s / 2, 1 - t / 2)` of the fold. -/
private theorem ae_sheets_of_ae {P : ℝ × ℝ → Prop} (h : ∀ᵐ z ∂stripMeasure, P z) :
    ∀ᵐ z ∂stripMeasure, P (z.1 / 2, z.2 / 2) ∧ P (z.1 / 2, 1 - z.2 / 2) :=
  ((QuasiMeasurePreserving.of_map_le_smul (by fun_prop) map_half_le).ae h).and
    ((QuasiMeasurePreserving.of_map_le_smul (by fun_prop) map_one_sub_half_le).ae h)

/-- The fold acts pointwise: `(L f)(s, t) = A₀(s, t) f(s / 2, t / 2) + A₁(s, t) f(s / 2, 1 - t / 2)`
almost everywhere on the strip. -/
theorem coeFn_cylinderFoldL (hA₀ : MemLp A₀ ∞ stripMeasure) (hA₁ : MemLp A₁ ∞ stripMeasure)
    (f : Lp E p stripMeasure) :
    cylinderFoldL hA₀ hA₁ f =ᵐ[stripMeasure] fun z ↦
      A₀ z (f (z.1 / 2, z.2 / 2)) + A₁ z (f (z.1 / 2, 1 - z.2 / 2)) := by
  have h₀ := Lp.coeFn_compOfMapLeSmul (𝕜 := ℝ) (by fun_prop) (by norm_num) map_half_le f
  have h₁ := Lp.coeFn_compOfMapLeSmul (𝕜 := ℝ) (by fun_prop) (by norm_num) map_one_sub_half_le f
  set f₀ := Lp.compOfMapLeSmul ℝ (p := p) (E := E) (μ := stripMeasure) (ν := stripMeasure)
    (by fun_prop) (by norm_num) map_half_le f
  set f₁ := Lp.compOfMapLeSmul ℝ (p := p) (E := E) (μ := stripMeasure) (ν := stripMeasure)
    (by fun_prop) (by norm_num) map_one_sub_half_le f
  have hdef : cylinderFoldL hA₀ hA₁ f = Lp.operatorMultiplication p (hA₀.toLp A₀) f₀ +
      Lp.operatorMultiplication p (hA₁.toLp A₁) f₁ := by
    simp only [cylinderFoldL, add_apply, ContinuousLinearMap.comp_apply, f₀, f₁]
  rw [hdef]
  filter_upwards [Lp.coeFn_add (Lp.operatorMultiplication p (hA₀.toLp A₀) f₀)
      (Lp.operatorMultiplication p (hA₁.toLp A₁) f₁), h₀, h₁, hA₀.coeFn_toLp, hA₁.coeFn_toLp,
    Lp.operatorMultiplication_ae (hA₀.toLp A₀) f₀, Lp.operatorMultiplication_ae (hA₁.toLp A₁) f₁]
    with z hadd h₀ h₁ hA₀ hA₁ hm₀ hm₁
  rw [hadd, Pi.add_apply, hm₀, hm₁, hA₀, hA₁, h₀, h₁, Function.comp_apply, Function.comp_apply]

/-- The lower half `t < 1 / 2` of the strip is the band `ℝ × [0, 1 / 2)`. -/
private theorem stripMeasure_restrict_lower :
    stripMeasure.restrict {w | w.2 < 1 / 2} = volume.restrict (univ ×ˢ Ico (0 : ℝ) (1 / 2)) := by
  rw [Measure.restrict_restrict (measurableSet_lt measurable_snd measurable_const)]
  congr 1
  ext w
  simp only [mem_inter_iff, mem_ofPred_eq, mem_prod, mem_univ, true_and, mem_Icc, mem_Ico]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> refine ⟨?_, ?_⟩ <;>
    first | linarith | constructor <;> linarith

/-- **The fold is onto.** If the field `A₀` has an essentially bounded right inverse `B₀` on the
strip, then every `f ∈ Lᵖ(ℝ × [0, 1], V)` is the fold of a section `g`: the first sheet covers the
lower half `t < 1 / 2` of the strip and the second sheet the upper half, so `g` can be the lift of
`f` to the first sheet on the lower half and `0` on the upper half. -/
theorem surjective_cylinderFoldL (hA₀ : MemLp A₀ ∞ stripMeasure) (hA₁ : MemLp A₁ ∞ stripMeasure)
    {B₀ : ℝ × ℝ → V →L[ℝ] E} (hB₀ : MemLp B₀ ∞ stripMeasure) (hAB₀ : ∀ z v, A₀ z (B₀ z v) = v) :
    Function.Surjective (cylinderFoldL (p := p) hA₀ hA₁) := by
  intro f
  set s : Set (ℝ × ℝ) := {w | w.2 < 1 / 2}
  have hs : MeasurableSet s := measurableSet_lt measurable_snd measurable_const
  have hlift : MemLp (fun z ↦ B₀ z (f z)) p stripMeasure :=
    (ContinuousLinearMap.id ℝ (V →L[ℝ] E)).memLp_of_bilin p hB₀ (Lp.memLp f)
  -- The lift of `f` to the first sheet.
  set g₀ : ℝ × ℝ → E := (fun z ↦ B₀ z (f z)) ∘ fun w ↦ (2 * w.1 + 0, 2 * w.2 + 0)
  have hg₀ : MemLp g₀ p (stripMeasure.restrict s) := by
    rw [stripMeasure_restrict_lower]
    exact (hlift.of_measure_le_smul (by finiteness)
      (map_restrict_mul_add_prod_mul_add_le two_ne_zero two_ne_zero 0 0
        (MeasurableSet.univ.prod measurableSet_Icc) fun z hz ↦ ⟨mem_univ _, by
          constructor <;> linarith [hz.2.1, hz.2.2]⟩)).comp_of_map (by fun_prop)
  have hg : MemLp (s.indicator g₀) p stripMeasure :=
    (memLp_indicator_iff_restrict hs.nullMeasurableSet).2 hg₀
  refine ⟨hg.toLp _, Lp.ext ?_⟩
  have hmem : ∀ᵐ z ∂stripMeasure, z ∈ (univ : Set ℝ) ×ˢ Ioo (0 : ℝ) 1 := by
    rw [stripMeasure_eq_restrict_univ_prod_Ioo]
    exact ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Ioo)
  filter_upwards [coeFn_cylinderFoldL hA₀ hA₁ (hg.toLp _), ae_sheets_of_ae hg.coeFn_toLp, hmem]
    with z h₁ h₂ hz
  have hz₀ : ((z.1 / 2, z.2 / 2) : ℝ × ℝ) ∈ s := by
    simp only [s, mem_ofPred_eq]; linarith [hz.2.2]
  have hz₁ : ((z.1 / 2, 1 - z.2 / 2) : ℝ × ℝ) ∉ s := by
    simp only [s, mem_ofPred_eq, not_lt]; linarith [hz.2.2]
  have e₀ : ((2 * (z.1 / 2) + 0, 2 * (z.2 / 2) + 0) : ℝ × ℝ) = z := by ext <;> dsimp only <;> ring
  rw [h₁, h₂.1, h₂.2, indicator_of_mem hz₀, indicator_of_notMem hz₁, map_zero, add_zero]
  simp only [g₀, Function.comp_apply, e₀, hAB₀]

end Lp

/-! ### Folding sections and their jets -/

section Jet

variable {Θ₀ Θ₁ : ℝ → F →L[ℝ] V}

/-- **The fold of a section of the cylinder onto the strip.** For families `Θ₀ t`, `Θ₁ t` of linear
maps `F → V`, the section `(s, t) ↦ Θ₀(t) η(s / 2, t / 2) + Θ₁(t) η(s / 2, 1 - t / 2)`. The two
sheets of the fold `(s, t) ↦ (2 s, 2 t)`, `(s, t) ↦ (2 s, 2 - 2 t)` of the cylinder `ℝ × S¹` onto
the strip `ℝ × [0, 1]` meet over the two edges `t = 0` and `t = 1`. -/
def cylinderFold (Θ₀ Θ₁ : ℝ → F →L[ℝ] V) (η : ℝ × ℝ → F) (z : ℝ × ℝ) : V :=
  Θ₀ z.2 (η (z.1 / 2, z.2 / 2)) + Θ₁ z.2 (η (z.1 / 2, 1 - z.2 / 2))

/-- The value of the fold of a section. -/
@[simp]
theorem cylinderFold_apply (Θ₀ Θ₁ : ℝ → F →L[ℝ] V) (η : ℝ × ℝ → F) (z : ℝ × ℝ) :
    cylinderFold Θ₀ Θ₁ η z =
      Θ₀ z.2 (η (z.1 / 2, z.2 / 2)) + Θ₁ z.2 (η (z.1 / 2, 1 - z.2 / 2)) :=
  (rfl)

/-- **The fold of a test section of the cylinder is a test section of the strip**, with boundary
values in `F₀` and `F₁`, as soon as `Θ₀(0) + Θ₁(0)` takes values in `F₀` and `Θ₀(1) + Θ₁(1)` takes
values in `F₁`: over an edge the two sheets of the fold meet. -/
theorem cylinderFold_mem_testSection (hΘ₀ : ContDiff ℝ 2 Θ₀) (hΘ₁ : ContDiff ℝ 2 Θ₁)
    {F₀ F₁ : Submodule ℝ V} (h₀ : ∀ v, Θ₀ 0 v + Θ₁ 0 v ∈ F₀) (h₁ : ∀ v, Θ₀ 1 v + Θ₁ 1 v ∈ F₁)
    {η : ℝ × ℝ → F} (hη : η ∈ CylinderSobolev.testSection F) :
    cylinderFold Θ₀ Θ₁ η ∈ testSection F₀ F₁ := by
  obtain ⟨hη2, hηp, R, hR⟩ := CylinderSobolev.mem_testSection_iff.1 hη
  refine mem_testSection_iff.2 ⟨?_, fun s ↦ ?_, fun s ↦ ?_, 2 * R, fun s t hs ↦ ?_⟩
  · exact ((hΘ₀.comp contDiff_snd).clm_apply (hη2.comp (by fun_prop))).add
      ((hΘ₁.comp contDiff_snd).clm_apply (hη2.comp (by fun_prop)))
  · have h := hηp (s / 2) 0
    simpa [← h] using h₀ (η (s / 2, 0))
  · have h : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    simpa only [cylinderFold_apply, h] using h₁ (η (s / 2, 1 / 2))
  · have hs' : R ≤ |s / 2| := by
      rw [abs_div, abs_two]
      linarith
    simp [hR _ _ hs']

/-- The coefficient field through which one sheet `(s, t) ↦ Θ(t) η(s / 2, c t + d)` of the fold
acts on jets: `(a, b, e) ↦ (Θ a, Θ b / 2, c Θ e + Θ' a)`. -/
def cylinderFoldJetCoeff (Θ : ℝ → F →L[ℝ] V) (c : ℝ) (z : ℝ × ℝ) :
    F × F × F →L[ℝ] V × V × V :=
  (frameJetCoeff (fun w : ℝ × ℝ ↦ Θ w.2) z).comp
    ((ContinuousLinearMap.id ℝ F).prodMap (((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ F).prodMap
      (c • ContinuousLinearMap.id ℝ F)))

/-- The components of `cylinderFoldJetCoeff Θ c z v`. -/
@[simp]
theorem cylinderFoldJetCoeff_apply (Θ : ℝ → F →L[ℝ] V) (c : ℝ) (z : ℝ × ℝ) (v : F × F × F) :
    cylinderFoldJetCoeff Θ c z v =
      (Θ z.2 v.1, (1 / 2 : ℝ) • Θ z.2 v.2.1, c • Θ z.2 v.2.2 + deriv Θ z.2 v.1) := by
  have h (e : ℝ × ℝ) : fderiv ℝ (fun w : ℝ × ℝ ↦ Θ w.2) z e = e.2 • deriv Θ z.2 := by
    rw [← Function.comp_def Θ Prod.snd, fderiv_comp_snd, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_snd', ← fderiv_apply_one_eq_deriv, ← map_smul, smul_eq_mul, mul_one]
  simp [cylinderFoldJetCoeff, h]

/-- The jet of one sheet of the fold. -/
private theorem jet_sheet {Θ : ℝ → F →L[ℝ] V} {η : ℝ × ℝ → F} {c d : ℝ} {z : ℝ × ℝ}
    (hΘ : DifferentiableAt ℝ Θ z.2) (hη : Differentiable ℝ η) :
    jet (fun w : ℝ × ℝ ↦ Θ w.2 (η (w.1 / 2, c * w.2 + d))) z =
      cylinderFoldJetCoeff Θ c z (jet η (z.1 / 2, c * z.2 + d)) := by
  have hφ : HasFDerivAt (fun w : ℝ × ℝ ↦ (w.1 / 2, c * w.2 + d))
      (((1 / 2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (c • ContinuousLinearMap.snd ℝ ℝ ℝ))
      z := by
    refine HasFDerivAt.prodMk ?_ ((hasFDerivAt_snd.const_mul c).add_const d)
    simpa [div_eq_inv_mul] using (hasFDerivAt_fst (𝕜 := ℝ) (p := z)).const_mul (2⁻¹ : ℝ)
  have hd := ((hη (z.1 / 2, c * z.2 + d)).hasFDerivAt.comp z hφ)
  have hs : fderiv ℝ η (z.1 / 2, c * z.2 + d) (1 / 2, 0) =
      (1 / 2 : ℝ) • fderiv ℝ η (z.1 / 2, c * z.2 + d) (1, 0) := by
    rw [← map_smul]; simp
  have ht : fderiv ℝ η (z.1 / 2, c * z.2 + d) (0, c) =
      c • fderiv ℝ η (z.1 / 2, c * z.2 + d) (0, 1) := by
    rw [← map_smul]; simp
  have h := jet_frame_eq_frameJetCoeff (Φ := fun w : ℝ × ℝ ↦ Θ w.2)
    (hΘ.comp z differentiableAt_snd) hd.differentiableAt
  simp only [Function.comp_apply] at h
  rw [h, cylinderFoldJetCoeff, ContinuousLinearMap.comp_apply]
  congr 1
  simp only [jet_apply, Function.comp_apply, hd.fderiv]
  simpa [← ht] using hs

/-- **The jet of a fold** is the fold of the jet, through the coefficient fields
`TauCeti.StripSobolev.cylinderFoldJetCoeff` of the two sheets. -/
theorem jet_cylinderFold (hΘ₀ : Differentiable ℝ Θ₀) (hΘ₁ : Differentiable ℝ Θ₁)
    {η : ℝ × ℝ → F} (hη : Differentiable ℝ η) (z : ℝ × ℝ) :
    jet (cylinderFold Θ₀ Θ₁ η) z =
      cylinderFoldJetCoeff Θ₀ (1 / 2) z (jet η (z.1 / 2, z.2 / 2)) +
        cylinderFoldJetCoeff Θ₁ (-(1 / 2)) z (jet η (z.1 / 2, 1 - z.2 / 2)) := by
  have h₀ := jet_sheet (c := 1 / 2) (d := 0) (z := z) (hΘ₀ z.2) hη
  have h₁ := jet_sheet (c := -(1 / 2)) (d := 1) (z := z) (hΘ₁ z.2) hη
  have e₀ (t : ℝ) : 1 / 2 * t + 0 = t / 2 := by ring
  have e₁ (t : ℝ) : -(1 / 2) * t + 1 = 1 - t / 2 := by ring
  simp only [e₀] at h₀
  simp only [e₁] at h₁
  rw [← h₀, ← h₁, ← Pi.add_apply, ← jet_add]
  · exact congrArg (jet · z) (funext fun w ↦ by rw [cylinderFold_apply, Pi.add_apply])
  · exact fun w ↦ ((hΘ₀ w.2).comp w differentiableAt_snd).clm_apply
      ((hη _).comp w (by fun_prop))
  · exact fun w ↦ ((hΘ₁ w.2).comp w differentiableAt_snd).clm_apply
      ((hη _).comp w (by fun_prop))

/-- For a `C¹` family `Θ`, the coefficient field of a sheet of the fold is essentially bounded on
the strip. -/
theorem memLp_cylinderFoldJetCoeff {Θ : ℝ → F →L[ℝ] V} (hΘ : ContDiff ℝ 1 Θ) (c : ℝ) :
    MemLp (cylinderFoldJetCoeff Θ c) ∞ stripMeasure := by
  refine CylinderSobolev.memLp_top_of_eq_comp_snd ?_ fun z ↦
    ContinuousLinearMap.ext fun v ↦ by simp only [cylinderFoldJetCoeff_apply]
  exact ((continuous_frameJetCoeff (hΘ.comp contDiff_snd)).clm_comp continuous_const).comp
    (by fun_prop)

end Jet

/-! ### Folding Sobolev spaces -/

section Sobolev

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {Θ₀ Θ₁ : ℝ → F →L[ℝ] V} {F₀ F₁ : Submodule ℝ V}

/-- The operator of the two coefficient fields `TauCeti.StripSobolev.cylinderFoldJetCoeff` takes the
`Lᵖ` jet of a test section `η` of the cylinder to the `Lᵖ` jet of its fold. -/
theorem cylinderFoldL_jetLp (hΘ₀ : ContDiff ℝ 2 Θ₀) (hΘ₁ : ContDiff ℝ 2 Θ₁)
    (h₀ : ∀ v, Θ₀ 0 v + Θ₁ 0 v ∈ F₀) (h₁ : ∀ v, Θ₀ 1 v + Θ₁ 1 v ∈ F₁)
    (η : CylinderSobolev.testSection F) :
    cylinderFoldL (memLp_cylinderFoldJetCoeff (hΘ₀.of_le one_le_two) (1 / 2))
        (memLp_cylinderFoldJetCoeff (hΘ₁.of_le one_le_two) (-(1 / 2)))
        (jetLp p (CylinderSobolev.testSection F) η) =
      jetLp p (testSection F₀ F₁)
        ⟨_, cylinderFold_mem_testSection hΘ₀ hΘ₁ h₀ h₁ η.property⟩ := by
  refine Lp.ext ?_
  filter_upwards [coeFn_cylinderFoldL (memLp_cylinderFoldJetCoeff (hΘ₀.of_le one_le_two) (1 / 2))
      (memLp_cylinderFoldJetCoeff (hΘ₁.of_le one_le_two) (-(1 / 2)))
      (jetLp p (CylinderSobolev.testSection F) η), ae_sheets_of_ae (coeFn_jetLp p η),
    coeFn_jetLp p (S := testSection F₀ F₁)
      ⟨_, cylinderFold_mem_testSection hΘ₀ hΘ₁ h₀ h₁ η.property⟩] with z hz₁ hz₂ hz₃
  rw [hz₁, hz₂.1, hz₂.2, hz₃, jet_cylinderFold (hΘ₀.differentiable two_ne_zero)
    (hΘ₁.differentiable two_ne_zero) (HasLpJets.differentiable p _ η.property)]

/-- **The fold on Sobolev spaces.** Folding sections of the cylinder onto the strip, as an operator
from `W^{1,p}(ℝ × S¹, F)` to the Sobolev space `W^{1,p}` of the strip with boundary values in `F₀`
and `F₁`, for `C²` families `Θ₀` and `Θ₁` such that `Θ₀(0) + Θ₁(0)` takes values in `F₀` and
`Θ₀(1) + Θ₁(1)` takes values in `F₁`. -/
def cylinderFoldW1p (hΘ₀ : ContDiff ℝ 2 Θ₀) (hΘ₁ : ContDiff ℝ 2 Θ₁)
    (h₀ : ∀ v, Θ₀ 0 v + Θ₁ 0 v ∈ F₀) (h₁ : ∀ v, Θ₀ 1 v + Θ₁ 1 v ∈ F₁) :
    CylinderSobolev.W1p F p →L[ℝ] W1p F₀ F₁ p :=
  ((cylinderFoldL (memLp_cylinderFoldJetCoeff (hΘ₀.of_le one_le_two) (1 / 2))
      (memLp_cylinderFoldJetCoeff (hΘ₁.of_le one_le_two) (-(1 / 2)))).comp
    (CylinderSobolev.W1p F p).subtypeL).codRestrict (W1p F₀ F₁ p) fun x ↦ by
      refine jetClosure_subset_of_isClosed ((isClosed_jetClosure p (testSection F₀ F₁)).preimage
        (cylinderFoldL (memLp_cylinderFoldJetCoeff (hΘ₀.of_le one_le_two) (1 / 2))
          (memLp_cylinderFoldJetCoeff (hΘ₁.of_le one_le_two) (-(1 / 2)))).continuous) ?_ x.property
      rintro _ ⟨η, rfl⟩
      rw [mem_preimage, cylinderFoldL_jetLp hΘ₀ hΘ₁ h₀ h₁]
      exact jetLp_mem_jetClosure _

/-- As an `Lᵖ` jet, the fold of an element of `W^{1,p}` of the cylinder is the fold of its jet. -/
@[simp]
theorem coe_cylinderFoldW1p (hΘ₀ : ContDiff ℝ 2 Θ₀) (hΘ₁ : ContDiff ℝ 2 Θ₁)
    (h₀ : ∀ v, Θ₀ 0 v + Θ₁ 0 v ∈ F₀) (h₁ : ∀ v, Θ₀ 1 v + Θ₁ 1 v ∈ F₁)
    (x : CylinderSobolev.W1p F p) :
    (cylinderFoldW1p hΘ₀ hΘ₁ h₀ h₁ x : Lp (V × V × V) p stripMeasure) =
      cylinderFoldL (memLp_cylinderFoldJetCoeff (hΘ₀.of_le one_le_two) (1 / 2))
        (memLp_cylinderFoldJetCoeff (hΘ₁.of_le one_le_two) (-(1 / 2)))
        (x : Lp (F × F × F) p stripMeasure) :=
  (rfl)

/-- The fold of the jet of a test section is the jet of its fold. -/
@[simp]
theorem cylinderFoldW1p_toW1p (hΘ₀ : ContDiff ℝ 2 Θ₀) (hΘ₁ : ContDiff ℝ 2 Θ₁)
    (h₀ : ∀ v, Θ₀ 0 v + Θ₁ 0 v ∈ F₀) (h₁ : ∀ v, Θ₀ 1 v + Θ₁ 1 v ∈ F₁)
    (η : CylinderSobolev.testSection F) :
    cylinderFoldW1p hΘ₀ hΘ₁ h₀ h₁ (CylinderSobolev.toW1p p η) =
      toW1p F₀ F₁ p ⟨_, cylinderFold_mem_testSection hΘ₀ hΘ₁ h₀ h₁ η.property⟩ :=
  Subtype.ext <| by
    rw [coe_cylinderFoldW1p, coe_toJetClosure, coe_toJetClosure,
      cylinderFoldL_jetLp hΘ₀ hΘ₁ h₀ h₁]

/-- **First-order operators and the fold.** Let `M` and `N` be essentially bounded coefficient
fields of first-order operators on the strip and on the cylinder. If on each sheet of the fold
`M` acts on the jet of the fold as `c` times `N` on the cylinder, followed by the family `Θ₀` or
`Θ₁`, then the operator of `M` on the fold of an `Lᵖ` jet `x` is `c` times the fold of the operator
of `N` on `x`. -/
theorem jetOperator_cylinderFoldL {M : ℝ × ℝ → V × V × V →L[ℝ] V}
    {N : ℝ × ℝ → F × F × F →L[ℝ] F} (hM : MemLp M ∞ stripMeasure) (hN : MemLp N ∞ stripMeasure)
    (hΘ₀ : ContDiff ℝ 1 Θ₀) (hΘ₁ : ContDiff ℝ 1 Θ₁) {c : ℝ}
    (h₀ : ∀ z v, M z (cylinderFoldJetCoeff Θ₀ (1 / 2) z v) =
      c • Θ₀ z.2 (N (z.1 / 2, z.2 / 2) v))
    (h₁ : ∀ z v, M z (cylinderFoldJetCoeff Θ₁ (-(1 / 2)) z v) =
      c • Θ₁ z.2 (N (z.1 / 2, 1 - z.2 / 2) v)) (x : Lp (F × F × F) p stripMeasure) :
    jetOperator p stripMeasure M (cylinderFoldL (memLp_cylinderFoldJetCoeff hΘ₀ (1 / 2))
        (memLp_cylinderFoldJetCoeff hΘ₁ (-(1 / 2))) x) =
      c • cylinderFoldL (CylinderSobolev.memLp_top_comp_snd hΘ₀.continuous)
        (CylinderSobolev.memLp_top_comp_snd hΘ₁.continuous) (jetOperator p stripMeasure N x) := by
  set L := cylinderFoldL (p := p) (memLp_cylinderFoldJetCoeff hΘ₀ (1 / 2))
    (memLp_cylinderFoldJetCoeff hΘ₁ (-(1 / 2)))
  refine Lp.ext ?_
  filter_upwards [coeFn_jetOperator hM (L x), coeFn_cylinderFoldL (memLp_cylinderFoldJetCoeff hΘ₀
      (1 / 2)) (memLp_cylinderFoldJetCoeff hΘ₁ (-(1 / 2))) x,
    Lp.coeFn_smul c (cylinderFoldL (CylinderSobolev.memLp_top_comp_snd hΘ₀.continuous)
      (CylinderSobolev.memLp_top_comp_snd hΘ₁.continuous) (jetOperator p stripMeasure N x)),
    coeFn_cylinderFoldL (CylinderSobolev.memLp_top_comp_snd hΘ₀.continuous)
      (CylinderSobolev.memLp_top_comp_snd hΘ₁.continuous) (jetOperator p stripMeasure N x),
    ae_sheets_of_ae (coeFn_jetOperator hN x)] with z hz₁ hz₂ hz₃ hz₄ hz₅
  rw [hz₁, hz₂, hz₃, Pi.smul_apply, hz₄, hz₅.1, hz₅.2, map_add, h₀, h₁, smul_add]

end Sobolev

end TauCeti.StripSobolev

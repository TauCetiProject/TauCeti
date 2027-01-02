/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.MulAction
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import TauCeti.Analysis.Complex.Determinant
public import TauCeti.Analysis.Quasiconformal.Modulus.Basic

/-!
# Anti-holomorphic similarity invariance of the modulus of a path family

The modulus of a path family is invariant under every orientation-reversing similarity of the
plane: for `c ≠ 0` and `d : ℂ`, the map `φ z = c * conj z + d` sends a path family to a path family
of the same modulus. The length element still scales by `‖c‖`, the area element by `‖c‖ ^ 2`, and
the orientation reversal changes the sign of the determinant but not its absolute value.

## Main results

* `TauCeti.pathModulus_antiholo_affine`: for `c ≠ 0` and `d : ℂ`,
  `pathModulus ((fun γ t => c * conj (γ t) + d) '' Γ) = pathModulus Γ`.
-/

public section

noncomputable section

open Set MeasureTheory Topology Filter
open scoped ENNReal Pointwise ComplexConjugate

namespace TauCeti

/-! ### Arc length under a complex affine map -/

/-- Variation of a curve multiplied by zero is zero. -/
private lemma eVariationOn_zero_mul (γ : ℝ → ℂ) (s : Set ℝ) :
    eVariationOn (fun t : ℝ => (0 : ℂ) * γ t) s = 0 := by
  have h : (fun t : ℝ => (0 : ℂ) * γ t) = fun _ => (0 : ℂ) := by
    funext t
    simp
  rw [h]
  refine eVariationOn.constant_on ?_
  rintro _ ⟨a, _ha, rfl⟩ _ ⟨b, _hb, rfl⟩
  rfl

/-- Multiplication by a complex constant is Lipschitz with constant `‖c‖₊`. -/
private lemma lipschitzWith_const_mul (c : ℂ) :
    LipschitzWith ‖c‖₊ (fun z : ℂ => c * z) := by
  refine LipschitzWith.of_dist_le_mul ?_
  intro x y
  rw [dist_eq_norm, dist_eq_norm]
  have hsub : c * x - c * y = c * (x - y) := by ring
  rw [hsub, norm_mul]
  simp

private lemma eVariationOn_const_mul_le (c : ℂ) (γ : ℝ → ℂ) (s : Set ℝ) :
    eVariationOn (fun t => c * γ t) s ≤ (‖c‖₊ : ℝ≥0∞) * eVariationOn γ s := by
  have hL := lipschitzWith_const_mul c
  have h := hL.lipschitzOnWith.comp_eVariationOn_le
    (s := s) (g := γ) (t := Set.univ) (by intro x _hx; trivial)
  have hcomp_fun : ((fun z : ℂ => c * z) ∘ γ) = (fun t => c * γ t) := rfl
  rw [hcomp_fun] at h
  exact h

private lemma eVariationOn_const_mul_ge {c : ℂ} (hc : c ≠ 0) (γ : ℝ → ℂ) (s : Set ℝ) :
    (‖c‖₊ : ℝ≥0∞) * eVariationOn γ s ≤ eVariationOn (fun t => c * γ t) s := by
  have hLinv := lipschitzWith_const_mul c⁻¹
  have hcomp : (fun z : ℂ => c⁻¹ * z) ∘ (fun t => c * γ t) = γ := by
    funext t
    simp [← mul_assoc, inv_mul_cancel₀ hc]
  have hcoecinv : (‖c⁻¹‖₊ : ℝ≥0∞) = (‖c‖₊ : ℝ≥0∞)⁻¹ := by
    rw [show ‖c⁻¹‖₊ = ‖c‖₊⁻¹ by simp]
    exact ENNReal.coe_inv (by simpa [norm_ne_zero_iff] using hc)
  have hle2 : eVariationOn γ s ≤
      (‖c‖₊ : ℝ≥0∞)⁻¹ * eVariationOn (fun t => c * γ t) s := by
    have h := hLinv.lipschitzOnWith.comp_eVariationOn_le
      (s := s) (g := fun t => c * γ t) (t := Set.univ) (by intro x _hx; trivial)
    rw [hcomp, hcoecinv] at h
    exact h
  have hmul : (‖c‖₊ : ℝ≥0∞) *
      ((‖c‖₊ : ℝ≥0∞)⁻¹ * eVariationOn (fun t => c * γ t) s) =
      eVariationOn (fun t => c * γ t) s := by
    rw [← mul_assoc]
    rw [ENNReal.mul_inv_cancel (by simpa [norm_ne_zero_iff] using hc) ENNReal.coe_ne_top,
      one_mul]
  calc (‖c‖₊ : ℝ≥0∞) * eVariationOn γ s
      ≤ (‖c‖₊ : ℝ≥0∞) *
          ((‖c‖₊ : ℝ≥0∞)⁻¹ * eVariationOn (fun t => c * γ t) s) := by
        gcongr
    _ = eVariationOn (fun t => c * γ t) s := hmul

/-- Scaling of variation under complex multiplication. -/
private lemma eVariationOn_const_mul (c : ℂ) (γ : ℝ → ℂ) (s : Set ℝ) :
    eVariationOn (fun t => c * γ t) s = ENNReal.ofReal ‖c‖ * eVariationOn γ s := by
  by_cases hc : c = 0
  · subst hc
    have hzero : eVariationOn (fun t : ℝ => (0 : ℂ) * γ t) s = 0 := eVariationOn_zero_mul γ s
    rw [hzero]
    simp
  · have hcoec : (‖c‖₊ : ℝ≥0∞) = ENNReal.ofReal ‖c‖ := by
      simpa using ENNReal.coe_nnreal_eq (‖c‖₊)
    refine le_antisymm ?_ ?_
    · simpa [hcoec] using eVariationOn_const_mul_le c γ s
    · simpa [hcoec] using eVariationOn_const_mul_ge hc γ s

/-- Scaling of arc length under complex multiplication. -/
private lemma arcLength_const_mul (c : ℂ) (γ : ℝ → ℂ) (a b : ℝ) :
    arcLength (fun t => c * γ t) a b = ENNReal.ofReal ‖c‖ * arcLength γ a b := by
  simpa [arcLength] using eVariationOn_const_mul c γ (Icc a b)

/-- Arc length is invariant under translation. -/
private lemma arcLength_add_const (d : ℂ) (γ : ℝ → ℂ) (a b : ℝ) :
    arcLength (fun t => d + γ t) a b = arcLength γ a b := by
  have hdist : ∀ (e : ℂ) (x y : ℂ), dist (e + x) (e + y) = dist x y := by
    intro e x y
    rw [dist_eq_norm, dist_eq_norm]
    congr 1
    abel
  have hL : LipschitzWith 1 (fun z : ℂ => d + z) :=
    LipschitzWith.of_dist_le_mul fun x y => by
      rw [hdist d]
      simp
  have hLinv : LipschitzWith 1 (fun z : ℂ => -d + z) :=
    LipschitzWith.of_dist_le_mul fun x y => by
      rw [hdist (-d)]
      simp
  have hle1 : eVariationOn (fun t => d + γ t) (Icc a b) ≤ eVariationOn γ (Icc a b) := by
    have h := hL.lipschitzOnWith.comp_eVariationOn_le
      (s := Icc a b) (g := γ) (t := Set.univ) (by intro x _hx; trivial)
    have hcomp_fun : ((fun z : ℂ => d + z) ∘ γ) = (fun t => d + γ t) := rfl
    rw [hcomp_fun] at h
    simpa only [ENNReal.coe_one, one_mul] using h
  have hcomp : (fun z : ℂ => -d + z) ∘ (fun t => d + γ t) = γ := by
    funext t
    simp
  have hle2 : eVariationOn γ (Icc a b) ≤ eVariationOn (fun t => d + γ t) (Icc a b) := by
    have h := hLinv.lipschitzOnWith.comp_eVariationOn_le
      (s := Icc a b) (g := fun t => d + γ t) (t := Set.univ) (by intro x _hx; trivial)
    rw [hcomp] at h
    simpa only [ENNReal.coe_one, one_mul] using h
  exact le_antisymm hle1 hle2

/-- Complex conjugation preserves the variation of a curve, because it preserves `edist`. -/
private lemma eVariationOn_conj (γ : ℝ → ℂ) (s : Set ℝ) :
    eVariationOn (fun t => conj (γ t)) s = eVariationOn γ s := by
  unfold eVariationOn
  congr 1 with p
  congr 1 with i
  simp only [edist_dist, Complex.dist_eq]
  rw [← map_sub, Complex.norm_conj]

/-- **Arc length under complex multiplication followed by conjugation**:
`arcLength (fun t ↦ c * conj (γ t)) a b = ofReal ‖c‖ * arcLength γ a b`. -/
private lemma arcLength_const_mul_conj (c : ℂ) (γ : ℝ → ℂ) (a b : ℝ) :
    arcLength (fun t => c * conj (γ t)) a b = ENNReal.ofReal ‖c‖ * arcLength γ a b := by
  have h1 : (fun t => c * conj (γ t)) = (fun t => c * (fun t => conj (γ t)) t) := rfl
  have h2 : arcLength (fun t : ℝ => conj (γ t)) a b = arcLength γ a b := by
    simpa [arcLength] using eVariationOn_conj γ (Icc a b)
  rw [h1, arcLength_const_mul, h2]

/-- **Arc length under an anti-holomorphic similarity**:
`arcLength (fun t ↦ c * conj (γ t) + d) a b = ofReal ‖c‖ * arcLength γ a b`. -/
private lemma arcLength_antiholo_affine (c d : ℂ) (γ : ℝ → ℂ) (a b : ℝ) :
    arcLength (fun t => c * conj (γ t) + d) a b = ENNReal.ofReal ‖c‖ * arcLength γ a b := by
  have h1 : (fun t => c * conj (γ t) + d) =
      (fun t => d + (fun t => c * conj (γ t)) t) := by
    funext t
    rw [add_comm]
  rw [h1, arcLength_add_const, arcLength_const_mul_conj]

/-! ### The arc-length measure and the line integral under an affine map -/

/-- Right limits of a nonnegative multiple of a monotone function. -/
private lemma rightLim_const_mul {f : ℝ → ℝ} (hf : Monotone f) (c : ℝ) (t : ℝ) :
    Function.rightLim (fun s => c * f s) t = c * Function.rightLim f t := by
  rcases eq_or_neBot (𝓝[>] t) with h | h
  · rw [rightLim_eq_of_eq_bot _ h, rightLim_eq_of_eq_bot _ h]
  · exact rightLim_eq_of_tendsto (h := h) ((hf.tendsto_rightLim t).const_mul c)

private lemma arcLengthMeasure_antiholo_affine (c d : ℂ) (hc : c ≠ 0) (γ : ℝ → ℂ) :
    arcLengthMeasure (fun t => c * conj (γ t) + d) =
      ENNReal.ofReal ‖c‖ • arcLengthMeasure γ := by
  have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  by_cases hγ : arcLength γ 0 1 = ∞
  · have hγ' : arcLength (fun t => c * conj (γ t) + d) 0 1 = ∞ := by
      rw [arcLength_antiholo_affine, hγ]
      exact ENNReal.mul_top (ENNReal.ofReal_pos.mpr hcpos).ne'
    rw [arcLengthMeasure_of_arcLength_eq_top hγ', arcLengthMeasure_of_arcLength_eq_top hγ]
    simp
  · have hγ' : arcLength (fun t => c * conj (γ t) + d) 0 1 ≠ ∞ := by
      rw [arcLength_antiholo_affine]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hγ
    refine Measure.ext_of_Iic _ _ fun t => ?_
    have hFmono : Monotone fun s : ℝ => (arcLength γ 0 (min s 1)).toReal := by
      intro s u hsu
      refine ENNReal.toReal_mono (ne_top_of_le_ne_top hγ ?_) ?_
      · exact eVariationOn.mono γ (Icc_subset_Icc_right (min_le_right u 1))
      · exact eVariationOn.mono γ (Icc_subset_Icc_right (min_le_min_right 1 hsu))
    have hscale :
        (fun s : ℝ => (arcLength (fun t => c * conj (γ t) + d) 0 (min s 1)).toReal) =
        fun s => ‖c‖ * (arcLength γ 0 (min s 1)).toReal := by
      funext s
      rw [arcLength_antiholo_affine]
      rw [ENNReal.toReal_mul]
      simp
    rw [arcLengthMeasure_Iic hγ' t]
    rw [smul_apply, arcLengthMeasure_Iic hγ t, smul_eq_mul]
    rw [hscale, rightLim_const_mul hFmono]
    rw [ENNReal.ofReal_mul hcpos.le]

private lemma lineIntegral_antiholo_affine (c d : ℂ) (hc : c ≠ 0) (γ : ℝ → ℂ)
    (ρ : ℂ → ℝ≥0∞) :
    lineIntegral (fun t => c * conj (γ t) + d) ρ =
      ENNReal.ofReal ‖c‖ * lineIntegral γ (fun z => ρ (c * conj z + d)) := by
  have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  by_cases hγ : arcLength γ 0 1 = ∞
  · have hγ' : arcLength (fun t => c * conj (γ t) + d) 0 1 = ∞ := by
      rw [arcLength_antiholo_affine, hγ]
      exact ENNReal.mul_top (ENNReal.ofReal_pos.mpr hcpos).ne'
    rw [lineIntegral_of_arcLength_eq_top hγ', lineIntegral_of_arcLength_eq_top hγ]
    exact (ENNReal.mul_top (ENNReal.ofReal_pos.mpr hcpos).ne').symm
  · have hγ' : arcLength (fun t => c * conj (γ t) + d) 0 1 ≠ ∞ := by
      rw [arcLength_antiholo_affine]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hγ
    rw [lineIntegral_of_arcLength_ne_top hγ', lineIntegral_of_arcLength_ne_top hγ,
      arcLengthMeasure_antiholo_affine c d hc γ]
    rw [Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]

/-! ### Area scaling under an anti-holomorphic similarity -/

/-- The real-linear map `z ↦ c * z` of the plane. -/
private noncomputable def mulLin (c : ℂ) : ℂ →L[ℝ] ℂ :=
  (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) c).restrictScalars ℝ

private lemma mulLin_apply (c z : ℂ) : mulLin c z = c * z := by
  simp [mulLin, ContinuousLinearMap.smulRight_apply, mul_comm]

private lemma mulLin_det (c : ℂ) :
    LinearMap.det ((mulLin c : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) = ‖c‖ ^ 2 := by
  change (mulLin c).det = ‖c‖ ^ 2
  simpa [mulLin] using ContinuousLinearMap.det_restrictScalars_smulRight_one c

/-- The real-linear map `z ↦ c * conj z` of the plane. -/
private noncomputable def antiholoLin (c : ℂ) : ℂ →L[ℝ] ℂ :=
  (mulLin c).comp (Complex.conjCLE : ℂ →L[ℝ] ℂ)

private lemma antiholoLin_apply (c z : ℂ) : antiholoLin c z = c * conj z := by
  simp [antiholoLin, mulLin_apply]

private lemma antiholoLin_det (c : ℂ) :
    LinearMap.det ((antiholoLin c : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) = -(‖c‖ ^ 2) := by
  have hconj : LinearMap.det ((Complex.conjCLE : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) = -1 := by
    change (Complex.conjCLE : ℂ →L[ℝ] ℂ).det = -1
    exact Complex.det_conjCLE
  have hcomp := LinearMap.det_comp ((mulLin c : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ)
    ((Complex.conjCLE : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ)
  rw [mulLin_det, hconj] at hcomp
  simpa [antiholoLin] using hcomp

private lemma map_antiholo_volume (c d : ℂ) (hc : c ≠ 0) :
    Measure.map (fun z : ℂ => c * conj z + d) (volume : Measure ℂ) =
      ENNReal.ofReal (‖c‖ ^ 2)⁻¹ • (volume : Measure ℂ) := by
  have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hdet0 : ((antiholoLin c : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ).det ≠ 0 := by
    rw [antiholoLin_det]
    exact neg_ne_zero.mpr (pow_ne_zero 2 hcpos.ne')
  have hlin : Measure.map (antiholoLin c : ℂ → ℂ) (volume : Measure ℂ) =
      ENNReal.ofReal (‖c‖ ^ 2)⁻¹ • (volume : Measure ℂ) := by
    have h := Measure.map_linearMap_addHaar_eq_smul_addHaar (μ := (volume : Measure ℂ))
      (f := ((antiholoLin c : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ)) hdet0
    rw [antiholoLin_det] at h
    rw [inv_neg, abs_neg, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _))] at h
    exact h
  have htrans : Measure.map (fun z : ℂ => z + d) (volume : Measure ℂ) = volume :=
    map_add_right_eq_self volume d
  have hcomp : (fun z : ℂ => c * conj z + d) =
      (fun z : ℂ => z + d) ∘ (antiholoLin c : ℂ → ℂ) := by
    funext z
    rw [Function.comp_apply, antiholoLin_apply]
  have hmap_comp : Measure.map ((fun z : ℂ => z + d) ∘ (antiholoLin c : ℂ → ℂ)) volume =
      Measure.map (fun z : ℂ => z + d) (Measure.map (antiholoLin c : ℂ → ℂ) volume) :=
    (Measure.map_map (μ := (volume : Measure ℂ)) (f := (antiholoLin c : ℂ → ℂ))
      (g := fun z : ℂ => z + d) (continuous_id.add continuous_const).measurable
      (antiholoLin c).continuous.measurable).symm
  have htrans_smul : Measure.map (fun z : ℂ => z + d)
      (ENNReal.ofReal (‖c‖ ^ 2)⁻¹ • (volume : Measure ℂ)) =
      ENNReal.ofReal (‖c‖ ^ 2)⁻¹ • (volume : Measure ℂ) := by
    have h := Measure.map_smul (c := ENNReal.ofReal (‖c‖ ^ 2)⁻¹)
      (f := fun z : ℂ => z + d) (μ := (volume : Measure ℂ))
      (continuous_id.add continuous_const).measurable.aemeasurable
    rw [h, htrans]
  rw [hcomp, hmap_comp, hlin, htrans_smul]

private lemma lintegral_antiholo_affine (c d : ℂ) (hc : c ≠ 0) {g : ℂ → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ z, g (c * conj z + d) ∂(volume : Measure ℂ) =
      ENNReal.ofReal (‖c‖ ^ 2)⁻¹ * ∫⁻ z, g z ∂(volume : Measure ℂ) := by
  have hmap := map_antiholo_volume c d hc
  have h1 : ∫⁻ z, g z ∂(Measure.map (fun z : ℂ => c * conj z + d) (volume : Measure ℂ)) =
      ∫⁻ z, g (c * conj z + d) ∂(volume : Measure ℂ) :=
    lintegral_map hg (by fun_prop : Measurable fun z : ℂ => c * conj z + d)
  rw [← h1, hmap, lintegral_smul_measure, smul_eq_mul]

private lemma lintegral_comp_inv_antiholo_sq (c d : ℂ) (hc : c ≠ 0) {ρ : ℂ → ℝ≥0∞}
    (hρ : Measurable ρ) :
    ∫⁻ z, (ρ (conj (c⁻¹ * (z - d)))) ^ 2 ∂(volume : Measure ℂ) =
      ENNReal.ofReal (‖c‖ ^ 2) * ∫⁻ z, ρ z ^ 2 ∂(volume : Measure ℂ) := by
  let c' : ℂ := (conj c)⁻¹
  let d' : ℂ := -(c' * conj d)
  have hc' : c' ≠ 0 := by
    intro h
    apply hc
    have hconj : conj c = 0 := by
      have := congrArg (fun w : ℂ => w⁻¹) h
      simpa [c'] using this
    simpa using congrArg conj hconj
  have hnorm : (‖c'‖ ^ 2)⁻¹ = ‖c‖ ^ 2 := by
    rw [show c' = (conj c)⁻¹ from rfl, norm_inv, Complex.norm_conj, inv_pow, inv_inv]
  have hfun : (fun z : ℂ => (ρ (conj (c⁻¹ * (z - d)))) ^ 2) =
      fun z => (fun w => ρ w ^ 2) (c' * conj z + d') := by
    funext z
    congr 2
    simp only [c', d', map_mul, map_sub, map_inv₀]
    ring
  have hg : Measurable fun w : ℂ => ρ w ^ 2 := hρ.pow_const 2
  rw [hfun]
  rw [lintegral_antiholo_affine c' d' hc' hg, hnorm]

/-- Energy of the rescaled pullback density `ρ'(z) = ‖c‖⁻¹ ρ(conj(c⁻¹(z-d)))`. -/
private lemma lintegral_rescaled_comp_sq (c d : ℂ) (hc : c ≠ 0) {ρ : ℂ → ℝ≥0∞}
    (hρ : Measurable ρ) :
    ∫⁻ z, ((ENNReal.ofReal ‖c‖)⁻¹ * ρ (conj (c⁻¹ * (z - d)))) ^ 2 ∂(volume : Measure ℂ) =
      ∫⁻ z, ρ z ^ 2 ∂(volume : Measure ℂ) := by
  have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hψ : Measurable fun z : ℂ => conj (c⁻¹ * (z - d)) := by fun_prop
  have hmeas : Measurable fun z : ℂ => ρ (conj (c⁻¹ * (z - d))) ^ 2 :=
    (hρ.comp hψ).pow_const 2
  have hfun : (fun z : ℂ => ((ENNReal.ofReal ‖c‖)⁻¹ * ρ (conj (c⁻¹ * (z - d)))) ^ 2) =
      fun z => ((ENNReal.ofReal ‖c‖)⁻¹) ^ 2 * ρ (conj (c⁻¹ * (z - d))) ^ 2 := by
    funext z
    rw [mul_pow]
  rw [hfun, lintegral_const_mul _ hmeas,
    lintegral_comp_inv_antiholo_sq c d hc hρ]
  have hc0 : ENNReal.ofReal ‖c‖ ≠ 0 := (ENNReal.ofReal_pos.mpr hcpos).ne'
  have hcfin : ENNReal.ofReal ‖c‖ ≠ ∞ := ENNReal.ofReal_ne_top
  have hsq : ((ENNReal.ofReal ‖c‖)⁻¹) ^ 2 * ENNReal.ofReal (‖c‖ ^ 2) = 1 := by
    rw [ENNReal.ofReal_pow hcpos.le, ← mul_pow, ENNReal.inv_mul_cancel hc0 hcfin, one_pow]
  rw [← mul_assoc, hsq, one_mul]

private lemma pathModulus_antiholo_le (c d : ℂ) (hc : c ≠ 0) (Γ : Set (ℝ → ℂ)) :
    pathModulus ((fun γ : ℝ → ℂ => fun t => c * conj (γ t) + d) '' Γ) ≤ pathModulus Γ := by
  have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hc0 : ENNReal.ofReal ‖c‖ ≠ 0 := (ENNReal.ofReal_pos.mpr hcpos).ne'
  have hcfin : ENNReal.ofReal ‖c‖ ≠ ∞ := ENNReal.ofReal_ne_top
  conv_rhs => rw [pathModulus_apply]
  refine le_iInf (fun ρ : ℂ → ℝ≥0∞ => le_iInf (fun hρ : Measurable ρ =>
    le_iInf (fun hadm : ∀ γ ∈ Γ, 1 ≤ lineIntegral γ ρ => ?_)))
  let ρ' : ℂ → ℝ≥0∞ := fun z => (ENNReal.ofReal ‖c‖)⁻¹ * ρ (conj (c⁻¹ * (z - d)))
  have hρ' : Measurable ρ' :=
    measurable_const.mul (hρ.comp (by fun_prop : Measurable fun z : ℂ => conj (c⁻¹ * (z - d))))
  have hadm' : ∀ γ' ∈ (fun γ : ℝ → ℂ => fun t => c * conj (γ t) + d) '' Γ,
      1 ≤ lineIntegral γ' ρ' := by
    rintro γ' ⟨γ, hγ, rfl⟩
    rw [lineIntegral_antiholo_affine c d hc γ ρ']
    have hcomp : (fun z : ℂ => ρ' (c * conj z + d)) =
        fun z => (ENNReal.ofReal ‖c‖)⁻¹ * ρ z := by
      funext z
      simp only [ρ']
      have hψφ : conj (c⁻¹ * (c * conj z + d - d)) = z := by
        rw [add_sub_cancel_right, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
        simp
      rw [hψφ]
    rw [hcomp]
    have hL : 1 ≤ lineIntegral γ ρ := hadm γ hγ
    rw [← lineIntegral_const_mul hc0 hcfin
      (fun z : ℂ => (ENNReal.ofReal ‖c‖)⁻¹ * ρ z)]
    have hinner : (fun z : ℂ => ENNReal.ofReal ‖c‖ *
        ((ENNReal.ofReal ‖c‖)⁻¹ * ρ z)) = ρ := by
      funext z
      rw [← mul_assoc, ENNReal.mul_inv_cancel hc0 hcfin, one_mul]
    rw [hinner]
    exact hL
  have henergy : ∫⁻ z, ρ' z ^ 2 ∂(volume : Measure ℂ) =
      ∫⁻ z, ρ z ^ 2 ∂(volume : Measure ℂ) := lintegral_rescaled_comp_sq c d hc hρ
  calc pathModulus ((fun γ : ℝ → ℂ => fun t => c * conj (γ t) + d) '' Γ)
      ≤ ∫⁻ z, ρ' z ^ 2 ∂(volume : Measure ℂ) := pathModulus_le hρ' hadm'
    _ = ∫⁻ z, ρ z ^ 2 ∂(volume : Measure ℂ) := henergy

private lemma pathModulus_antiholo_ge (c d : ℂ) (hc : c ≠ 0) (Γ : Set (ℝ → ℂ)) :
    pathModulus Γ ≤ pathModulus ((fun γ : ℝ → ℂ => fun t => c * conj (γ t) + d) '' Γ) := by
  have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hc0 : ENNReal.ofReal ‖c‖ ≠ 0 := (ENNReal.ofReal_pos.mpr hcpos).ne'
  have hcfin : ENNReal.ofReal ‖c‖ ≠ ∞ := ENNReal.ofReal_ne_top
  conv_rhs => rw [pathModulus_apply]
  refine le_iInf (fun σ : ℂ → ℝ≥0∞ => le_iInf (fun hσ : Measurable σ =>
    le_iInf (fun hσadm : ∀ γ ∈ (fun γ : ℝ → ℂ => fun t => c * conj (γ t) + d) '' Γ,
      1 ≤ lineIntegral γ σ => ?_)))
  let ρ : ℂ → ℝ≥0∞ := fun z => ENNReal.ofReal ‖c‖ * σ (c * conj z + d)
  have hρ : Measurable ρ :=
    measurable_const.mul (hσ.comp (by fun_prop : Measurable fun z : ℂ => c * conj z + d))
  have hadm : ∀ γ ∈ Γ, 1 ≤ lineIntegral γ ρ := by
    intro γ hγ
    have h1 : 1 ≤ lineIntegral (fun t => c * conj (γ t) + d) σ :=
      hσadm _ ⟨γ, hγ, rfl⟩
    rw [lineIntegral_antiholo_affine c d hc γ σ] at h1
    have hρeq : (fun z : ℂ => ENNReal.ofReal ‖c‖ * σ (c * conj z + d)) = ρ := rfl
    rw [← hρeq]
    rw [lineIntegral_const_mul hc0 hcfin (fun z : ℂ => σ (c * conj z + d))]
    exact h1
  have henergy : ∫⁻ z, ρ z ^ 2 ∂(volume : Measure ℂ) =
      ∫⁻ z, σ z ^ 2 ∂(volume : Measure ℂ) := by
    have hσmeas : Measurable fun z : ℂ => σ z ^ 2 := hσ.pow_const 2
    have hfun : (fun z : ℂ => ρ z ^ 2) =
        fun z => (ENNReal.ofReal ‖c‖) ^ 2 *
          ((fun w : ℂ => σ w ^ 2) ∘ fun z : ℂ => c * conj z + d) z := by
      funext z
      simp only [ρ, Function.comp_apply]
      rw [mul_pow]
    rw [hfun, lintegral_const_mul _
      (hσmeas.comp (by fun_prop : Measurable fun z : ℂ => c * conj z + d))]
    simp only [Function.comp_apply]
    rw [lintegral_antiholo_affine c d hc hσmeas]
    have hsq : (ENNReal.ofReal ‖c‖) ^ 2 * ENNReal.ofReal (‖c‖ ^ 2)⁻¹ = 1 := by
      rw [← ENNReal.ofReal_pow hcpos.le, ← ENNReal.ofReal_mul (sq_nonneg _)]
      rw [mul_inv_cancel₀ (sq_pos_of_pos hcpos).ne']
      simp
    rw [← mul_assoc, hsq, one_mul]
  calc pathModulus Γ
      ≤ ∫⁻ z, ρ z ^ 2 ∂(volume : Measure ℂ) := pathModulus_le hρ hadm
    _ = ∫⁻ z, σ z ^ 2 ∂(volume : Measure ℂ) := henergy

/-- **Anti-holomorphic similarity invariance of the modulus of a path family.** For `c ≠ 0` and
`d : ℂ`, the orientation-reversing similarity `φ z = c * conj z + d` maps every path family to a
path family of the same modulus. -/
theorem pathModulus_antiholo_affine (c d : ℂ) (hc : c ≠ 0) (Γ : Set (ℝ → ℂ)) :
    pathModulus ((fun γ : ℝ → ℂ => fun t => c * conj (γ t) + d) '' Γ) = pathModulus Γ :=
  le_antisymm (pathModulus_antiholo_le c d hc Γ) (pathModulus_antiholo_ge c d hc Γ)

/-- **Complex conjugation preserves the modulus of a path family.** -/
theorem pathModulus_conj (Γ : Set (ℝ → ℂ)) :
    pathModulus ((fun γ : ℝ → ℂ => fun t => conj (γ t)) '' Γ) = pathModulus Γ := by
  simpa using pathModulus_antiholo_affine 1 0 one_ne_zero Γ

end TauCeti

end

end

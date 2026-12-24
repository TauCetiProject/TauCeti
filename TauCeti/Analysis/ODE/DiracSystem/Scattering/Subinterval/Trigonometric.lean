/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.DiracSystem.HermiteBiehler.Reflection
public import TauCeti.Analysis.ODE.DiracSystem.Resonance.Factor
public import TauCeti.Analysis.ODE.DiracSystem.Scattering.Subinterval.Boundary
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.SpecialFunctions.Trigonometric.CosSinCombination
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Trigonometric evaluation of the scattering data of a subinterval

Near a resonance the Hermite–Biehler functions `E = E(t, ·)` and `E~ = E~(t, ·)` of a Dirac
system are approximated, at a real point `x`, by trigonometric forms
`E(t, x) = α γ(Im θ) sin θ / √w` and `E~(t, x) = α γ(Im θ) cos (θ - Φ) / √w~`, where `γ` is the
normalising factor `TauCeti.resonanceFactor`, `θ = t (x - z₀)` for a point `z₀` in the lower
half-plane, `α` is a unimodular constant, `w, w~` are the densities of the two spectral measures
at `x` and `Φ` is an angle. This file evaluates the scattering data of a subinterval `(t₁, t₂)`
exactly when the data at both endpoints have this form, with the same `w`, `w~` and `Φ`.

**The determinant identity forces the normalisation.** The determinant identity
`E E~# - E~ E# = 2i` turns a trigonometric form into a relation between its parameters: for
`Im θ > 0`, `E conj E~ - E~ conj E = 2i |α|² cos Φ / (√w √w~)`
(`TauCeti.resonanceFactor_sin_mul_conj_sub_cos_mul_conj`), so the data of a single time satisfy the
determinant identity exactly when `cos Φ = √(w w~)` for unimodular `α`
(`TauCeti.resonanceFactor_sin_mul_conj_sub_cos_mul_conj_eq_two_mul_I_iff`). For the actual
Hermite–Biehler functions the identity holds, so a trigonometric form at a time `t` has `w, w~ > 0`,
`Im θ > 0` and `|α|² cos Φ = √(w w~)`
(`TauCeti.norm_sq_mul_cos_eq_sqrt_mul_of_diracHermiteBiehler_eq`). With this, it suffices to
normalise `α₁` at the left endpoint: the remaining relations follow.

**The subinterval data.** Let `0 ≤ t₁ ≤ t₂`, let the data at `t₁` and `t₂` have trigonometric forms
with parameters `(α₁, θ₁)` and `(α₂, θ₂)`, the same `w`, `w~`, `Φ`, and `|α₁| = 1`. Write
`N = √(sinh (2 Im θ₁) sinh (2 Im θ₂))`. The scattering functions `a_{t₁→t₂}`, `b_{t₁→t₂}` of the
translated potential `q(t₁ + ·)` at time `t₂ - t₁` are, at `x`,

* `a_{t₁→t₂}(x) = e^{i(t₂ - t₁)x} α₂ conj α₁ sin (θ₂ - conj θ₁) / (i N)`
  (`TauCeti.diracScatteringA_comp_add_ofReal_eq_sin`);
* `b_{t₁→t₂}(x) = -e^{i(t₂ - t₁)x} α₂ α₁ sin (θ₂ - θ₁) / (i N)`
  (`TauCeti.diracScatteringB_comp_add_ofReal_eq_sin`);
* the boundary function of the cut-off potential `q 1_{(t₁, t₂)}` is
  `-e^{2i t₁ x} α₁² sin (θ₂ - θ₁) / sin (θ₂ - conj θ₁)`
  (`TauCeti.diracNonlinearFourierBoundary_indicator_Ioo_ofReal_eq_sin_div_sin`);
* `|a_{t₁→t₂}(x)|² = 1 + (sin² Re (θ₂ - θ₁) + sinh² Im (θ₂ - θ₁)) / N²`
  (`TauCeti.norm_diracScatteringA_comp_add_ofReal_sq_eq`).

In the notation of Poltoratski, `θ_k = t_k (x - x_k + i y_k)`, `e = θ₂ - θ₁` is the increment and
`υ = Im θ₁`, so that `θ₂ - conj θ₁ = e + 2iυ`. The computation rests on the identity
`sin A cos (B - Φ) - cos (A - Φ) sin B = cos Φ sin (A - B)`
(`Complex.sin_mul_cos_sub_sub_cos_sub_mul_sin`) and on
`γ(p) γ(p') = 2 / √(sinh 2p sinh 2p')` (`TauCeti.resonanceFactor_mul_resonanceFactor`).

## References

* A. Poltoratski, *Pointwise convergence of the non-linear Fourier transform*,
  Ann. of Math. 199 (2024), 741–793, Section 9, (9.2)–(9.4).
-/

public section

open Complex MeasureTheory Set
open scoped ComplexConjugate

namespace TauCeti

variable {q : ℝ → ℂ} {t t₁ t₂ x w w' Φ : ℝ} {α α₁ α₂ θ θ₁ θ₂ : ℂ}

/-- The cross term of two trigonometric forms with a reflection. -/
private theorem cross_conj (r₁ r₂ : ℝ) :
    α₂ * r₂ * sin θ₂ / √w * conj (α₁ * r₁ * cos (θ₁ - Φ) / √w') -
        α₂ * r₂ * cos (θ₂ - Φ) / √w' * conj (α₁ * r₁ * sin θ₁ / √w) =
      α₂ * conj α₁ * r₁ * r₂ * (Real.cos Φ : ℂ) * sin (θ₂ - conj θ₁) / (√w * √w') := by
  simp only [map_div₀, map_mul, conj_ofReal, ← sin_conj, ← cos_conj, map_sub]
  rw [ofReal_cos]
  linear_combination (α₂ * conj α₁ * r₁ * r₂ / (√w * √w')) *
    sin_mul_cos_sub_sub_cos_sub_mul_sin θ₂ (conj θ₁) Φ

/-- The cross term of two trigonometric forms without a reflection. -/
private theorem cross (r₁ r₂ : ℝ) :
    α₂ * r₂ * cos (θ₂ - Φ) / √w' * (α₁ * r₁ * sin θ₁ / √w) -
        α₂ * r₂ * sin θ₂ / √w * (α₁ * r₁ * cos (θ₁ - Φ) / √w') =
      -(α₂ * α₁ * r₁ * r₂ * (Real.cos Φ : ℂ) * sin (θ₂ - θ₁) / (√w * √w')) := by
  rw [ofReal_cos]
  linear_combination (-(α₂ * α₁ * r₁ * r₂) / (√w * √w')) *
    sin_mul_cos_sub_sub_cos_sub_mul_sin θ₂ θ₁ Φ

/-- **The determinant of a trigonometric form.** For `Im θ > 0`, the numbers
`E = α γ(Im θ) sin θ / √w` and `E~ = α γ(Im θ) cos (θ - Φ) / √w'` satisfy
`E conj E~ - E~ conj E = 2i |α|² cos Φ / (√w √w')`. -/
theorem resonanceFactor_sin_mul_conj_sub_cos_mul_conj (hθ : 0 < θ.im) :
    α * resonanceFactor θ.im * sin θ / √w *
          conj (α * resonanceFactor θ.im * cos (θ - Φ) / √w') -
        α * resonanceFactor θ.im * cos (θ - Φ) / √w' *
          conj (α * resonanceFactor θ.im * sin θ / √w) =
      2 * I * ‖α‖ ^ 2 * (Real.cos Φ : ℂ) / (√w * √w') := by
  have hγ : (resonanceFactor θ.im : ℂ) * resonanceFactor θ.im * Real.sinh (2 * θ.im) = 2 := by
    have h := resonanceFactor_sq_mul_sinh hθ
    rw [sq] at h
    exact_mod_cast h
  rw [cross_conj, sub_conj, sin_mul_I, mul_conj', ← ofReal_sinh]
  push_cast at hγ ⊢
  linear_combination (I * ‖α‖ ^ 2 * cos (Φ : ℂ) / (√w * √w')) * hγ

/-- **Check: the determinant identity for a trigonometric form.** For `w, w' > 0`, `Im θ > 0` and
`|α| = 1`, the numbers `E = α γ(Im θ) sin θ / √w` and `E~ = α γ(Im θ) cos (θ - Φ) / √w'` satisfy
the determinant identity `E conj E~ - E~ conj E = 2i` exactly when `cos Φ = √(w w')`. -/
theorem resonanceFactor_sin_mul_conj_sub_cos_mul_conj_eq_two_mul_I_iff (hw : 0 < w) (hw' : 0 < w')
    (hθ : 0 < θ.im) (hα : ‖α‖ = 1) :
    α * resonanceFactor θ.im * sin θ / √w *
          conj (α * resonanceFactor θ.im * cos (θ - Φ) / √w') -
        α * resonanceFactor θ.im * cos (θ - Φ) / √w' *
          conj (α * resonanceFactor θ.im * sin θ / √w) = 2 * I ↔
      Real.cos Φ = √(w * w') := by
  have hs : (√w * √w' : ℂ) ≠ 0 := by
    norm_cast
    positivity
  rw [resonanceFactor_sin_mul_conj_sub_cos_mul_conj hθ, hα, div_eq_iff hs, Real.sqrt_mul hw.le]
  constructor
  · intro h
    have h' : ((Real.cos Φ : ℝ) : ℂ) = ((√w * √w' : ℝ) : ℂ) :=
      mul_left_cancel₀ (mul_ne_zero two_ne_zero I_ne_zero) (by
        push_cast at h ⊢
        linear_combination h)
    exact_mod_cast h'
  · intro h
    rw [h]
    push_cast
    ring

/-- **The determinant identity forces the normalisation of a trigonometric form.** If the
Hermite–Biehler functions of a Dirac system at a time `t ≥ 0` and a real point `x` have the
trigonometric forms `E(t, x) = α γ(Im θ) sin θ / √w` and `E~(t, x) = α γ(Im θ) cos (θ - Φ) / √w'`,
then `|α|² cos Φ = √(w w')`, `w > 0`, `w' > 0` and `Im θ > 0`. -/
theorem norm_sq_mul_cos_eq_sqrt_mul_of_diracHermiteBiehler_eq (hq : IntegrableOn q (Icc 0 t))
    (ht : 0 ≤ t) (hE : diracHermiteBiehler q t x = α * resonanceFactor θ.im * sin θ / √w)
    (hE' : diracHermiteBiehlerDirichlet q t x = α * resonanceFactor θ.im * cos (θ - Φ) / √w') :
    ‖α‖ ^ 2 * Real.cos Φ = √(w * w') ∧ 0 < w ∧ 0 < w' ∧ 0 < θ.im := by
  have hW := diracHermiteBiehler_mul_conj_sub_mul_conj hq ht x
  rw [conj_ofReal, hE, hE'] at hW
  -- A degenerate parameter makes `E(t, x)` or `E~(t, x)` vanish, against the identity.
  have hθ : 0 < θ.im := by
    by_contra h
    rw [resonanceFactor_of_nonpos (not_lt.1 h)] at hW
    simp at hW
  have hw : 0 < w := by
    by_contra h
    rw [Real.sqrt_eq_zero'.2 (not_lt.1 h)] at hW
    simp at hW
  have hw' : 0 < w' := by
    by_contra h
    rw [Real.sqrt_eq_zero'.2 (not_lt.1 h)] at hW
    simp at hW
  refine ⟨?_, hw, hw', hθ⟩
  have hs : (√w * √w' : ℂ) ≠ 0 := by
    norm_cast
    positivity
  rw [resonanceFactor_sin_mul_conj_sub_cos_mul_conj hθ, div_eq_iff hs] at hW
  rw [Real.sqrt_mul hw.le]
  have h : ((‖α‖ ^ 2 * Real.cos Φ : ℝ) : ℂ) = ((√w * √w' : ℝ) : ℂ) :=
    mul_left_cancel₀ (mul_ne_zero two_ne_zero I_ne_zero) (by
      push_cast at hW ⊢
      linear_combination hW)
  exact_mod_cast h

/-- For `p, p' > 0`, `γ(p) γ(p') √(sinh 2p sinh 2p') = 2`, and the square root is positive. -/
private theorem resonanceFactor_mul_mul_sqrt {p p' : ℝ} (hp : 0 < p) (hp' : 0 < p') :
    (resonanceFactor p : ℂ) * resonanceFactor p' * √(Real.sinh (2 * p) * Real.sinh (2 * p')) = 2 ∧
      (√(Real.sinh (2 * p) * Real.sinh (2 * p')) : ℂ) ≠ 0 := by
  have hN : 0 < √(Real.sinh (2 * p) * Real.sinh (2 * p')) :=
    Real.sqrt_pos.2 (mul_pos (Real.sinh_pos_iff.2 (by positivity))
      (Real.sinh_pos_iff.2 (by positivity)))
  refine ⟨?_, by exact_mod_cast hN.ne'⟩
  have h :
      resonanceFactor p * resonanceFactor p' * √(Real.sinh (2 * p) * Real.sinh (2 * p')) = 2 := by
    rw [resonanceFactor_mul_resonanceFactor hp.le, div_mul_cancel₀ _ hN.ne']
  exact_mod_cast h

section Subinterval

variable (hq : IntegrableOn q (Icc 0 t₂)) (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (hα₁ : ‖α₁‖ = 1)
  (hE₁ : diracHermiteBiehler q t₁ x = α₁ * resonanceFactor θ₁.im * sin θ₁ / √w)
  (hE₁' : diracHermiteBiehlerDirichlet q t₁ x = α₁ * resonanceFactor θ₁.im * cos (θ₁ - Φ) / √w')
  (hE₂ : diracHermiteBiehler q t₂ x = α₂ * resonanceFactor θ₂.im * sin θ₂ / √w)
  (hE₂' : diracHermiteBiehlerDirichlet q t₂ x = α₂ * resonanceFactor θ₂.im * cos (θ₂ - Φ) / √w')
include hq ht₁ ht₁₂ hα₁ hE₁ hE₁' hE₂ hE₂'

/-- The relations between the parameters forced by the determinant identity at both endpoints. -/
private theorem trigonometricForm_relations :
    Real.cos Φ = √w * √w' ∧ 0 < w ∧ 0 < w' ∧ 0 < θ₁.im ∧ 0 < θ₂.im ∧ ‖α₂‖ = 1 := by
  obtain ⟨h₁, hw, hw', hθ₁⟩ := norm_sq_mul_cos_eq_sqrt_mul_of_diracHermiteBiehler_eq
    (hq.mono_set (Icc_subset_Icc_right ht₁₂)) ht₁ hE₁ hE₁'
  obtain ⟨h₂, -, -, hθ₂⟩ := norm_sq_mul_cos_eq_sqrt_mul_of_diracHermiteBiehler_eq hq
    (ht₁.trans ht₁₂) hE₂ hE₂'
  rw [hα₁, one_pow, one_mul, Real.sqrt_mul hw.le] at h₁
  refine ⟨h₁, hw, hw', hθ₁, hθ₂, ?_⟩
  rw [h₁, Real.sqrt_mul hw.le] at h₂
  have hpos : 0 < √w * √w' := by positivity
  have : ‖α₂‖ ^ 2 = 1 := by
    simpa [hpos.ne'] using h₂
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this

/-- **The transmission coefficient of a subinterval in trigonometric form.** If the
Hermite–Biehler functions at the times `0 ≤ t₁ ≤ t₂` and the real point `x` have trigonometric forms
with parameters `(α₁, θ₁)` and `(α₂, θ₂)` and common `w`, `w'`, `Φ`, and `|α₁| = 1`, then
`a_{t₁→t₂}(x) = e^{i(t₂ - t₁)x} α₂ conj α₁ sin (θ₂ - conj θ₁) / (i N)` with
`N = √(sinh (2 Im θ₁) sinh (2 Im θ₂))`. -/
theorem diracScatteringA_comp_add_ofReal_eq_sin :
    diracScatteringA (fun u ↦ q (t₁ + u)) (t₂ - t₁) x =
      exp (I * ((t₂ - t₁ : ℝ) * x)) * α₂ * conj α₁ * sin (θ₂ - conj θ₁) /
        (I * √(Real.sinh (2 * θ₁.im) * Real.sinh (2 * θ₂.im))) := by
  obtain ⟨hcos, hw, hw', hθ₁, hθ₂, -⟩ :=
    trigonometricForm_relations hq ht₁ ht₁₂ hα₁ hE₁ hE₁' hE₂ hE₂'
  obtain ⟨hγ, hN⟩ := resonanceFactor_mul_mul_sqrt hθ₁ hθ₂
  have : (√w : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hw).ne'
  have : (√w' : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hw').ne'
  rw [diracScatteringA_comp_add_eq_hermiteBiehler hq ⟨ht₁, ht₁₂⟩, conj_ofReal, hE₂, hE₁', hE₂',
    hE₁, cross_conj, hcos]
  push_cast
  field_simp
  linear_combination α₂ * conj α₁ * sin (θ₂ - conj θ₁) * hγ

/-- **The reflection coefficient of a subinterval in trigonometric form.** Under the hypotheses of
`TauCeti.diracScatteringA_comp_add_ofReal_eq_sin`,
`b_{t₁→t₂}(x) = -e^{i(t₂ - t₁)x} α₂ α₁ sin (θ₂ - θ₁) / (i N)` with
`N = √(sinh (2 Im θ₁) sinh (2 Im θ₂))`. -/
theorem diracScatteringB_comp_add_ofReal_eq_sin :
    diracScatteringB (fun u ↦ q (t₁ + u)) (t₂ - t₁) x =
      -(exp (I * ((t₂ - t₁ : ℝ) * x)) * α₂ * α₁ * sin (θ₂ - θ₁) /
        (I * √(Real.sinh (2 * θ₁.im) * Real.sinh (2 * θ₂.im)))) := by
  obtain ⟨hcos, hw, hw', hθ₁, hθ₂, -⟩ :=
    trigonometricForm_relations hq ht₁ ht₁₂ hα₁ hE₁ hE₁' hE₂ hE₂'
  obtain ⟨hγ, hN⟩ := resonanceFactor_mul_mul_sqrt hθ₁ hθ₂
  have : (√w : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hw).ne'
  have : (√w' : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hw').ne'
  rw [diracScatteringB_comp_add_eq_hermiteBiehler hq ⟨ht₁, ht₁₂⟩, hE₂, hE₁', hE₂', hE₁, cross,
    hcos]
  push_cast
  field_simp
  linear_combination -(α₂ * α₁ * sin (θ₂ - θ₁)) * hγ

/-- **The non-linear Fourier transform of a cut-off potential in trigonometric form.** Under the
hypotheses of `TauCeti.diracScatteringA_comp_add_ofReal_eq_sin`, the boundary function of the
cut-off potential `q 1_{(t₁, t₂)}` at `x` is
`-e^{2i t₁ x} α₁² sin (θ₂ - θ₁) / sin (θ₂ - conj θ₁)`. -/
theorem diracNonlinearFourierBoundary_indicator_Ioo_ofReal_eq_sin_div_sin :
    diracNonlinearFourierBoundary ((Ioo t₁ t₂).indicator q) x =
      -(exp (2 * I * (t₁ * x)) * α₁ ^ 2 * sin (θ₂ - θ₁) / sin (θ₂ - conj θ₁)) := by
  obtain ⟨-, -, -, hθ₁, hθ₂, hα₂⟩ :=
    trigonometricForm_relations hq ht₁ ht₁₂ hα₁ hE₁ hE₁' hE₂ hE₂'
  -- `sin (θ₂ - conj θ₁)` does not vanish, as its argument lies in the upper half-plane.
  have hsin : sin (θ₂ - conj θ₁) ≠ 0 := by
    rw [Ne, sin_eq_zero_iff]
    rintro ⟨k, hk⟩
    have := congrArg im hk
    simp only [sub_im, conj_im, mul_im, intCast_re, intCast_im, ofReal_re, ofReal_im,
      mul_zero, zero_mul, add_zero] at this
    linarith
  have hα₁' : α₁ * conj α₁ = 1 := by rw [mul_conj', hα₁]; simp
  have hα₂' : α₂ ≠ 0 := norm_ne_zero_iff.1 (by rw [hα₂]; exact one_ne_zero)
  have := (resonanceFactor_mul_mul_sqrt hθ₁ hθ₂).2
  have hconj : conj α₁ ≠ 0 := right_ne_zero_of_mul_eq_one hα₁'
  rw [diracNonlinearFourierBoundary_indicator_Ioo (hq.mono_set (Icc_subset_Icc_left ht₁)) ht₁
    ht₁₂, diracScatteringA_comp_add_ofReal_eq_sin hq ht₁ ht₁₂ hα₁ hE₁ hE₁' hE₂ hE₂',
    diracScatteringB_comp_add_ofReal_eq_sin hq ht₁ ht₁₂ hα₁ hE₁ hE₁' hE₂ hE₂']
  field_simp
  linear_combination α₁ * sin (θ₂ - θ₁) * hα₁'

/-- **The modulus of the transmission coefficient of a subinterval in trigonometric form.** Under
the hypotheses of `TauCeti.diracScatteringA_comp_add_ofReal_eq_sin`,
`|a_{t₁→t₂}(x)|² = 1 + (sin² Re (θ₂ - θ₁) + sinh² Im (θ₂ - θ₁)) / (sinh (2 Im θ₁) sinh (2 Im θ₂))`.
-/
theorem norm_diracScatteringA_comp_add_ofReal_sq_eq :
    ‖diracScatteringA (fun u ↦ q (t₁ + u)) (t₂ - t₁) x‖ ^ 2 =
      1 + (Real.sin (θ₂ - θ₁).re ^ 2 + Real.sinh (θ₂ - θ₁).im ^ 2) /
        (Real.sinh (2 * θ₁.im) * Real.sinh (2 * θ₂.im)) := by
  obtain ⟨-, -, -, hθ₁, hθ₂, hα₂⟩ :=
    trigonometricForm_relations hq ht₁ ht₁₂ hα₁ hE₁ hE₁' hE₂ hE₂'
  have hS : 0 ≤ Real.sinh (2 * θ₁.im) * Real.sinh (2 * θ₂.im) :=
    mul_nonneg (Real.sinh_nonneg_iff.2 (by positivity)) (Real.sinh_nonneg_iff.2 (by positivity))
  have hshift : IntegrableOn (fun u ↦ q (t₁ + u)) (Icc 0 (t₂ - t₁)) := by
    simpa only [add_comm t₁, sub_self] using
      IntegrableOn.comp_add_right_Icc (hq.mono_set (Icc_subset_Icc_left ht₁)) t₁
  have h := norm_diracScatteringA_sq_sub_norm_diracScatteringB_sq hshift (sub_nonneg.2 ht₁₂) x
  have hre : (I * ((t₂ - t₁ : ℝ) * (x : ℂ))).re = 0 := by simp
  rw [diracScatteringB_comp_add_ofReal_eq_sin hq ht₁ ht₁₂ hα₁ hE₁ hE₁' hE₂ hE₂'] at h
  simp only [norm_neg, norm_div, norm_mul, norm_exp, hre, Real.exp_zero, hα₁, hα₂, norm_I,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_one, one_mul,
    div_pow, Real.sq_sqrt hS, sq_norm_sin] at h
  linarith

end Subinterval

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Darboux
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Change of variables on an interval with a nonvanishing derivative

Mathlib's one-dimensional change of variables formula
`MeasureTheory.integral_image_eq_integral_abs_deriv_smul` asks for `f` to be injective on the set
of integration. On a convex subset `s` of `ℝ`, a derivative that never vanishes already forces
this: by Darboux's theorem the derivative has a constant sign on `s`, so `f` is strictly monotone
there. Hence the integral of `g` over `f '' s` is the integral of `|f'| • g ∘ f` over `s`
(`MeasureTheory.integral_image_eq_integral_abs_deriv_smul_of_ne_zero`). No continuity of the
derivative is needed.

If moreover `f` runs on `[t₁, t₂]` from one of `a`, `b` to the other while staying strictly
between them, then `f` maps `(t₁, t₂)` onto `(a, b)`, and the integral of `g` from `a` to `b` is
the integral of `|f'| • g ∘ f` over `(t₁, t₂)`
(`intervalIntegral.integral_eq_integral_Ioo_abs_deriv_smul_of_ne_zero`). This is the step
`dt = dx / |x'|` of the time quadratures of one-dimensional motions.

Two explicit substitutions in lower integrals over intervals are recorded as well: `s = ρ²` turns
a radial integral against `ρ dρ` over `(0, √c)` into half an integral over `(0, c)`
(`MeasureTheory.setLIntegral_Ioo_ofReal_mul_comp_sq`), and the decreasing affine substitution
`s = (c - a t) / b` exchanges `(0, c / a)` and `(0, c / b)` at the cost of the factor `b / a`
(`MeasureTheory.setLIntegral_Ioo_comp_sub_mul_div`). These are the radial steps of computing areas
in polar coordinates.

The substitutions `x = t²` and `t = cos θ` on `[0, 1]` are also provided for functions into any
real normed space by `intervalIntegral.integral_zero_one_eq_integral_mul_comp_sq` and
`intervalIntegral.integral_zero_one_eq_integral_sin_smul_comp_cos`. These two substitutions are
adapted from `integral_unit_eq_integral_sq` and `integral_unit_eq_integral_cos` in
`DLMF/Struve/Poisson.lean` of lean-DLMF (<https://github.com/bjbraams/lean-DLMF>).
-/

public section

open Set
open scoped ENNReal

namespace MeasureTheory

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {s : Set ℝ} {f f' : ℝ → ℝ}

/-- **Change of variables for a nonvanishing derivative.** If `f` has a nonvanishing derivative
`f'` within a convex set `s ⊆ ℝ` at each point of `s`, then the integral of `g` over `f '' s` is
the integral of `|f'| • g ∘ f` over `s`. -/
theorem integral_image_eq_integral_abs_deriv_smul_of_ne_zero (hs : Convex ℝ s)
    (hf' : ∀ x ∈ s, HasDerivWithinAt f (f' x) s x) (hf'0 : ∀ x ∈ s, f' x ≠ 0) (g : ℝ → F) :
    ∫ x in f '' s, g x = ∫ x in s, |f' x| • g (f x) := by
  have hc : ContinuousOn f s := fun x hx ↦ (hf' x hx).continuousWithinAt
  have hi (x : ℝ) (hx : x ∈ interior s) : HasDerivWithinAt f (f' x) (interior s) x :=
    (hf' x (interior_subset hx)).mono interior_subset
  have hinj : InjOn f s := by
    rcases hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne hs hf' hf'0 with hneg | hpos
    · exact (strictAntiOn_of_hasDerivWithinAt_neg hs hc hi
        fun x hx ↦ hneg x (interior_subset hx)).injOn
    · exact (strictMonoOn_of_hasDerivWithinAt_pos hs hc hi
        fun x hx ↦ hpos x (interior_subset hx)).injOn
  exact integral_image_eq_integral_abs_deriv_smul hs.ordConnected.measurableSet hf' hinj g

/-- **The substitution `s = ρ²` in a radial integral against `ρ dρ`.** For any `J : ℝ → [0, ∞]`,
`∫_0^√c J(ρ²) ρ dρ = (1 / 2) ∫_0^c J(s) ds`. -/
theorem setLIntegral_Ioo_ofReal_mul_comp_sq (c : ℝ) (J : ℝ → ℝ≥0∞) :
    ∫⁻ ρ in Ioo 0 √c, ENNReal.ofReal ρ * J (ρ ^ 2) = 2⁻¹ * ∫⁻ s in Ioo 0 c, J s := by
  have himage : (fun ρ : ℝ ↦ ρ ^ 2) '' Ioo 0 √c = Ioo 0 c := by
    ext s
    constructor
    · rintro ⟨ρ, ⟨hρ, hρc⟩, rfl⟩
      exact ⟨by positivity, (Real.lt_sqrt hρ.le).1 hρc⟩
    · rintro ⟨hs, hsc⟩
      exact ⟨√s, ⟨Real.sqrt_pos.2 hs, Real.sqrt_lt_sqrt hs.le hsc⟩, Real.sq_sqrt hs.le⟩
  have hinj : InjOn (fun ρ : ℝ ↦ ρ ^ 2) (Ioo 0 √c) := fun x hx y hy hxy ↦
    (pow_left_inj₀ hx.1.le hy.1.le two_ne_zero).1 hxy
  rw [← himage, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
    (fun ρ _ ↦ (hasDerivAt_pow 2 ρ).hasDerivWithinAt) hinj, ← lintegral_const_mul' _ _
    (ENNReal.inv_ne_top.2 two_ne_zero)]
  refine setLIntegral_congr_fun measurableSet_Ioo fun ρ hρ ↦ ?_
  have hderiv : ENNReal.ofReal |(2 : ℕ) * ρ ^ (2 - 1)| = 2 * ENNReal.ofReal ρ := by
    simp [abs_of_pos hρ.1, ENNReal.ofReal_mul]
  rw [hderiv, mul_assoc, ENNReal.inv_mul_cancel_left two_ne_zero ENNReal.ofNat_ne_top]

/-- **The affine substitution `s = (c - a t) / b`**, which maps `(0, c / a)` onto `(0, c / b)`
reversing orientation: for `a, b > 0` and any `J : ℝ → [0, ∞]`,
`∫_0^(c/a) J((c - a t) / b) dt = (b / a) ∫_0^(c/b) J(s) ds`. -/
theorem setLIntegral_Ioo_comp_sub_mul_div {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (J : ℝ → ℝ≥0∞) :
    ∫⁻ t in Ioo 0 (c / a), J ((c - a * t) / b) =
      ENNReal.ofReal (b / a) * ∫⁻ s in Ioo 0 (c / b), J s := by
  have himage : (fun s : ℝ ↦ (c - b * s) / a) '' Ioo 0 (c / b) = Ioo 0 (c / a) := by
    ext t
    constructor
    · rintro ⟨s, ⟨hs, hsc⟩, rfl⟩
      rw [lt_div_iff₀ hb] at hsc
      refine ⟨div_pos (by linarith) ha, div_lt_div_of_pos_right (by nlinarith) ha⟩
    · rintro ⟨ht, htc⟩
      rw [lt_div_iff₀ ha] at htc
      refine ⟨(c - a * t) / b, ⟨div_pos (by linarith) hb, div_lt_div_of_pos_right
        (by nlinarith) hb⟩, ?_⟩
      field_simp
      ring
  have hinj : InjOn (fun s : ℝ ↦ (c - b * s) / a) (Ioo 0 (c / b)) := fun x _ y _ hxy ↦ by
    simp only at hxy
    field_simp at hxy
    nlinarith
  have hderiv : ∀ s, HasDerivAt (fun s : ℝ ↦ (c - b * s) / a) (-b / a) s := fun s ↦ by
    simpa using (((hasDerivAt_id s).const_mul b).const_sub c).div_const a
  rw [← himage, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
    (fun s _ ↦ (hderiv s).hasDerivWithinAt) hinj, ← lintegral_const_mul' _ _
    ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
  congr 1
  · rw [neg_div, abs_neg, abs_of_pos (div_pos hb ha)]
  · congr 1
    field_simp
    ring

end MeasureTheory

namespace intervalIntegral

open MeasureTheory

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f f' : ℝ → ℝ} {a b t₁ t₂ : ℝ}

/-- **Change of variables along a monotone passage.** Let `f` be continuous on `[t₁, t₂]` with a
nonvanishing derivative `f'` on `(t₁, t₂)`, run from one of `a`, `b` to the other on `[t₁, t₂]` and
stay strictly between them on `(t₁, t₂)`. Then the integral of `g` from `a` to `b` is the integral
of `|f'| • g ∘ f` over `(t₁, t₂)`. -/
theorem integral_eq_integral_Ioo_abs_deriv_smul_of_ne_zero (ht : t₁ ≤ t₂)
    (hf : ContinuousOn f (Icc t₁ t₂))
    (hf' : ∀ t ∈ Ioo t₁ t₂, HasDerivWithinAt f (f' t) (Ioo t₁ t₂) t)
    (hf'0 : ∀ t ∈ Ioo t₁ t₂, f' t ≠ 0) (hends : f t₁ = a ∧ f t₂ = b ∨ f t₁ = b ∧ f t₂ = a)
    (hmaps : MapsTo f (Ioo t₁ t₂) (Ioo a b)) (g : ℝ → F) :
    ∫ x in a..b, g x = ∫ t in Ioo t₁ t₂, |f' t| • g (f t) := by
  have himage : f '' Ioo t₁ t₂ = Ioo a b := by
    refine hmaps.image_subset.antisymm ?_
    rcases hends with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · simpa only [h₁, h₂] using intermediate_value_Ioo ht hf
    · simpa only [h₁, h₂] using intermediate_value_Ioo' ht hf
  have hab : a ≤ b := by
    rcases ht.eq_or_lt with rfl | ht'
    · rcases hends with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rw [← h₁, ← h₂]
    · obtain ⟨h₁, h₂⟩ := hmaps ⟨left_lt_add_div_two.2 ht', add_div_two_lt_right.2 ht'⟩
      exact (h₁.trans h₂).le
  rw [integral_of_le hab, integral_Ioc_eq_integral_Ioo, ← himage,
    integral_image_eq_integral_abs_deriv_smul_of_ne_zero (convex_Ioo t₁ t₂) hf' hf'0 g]

/-- The substitution `x = t²` on `[0, 1]`: `∫₀¹ g(x) dx = ∫₀¹ 2t g(t²) dt`. -/
theorem integral_zero_one_eq_integral_mul_comp_sq (g : ℝ → F) :
    ∫ x in (0 : ℝ)..1, g x = ∫ t in (0 : ℝ)..1, (2 * t) • g (t ^ 2) := by
  rw [integral_eq_integral_Ioo_abs_deriv_smul_of_ne_zero (f := fun t : ℝ => t ^ 2)
    (f' := fun t => 2 * t) zero_le_one (by fun_prop)
    (fun t _ => by simpa using (hasDerivAt_pow 2 t).hasDerivWithinAt)
    (fun t ht => mul_ne_zero two_ne_zero (ne_of_gt ht.1)) (Or.inl ⟨by simp, by simp⟩)
    (fun t ht => by
      dsimp
      exact ⟨sq_pos_of_pos ht.1, by nlinarith [ht.1, ht.2]⟩) g,
    integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo fun t ht => by
    rw [abs_of_pos (by linarith [ht.1] : (0 : ℝ) < 2 * t)]

/-- The substitution `t = cos θ` on `[0, 1]`: `∫₀¹ g(t) dt = ∫₀^{π/2} sin θ g(cos θ) dθ`. -/
theorem integral_zero_one_eq_integral_sin_smul_comp_cos (g : ℝ → F) :
    ∫ t in (0 : ℝ)..1, g t = ∫ θ in (0 : ℝ)..Real.pi / 2, Real.sin θ • g (Real.cos θ) := by
  have hsin (t : ℝ) (ht : t ∈ Ioo 0 (Real.pi / 2)) : 0 < Real.sin t :=
    Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2, Real.pi_pos])
  rw [integral_eq_integral_Ioo_abs_deriv_smul_of_ne_zero (f := Real.cos)
    (f' := fun t => -Real.sin t) (by positivity) Real.continuous_cos.continuousOn
    (fun t _ => (Real.hasDerivAt_cos t).hasDerivWithinAt)
    (fun t ht => neg_ne_zero.2 (hsin t ht).ne')
    (Or.inr ⟨Real.cos_zero, Real.cos_pi_div_two⟩)
    (fun t ht => ⟨Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩,
      by simpa using Real.cos_lt_cos_of_nonneg_of_le_pi_div_two le_rfl ht.2.le ht.1⟩) g,
    integral_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2), integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo fun t ht => by
    rw [abs_neg, abs_of_pos (hsin t ht)]

end intervalIntegral

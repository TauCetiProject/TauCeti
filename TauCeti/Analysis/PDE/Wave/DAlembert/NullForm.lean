/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.PDE.Wave.NullForm
import Mathlib.Analysis.InnerProductSpace.Laplacian
import TauCeti.Analysis.Calculus.ParametricFDeriv
import TauCeti.Analysis.Normed.Ring.Basic
import TauCeti.Analysis.PDE.Wave.DAlembert.Basic
import TauCeti.MeasureTheory.Integral.Lebesgue.NullCoordinates
import TauCeti.MeasureTheory.Integral.MeanInequalities

/-!
# The null-form estimate for one-dimensional free waves

In one space dimension every classical solution of the wave equation `∂ₜ²u = ∂ₓ²u` is the sum
`u(t, x) = F(x + t) + G(x - t)` of a left-moving and a right-moving wave. Writing
`α = (u₀' + u₁) / 2` and `β = (u₀' - u₁) / 2` for its data `(u₀, u₁)`, its derivatives are
`∂ₜu = α(x + t) - β(x - t)` and `∂ₓu = α(x + t) + β(x - t)`. For two solutions `φ` and `ψ` the
products of two left-moving or of two right-moving factors cancel in the null form
`Q₀(φ, ψ) = ∂ₜφ ∂ₜψ - ∂ₓφ ∂ₓψ`:

`Q₀(φ, ψ)(t, x) = -2 (α_φ(x + t) β_ψ(x - t) + α_ψ(x + t) β_φ(x - t))`,

and likewise `Q₀₁(φ, ψ) = ∂ₜφ ∂ₓψ - ∂ₓφ ∂ₜψ = 2 (α_φ(x + t) β_ψ(x - t) - α_ψ(x + t) β_φ(x - t))`.
Only products of functions of the two different null coordinates `x + t` and `x - t` remain, and
these are square integrable over space-time by Fubini's theorem. This gives the **Klainerman–
Machedon estimate** in dimension one, with the sharp constant:

`∫∫ |Q(φ, ψ)|² dx dt ≤ (1 / 2) E(φ) E(ψ)`, `E(u) = ∫ (∂ₜu(0, x)² + ∂ₓu(0, x)²) dx`,

for `Q = Q₀` and `Q = Q₀₁`. Here `E(u)` is the squared norm of the data of `u` in
`\dot H¹ × L²`, which in dimension one is also `\dot H^{(d + 1) / 2} × \dot H^{(d - 1) / 2}`.
For `Q₀`, equality holds for every pair of a left-moving and a right-moving wave, while two waves
travelling in the same direction do not interact: their null form vanishes identically. By
contrast, the product `∂ₜφ ∂ₜψ`, which is not a null form, contains the term
`α_φ(x + t) α_ψ(x + t)` of two left-moving factors, which is constant along the lines
`x + t = const`.

The estimate is stated for classical (`C²`) solutions on the whole space-time plane, with no decay
assumption: all integrals are lower Lebesgue integrals in `ℝ≥0∞`, so solutions of infinite energy
are allowed. The analytic content is
`TauCeti.PDE.lintegral_lintegral_enorm_mul_add_mul_sq_le`, the bilinear estimate
`∫∫ |a(x + t) d(x - t) + c(x + t) b(x - t)|² ≤ (1 / 2) (‖a‖² + ‖b‖²) (‖c‖² + ‖d‖²)` in `L²(ℝ)`,
which follows from the change of variables to the null coordinates `(x + t, x - t)` and the
Cauchy–Schwarz inequality.

## Main declarations

* `TauCeti.PDE.lintegral_lintegral_enorm_mul_add_mul_sq_le`: the bilinear estimate for products of
  functions of the two null coordinates.
* `TauCeti.PDE.lintegral_lintegral_nullFormQ₀_sq_le`: the Klainerman–Machedon estimate for `Q₀`.
* `TauCeti.PDE.lintegral_lintegral_nullFormQ_sq_le`: the same estimate for `Q₀₁`.
* `TauCeti.PDE.lintegral_lintegral_nullFormQ₀_comp_add_comp_sub_sq`: equality for a left-moving
  and a right-moving wave, so the constant `1 / 2` is sharp.
* `TauCeti.PDE.nullFormQ₀_comp_add_comp_add`: waves travelling in the same direction do not
  interact.

## References

* S. Klainerman and M. Machedon, *Space-time estimates for null forms and the local existence
  theorem*, Comm. Pure Appl. Math. 46 (1993) 1221–1268, Theorem 2.3, for the estimate in three
  space dimensions.
* T. Tao, *Nonlinear Dispersive Equations: Local and Global Analysis*, CBMS Regional Conference
  Series in Mathematics 106, AMS, 2006, (6.29) and Exercise 6.23, for the estimate in one space
  dimension through null coordinates.
-/

public section

noncomputable section

open Function MeasureTheory
open scoped ENNReal

namespace TauCeti

namespace PDE

/-! ### The bilinear estimate in null coordinates -/

/-- The bilinear estimate `lintegral_lintegral_enorm_mul_add_mul_sq_le` for `ℝ≥0∞`-valued
functions. -/
private theorem lintegral_lintegral_mul_add_mul_sq_le {a b c d : ℝ → ℝ≥0∞} (ha : AEMeasurable a)
    (hb : AEMeasurable b) (hc : AEMeasurable c) (hd : AEMeasurable d) :
    ∫⁻ t, ∫⁻ x, (a (x + t) * d (x - t) + c (x + t) * b (x - t)) ^ 2 ≤
      2⁻¹ * ((∫⁻ z, a z ^ 2) + ∫⁻ z, b z ^ 2) * ((∫⁻ z, c z ^ 2) + ∫⁻ z, d z ^ 2) := by
  have hamgm (x y : ℝ≥0∞) : 2 * x * y ≤ x ^ 2 + y ^ 2 := by
    rcases eq_or_ne x ⊤ with rfl | hx
    · simp
    rcases eq_or_ne y ⊤ with rfl | hy
    · simp
    lift x to NNReal using hx
    lift y to NNReal using hy
    exact_mod_cast two_mul_le_add_sq x y
  -- Pass to null coordinates and expand the square into three products of a function of `u` and
  -- a function of `v`.
  have hnull := lintegral_lintegral_comp_add_comp_sub
    (H := fun p ↦ (a p.1 * d p.2 + c p.1 * b p.2) ^ 2) (by fun_prop)
  have hexp : ∫⁻ p : ℝ × ℝ, (a p.1 * d p.2 + c p.1 * b p.2) ^ 2 =
      (∫⁻ z, a z ^ 2) * (∫⁻ z, d z ^ 2) + (∫⁻ z, c z ^ 2) * (∫⁻ z, b z ^ 2) +
        2 * ((∫⁻ z, a z * c z) * ∫⁻ z, d z * b z) := by
    rw [Measure.volume_eq_prod, ← lintegral_prod_mul (by fun_prop) (by fun_prop),
      ← lintegral_prod_mul (by fun_prop) (by fun_prop),
      ← lintegral_prod_mul (by fun_prop) (by fun_prop), ← lintegral_const_mul' _ _ (by simp),
      ← lintegral_add_left' (by fun_prop), ← lintegral_add_left' (by fun_prop)]
    exact lintegral_congr fun p ↦ by ring
  -- The cross term is bounded by the Cauchy–Schwarz inequality.
  have hX : (∫⁻ z, a z * c z) ^ 2 ≤ (∫⁻ z, a z ^ 2) * ∫⁻ z, c z ^ 2 :=
    sq_lintegral_le (by fun_prop) (by fun_prop) (ae_of_all _ fun z ↦ (mul_pow _ _ _).le)
  have hY : (∫⁻ z, d z * b z) ^ 2 ≤ (∫⁻ z, b z ^ 2) * ∫⁻ z, d z ^ 2 :=
    sq_lintegral_le (by fun_prop) (by fun_prop)
      (ae_of_all _ fun z ↦ (by rw [mul_pow, mul_comm]))
  simp only at hnull
  rw [hnull, hexp, mul_assoc]
  gcongr
  calc _ ≤ (∫⁻ z, a z ^ 2) * (∫⁻ z, d z ^ 2) + (∫⁻ z, c z ^ 2) * (∫⁻ z, b z ^ 2) +
        ((∫⁻ z, a z ^ 2) * (∫⁻ z, c z ^ 2) + (∫⁻ z, b z ^ 2) * ∫⁻ z, d z ^ 2) := by
        gcongr
        exact (mul_assoc (2 : ℝ≥0∞) _ _ ▸ hamgm _ _).trans (add_le_add hX hY)
    _ = _ := by ring

/-- **The bilinear estimate in null coordinates.** For square-integrable `a, b, c, d` on `ℝ` with
values in a seminormed ring,
`∫∫ |a(x + t) d(x - t) + c(x + t) b(x - t)|² dx dt ≤ (1 / 2) (‖a‖² + ‖b‖²) (‖c‖² + ‖d‖²)`, with
`L²` norms on the right. Each summand is a product of a function of `x + t` and a function of
`x - t`, which are integrated separately in null coordinates; the cross term is bounded by the
Cauchy–Schwarz inequality. -/
theorem lintegral_lintegral_enorm_mul_add_mul_sq_le {R : Type*} [NonUnitalSeminormedRing R]
    {a b c d : ℝ → R} (ha : AEStronglyMeasurable a) (hb : AEStronglyMeasurable b)
    (hc : AEStronglyMeasurable c) (hd : AEStronglyMeasurable d) :
    ∫⁻ t, ∫⁻ x, ‖a (x + t) * d (x - t) + c (x + t) * b (x - t)‖ₑ ^ 2 ≤
      2⁻¹ * ((∫⁻ z, ‖a z‖ₑ ^ 2) + ∫⁻ z, ‖b z‖ₑ ^ 2) *
        ((∫⁻ z, ‖c z‖ₑ ^ 2) + ∫⁻ z, ‖d z‖ₑ ^ 2) := by
  refine le_trans (lintegral_mono fun t ↦ lintegral_mono fun x ↦ ?_)
    (lintegral_lintegral_mul_add_mul_sq_le ha.eNorm hb.eNorm hc.eNorm hd.eNorm)
  gcongr
  exact (eNorm_add_le _ _).trans (add_le_add (eNorm_mul_le _ _) (eNorm_mul_le _ _))

/-! ### Free waves in null coordinates -/

section FreeWave

variable {u φ ψ : ℝ → ℝ → ℝ}

/-- The profile `α = (u₀' + u₁) / 2` of the left-moving part of a free wave `u`, with
`∂ₜu + ∂ₓu = 2 α(x + t)`. -/
private def leftProfile (u : ℝ → ℝ → ℝ) (z : ℝ) : ℝ :=
  2⁻¹ * (deriv (u 0) z + timeDeriv u 0 z)

/-- The profile `β = (u₀' - u₁) / 2` of the right-moving part of a free wave `u`, with
`∂ₓu - ∂ₜu = 2 β(x - t)`. -/
private def rightProfile (u : ℝ → ℝ → ℝ) (z : ℝ) : ℝ :=
  2⁻¹ * (deriv (u 0) z - timeDeriv u 0 z)

/-- For a `C²` function `u` on the plane, `∂ₜu(0, ·)` and `∂ₓu(0, ·)` are continuous, and so are
the two profiles. -/
private theorem continuous_leftProfile_rightProfile (hu : ContDiff ℝ 2 (uncurry u)) :
    Continuous (leftProfile u) ∧ Continuous (rightProfile u) := by
  have hf : ContDiff ℝ 2 (u 0) := hu.comp (contDiff_const.prodMk contDiff_id)
  have hd : Continuous (deriv (u 0)) := hf.continuous_deriv one_le_two
  have hg : Continuous (timeDeriv u 0) := by
    rw [funext (timeDeriv_def u 0)]
    exact (contDiff_deriv_slice_left (n := 1) hu 0).continuous
  exact ⟨continuous_const.mul (hd.add hg), continuous_const.mul (hd.sub hg)⟩

/-- **The derivatives of a free wave in one space dimension.** A `C²` solution of `Pu = 0` on the
plane has `∂ₜu(t, x) = α(x + t) - β(x - t)` and `∂ₓu(t, x) = α(x + t) + β(x - t)`. -/
private theorem timeDeriv_eq_and_deriv_eq (hu : ContDiff ℝ 2 (uncurry u))
    (hPu : ∀ t x, waveOp u t x = 0) (t x : ℝ) :
    timeDeriv u t x = leftProfile u (x + t) - rightProfile u (x - t) ∧
      deriv (u t) x = leftProfile u (x + t) + rightProfile u (x - t) := by
  have hwave (t x : ℝ) : deriv (fun s ↦ deriv (fun r ↦ u r x) s) t = deriv (deriv (u t)) x := by
    have h := hPu t x
    rwa [waveOp_def, InnerProductSpace.laplacian_eq_iteratedDeriv_real, iteratedDeriv_succ,
      iteratedDeriv_one, sub_eq_zero] at h
  have hf : Differentiable ℝ (u 0) :=
    (hu.comp (contDiff_const.prodMk contDiff_id)).differentiable two_ne_zero
  have hg : Continuous (timeDeriv u 0) := by
    rw [funext (timeDeriv_def u 0)]
    exact (contDiff_deriv_slice_left (n := 1) hu 0).continuous
  unfold leftProfile rightProfile
  have hrep' := funext fun t ↦ funext (eq_dAlembert_of_deriv_deriv_eq hu hwave t)
  rw [← funext (timeDeriv_def u 0)] at hrep'
  set f := u 0
  set g := timeDeriv u 0
  have hrep : u = dAlembert f g := hrep'
  rw [timeDeriv_def, hrep, (hasDerivAt_dAlembert_time hf hg t x).deriv,
    (hasDerivAt_dAlembert_space hf hg t x).deriv]
  simp only [smul_eq_mul, and_self]

/-- The data norm `∫ (∂ₜu(0, x)² + ∂ₓu(0, x)²) dx` of a free wave is `2 (‖α‖² + ‖β‖²)`. -/
private theorem lintegral_timeDeriv_sq_add_deriv_sq_eq (hu : ContDiff ℝ 2 (uncurry u))
    (hPu : ∀ t x, waveOp u t x = 0) :
    ∫⁻ x, (‖timeDeriv u 0 x‖ₑ ^ 2 + ‖deriv (u 0) x‖ₑ ^ 2) =
      2 * ((∫⁻ z, ‖leftProfile u z‖ₑ ^ 2) + ∫⁻ z, ‖rightProfile u z‖ₑ ^ 2) := by
  have h := lintegral_enorm_sub_sq_add_enorm_add_sq (B' := rightProfile u)
    (continuous_leftProfile_rightProfile hu).1.aestronglyMeasurable 0
  simp only [add_zero, sub_zero] at h
  rw [mul_add, ← h]
  refine lintegral_congr fun x ↦ ?_
  obtain ⟨h₁, h₂⟩ := timeDeriv_eq_and_deriv_eq hu hPu 0 x
  simp only [add_zero, sub_zero] at h₁ h₂
  rw [h₁, h₂]

/-- The common step of the estimates for `Q₀` and `Q₀₁`: a function `Q` of `(t, x)` with
`|Q| = |2| |α_φ(x + t) β_ψ(x - t) + α_ψ(x + t) b(x - t)|`, where `|b| = |β_φ|`, satisfies
`∫∫ |Q|² ≤ (1 / 2) E(φ) E(ψ)`. -/
private theorem lintegral_lintegral_sq_le_of_eNorm_eq (hφ : ContDiff ℝ 2 (uncurry φ))
    (hψ : ContDiff ℝ 2 (uncurry ψ)) (hPφ : ∀ t x, waveOp φ t x = 0)
    (hPψ : ∀ t x, waveOp ψ t x = 0) {b : ℝ → ℝ} (hbc : Continuous b)
    (hb : ∀ z, ‖b z‖ₑ = ‖rightProfile φ z‖ₑ) {Q : ℝ → ℝ → ℝ}
    (hQ : ∀ t x, ‖Q t x‖ₑ = ‖(2 : ℝ)‖ₑ *
      ‖leftProfile φ (x + t) * rightProfile ψ (x - t) + leftProfile ψ (x + t) * b (x - t)‖ₑ) :
    ∫⁻ t, ∫⁻ x, ‖Q t x‖ₑ ^ 2 ≤
      2⁻¹ * (∫⁻ x, (‖timeDeriv φ 0 x‖ₑ ^ 2 + ‖deriv (φ 0) x‖ₑ ^ 2)) *
        ∫⁻ x, (‖timeDeriv ψ 0 x‖ₑ ^ 2 + ‖deriv (ψ 0) x‖ₑ ^ 2) := by
  have hαφ := (continuous_leftProfile_rightProfile hφ).1
  obtain ⟨hαψ, hβψ⟩ := continuous_leftProfile_rightProfile hψ
  have h := lintegral_lintegral_enorm_mul_add_mul_sq_le hαφ.aestronglyMeasurable
    hbc.aestronglyMeasurable hαψ.aestronglyMeasurable hβψ.aestronglyMeasurable
  have h2 : ‖(2 : ℝ)‖ₑ = 2 := by simpa using Real.eNorm_natCast 2
  simp only [hb] at h
  simp_rw [hQ, h2, mul_pow, lintegral_const_mul' _ _ (by simp : (2 : ℝ≥0∞) ^ 2 ≠ ⊤)]
  rw [lintegral_timeDeriv_sq_add_deriv_sq_eq hφ hPφ, lintegral_timeDeriv_sq_add_deriv_sq_eq hψ hPψ]
  calc _ ≤ 2 ^ 2 * (2⁻¹ * ((∫⁻ z, ‖leftProfile φ z‖ₑ ^ 2) + ∫⁻ z, ‖rightProfile φ z‖ₑ ^ 2) *
        ((∫⁻ z, ‖leftProfile ψ z‖ₑ ^ 2) + ∫⁻ z, ‖rightProfile ψ z‖ₑ ^ 2)) := by gcongr
    _ = _ := by ring

/-- **The Klainerman–Machedon estimate in one space dimension.** For `C²` solutions `φ, ψ` of the
free wave equation `∂ₜ²u = ∂ₓ²u` on the plane, the null form `Q₀(φ, ψ) = ∂ₜφ ∂ₜψ - ∂ₓφ ∂ₓψ`
satisfies `∫∫ |Q₀(φ, ψ)|² dx dt ≤ (1 / 2) E(φ) E(ψ)`, where
`E(u) = ∫ (∂ₜu(0, x)² + ∂ₓu(0, x)²) dx` is the squared `\dot H¹ × L²` norm of the data of `u`. The
constant `1 / 2` is sharp (`lintegral_lintegral_nullFormQ₀_comp_add_comp_sub_sq`). -/
theorem lintegral_lintegral_nullFormQ₀_sq_le (hφ : ContDiff ℝ 2 (uncurry φ))
    (hψ : ContDiff ℝ 2 (uncurry ψ)) (hPφ : ∀ t x, waveOp φ t x = 0)
    (hPψ : ∀ t x, waveOp ψ t x = 0) :
    ∫⁻ t, ∫⁻ x, ‖nullFormQ₀ φ ψ t x‖ₑ ^ 2 ≤
      2⁻¹ * (∫⁻ x, (‖timeDeriv φ 0 x‖ₑ ^ 2 + ‖deriv (φ 0) x‖ₑ ^ 2)) *
        ∫⁻ x, (‖timeDeriv ψ 0 x‖ₑ ^ 2 + ‖deriv (ψ 0) x‖ₑ ^ 2) := by
  refine lintegral_lintegral_sq_le_of_eNorm_eq hφ hψ hPφ hPψ
    (continuous_leftProfile_rightProfile hφ).2 (fun _ ↦ rfl) fun t x ↦ ?_
  obtain ⟨hφt, hφx⟩ := timeDeriv_eq_and_deriv_eq hφ hPφ t x
  obtain ⟨hψt, hψx⟩ := timeDeriv_eq_and_deriv_eq hψ hPψ t x
  rw [nullFormQ₀_eq_timeDeriv_mul_sub_deriv_mul, hφt, hφx, hψt, hψx,
    show ∀ p q r s : ℝ, (p - q) * (r - s) - (p + q) * (r + s) = -2 * (p * s + r * q) from
      fun _ _ _ _ ↦ by ring, eNorm_mul, eNorm_neg]

/-- **The Klainerman–Machedon estimate for `Q₀₁` in one space dimension.** For `C²` solutions
`φ, ψ` of the free wave equation on the plane, the antisymmetric null form
`Q₀₁(φ, ψ) = ∂ₜφ ∂ₓψ - ∂ₓφ ∂ₜψ` satisfies `∫∫ |Q₀₁(φ, ψ)|² dx dt ≤ (1 / 2) E(φ) E(ψ)`, where
`E(u) = ∫ (∂ₜu(0, x)² + ∂ₓu(0, x)²) dx`. -/
theorem lintegral_lintegral_nullFormQ_sq_le (hφ : ContDiff ℝ 2 (uncurry φ))
    (hψ : ContDiff ℝ 2 (uncurry ψ)) (hPφ : ∀ t x, waveOp φ t x = 0)
    (hPψ : ∀ t x, waveOp ψ t x = 0) :
    ∫⁻ t, ∫⁻ x, ‖nullFormQ (1, 0) (0, 1) φ ψ t x‖ₑ ^ 2 ≤
      2⁻¹ * (∫⁻ x, (‖timeDeriv φ 0 x‖ₑ ^ 2 + ‖deriv (φ 0) x‖ₑ ^ 2)) *
        ∫⁻ x, (‖timeDeriv ψ 0 x‖ₑ ^ 2 + ‖deriv (ψ 0) x‖ₑ ^ 2) := by
  refine lintegral_lintegral_sq_le_of_eNorm_eq hφ hψ hPφ hPψ
    (continuous_leftProfile_rightProfile hφ).2.neg (fun _ ↦ eNorm_neg _) fun t x ↦ ?_
  obtain ⟨hφt, hφx⟩ := timeDeriv_eq_and_deriv_eq hφ hPφ t x
  obtain ⟨hψt, hψx⟩ := timeDeriv_eq_and_deriv_eq hψ hPψ t x
  rw [nullFormQ_mk_one_zero_mk_zero ((hφ.differentiable two_ne_zero) _)
      ((hψ.differentiable two_ne_zero) _), fderiv_apply_one_eq_deriv, fderiv_apply_one_eq_deriv,
    hφt, hφx, hψt, hψx,
    show ∀ p q r s : ℝ, (p - q) * (r + s) - (p + q) * (r - s) = 2 * (p * s + r * -q) from
      fun _ _ _ _ ↦ by ring, eNorm_mul, Pi.neg_apply]

end FreeWave

/-! ### Travelling waves -/

section TravellingWave

variable (A B : ℝ → ℝ)

/-- **Waves travelling to the left do not interact.** For any profiles `A, B`, the null form of
`A(x + t)` and `B(x + t)` vanishes. -/
@[simp]
theorem nullFormQ₀_comp_add_comp_add (t x : ℝ) :
    nullFormQ₀ (fun s y ↦ A (y + s)) (fun s y ↦ B (y + s)) t x = 0 := by
  rw [nullFormQ₀_eq_timeDeriv_mul_sub_deriv_mul, timeDeriv_def, timeDeriv_def]
  simp only [deriv_comp_const_add, deriv_comp_add_const, sub_self]

/-- **Waves travelling to the right do not interact.** For any profiles `A, B`, the null form of
`A(x - t)` and `B(x - t)` vanishes. -/
@[simp]
theorem nullFormQ₀_comp_sub_comp_sub (t x : ℝ) :
    nullFormQ₀ (fun s y ↦ A (y - s)) (fun s y ↦ B (y - s)) t x = 0 := by
  rw [nullFormQ₀_eq_timeDeriv_mul_sub_deriv_mul, timeDeriv_def, timeDeriv_def]
  simp only [deriv_comp_const_sub, deriv_comp_sub_const, neg_mul_neg, sub_self]

/-- The null form of a left-moving wave `A(x + t)` and a right-moving wave `B(x - t)` is
`-2 A'(x + t) B'(x - t)`. -/
@[simp]
theorem nullFormQ₀_comp_add_comp_sub (t x : ℝ) :
    nullFormQ₀ (fun s y ↦ A (y + s)) (fun s y ↦ B (y - s)) t x =
      -2 * (deriv A (x + t) * deriv B (x - t)) := by
  rw [nullFormQ₀_eq_timeDeriv_mul_sub_deriv_mul, timeDeriv_def, timeDeriv_def]
  simp only [deriv_comp_const_add, deriv_comp_add_const, deriv_comp_const_sub,
    deriv_comp_sub_const]
  ring

/-- **The constant of the Klainerman–Machedon estimate is sharp.** For a left-moving wave
`φ(t, x) = A(x + t)` and a right-moving wave `ψ(t, x) = B(x - t)`, with arbitrary profiles,
`∫∫ |Q₀(φ, ψ)|² dx dt = (1 / 2) E(φ) E(ψ)`, where `E(u) = ∫ (∂ₜu(0, x)² + ∂ₓu(0, x)²) dx`. -/
theorem lintegral_lintegral_nullFormQ₀_comp_add_comp_sub_sq :
    ∫⁻ t, ∫⁻ x, ‖nullFormQ₀ (fun s y ↦ A (y + s)) (fun s y ↦ B (y - s)) t x‖ₑ ^ 2 =
      2⁻¹ * (∫⁻ x, (‖timeDeriv (fun s y ↦ A (y + s)) 0 x‖ₑ ^ 2 +
          ‖deriv ((fun s y ↦ A (y + s)) 0) x‖ₑ ^ 2)) *
        ∫⁻ x, (‖timeDeriv (fun s y ↦ B (y - s)) 0 x‖ₑ ^ 2 +
          ‖deriv ((fun s y ↦ B (y - s)) 0) x‖ₑ ^ 2) := by
  have h2 : ‖(-2 : ℝ)‖ₑ = 2 := by simpa using Real.eNorm_natCast 2
  have hnull := lintegral_lintegral_comp_add_comp_sub
    (H := fun p ↦ 2 ^ 2 * (‖deriv A p.1‖ₑ ^ 2 * ‖deriv B p.2‖ₑ ^ 2)) (by fun_prop)
  simp only [nullFormQ₀_comp_add_comp_sub, eNorm_mul, h2, mul_pow, timeDeriv_def,
    deriv_comp_const_add, deriv_comp_const_sub, add_zero, sub_zero, eNorm_neg] at hnull ⊢
  rw [hnull, lintegral_const_mul' _ _ (by simp), Measure.volume_eq_prod,
    lintegral_prod_mul (f := fun z ↦ ‖deriv A z‖ₑ ^ 2) (g := fun z ↦ ‖deriv B z‖ₑ ^ 2)
      (by fun_prop) (by fun_prop)]
  simp only [← two_mul, lintegral_const_mul' _ _ (by simp : (2 : ℝ≥0∞) ≠ ⊤)]
  ring

end TravellingWave

end PDE

end TauCeti

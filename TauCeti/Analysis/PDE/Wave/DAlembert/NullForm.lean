/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.PDE.Wave.NullForm
import TauCeti.Analysis.Calculus.FDeriv.Comp
import TauCeti.Analysis.Calculus.ParametricFDeriv
import TauCeti.Analysis.PDE.Wave.DAlembert.Basic
import TauCeti.MeasureTheory.Integral.Lebesgue.NullCoordinates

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
For both forms, equality holds for every pair of a left-moving and a right-moving wave, while two
waves travelling in the same direction do not interact: their null forms vanish identically. By
contrast, the product `∂ₜφ ∂ₜψ`, which is not a null form, contains the term
`α_φ(x + t) α_ψ(x + t)` of two left-moving factors, which is constant along the lines
`x + t = const`.

The estimate is stated for classical (`C²`) solutions on the whole space-time plane, with no decay
assumption: all integrals are lower Lebesgue integrals in `ℝ≥0∞`, so solutions of infinite energy
are allowed. The analytic content is
`TauCeti.lintegral_lintegral_enorm_mul_add_mul_sq_le`, the bilinear estimate
`∫∫ |a(x + t) d(x - t) + c(x + t) b(x - t)|² ≤ (1 / 2) (‖a‖² + ‖b‖²) (‖c‖² + ‖d‖²)` in `L²(ℝ)`,
which follows from the change of variables to the null coordinates `(x + t, x - t)` and the
Cauchy–Schwarz inequality.

## Main declarations

* `TauCeti.PDE.lintegral_lintegral_nullFormQ₀_sq_le`: the Klainerman–Machedon estimate for `Q₀`.
* `TauCeti.PDE.lintegral_lintegral_nullFormQ_mk_one_zero_mk_zero_sq_le`: the same estimate for
  `Q₀₁`.
* `TauCeti.PDE.lintegral_lintegral_nullFormQ₀_comp_add_comp_sub_sq` and
  `TauCeti.PDE.lintegral_lintegral_nullFormQ_mk_one_zero_mk_zero_comp_add_comp_sub_sq`: equality
  for a left-moving and a right-moving wave, so the constant `1 / 2` is sharp for `Q₀` and `Q₀₁`.
* `TauCeti.PDE.nullFormQ₀_comp_add_comp_add` and `TauCeti.PDE.nullFormQ_comp_add_comp_add`: waves
  travelling in the same direction do not interact.
* `TauCeti.PDE.nullFormQ₀_comp_add_comp_sub` and `TauCeti.PDE.nullFormQ_comp_add_comp_sub`: the
  null forms of a left-moving and a right-moving wave.

## References

* S. Klainerman and M. Machedon, *Space-time estimates for null forms and the local existence
  theorem*, Comm. Pure Appl. Math. 46 (1993) 1221–1268, Theorem 2.3, for the estimate in three
  space dimensions.
* T. Tao, *Nonlinear Dispersive Equations: Local and Global Analysis*, CBMS Regional Conference
  Series in Mathematics 106, AMS, 2006, Exercise 6.23, p. 298, for the estimate in one space
  dimension through null coordinates.
-/

public section

noncomputable section

open Function MeasureTheory
open scoped ENNReal

namespace TauCeti

namespace PDE

/-! ### Free waves in null coordinates -/

section FreeWave

variable {u φ ψ : ℝ → ℝ → ℝ}

/-- The profile `α = (u₀' + u₁) / 2` of the left-moving part of a free wave `u`, with
`∂ₜu + ∂ₓu = 2 α(x + t)`. -/
private def leftProfile (u : ℝ → ℝ → ℝ) (z : ℝ) : ℝ :=
  (2 : ℝ)⁻¹ • (deriv (u 0) z + deriv (fun s ↦ u s z) 0)

/-- The profile `β = (u₀' - u₁) / 2` of the right-moving part of a free wave `u`, with
`∂ₓu - ∂ₜu = 2 β(x - t)`. -/
private def rightProfile (u : ℝ → ℝ → ℝ) (z : ℝ) : ℝ :=
  (2 : ℝ)⁻¹ • (deriv (u 0) z - deriv (fun s ↦ u s z) 0)

/-- For a `C²` function `u` on the plane, `∂ₜu(0, ·)` and `∂ₓu(0, ·)` are continuous, and so are
the two profiles. -/
private theorem continuous_leftProfile_rightProfile (hu : ContDiff ℝ 2 (uncurry u)) :
    Continuous (leftProfile u) ∧ Continuous (rightProfile u) := by
  have hd : Continuous (deriv (u 0)) :=
    (hu.comp (contDiff_const.prodMk contDiff_id)).continuous_deriv one_le_two
  have hg : Continuous fun z ↦ deriv (fun s ↦ u s z) 0 :=
    (contDiff_deriv_slice_left (n := 1) hu 0).continuous
  exact ⟨by unfold leftProfile; fun_prop, by unfold rightProfile; fun_prop⟩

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
  -- The data norm of a free wave `u` is `2 (‖α‖² + ‖β‖²)`.
  have hE {u : ℝ → ℝ → ℝ} (hu : ContDiff ℝ 2 (uncurry u)) (hPu : ∀ t x, waveOp u t x = 0) :
      ∫⁻ x, (‖timeDeriv u 0 x‖ₑ ^ 2 + ‖deriv (u 0) x‖ₑ ^ 2) =
        2 * ((∫⁻ z, ‖leftProfile u z‖ₑ ^ 2) + ∫⁻ z, ‖rightProfile u z‖ₑ ^ 2) := by
    simp_rw [timeDeriv_def, mul_add]
    exact lintegral_enorm_deriv_sq_add_enorm_deriv_sq_eq_two_mul hu
      (fun t x ↦ waveOp_eq_zero_iff_deriv_deriv_eq.1 (hPu t x)) 0
  simp only [hb] at h
  simp_rw [hQ, h2, mul_pow, lintegral_const_mul' _ _ (by simp : (2 : ℝ≥0∞) ^ 2 ≠ ⊤)]
  rw [hE hφ hPφ, hE hψ hPψ]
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
  obtain ⟨hφt, hφx⟩ :=
    deriv_eq_sub_and_deriv_eq_add_of_deriv_deriv_eq hφ
      (fun t x ↦ waveOp_eq_zero_iff_deriv_deriv_eq.1 (hPφ t x)) t x
  obtain ⟨hψt, hψx⟩ :=
    deriv_eq_sub_and_deriv_eq_add_of_deriv_deriv_eq hψ
      (fun t x ↦ waveOp_eq_zero_iff_deriv_deriv_eq.1 (hPψ t x)) t x
  rw [nullFormQ₀_eq_timeDeriv_mul_sub_deriv_mul, timeDeriv_def, timeDeriv_def, hφt, hφx, hψt, hψx,
    show ∀ p q r s : ℝ, (p - q) * (r - s) - (p + q) * (r + s) = -2 * (p * s + r * q) from
      fun _ _ _ _ ↦ by ring, eNorm_mul, eNorm_neg]
  rfl

/-- **The Klainerman–Machedon estimate for `Q₀₁` in one space dimension.** For `C²` solutions
`φ, ψ` of the free wave equation on the plane, the antisymmetric null form
`Q₀₁(φ, ψ) = ∂ₜφ ∂ₓψ - ∂ₓφ ∂ₜψ` satisfies `∫∫ |Q₀₁(φ, ψ)|² dx dt ≤ (1 / 2) E(φ) E(ψ)`, where
`E(u) = ∫ (∂ₜu(0, x)² + ∂ₓu(0, x)²) dx`. The constant `1 / 2` is sharp
(`lintegral_lintegral_nullFormQ_mk_one_zero_mk_zero_comp_add_comp_sub_sq`). -/
theorem lintegral_lintegral_nullFormQ_mk_one_zero_mk_zero_sq_le (hφ : ContDiff ℝ 2 (uncurry φ))
    (hψ : ContDiff ℝ 2 (uncurry ψ)) (hPφ : ∀ t x, waveOp φ t x = 0)
    (hPψ : ∀ t x, waveOp ψ t x = 0) :
    ∫⁻ t, ∫⁻ x, ‖nullFormQ (1, 0) (0, 1) φ ψ t x‖ₑ ^ 2 ≤
      2⁻¹ * (∫⁻ x, (‖timeDeriv φ 0 x‖ₑ ^ 2 + ‖deriv (φ 0) x‖ₑ ^ 2)) *
        ∫⁻ x, (‖timeDeriv ψ 0 x‖ₑ ^ 2 + ‖deriv (ψ 0) x‖ₑ ^ 2) := by
  refine lintegral_lintegral_sq_le_of_eNorm_eq hφ hψ hPφ hPψ
    (continuous_leftProfile_rightProfile hφ).2.neg (fun _ ↦ eNorm_neg _) fun t x ↦ ?_
  obtain ⟨hφt, hφx⟩ :=
    deriv_eq_sub_and_deriv_eq_add_of_deriv_deriv_eq hφ
      (fun t x ↦ waveOp_eq_zero_iff_deriv_deriv_eq.1 (hPφ t x)) t x
  obtain ⟨hψt, hψx⟩ :=
    deriv_eq_sub_and_deriv_eq_add_of_deriv_deriv_eq hψ
      (fun t x ↦ waveOp_eq_zero_iff_deriv_deriv_eq.1 (hPψ t x)) t x
  rw [nullFormQ_mk_one_zero_mk_zero ((hφ.differentiable two_ne_zero) _)
      ((hψ.differentiable two_ne_zero) _), fderiv_apply_one_eq_deriv, fderiv_apply_one_eq_deriv,
    timeDeriv_def, timeDeriv_def, hφt, hφx, hψt, hψx,
    show ∀ p q r s : ℝ, (p - q) * (r + s) - (p + q) * (r - s) = 2 * (p * s + r * -q) from
      fun _ _ _ _ ↦ by ring, eNorm_mul, Pi.neg_apply]
  rfl

end FreeWave

/-! ### Travelling waves -/

section AntisymmetricTravellingWave

/-- The derivative of a left-moving wave `A(x + t)` along `v` is `(v₁ + v₂) A'(x + t)`. No
differentiability is needed: otherwise both sides are `0`. -/
private theorem fderiv_uncurry_comp_add_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : ℝ → F) (t x : ℝ) (v : ℝ × ℝ) :
    fderiv ℝ (uncurry fun s y ↦ A (y + s)) (t, x) v = (v.1 + v.2) • deriv A (x + t) := by
  have h := (ContinuousLinearMap.snd ℝ ℝ ℝ + .fst ℝ ℝ ℝ).fderiv_comp_right_of_rightInverse
    (.inr ℝ ℝ ℝ) (fun _ ↦ by simp) A (t, x)
  refine (DFunLike.congr_fun h v).trans ?_
  simp [fderiv_eq_smul_deriv, add_smul, add_comm]

/-- The derivative of a right-moving wave `A(x - t)` along `v` is `(v₂ - v₁) A'(x - t)`. No
differentiability is needed: otherwise both sides are `0`. -/
private theorem fderiv_uncurry_comp_sub_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : ℝ → F) (t x : ℝ) (v : ℝ × ℝ) :
    fderiv ℝ (uncurry fun s y ↦ A (y - s)) (t, x) v = (v.2 - v.1) • deriv A (x - t) := by
  have h := (ContinuousLinearMap.snd ℝ ℝ ℝ - .fst ℝ ℝ ℝ).fderiv_comp_right_of_rightInverse
    (.inr ℝ ℝ ℝ) (fun _ ↦ by simp) A (t, x)
  refine (DFunLike.congr_fun h v).trans ?_
  simp [fderiv_eq_smul_deriv, sub_smul]

variable {𝔸 : Type*} [NormedCommRing 𝔸] [NormedAlgebra ℝ 𝔸] (v w : ℝ × ℝ) (A B : ℝ → 𝔸) (t x : ℝ)

/-- **Waves travelling to the left do not interact** through the antisymmetric null forms: for any
profiles `A, B`, every `Q_{vw}` of `A(x + t)` and `B(x + t)` vanishes. -/
@[simp]
theorem nullFormQ_comp_add_comp_add :
    nullFormQ v w (fun s y ↦ A (y + s)) (fun s y ↦ B (y + s)) t x = 0 := by
  simp only [nullFormQ_def, fderiv_uncurry_comp_add_apply, smul_mul_smul_comm]
  module

/-- **Waves travelling to the right do not interact** through the antisymmetric null forms: for any
profiles `A, B`, every `Q_{vw}` of `A(x - t)` and `B(x - t)` vanishes. -/
@[simp]
theorem nullFormQ_comp_sub_comp_sub :
    nullFormQ v w (fun s y ↦ A (y - s)) (fun s y ↦ B (y - s)) t x = 0 := by
  simp only [nullFormQ_def, fderiv_uncurry_comp_sub_apply, smul_mul_smul_comm]
  module

/-- The antisymmetric null form `Q_{vw}` of a left-moving wave `A(x + t)` and a right-moving wave
`B(x - t)` is `2 (v₁ w₂ - w₁ v₂) A'(x + t) B'(x - t)`. In particular `Q₀₁`, with `v = (1, 0)` and
`w = (0, 1)`, is `2 A'(x + t) B'(x - t)`. -/
@[simp]
theorem nullFormQ_comp_add_comp_sub :
    nullFormQ v w (fun s y ↦ A (y + s)) (fun s y ↦ B (y - s)) t x =
      (2 * (v.1 * w.2 - w.1 * v.2)) • (deriv A (x + t) * deriv B (x - t)) := by
  simp only [nullFormQ_def, fderiv_uncurry_comp_add_apply, fderiv_uncurry_comp_sub_apply,
    smul_mul_smul_comm]
  module

/-- The antisymmetric null form `Q_{vw}` of a right-moving wave `B(x - t)` and a left-moving wave
`A(x + t)` is `-2 (v₁ w₂ - w₁ v₂) A'(x + t) B'(x - t)`. In particular `Q₀₁`, with `v = (1, 0)` and
`w = (0, 1)`, is `-2 A'(x + t) B'(x - t)`. -/
@[simp]
theorem nullFormQ_comp_sub_comp_add :
    nullFormQ v w (fun s y ↦ B (y - s)) (fun s y ↦ A (y + s)) t x =
      (-2 * (v.1 * w.2 - w.1 * v.2)) • (deriv A (x + t) * deriv B (x - t)) := by
  rw [← nullFormQ_anticomm, nullFormQ_comp_add_comp_sub, neg_mul, neg_smul]

end AntisymmetricTravellingWave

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

/-- The null form of a right-moving wave `B(x - t)` and a left-moving wave `A(x + t)` is
`-2 A'(x + t) B'(x - t)`. -/
@[simp]
theorem nullFormQ₀_comp_sub_comp_add (t x : ℝ) :
    nullFormQ₀ (fun s y ↦ B (y - s)) (fun s y ↦ A (y + s)) t x =
      -2 * (deriv A (x + t) * deriv B (x - t)) := by
  rw [nullFormQ₀_comm, nullFormQ₀_comp_add_comp_sub]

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

/-- **The constant of the Klainerman–Machedon estimate for `Q₀₁` is sharp.** For a left-moving wave
`φ(t, x) = A(x + t)` and a right-moving wave `ψ(t, x) = B(x - t)`, with arbitrary profiles,
`∫∫ |Q₀₁(φ, ψ)|² dx dt = (1 / 2) E(φ) E(ψ)`, where `E(u) = ∫ (∂ₜu(0, x)² + ∂ₓu(0, x)²) dx`. -/
theorem lintegral_lintegral_nullFormQ_mk_one_zero_mk_zero_comp_add_comp_sub_sq :
    ∫⁻ t, ∫⁻ x, ‖nullFormQ (1, 0) (0, 1) (fun s y ↦ A (y + s)) (fun s y ↦ B (y - s)) t x‖ₑ ^ 2 =
      2⁻¹ * (∫⁻ x, (‖timeDeriv (fun s y ↦ A (y + s)) 0 x‖ₑ ^ 2 +
          ‖deriv ((fun s y ↦ A (y + s)) 0) x‖ₑ ^ 2)) *
        ∫⁻ x, (‖timeDeriv (fun s y ↦ B (y - s)) 0 x‖ₑ ^ 2 +
          ‖deriv ((fun s y ↦ B (y - s)) 0) x‖ₑ ^ 2) := by
  -- On these waves `Q₀₁ = -Q₀`.
  rw [← lintegral_lintegral_nullFormQ₀_comp_add_comp_sub_sq]
  simp [eNorm_mul]

end TravellingWave

end PDE

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Determinantal.SineKernel.PainleveV
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Normed.Operator.Basic
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Integral.ComapSubtype
import TauCeti.MeasureTheory.Integral.OddSymmetric
import TauCeti.MeasureTheory.Measure.Comap

/-!
# The resolvent kernel of the sine kernel at the endpoints of a window

Let `K(ξ, η) = sin (ξ - η) / (π (ξ - η))`, and let `R_x = K (1 - K)⁻¹` be the resolvent of `K` on
the window `(-x/2, x/2)`. Its kernel is characterized by the resolvent equation

`R_x(ξ, η) - ∫_{-x/2}^{x/2} K(ξ, ζ) R_x(ζ, η) dζ = K(ξ, η)`.

In `TauCeti.Probability.Determinantal.SineKernel.PainleveV` the functions
`TauCeti.sineResolventDiag` and `TauCeti.sineResolventAntidiag` are defined in closed form, as
combinations of inner products in `L²(-1, 1)`. This file shows that they are the values
`R_x(x/2, x/2)` and `R_x(-x/2, x/2)`: if a continuous function `ρ` on the window solves the
resolvent equation for `η = x/2`, then `ρ(x/2) = R(x)` and `ρ(-x/2) = r(x)`.

## Proof

Put `t = x/2` and let `T_c` and `T_s` be the transforms `(T_c f)(v) = ∫ cos (t v w) f(w) dw` and
`(T_s f)(v) = ∫ sin (t v w) f(w) dw` of `L²(-1, 1)`. They are symmetric, and the even and odd parts
of the sine kernel operator `K_t` of the window, rescaled to `(-1, 1)`, are `(2π)⁻¹ t T_c²` and
`(2π)⁻¹ t T_s²`. So both transforms commute with `K_t`. With `c = cos (t ·)` and `s = sin (t ·)`,
the right-hand side `v ↦ K(t v, t)` of the resolvent equation is `(2π)⁻¹ (T_c c + T_s s)`, and hence
the solution is `(2π)⁻¹ (T_c (1 - K_t)⁻¹ c + T_s (1 - K_t)⁻¹ s)`. Its values at `v = ±1` are `R(x)`
and `r(x)`.

## Main results

* `TauCeti.eq_sineResolventDiag_of_sub_integral_eq`: `R(x) = R_x(x/2, x/2)`.
* `TauCeti.eq_sineResolventAntidiag_of_sub_integral_eq`: `r(x) = R_x(-x/2, x/2)`.

## References

* G. W. Anderson, A. Guionnet and O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press, 2010, §3.6.
-/

public section

open MeasureTheory Set InnerProductSpace
open scoped Real RealInnerProductSpace Ring

namespace TauCeti

/-- Lebesgue measure on `[-1, 1]`. -/
local notation "λ₁" => Measure.comap (Subtype.val : Icc (-1 : ℝ) 1 → ℝ) volume

/-- `L²(-1, 1)`. -/
local notation "L2I" => Lp ℝ 2 λ₁

/-! ### The cosine and sine transforms on a window -/

/-- The function `v ↦ ⟪e (t v), f⟫` on `[-1, 1]`. -/
private noncomputable def transformMap (e : C(ℝ, L2I)) (t : ℝ) (f : L2I) :
    C(Icc (-1 : ℝ) 1, ℝ) := ⟨fun v ↦ ⟪e (t * v), f⟫, by fun_prop⟩

/-- The transform `v ↦ ⟪e (t v), f⟫` in `L²(-1, 1)`. -/
private noncomputable def transform (e : C(ℝ, L2I)) (t : ℝ) (f : L2I) : L2I :=
  ContinuousMap.toLp 2 λ₁ ℝ (transformMap e t f)

private theorem transformMap_apply (e : C(ℝ, L2I)) (t : ℝ) (f : L2I) (v : Icc (-1 : ℝ) 1) :
    transformMap e t f v = ⟪e (t * v), f⟫ := rfl

private theorem transform_sub (e : C(ℝ, L2I)) (t : ℝ) (f g : L2I) :
    transform e t (f - g) = transform e t f - transform e t g := by
  rw [transform, transform, transform, ← map_sub]
  congr 1
  ext v
  simp [transformMap_apply, inner_sub_right]

/-- The transform with profile `φ` is symmetric, by Fubini's theorem. -/
private theorem inner_transform_left {e : C(ℝ, L2I)} {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hφ1 : ∀ x, |φ x| ≤ 1) (he : ∀ τ f, ⟪e τ, f⟫ = ∫ x : Icc (-1 : ℝ) 1, φ (τ * x) * f x ∂λ₁)
    (t : ℝ) (f g : L2I) : ⟪transform e t f, g⟫ = ⟪f, transform e t g⟫ := by
  have key (f g : L2I) : ⟪f, transform e t g⟫ =
      ∫ v : Icc (-1 : ℝ) 1, ∫ w : Icc (-1 : ℝ) 1, φ (t * v * w) * (f v * g w) ∂λ₁ ∂λ₁ := by
    rw [transform, L2.inner_toLp_continuousMap]
    simp only [transformMap_apply, he, conj_trivial, ← integral_mul_const]
    congr 1 with v
    congr 1 with w
    ring
  have hint : Integrable (Function.uncurry fun v w : Icc (-1 : ℝ) 1 ↦
      φ (t * v * w) * (g v * f w)) (Measure.prod λ₁ λ₁) :=
    (((Lp.memLp g).integrable one_le_two).mul_prod ((Lp.memLp f).integrable one_le_two)).bdd_mul
      (c := 1) (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun _ ↦ hφ1 _)
  rw [real_inner_comm, key, key, integral_integral_swap hint]
  congr 1 with v
  congr 1 with w
  rw [mul_right_comm t, mul_comm (g w)]

section Commute

variable {e e' : C(ℝ, L2I)} {t : ℝ}

/-- The quadratic form of the part of `K_t` which belongs to the curve `e` is that of the square of
the transform. -/
private theorem integral_inner_mul_inner (heven : ∀ τ f g,
    ⟪e (-τ), f⟫ * ⟪e (-τ), g⟫ = ⟪e τ, f⟫ * ⟪e τ, g⟫) (t : ℝ) (f g : L2I) :
    ∫ τ in 0..t, ⟪e τ, f⟫ * ⟪e τ, g⟫ = t / 2 * ⟪transform e t f, transform e t g⟫ := by
  have h : ⟪transform e t f, transform e t g⟫ =
      ∫ v in (-1 : ℝ)..1, ⟪e (t * v), f⟫ * ⟪e (t * v), g⟫ := by
    rw [transform, transform, ContinuousMap.inner_toLp,
      ← integral_comap_subtypeVal_Icc (by norm_num)]
    simp [transformMap_apply, mul_comm]
  rw [h, intervalIntegral.integral_eq_two_smul_of_even (.of_forall fun v ↦ by
    rw [mul_neg, heven]), smul_eq_mul, ← mul_assoc, div_mul_cancel₀ _ two_ne_zero,
    intervalIntegral.mul_integral_comp_mul_left (f := fun τ ↦ ⟪e τ, f⟫ * ⟪e τ, g⟫), mul_zero,
    mul_one]

/-- The transform commutes with the sine kernel operator. -/
private theorem sineKernelGram_transform
    (hK : ∀ f g, ⟪f, sineKernelGram t g⟫ =
      π⁻¹ * ∫ τ in 0..t, (⟪e τ, f⟫ * ⟪e τ, g⟫ + ⟪e' τ, f⟫ * ⟪e' τ, g⟫))
    (horth : ∀ τ u, ⟪e τ, e' u⟫ = 0)
    (hsymm : ∀ f g, ⟪transform e t f, g⟫ = ⟪f, transform e t g⟫)
    (heven : ∀ τ f g, ⟪e (-τ), f⟫ * ⟪e (-τ), g⟫ = ⟪e τ, f⟫ * ⟪e τ, g⟫) (f : L2I) :
    sineKernelGram t (transform e t f) = transform e t (sineKernelGram t f) := by
  have h0 (τ : ℝ) (g : L2I) : ⟪e' τ, transform e t g⟫ = 0 := by
    have h : transformMap e t (e' τ) = 0 := by
      ext v
      simp [transformMap_apply, horth]
    rw [← hsymm, transform, h, map_zero, inner_zero_left]
  refine ext_inner_left ℝ fun g ↦ ?_
  rw [← hsymm, hK, hK]
  simp only [h0, mul_zero, zero_mul, add_zero, integral_inner_mul_inner heven, hsymm]

end Commute

private noncomputable def cosCurve : C(ℝ, L2I) := ⟨cosLp, continuous_cosLp⟩

private noncomputable def sinCurve : C(ℝ, L2I) := ⟨sinLp, continuous_sinLp⟩

private theorem cosCurve_apply (t : ℝ) : cosCurve t = cosLp t := rfl

private theorem sinCurve_apply (t : ℝ) : sinCurve t = sinLp t := rfl

private theorem sineKernelGram_transform_cosCurve (t : ℝ) (f : L2I) :
    sineKernelGram t (transform cosCurve t f) = transform cosCurve t (sineKernelGram t f) :=
  sineKernelGram_transform (e' := sinCurve) (fun f g ↦ inner_sineKernelGram f g t)
    (fun τ u ↦ inner_cosLp_sinLp τ u)
    (inner_transform_left Real.continuous_cos Real.abs_cos_le_one inner_cosLp_left t)
    (fun τ f g ↦ by simp [cosCurve_apply]) f

private theorem sineKernelGram_transform_sinCurve (t : ℝ) (f : L2I) :
    sineKernelGram t (transform sinCurve t f) = transform sinCurve t (sineKernelGram t f) :=
  sineKernelGram_transform (e' := cosCurve)
    (fun f g ↦ by simpa only [add_comm] using! inner_sineKernelGram f g t)
    (fun τ u ↦ inner_sinLp_cosLp τ u)
    (inner_transform_left Real.continuous_sin Real.abs_sin_le_one inner_sinLp_left t)
    (fun τ f g ↦ by simp [sinCurve_apply]) f

/-! ### The solution of the resolvent equation -/

/-- The solution `v ↦ R_{2t}(t v, t)` of the resolvent equation, in the variable on `[-1, 1]`. -/
private noncomputable def resolventMap (t : ℝ) : C(Icc (-1 : ℝ) 1, ℝ) :=
  (2 * π)⁻¹ • (transformMap cosCurve t ((1 - sineKernelGram t)⁻¹ʳ (cosLp t)) +
    transformMap sinCurve t ((1 - sineKernelGram t)⁻¹ʳ (sinLp t)))

private theorem resolventMap_apply (t : ℝ) (v : Icc (-1 : ℝ) 1) : resolventMap t v =
    (2 * π)⁻¹ * (⟪cosLp (t * v), (1 - sineKernelGram t)⁻¹ʳ (cosLp t)⟫ +
      ⟪sinLp (t * v), (1 - sineKernelGram t)⁻¹ʳ (sinLp t)⟫) := rfl

/-- The right-hand side `v ↦ sin (t v - t) / (π (t v - t))` of the resolvent equation. -/
private noncomputable def sincMap (t : ℝ) : C(Icc (-1 : ℝ) 1, ℝ) :=
  ⟨fun v ↦ π⁻¹ * Real.sinc (t * v - t), by fun_prop⟩

private theorem sincMap_apply (t : ℝ) (v : Icc (-1 : ℝ) 1) :
    sincMap t v = π⁻¹ * Real.sinc (t * v - t) := rfl

private theorem sub_sineKernelGram_resolventMap (t : ℝ) :
    ContinuousMap.toLp 2 λ₁ ℝ (resolventMap t) -
        sineKernelGram t (ContinuousMap.toLp 2 λ₁ ℝ (resolventMap t)) =
      ContinuousMap.toLp 2 λ₁ ℝ (sincMap t) := by
  have hR (f : L2I) :
      (1 - sineKernelGram t)⁻¹ʳ f - sineKernelGram t ((1 - sineKernelGram t)⁻¹ʳ f) = f := by
    simpa only [sub_apply, one_apply_eq_self] using
      ContinuousLinearMap.apply_ringInverse_apply (isUnit_one_sub_sineKernelGram t) f
  have h : ContinuousMap.toLp 2 λ₁ ℝ (resolventMap t) =
      (2 * π)⁻¹ • (transform cosCurve t ((1 - sineKernelGram t)⁻¹ʳ (cosLp t)) +
        transform sinCurve t ((1 - sineKernelGram t)⁻¹ʳ (sinLp t))) := by
    rw [resolventMap, map_smul, map_add, transform, transform]
  rw [h, map_smul, map_add, sineKernelGram_transform_cosCurve, sineKernelGram_transform_sinCurve,
    ← smul_sub, add_sub_add_comm, ← transform_sub, ← transform_sub, hR, hR, transform, transform,
    ← map_add, ← map_smul]
  congr 1
  ext v
  rw [sincMap_apply, smul_apply, add_apply, transformMap_apply, transformMap_apply, cosCurve_apply,
    sinCurve_apply, inner_cosLp_add_inner_sinLp, smul_eq_mul, mul_inv]
  ring

/-- The substitution `ζ = t y` in the integral operator of the sine kernel on `[-t, t]`. -/
private theorem integral_sinc_mul_toLp {t : ℝ} {ρ : ℝ → ℝ} {ρ' : C(Icc (-1 : ℝ) 1, ℝ)}
    (hρ' : ∀ v : Icc (-1 : ℝ) 1, ρ' v = ρ (t * v)) (v : ℝ) :
    ∫ y : Icc (-1 : ℝ) 1, t / π * Real.sinc (t * (v - y)) * ContinuousMap.toLp 2 λ₁ ℝ ρ' y ∂λ₁ =
      ∫ ζ in -t..t, π⁻¹ * Real.sinc (t * v - ζ) * ρ ζ := by
  calc _ = ∫ y : Icc (-1 : ℝ) 1, t / π * Real.sinc (t * (v - y)) * ρ (t * y) ∂λ₁ := by
        refine integral_congr_ae ?_
        filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) λ₁ ρ'] with y hy
        rw [hy, hρ']
    _ = t * ∫ y in (-1 : ℝ)..1, π⁻¹ * Real.sinc (t * v - t * y) * ρ (t * y) := by
        rw [integral_comap_subtypeVal_Icc (by norm_num)
          (fun y ↦ t / π * Real.sinc (t * (v - y)) * ρ (t * y)),
          ← intervalIntegral.integral_const_mul]
        congr 1 with y
        rw [mul_sub]
        ring
    _ = _ := by
        rw [intervalIntegral.mul_integral_comp_mul_left
          (f := fun ζ ↦ π⁻¹ * Real.sinc (t * v - ζ) * ρ ζ), mul_neg, mul_one]

/-- A continuous solution of the resolvent equation on the window `[-t, t]` is given by
`resolventMap`. -/
private theorem eq_resolventMap {t : ℝ} (ht : 0 ≤ t) {ρ : ℝ → ℝ}
    (hρ : ContinuousOn ρ (Icc (-t) t))
    (h : ∀ ξ ∈ Icc (-t) t, ρ ξ - ∫ ζ in -t..t, π⁻¹ * Real.sinc (ξ - ζ) * ρ ζ =
      π⁻¹ * Real.sinc (ξ - t)) (v : Icc (-1 : ℝ) 1) : ρ (t * v) = resolventMap t v := by
  have hmem (v : Icc (-1 : ℝ) 1) : t * v ∈ Icc (-t) t :=
    ⟨by nlinarith [v.property.1], by nlinarith [v.property.2]⟩
  let ρ' : C(Icc (-1 : ℝ) 1, ℝ) :=
    ⟨fun v ↦ ρ (t * v), hρ.comp_continuous (by fun_prop) hmem⟩
  have hρ' (v : Icc (-1 : ℝ) 1) : ρ' v = ρ (t * v) := rfl
  -- The resolvent equation in `L²(-1, 1)`.
  have heq : ContinuousMap.toLp 2 λ₁ ℝ ρ' - sineKernelGram t (ContinuousMap.toLp 2 λ₁ ℝ ρ') =
      ContinuousMap.toLp 2 λ₁ ℝ (sincMap t) := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_sub (ContinuousMap.toLp 2 λ₁ ℝ ρ')
      (sineKernelGram t (ContinuousMap.toLp 2 λ₁ ℝ ρ')), ContinuousMap.coeFn_toLp (p := 2)
      (𝕜 := ℝ) λ₁ ρ', ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) λ₁ (sincMap t),
      coeFn_sineKernelGram t (ContinuousMap.toLp 2 λ₁ ℝ ρ')] with v h1 h2 h3 h4
    rw [h1, Pi.sub_apply, h2, h3, h4, integral_sinc_mul_toLp hρ', hρ', h _ (hmem v),
      sincMap_apply]
  -- The operator `1 - K_t` is injective, and continuous functions which agree a.e. are equal.
  have hinj : ContinuousMap.toLp 2 λ₁ ℝ ρ' = ContinuousMap.toLp 2 λ₁ ℝ (resolventMap t) := by
    have hR (f : L2I) : (1 - sineKernelGram t)⁻¹ʳ (f - sineKernelGram t f) = f :=
      ContinuousLinearMap.ringInverse_apply_apply (isUnit_one_sub_sineKernelGram t) f
    rw [← hR (ContinuousMap.toLp 2 λ₁ ℝ ρ'), heq, ← sub_sineKernelGram_resolventMap, hR]
  have hae : (fun v ↦ ρ (t * v)) =ᵐ[volume.restrict (Icc (-1 : ℝ) 1)] fun v ↦
      (2 * π)⁻¹ * (⟪cosLp (t * v), (1 - sineKernelGram t)⁻¹ʳ (cosLp t)⟫ +
        ⟪sinLp (t * v), (1 - sineKernelGram t)⁻¹ʳ (sinLp t)⟫) := by
    refine (ae_restrict_iff_subtype measurableSet_Icc).2 ?_
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) λ₁ ρ',
      ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) λ₁ (resolventMap t)] with v h1 h2
    rw [← hρ', ← resolventMap_apply, ← h1, ← h2, hinj]
  rw [resolventMap_apply]
  exact Measure.eqOn_Icc_of_ae_eq volume (by norm_num) hae
    (hρ.comp (by fun_prop) fun v hv ↦ hmem ⟨v, hv⟩) (by fun_prop) v.property

variable {x : ℝ} {ρ : ℝ → ℝ}

/-- **`TauCeti.sineResolventDiag` is the value of the resolvent kernel at `(x/2, x/2)`.** Let `ρ` be
a continuous function on the window `[-x/2, x/2]` which solves the resolvent equation
`ρ(ξ) - ∫ K(ξ, ζ) ρ(ζ) dζ = K(ξ, x/2)` of the sine kernel `K(ξ, η) = sin (ξ - η) / (π (ξ - η))`, so
that `ρ(ξ) = R_x(ξ, x/2)`. Then `ρ(x/2) = R(x)`. -/
theorem eq_sineResolventDiag_of_sub_integral_eq (hx : 0 ≤ x)
    (hρ : ContinuousOn ρ (Icc (-(x / 2)) (x / 2)))
    (h : ∀ ξ ∈ Icc (-(x / 2)) (x / 2),
      ρ ξ - ∫ ζ in -(x / 2)..x / 2, π⁻¹ * Real.sinc (ξ - ζ) * ρ ζ =
        π⁻¹ * Real.sinc (ξ - x / 2)) :
    ρ (x / 2) = sineResolventDiag x := by
  have h1 := eq_resolventMap (by positivity) hρ h ⟨1, by norm_num⟩
  simpa [resolventMap_apply, sineResolventDiag_def] using h1

/-- **`TauCeti.sineResolventAntidiag` is the value of the resolvent kernel at `(-x/2, x/2)`.** Let
`ρ` be a continuous function on the window `[-x/2, x/2]` which solves the resolvent equation
`ρ(ξ) - ∫ K(ξ, ζ) ρ(ζ) dζ = K(ξ, x/2)` of the sine kernel `K(ξ, η) = sin (ξ - η) / (π (ξ - η))`, so
that `ρ(ξ) = R_x(ξ, x/2)`. Then `ρ(-x/2) = r(x)`. -/
theorem eq_sineResolventAntidiag_of_sub_integral_eq (hx : 0 ≤ x)
    (hρ : ContinuousOn ρ (Icc (-(x / 2)) (x / 2)))
    (h : ∀ ξ ∈ Icc (-(x / 2)) (x / 2),
      ρ ξ - ∫ ζ in -(x / 2)..x / 2, π⁻¹ * Real.sinc (ξ - ζ) * ρ ζ =
        π⁻¹ * Real.sinc (ξ - x / 2)) :
    ρ (-(x / 2)) = sineResolventAntidiag x := by
  have h1 := eq_resolventMap (by positivity) hρ h ⟨-1, by norm_num⟩
  simpa [resolventMap_apply, sineResolventAntidiag_def, sub_eq_add_neg] using h1

end TauCeti

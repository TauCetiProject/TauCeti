/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.HeatKernel.CauchyPotential
public import TauCeti.Basic.Real.Sign
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.MetricSpace.UniformConvergence
import TauCeti.Analysis.Calculus.MeanValue.SecondDerivative
import TauCeti.Analysis.Holder.Interpolation
import TauCeti.Analysis.InnerProductSpace.Reflection
import TauCeti.Analysis.PDE.HeatKernel.ApproximateIdentity
import TauCeti.Analysis.SpecialFunctions.Trigonometric.PlaneWave
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn
import TauCeti.MeasureTheory.Function.Sign

/-!
# Uniform attainment of the initial datum by the heat flow: examples

On a finite-dimensional real inner product space `E`, the heat flow `S(t) g = K_t ⋆ g` attains a
bounded uniformly continuous initial datum `g` uniformly, `‖S(t) g - g‖_∞ → 0` as `t → 0⁺`
(`TauCeti.tendstoUniformly_heatKernel_convolution`), and the rate is governed by a modulus of
continuity of `g`. This file records examples showing what this does and does not cover.

* **A Lipschitz datum.** For `g(x) = min ‖x‖ 1`, which is `1`-Lipschitz, the rate is `√t`:
  `|S(t) g (x) - g(x)| ≤ M₁ √t` with `M₁ = ∫ ‖y‖ K_1(y) dy`
  (`TauCeti.abs_heatCauchyPotential_min_norm_one_sub_le`). Here `S(t) g` is the Cauchy potential
  `TauCeti.heatCauchyPotential g t`, which is `K_t ⋆ g` for `t > 0` and `g` for `t = 0`.
  The supremum of the second derivatives `‖D²S(t) g‖` is at most `C t^(-1/2)` for all `t > 0`
  (`TauCeti.exists_norm_iteratedFDeriv_two_heatCauchyPotential_min_norm_one_le`). If `E` is
  nontrivial, it is also at least `c t^(-1/2)` for small `t`
  (`TauCeti.exists_le_norm_iteratedFDeriv_two_heatCauchyPotential_min_norm_one`), so it is of order
  exactly `t^(-1/2)`; on the trivial space it vanishes. In the same way, for `α ≤ 1` the Hessian
  `D²S(t) g` is `α`-Hölder with constant `C t^(-(1 + α)/2)`
  (`TauCeti.exists_holderWith_iteratedFDeriv_two_heatCauchyPotential` with `β = 1`), and on a
  nontrivial space every `α`-Hölder constant of it is at least `c t^(-(1 + α)/2)` for small `t`
  (`TauCeti.exists_le_of_holderWith_iteratedFDeriv_two_heatCauchyPotential_min_norm_one`).
* **A bounded datum that is not uniformly continuous.** For `e ≠ 0` and the sign
  `f(x) = sign ⟪e, x⟫` of a linear form, `‖S(t) f - f‖_∞ = 1` for every `t > 0`
  (`TauCeti.eLpNorm_heatKernel_convolution_sign_inner_sub`). So the heat flow is not strongly
  continuous on `L^∞` (`TauCeti.not_tendsto_eLpNorm_heatKernel_convolution_sign_inner_sub`): the
  uniform attainment fails for this bounded datum, which is not uniformly continuous.
* **A bounded family that is not uniformly equicontinuous.** The plane waves are eigenfunctions
  of the heat flow, `S(t) sin ⟪ξ, ·⟫ = exp (-t ‖ξ‖²) sin ⟪ξ, ·⟫`
  (`TauCeti.heatKernel_convolution_sin_inner`). The family `sin ⟪ξ, ·⟫`, `ξ ∈ E`, is bounded by
  `1`, but for every `t > 0` it moves by exactly
  `‖S(t) sin ⟪ξ, ·⟫ - sin ⟪ξ, ·⟫‖_∞ = 1 - exp (-t ‖ξ‖²)`
  (`TauCeti.eLpNorm_heatKernel_convolution_sin_inner_sub`), which tends to `1` along
  `ξ = k • e`, `k → ∞`, for any `e ≠ 0`
  (`TauCeti.tendsto_eLpNorm_heatKernel_convolution_sin_inner_smul_sub`). So a common modulus of
  continuity cannot be dropped from a uniform rate of attainment for a family of data.
* **Plane-wave families.** For a family of sine waves `gₖ = sin ⟪ξₖ, ·⟫`, the heat flow attains
  the data uniformly in the family, `sup_k ‖S(t) gₖ - gₖ‖_∞ → 0` as `t → 0⁺`, exactly when the
  frequencies are bounded
  (`TauCeti.tendsto_iSup_eLpNorm_heatKernel_convolution_sin_inner_sub_iff`), which is exactly when
  the family is uniformly equicontinuous (`TauCeti.uniformEquicontinuous_sin_inner_iff`). With
  unbounded frequencies, `sup_k ‖S(t) gₖ - gₖ‖_∞ = 1` for every `t > 0`
  (`TauCeti.iSup_eLpNorm_heatKernel_convolution_sin_inner_sub_eq_one`). On `ℝ` the family
  `sin (x / i)`, `i ≥ 1`, of `1`-Lipschitz waves
  (`TauCeti.lipschitzWith_sin_div_natCast_add_one`) is attained uniformly
  (`TauCeti.tendsto_iSup_eLpNorm_heatKernel_convolution_sin_div_natCast_add_one_sub`), while for
  `sin (i x)` the supremum is `1` at every `t > 0`
  (`TauCeti.iSup_eLpNorm_heatKernel_convolution_sin_natCast_add_one_mul_sub_eq_one`).

## The argument for the second derivatives

The upper bound is the heat-kernel derivative bound for a Lipschitz datum
(`TauCeti.exists_norm_iteratedFDeriv_heatCauchyPotential_le`). For the lower bound, `S(t) g` is
within `M₁ √t` of `g`, so its second difference `u(h) + u(-h) - 2 u(0)` at `‖h‖ = a √t` is at
least `2 a √t - 4 M₁ √t`, while it is at most `sup ‖D²u‖ ‖h‖²`
(`ContDiff.abs_add_sub_two_mul_le_of_norm_iteratedFDeriv_two_le`).

For the Hölder constant `H` of the Hessian, the second difference along `r e`, `‖e‖ = 1`, is
`r² D²u(0)(e, e)` up to `2 H r^(2 + α)`
(`ContDiff.norm_add_sub_two_smul_sub_iteratedFDeriv_two_le`). At `r₁ = a √t` the second
difference is at least `2 √t` as above, and at `r₂ = 4 a² √t` it is at most `2 r₂ + 4 M₁ √t`,
since the datum is at most `r₂` at `±r₂ e` and `0` at `0`. The two scales give incompatible
values of `D²u(0)(e, e)` unless `H (r₁^α + r₂^α) ≳ t^(-1/2)`, that is `H ≳ t^(-(1 + α)/2)`.

## The argument for the sign

Let `R` be the reflection in the hyperplane `⟪e, ·⟫ = 0`, an isometry, so measure preserving,
with `⟪e, R z⟫ = -⟪e, z⟫`. If `⟪e, x⟫ ≥ 0` and `⟪e, z⟫ ≥ 0`, then `‖x - z‖ ≤ ‖x - R z‖`, since
`‖x - R z‖² - ‖x - z‖² = 4 ⟪e, x⟫ ⟪e, z⟫ / ‖e‖²`. Averaging
`S(t) f (x) = ∫ K_t(x - z) sign ⟪e, z⟫ dz` with its image under `z ↦ R z` writes it as half the
integral of `(K_t(x - z) - K_t(x - R z)) sign ⟪e, z⟫`, which is nonnegative because `K_t` is
radially nonincreasing. Hence `S(t) f ≥ 0` where `⟪e, x⟫ ≥ 0`; being odd, `S(t) f ≤ 0` where
`⟪e, x⟫ ≤ 0`, so it vanishes on the hyperplane. With `|S(t) f| ≤ 1` this gives `|S(t) f - f| ≤ 1`.
Being continuous, `S(t) f` is small near the origin, while `f = 1` on the open half-space
`⟪e, ·⟫ > 0`. So `|S(t) f - f|` is close to `1` on a nonempty open set, which has positive
measure.

## References

* K.-J. Engel and R. Nagel, *One-Parameter Semigroups for Linear Evolution Equations*,
  Chapter II, 2.12 (diffusion on bounded uniformly continuous functions).
* A. Lunardi, *Analytic Semigroups and Optimal Regularity in Parabolic Problems*, Chapter 3.
-/

public section

open MeasureTheory Filter Topology Set Real
open scoped RealInnerProductSpace Convolution ENNReal NNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### A Lipschitz datum -/

/-- **The heat flow attains the datum `min ‖x‖ 1` at the rate `√t`.** For `t ≥ 0`,
`|S(t) g (x) - g(x)| ≤ M₁ √t`, where `g(x) = min ‖x‖ 1` and `M₁ = ∫ ‖y‖ K_1(y) dy` is
`TauCeti.heatKernelMoment E 1`. This is the rate given by the modulus of continuity `r ↦ r` of the
`1`-Lipschitz datum. -/
theorem abs_heatCauchyPotential_min_norm_one_sub_le {t : ℝ} (ht : 0 ≤ t) (x : E) :
    |heatCauchyPotential (fun y : E ↦ min ‖y‖ 1) t x - min ‖x‖ 1| ≤ heatKernelMoment E 1 * √t := by
  have hlip : LipschitzWith 1 fun y : E ↦ min ‖y‖ 1 := lipschitzWith_one_norm.min_const 1
  have h := norm_heatCauchyPotential_sub_le hlip.holderWith hlip.continuous ht x
  rw [Real.sqrt_eq_rpow]
  simpa using h

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The datum `min ‖x‖ 1` is bounded by `1`. -/
theorem norm_min_norm_one_le (y : E) : ‖min ‖y‖ 1‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (le_min (norm_nonneg y) zero_le_one)]
  exact min_le_right _ _

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The datum `min ‖x‖ 1` is `1`-Lipschitz. -/
theorem holderWith_min_norm_one : HolderWith 1 1 fun y : E ↦ min ‖y‖ 1 :=
  (lipschitzWith_one_norm.min_const 1).holderWith

/-- **The second derivatives of the heat flow of `min ‖x‖ 1` are `O(t^(-1/2))`.** -/
theorem exists_norm_iteratedFDeriv_two_heatCauchyPotential_min_norm_one_le :
    ∃ C ≥ 0, ∀ {t : ℝ}, 0 < t → ∀ x : E,
      ‖iteratedFDeriv ℝ 2 (heatCauchyPotential (fun y : E ↦ min ‖y‖ 1) t) x‖ ≤
        C * t ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨C, hC, h⟩ := exists_norm_iteratedFDeriv_heatCauchyPotential_le (E := E) (F := ℝ) 1
    two_ne_zero
  refine ⟨C, hC, fun {t} ht x => ?_⟩
  have := h (ae_of_all _ norm_min_norm_one_le) holderWith_min_norm_one ht x
  norm_num at this ⊢
  linarith

/-- The second difference of the heat flow of `min ‖x‖ 1` at the origin is at least
`2 ‖h‖ - 4 M₁ √t` for `‖h‖ ≤ 1`, where `M₁ = ∫ ‖y‖ K_1(y) dy`. -/
private theorem two_mul_norm_sub_le_heatCauchyPotential_min_norm_one_add_sub {t : ℝ} (ht : 0 ≤ t)
    {h : E} (hh : ‖h‖ ≤ 1) :
    2 * ‖h‖ - 4 * heatKernelMoment E 1 * √t ≤
      heatCauchyPotential (fun y : E ↦ min ‖y‖ 1) t h +
        heatCauchyPotential (fun y : E ↦ min ‖y‖ 1) t (-h) -
          2 * heatCauchyPotential (fun y : E ↦ min ‖y‖ 1) t 0 := by
  have happ := abs_heatCauchyPotential_min_norm_one_sub_le (E := E) ht
  have h₁ := abs_le.1 (happ h)
  have h₂ := abs_le.1 (happ (-h))
  have h₀ := abs_le.1 (happ 0)
  rw [min_eq_left hh] at h₁
  rw [norm_neg, min_eq_left hh] at h₂
  rw [norm_zero, min_eq_left zero_le_one] at h₀
  linarith [h₁.1, h₂.1, h₀.2]

/-- The second difference of the heat flow of `min ‖x‖ 1` at the origin is at most
`2 ‖h‖ + 4 M₁ √t`, where `M₁ = ∫ ‖y‖ K_1(y) dy`. -/
private theorem heatCauchyPotential_min_norm_one_add_sub_le {t : ℝ} (ht : 0 ≤ t) (h : E) :
    heatCauchyPotential (fun y : E ↦ min ‖y‖ 1) t h +
        heatCauchyPotential (fun y : E ↦ min ‖y‖ 1) t (-h) -
          2 * heatCauchyPotential (fun y : E ↦ min ‖y‖ 1) t 0 ≤
      2 * ‖h‖ + 4 * heatKernelMoment E 1 * √t := by
  have happ := abs_heatCauchyPotential_min_norm_one_sub_le (E := E) ht
  have h₁ := abs_le.1 (happ h)
  have h₂ := abs_le.1 (happ (-h))
  have h₀ := abs_le.1 (happ 0)
  rw [norm_neg] at h₂
  rw [norm_zero, min_eq_left zero_le_one] at h₀
  linarith [h₁.2, h₂.2, h₀.1, min_le_left ‖h‖ 1]

/-- For `a > 0` and `t ≤ 1 / a²`, the scale `a √t` is at most `1`. -/
private theorem mul_sqrt_le_one {a t : ℝ} (ha : 0 < a) (ht₀ : t ≤ 1 / a ^ 2) : a * √t ≤ 1 := by
  have : √t ≤ 1 / a := by
    rw [show 1 / a = √(1 / a ^ 2) by rw [Real.sqrt_div' _ (sq_nonneg a), Real.sqrt_one,
      Real.sqrt_sq ha.le]]
    exact Real.sqrt_le_sqrt ht₀
  calc a * √t ≤ a * (1 / a) := by gcongr
    _ = 1 := by field_simp

/-- **The rate `t^(-1/2)` is attained.** For the heat flow `u(t)` of `min ‖x‖ 1` on a nontrivial
space, `sup ‖D²u(t)‖ ≥ c t^(-1/2)` for all small `t > 0`. Together with
`TauCeti.exists_norm_iteratedFDeriv_two_heatCauchyPotential_min_norm_one_le`, the supremum of the
second derivatives is of order exactly `t^(-1/2)`. -/
theorem exists_le_norm_iteratedFDeriv_two_heatCauchyPotential_min_norm_one [Nontrivial E] :
    ∃ c > 0, ∃ t₀ > 0, ∀ {t : ℝ}, 0 < t → t ≤ t₀ → ∃ x : E,
      c * t ^ (-(1 / 2 : ℝ)) ≤
        ‖iteratedFDeriv ℝ 2 (heatCauchyPotential (fun y : E ↦ min ‖y‖ 1) t) x‖ := by
  -- With `A = ∫ ‖y‖ K_1(y) dy`, the heat flow is within `A √t` of the datum.
  set A : ℝ := (heatKernelMoment E 1 : ℝ)
  set a : ℝ := 2 * A + 1
  have ha : 0 < a := by positivity
  refine ⟨1 / a ^ 2, by positivity, 1 / a ^ 2, by positivity, fun {t} ht ht₀ => ?_⟩
  by_contra! hlt
  set u := heatCauchyPotential (fun y : E ↦ min ‖y‖ 1) t
  have hu : ContDiff ℝ 2 u :=
    (contDiff_heatCauchyPotential (ae_of_all _ norm_min_norm_one_le) ht).of_le
      (WithTop.coe_le_coe.2 le_top)
  set N : ℝ := 1 / a ^ 2 * t ^ (-(1 / 2 : ℝ))
  -- Test the second difference at `0` along `h = r e`, `‖e‖ = 1`, `r = a √t ≤ 1`.
  obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
  set r : ℝ := a * √t
  have hr : 0 ≤ r := by positivity
  have hnorm : ‖r • e‖ = r := by rw [norm_smul, he, mul_one, Real.norm_of_nonneg hr]
  -- If `‖D²u‖ ≤ N = t^(-1/2) / a²`, the second difference is at most `N r² = √t`.
  have hT := hu.abs_add_sub_two_mul_le_of_norm_iteratedFDeriv_two_le (fun y ↦ (hlt y).le) 0
    (r • e)
  rw [zero_add, zero_sub, hnorm] at hT
  have hNr : N * r ^ 2 = √t := by
    have ht' : t ^ (-(1 / 2 : ℝ)) * t = √t := by
      rw [Real.rpow_neg ht.le, ← Real.sqrt_eq_rpow]
      nth_rewrite 2 [← Real.mul_self_sqrt ht.le]
      field_simp
    calc N * r ^ 2 = t ^ (-(1 / 2 : ℝ)) * √t ^ 2 := by simp only [N, r]; field_simp
      _ = √t := by rw [Real.sq_sqrt ht.le, ht']
  -- But the datum makes it at least `2 a √t - 4 A √t = 2 √t`.
  have hlow := two_mul_norm_sub_le_heatCauchyPotential_min_norm_one_add_sub ht.le
    (hnorm.trans_le (mul_sqrt_le_one ha ht₀))
  rw [hnorm] at hlow
  have hs : 0 < √t := Real.sqrt_pos.2 ht
  have hra : r = 2 * A * √t + √t := by simp only [r, a]; ring
  linarith [(abs_le.1 hT).2, hra]

/-- The power `t^(-(1 + α)/2)` is `(√t √t^α)⁻¹`. -/
private theorem rpow_neg_one_add_div_two {t : ℝ} (ht : 0 < t) (α : ℝ) :
    t ^ (-(1 + α) / 2) = (√t * √t ^ α)⁻¹ := by
  rw [show -(1 + α) / 2 = -((1 + α) / 2) by ring, Real.rpow_neg ht.le, Real.sqrt_eq_rpow,
    ← Real.rpow_mul ht.le, ← Real.rpow_add ht]
  ring_nf

/-- The two-scale comparison behind
`TauCeti.exists_le_of_holderWith_iteratedFDeriv_two_heatCauchyPotential_min_norm_one`: if a
number `q` satisfies `2 s ≤ (a s)² q + X P (a s)²` and `(B s)² q ≤ 2 B s + 4 A s + X Q (B s)²`
with `a = 2 A + 1`, `A ≥ 0`, `B = 4 a²` and `s > 0`, then `1 ≤ a² (P + Q) s X`. -/
private theorem one_le_of_two_scales {A a B s q X P Q : ℝ} (hA : 0 ≤ A) (ha : a = 2 * A + 1)
    (hB : B = 4 * a ^ 2) (hs : 0 < s)
    (h₁ : 2 * s ≤ (a * s) ^ 2 * q + X * P * (a * s) ^ 2)
    (h₂ : (B * s) ^ 2 * q ≤ 2 * (B * s) + 4 * A * s + X * Q * (B * s) ^ 2) :
    1 ≤ a ^ 2 * (P + Q) * s * X := by
  have ha₁ : 1 ≤ a := by linarith
  have hA₂ : A ≤ 2 * a ^ 2 := by nlinarith
  subst hB
  have e₁ := mul_le_mul_of_nonneg_left h₁ (sq_nonneg (4 * a ^ 2))
  have e₂ := mul_le_mul_of_nonneg_left h₂ (sq_nonneg a)
  have e₃ := mul_le_mul_of_nonneg_left hA₂ (by positivity : (0 : ℝ) ≤ 4 * a ^ 2 * s)
  have h16 : 16 * a ^ 4 * s * 1 ≤ 16 * a ^ 4 * s * (a ^ 2 * (P + Q) * s * X) := by
    linarith
  exact le_of_mul_le_mul_left h16 (by positivity)

/-- **Hölder constants of the Hessian are at least of order `t^(-(1 + α)/2)`.** For the heat flow
`u(t)` of `min ‖x‖ 1` on a nontrivial space and any `α ≥ 0`, every `α`-Hölder constant `H` of
`D²u(t)` satisfies `H ≥ c t^(-(1 + α)/2)` for all small `t > 0`. For `α ≤ 1` the Hölder estimate for
Lipschitz data, `TauCeti.exists_holderWith_iteratedFDeriv_two_heatCauchyPotential` with `β = 1`,
gives a Hölder constant `C t^(-(1 + α)/2)`, so the best one is of order exactly `t^(-(1 + α)/2)`. -/
theorem exists_le_of_holderWith_iteratedFDeriv_two_heatCauchyPotential_min_norm_one
    [Nontrivial E] (α : ℝ≥0) :
    ∃ c > 0, ∃ t₀ > 0, ∀ {t : ℝ}, 0 < t → t ≤ t₀ → ∀ {H : ℝ≥0},
      HolderWith H α (iteratedFDeriv ℝ 2 (heatCauchyPotential (fun y : E ↦ min ‖y‖ 1) t)) →
        c * t ^ (-(1 + (α : ℝ)) / 2) ≤ H := by
  -- With `A = ∫ ‖y‖ K_1(y) dy`, compare the scales `a √t` and `B √t`.
  set A : ℝ := (heatKernelMoment E 1 : ℝ) with hAdef
  set a : ℝ := 2 * A + 1 with hadef
  set B : ℝ := 4 * a ^ 2 with hBdef
  have hA : 0 ≤ A := NNReal.coe_nonneg _
  have ha : 0 < a := by positivity
  have hB : 0 < B := by positivity
  refine ⟨1 / (2 * a ^ 2 * (a ^ (α : ℝ) + B ^ (α : ℝ))), by positivity, 1 / a ^ 2, by positivity,
    fun {t} ht ht₀ {H} hH => ?_⟩
  set u := heatCauchyPotential (fun y : E ↦ min ‖y‖ 1) t with hudef
  have hu : ContDiff ℝ 2 u :=
    (contDiff_heatCauchyPotential (ae_of_all _ norm_min_norm_one_le) ht).of_le
      (WithTop.coe_le_coe.2 le_top)
  obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
  set s : ℝ := √t with hsdef
  have hs : 0 < s := Real.sqrt_pos.2 ht
  have hnorm (r : ℝ) (hr : 0 ≤ r) : ‖r • e‖ = r := by
    rw [norm_smul, he, mul_one, Real.norm_of_nonneg hr]
  -- Along `r e`, the second difference at `0` is `r² q` up to `2 H r^(2 + α)`, `q = D²u(0)(e, e)`.
  set q : ℝ := iteratedFDeriv ℝ 2 u 0 ![e, e]
  have htaylor (r : ℝ) (hr : 0 ≤ r) :
      |u (r • e) + u (-(r • e)) - 2 * u 0 - r ^ 2 * q| ≤ 2 * H * r ^ (α : ℝ) * r ^ 2 := by
    have h := hu.norm_add_sub_two_smul_sub_iteratedFDeriv_two_le (x := 0) (h := r • e)
      (hH.holderOnWith _)
    have hq : iteratedFDeriv ℝ 2 u 0 ![r • e, r • e] = r ^ 2 * q := by
      simp only [q, iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        map_smul, smul_apply, smul_eq_mul]
      ring
    rw [zero_add, zero_sub, hnorm r hr, hq, Real.norm_eq_abs, smul_eq_mul,
      Real.rpow_add' hr (by positivity), Real.rpow_two] at h
    exact h.trans_eq (by ring)
  -- At `a √t ≤ 1` the second difference is at least `2 √t`, at `B √t` at most `2 B √t + 4 A √t`.
  have hlow := two_mul_norm_sub_le_heatCauchyPotential_min_norm_one_add_sub ht.le
    ((hnorm _ (by positivity)).trans_le (mul_sqrt_le_one ha ht₀))
  have hup := heatCauchyPotential_min_norm_one_add_sub_le ht.le ((B * s) • e)
  rw [hnorm _ (by positivity), ← hAdef, ← hsdef, ← hudef] at hlow hup
  have t₁ := (abs_le.1 (htaylor (a * s) (by positivity))).2
  have t₂ := (abs_le.1 (htaylor (B * s) (by positivity))).1
  rw [Real.mul_rpow ha.le hs.le] at t₁
  rw [Real.mul_rpow hB.le hs.le] at t₂
  have h2s : 2 * (a * s) - 4 * A * s = 2 * s := by rw [hadef]; ring
  have hkey := one_le_of_two_scales (q := q) (X := 2 * H * s ^ (α : ℝ)) (P := a ^ (α : ℝ))
    (Q := B ^ (α : ℝ)) hA hadef hBdef hs
    (by linarith [h2s]) (by linarith)
  rw [rpow_neg_one_add_div_two ht, ← hsdef, ← div_eq_mul_inv, div_div,
    div_le_iff₀ (by positivity)]
  exact hkey.trans_eq (by ring)

/-! ### The sign of a linear form -/

section Sign

variable {e : E} {t : ℝ}

/-- The heat flow of `sign ⟪e, ·⟫` is odd. -/
theorem heatKernel_convolution_sign_inner_neg (e : E) (t : ℝ) (x : E) :
    (heatKernel t ⋆ fun y ↦ Real.sign ⟪e, y⟫) (-x) =
      -(heatKernel t ⋆ fun y ↦ Real.sign ⟪e, y⟫) x := by
  rw [convolution_lsmul, convolution_lsmul, ← integral_neg, ← integral_neg_eq_self]
  congr 1
  ext y
  rw [show -x - -y = -(x - y) by abel]
  simp only [heatKernel_neg, inner_neg_right, Real.sign_neg, smul_neg]

omit [FiniteDimensional ℝ E] in
/-- `sign ⟪e, ·⟫` is measurable. -/
private theorem measurable_sign_inner (e : E) : Measurable fun y : E ↦ Real.sign ⟪e, y⟫ :=
  measurable_real_sign.comp (by fun_prop)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- `sign ⟪e, ·⟫` is bounded by one. -/
private theorem norm_sign_inner_le_one (e y : E) : ‖Real.sign ⟪e, y⟫‖ ≤ 1 :=
  (Real.norm_eq_abs _).trans_le (Real.abs_sign_le_one _)

/-- **The heat flow of `sign ⟪e, ·⟫` is nonnegative on the half-space `⟪e, ·⟫ ≥ 0`.** -/
theorem heatKernel_convolution_sign_inner_nonneg (ht : 0 < t) {x : E} (hx : 0 ≤ ⟪e, x⟫) :
    0 ≤ (heatKernel t ⋆ fun y ↦ Real.sign ⟪e, y⟫) x := by
  let R := (ℝ ∙ e)ᗮ.reflection
  have hRe (z : E) : ⟪e, R z⟫ = -⟪e, z⟫ := inner_reflection_orthogonal_singleton z
  have hRR (z : E) : R (R z) = z := Submodule.reflection_reflection _ z
  let g : E → ℝ := fun z ↦ heatKernel t (x - z) * Real.sign ⟪e, z⟫
  have hconv : (heatKernel t ⋆ fun y ↦ Real.sign ⟪e, y⟫) x = ∫ z, g z := by
    simp only [convolution_lsmul_swap, smul_eq_mul, g]
  have hg : Integrable g := ((integrable_heatKernel ht).comp_sub_left x).mul_bdd
    (measurable_sign_inner e).aestronglyMeasurable (ae_of_all _ (norm_sign_inner_le_one e))
  have hR := R.measurePreserving
  have hgR : Integrable fun z ↦ g (R z) :=
    (hR.integrable_comp_emb R.toHomeomorph.measurableEmbedding).2 hg
  -- The integrand averaged with its reflection is pointwise nonnegative.
  have hpt (z : E) : 0 ≤ g z + g (R z) := by
    simp only [g, hRe, Real.sign_neg]
    rcases lt_trichotomy 0 ⟪e, z⟫ with hz | hz | hz
    · rw [Real.sign_of_pos hz]
      linarith [heatKernel_le_heatKernel_of_norm_le ht
        (norm_sub_le_norm_sub_reflection_orthogonal_singleton hz.le hx)]
    · simp [← hz]
    · rw [Real.sign_of_neg hz]
      have h := norm_sub_le_norm_sub_reflection_orthogonal_singleton
        (x := R z) (by rw [hRe]; linarith) hx
      rw [hRR] at h
      linarith [heatKernel_le_heatKernel_of_norm_le ht h]
  have hsum := integral_nonneg (μ := volume) (f := fun z ↦ g z + g (R z)) hpt
  rw [integral_add hg hgR, hR.integral_comp R.toHomeomorph.measurableEmbedding g] at hsum
  rw [hconv]
  linarith

/-- The heat flow of `sign ⟪e, ·⟫` is nonpositive on the half-space `⟪e, ·⟫ ≤ 0`. -/
theorem heatKernel_convolution_sign_inner_nonpos (ht : 0 < t) {x : E} (hx : ⟪e, x⟫ ≤ 0) :
    (heatKernel t ⋆ fun y ↦ Real.sign ⟪e, y⟫) x ≤ 0 := by
  have h := heatKernel_convolution_sign_inner_nonneg ht (x := -x)
    (by rw [inner_neg_right]; linarith)
  rw [heatKernel_convolution_sign_inner_neg] at h
  linarith

/-- The heat flow of `sign ⟪e, ·⟫` vanishes on the hyperplane `⟪e, ·⟫ = 0`. -/
theorem heatKernel_convolution_sign_inner_eq_zero (ht : 0 < t) {x : E} (hx : ⟪e, x⟫ = 0) :
    (heatKernel t ⋆ fun y ↦ Real.sign ⟪e, y⟫) x = 0 :=
  le_antisymm (heatKernel_convolution_sign_inner_nonpos ht hx.le)
    (heatKernel_convolution_sign_inner_nonneg ht hx.ge)

/-- At every point, the heat flow of `sign ⟪e, ·⟫` differs from `sign ⟪e, ·⟫` by at most `1`. -/
theorem abs_heatKernel_convolution_sign_inner_sub_le (ht : 0 < t) (x : E) :
    |(heatKernel t ⋆ fun y ↦ Real.sign ⟪e, y⟫) x - Real.sign ⟪e, x⟫| ≤ 1 := by
  have hle := norm_heatKernel_convolution_le ht (ae_of_all _ (norm_sign_inner_le_one e)) x
  rw [Real.norm_eq_abs, abs_le] at hle
  rw [abs_le]
  rcases lt_trichotomy 0 ⟪e, x⟫ with hx | hx | hx
  · rw [Real.sign_of_pos hx]
    have := heatKernel_convolution_sign_inner_nonneg ht hx.le
    constructor <;> linarith
  · rw [← hx, Real.sign_zero, heatKernel_convolution_sign_inner_eq_zero ht hx.symm]
    norm_num
  · rw [Real.sign_of_neg hx]
    have := heatKernel_convolution_sign_inner_nonpos ht hx.le
    constructor <;> linarith

/-- **The heat flow does not attain `sign ⟪e, ·⟫` uniformly.** For `e ≠ 0` and every `t > 0`,
`‖S(t) f - f‖_∞ = 1` for `f = sign ⟪e, ·⟫`, a bounded function that is not uniformly
continuous. -/
theorem eLpNorm_heatKernel_convolution_sign_inner_sub (he : e ≠ 0) (ht : 0 < t) :
    eLpNorm (fun x ↦ (heatKernel t ⋆ fun y ↦ Real.sign ⟪e, y⟫) x - Real.sign ⟪e, x⟫) ∞
      volume = 1 := by
  set u := heatKernel t ⋆ fun y ↦ Real.sign ⟪e, y⟫
  have hu : Continuous u :=
    (contDiff_heatKernel_convolution ht (ae_of_all _ (norm_sign_inner_le_one e))).continuous
  refine le_antisymm ?_ ?_
  · have hm : AEStronglyMeasurable (fun x ↦ u x - Real.sign ⟪e, x⟫) volume :=
      (hu.measurable.sub (measurable_sign_inner e)).aestronglyMeasurable
    rw [eLpNorm_exponent_top hm, ← ENNReal.ofReal_one]
    exact eLpNormEssSup_le_of_ae_bound
      (ae_of_all _ fun x ↦ abs_heatKernel_convolution_sign_inner_sub_le ht x)
  -- On the open half-space `⟪e, ·⟫ > 0` the difference is the continuous `u - 1`, whose values
  -- along `s • e` tend to `u 0 - 1 = -1` as `s → 0⁺`.
  have hU : IsOpen {x : E | 0 < ⟪e, x⟫} := isOpen_lt continuous_const (by fun_prop)
  have hcont : ContinuousOn (fun x ↦ u x - Real.sign ⟪e, x⟫) {x : E | 0 < ⟪e, x⟫} :=
    (by fun_prop : Continuous fun x ↦ u x - 1).continuousOn.congr fun x (hx : 0 < ⟪e, x⟫) ↦ by
      rw [Real.sign_of_pos hx]
  have hpos (s : ℝ) (hs : 0 < s) : 0 < ⟪e, s • e⟫ := by
    rw [inner_smul_right, real_inner_self_eq_norm_sq]
    exact mul_pos hs (pow_pos (norm_pos_iff.2 he) 2)
  have hlim : Tendsto (fun s : ℝ ↦ ‖u (s • e) - 1‖ₑ) (𝓝[>] 0) (𝓝 1) := by
    have h0 : ‖u ((0 : ℝ) • e) - 1‖ₑ = 1 := by
      rw [zero_smul, show u 0 = 0 from
        heatKernel_convolution_sign_inner_eq_zero ht (inner_zero_right e)]
      simp
    rw [← h0]
    exact (((hu.comp (continuous_id.smul continuous_const)).sub continuous_const).eNorm.tendsto
      0).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto hlim (eventually_nhdsWithin_of_forall fun (s : ℝ) (hs : s ∈ Ioi 0) ↦ ?_)
  have h := (hcont.continuousAt (hU.mem_nhds (hpos s hs))).eNorm_le_eLpNorm_top (μ := volume)
  rwa [Real.sign_of_pos (hpos s hs)] at h

/-- **The heat flow is not strongly continuous on `L^∞`.** For `e ≠ 0`,
`‖S(t) f - f‖_∞` does not tend to `0` as `t → 0⁺` for `f = sign ⟪e, ·⟫`. -/
theorem not_tendsto_eLpNorm_heatKernel_convolution_sign_inner_sub (he : e ≠ 0) :
    ¬Tendsto (fun t ↦ eLpNorm (fun x ↦ (heatKernel t ⋆ fun y ↦ Real.sign ⟪e, y⟫) x -
      Real.sign ⟪e, x⟫) ∞ volume) (𝓝[>] 0) (𝓝 0) := by
  intro h
  have h1 : Tendsto (fun t ↦ eLpNorm (fun x ↦ (heatKernel t ⋆ fun y ↦ Real.sign ⟪e, y⟫) x -
      Real.sign ⟪e, x⟫) ∞ volume) (𝓝[>] 0) (𝓝 1) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun (t : ℝ) (ht : t ∈ Ioi 0) ↦
      (eLpNorm_heatKernel_convolution_sign_inner_sub he ht).symm)
  exact one_ne_zero (tendsto_nhds_unique h1 h)

end Sign

/-! ### Plane waves -/

section PlaneWave

variable {t : ℝ}

/-- For `t > 0`, the heat flow moves the sine wave `sin ⟪ξ, ·⟫` by exactly
`‖S(t) sin ⟪ξ, ·⟫ - sin ⟪ξ, ·⟫‖_∞ = 1 - exp (-t ‖ξ‖²)`. -/
theorem eLpNorm_heatKernel_convolution_sin_inner_sub (ht : 0 < t) (ξ : E) :
    eLpNorm (fun x ↦ (heatKernel t ⋆ fun y ↦ Real.sin ⟪ξ, y⟫) x - Real.sin ⟪ξ, x⟫) ∞ volume =
      ENNReal.ofReal (1 - Real.exp (-(t * ‖ξ‖ ^ 2))) := by
  set c := 1 - Real.exp (-(t * ‖ξ‖ ^ 2))
  have hc : 0 ≤ c := sub_nonneg.2 (Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg ‖ξ‖]))
  have heq (x : E) : (heatKernel t ⋆ fun y ↦ Real.sin ⟪ξ, y⟫) x - Real.sin ⟪ξ, x⟫ =
      -(c * Real.sin ⟪ξ, x⟫) := by
    rw [heatKernel_convolution_sin_inner ht]
    ring
  simp_rw [heq]
  refine le_antisymm ?_ ?_
  · rw [eLpNorm_exponent_top
      (by fun_prop : Continuous fun x : E ↦ -(c * Real.sin ⟪ξ, x⟫)).aestronglyMeasurable]
    refine eLpNormEssSup_le_of_ae_bound (ae_of_all _ fun x ↦ ?_)
    rw [norm_neg, norm_mul, Real.norm_of_nonneg hc]
    exact mul_le_of_le_one_right hc (Real.abs_sin_le_one _)
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp [c]
  -- At the point `x₀ = (π / 2 / ‖ξ‖²) • ξ` the sine equals `1`.
  set x₀ : E := (π / 2 / ‖ξ‖ ^ 2) • ξ
  have hx₀ : Real.sin ⟪ξ, x₀⟫ = 1 := sin_inner_smul_pi_div_two_div_norm_sq hξ
  have h := (by fun_prop : Continuous fun x : E ↦ -(c * Real.sin ⟪ξ, x⟫)).continuousAt
    |>.eNorm_le_eLpNorm_top (μ := volume) (x := x₀)
  rwa [hx₀, mul_one, eNorm_neg, Real.eNorm_of_nonneg hc] at h

/-- For `t > 0`, the amount `1 - exp (-t r²)` by which the heat flow moves a sine wave of
frequency norm `r` tends to `1` as `r → ∞`. -/
private theorem tendsto_ofReal_one_sub_exp_neg_mul_sq (ht : 0 < t) :
    Tendsto (fun r : ℝ ↦ ENNReal.ofReal (1 - Real.exp (-(t * r ^ 2)))) atTop (𝓝 1) := by
  have hexp : Tendsto (fun r : ℝ ↦ Real.exp (-(t * r ^ 2))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      ((tendsto_pow_atTop two_ne_zero).const_mul_atTop ht))
  have h := (ENNReal.continuous_ofReal.tendsto (1 - 0)).comp (tendsto_const_nhds.sub hexp)
  rwa [sub_zero, ENNReal.ofReal_one] at h

/-- **The heat flow does not attain a bounded family uniformly without a common modulus of
continuity.** For `e ≠ 0` and `t > 0`, the sine waves `sin ⟪k • e, ·⟫`, all bounded by `1`,
satisfy `‖S(t) sin ⟪k • e, ·⟫ - sin ⟪k • e, ·⟫‖_∞ → 1` as `k → ∞`. -/
theorem tendsto_eLpNorm_heatKernel_convolution_sin_inner_smul_sub {e : E} (he : e ≠ 0)
    (ht : 0 < t) :
    Tendsto (fun k : ℝ ↦ eLpNorm (fun x ↦ (heatKernel t ⋆ fun y ↦ Real.sin ⟪k • e, y⟫) x -
      Real.sin ⟪k • e, x⟫) ∞ volume) atTop (𝓝 1) := by
  have hnorm : Tendsto (fun k : ℝ ↦ ‖k • e‖) atTop atTop := by
    simp_rw [norm_smul, Real.norm_eq_abs]
    exact tendsto_abs_atTop_atTop.atTop_mul_const (norm_pos_iff.2 he)
  exact ((tendsto_ofReal_one_sub_exp_neg_mul_sq ht).comp hnorm).congr fun k ↦
    (eLpNorm_heatKernel_convolution_sin_inner_sub ht (k • e)).symm

/-- For `t > 0` and a frequency with `‖ξ‖ ≤ R`, the heat flow moves the sine wave `sin ⟪ξ, ·⟫` by
at most `1 - exp (-t R²)`: `‖S(t) sin ⟪ξ, ·⟫ - sin ⟪ξ, ·⟫‖_∞ ≤ 1 - exp (-t R²)`. -/
theorem eLpNorm_heatKernel_convolution_sin_inner_sub_le (ht : 0 < t) {ξ : E} {R : ℝ}
    (hξ : ‖ξ‖ ≤ R) :
    eLpNorm (fun x ↦ (heatKernel t ⋆ fun y ↦ Real.sin ⟪ξ, y⟫) x - Real.sin ⟪ξ, x⟫) ∞ volume ≤
      ENNReal.ofReal (1 - Real.exp (-(t * R ^ 2))) := by
  rw [eLpNorm_heatKernel_convolution_sin_inner_sub ht]
  refine ENNReal.ofReal_le_ofReal (sub_le_sub_left (Real.exp_le_exp.2 (neg_le_neg ?_)) 1)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg ξ) hξ 2) ht.le

/-- **Plane waves of unbounded frequency are not attained uniformly.** For a family of
frequencies `ξₖ` whose norms are unbounded and every `t > 0`, the heat flow moves the sine waves
`sin ⟪ξₖ, ·⟫`, all bounded by `1`, by `sup_k ‖S(t) sin ⟪ξₖ, ·⟫ - sin ⟪ξₖ, ·⟫‖_∞ = 1`. -/
theorem iSup_eLpNorm_heatKernel_convolution_sin_inner_sub_eq_one {κ : Type*} {ξ : κ → E}
    (hξ : ¬BddAbove (range fun k ↦ ‖ξ k‖)) (ht : 0 < t) :
    ⨆ k, eLpNorm (fun x ↦ (heatKernel t ⋆ fun y ↦ Real.sin ⟪ξ k, y⟫) x - Real.sin ⟪ξ k, x⟫)
      ∞ volume = 1 := by
  simp_rw [eLpNorm_heatKernel_convolution_sin_inner_sub ht]
  refine le_antisymm (iSup_le fun k ↦ ENNReal.ofReal_le_one.2 (sub_le_self _ (exp_pos _).le))
    (le_of_forall_lt fun c hc ↦ ?_)
  obtain ⟨M, hM⟩ :=
    eventually_atTop.1 ((tendsto_ofReal_one_sub_exp_neg_mul_sq ht).eventually (lt_mem_nhds hc))
  obtain ⟨_, ⟨k, rfl⟩, hk⟩ := not_bddAbove_iff.1 hξ M
  exact lt_iSup_iff.2 ⟨k, hM _ hk.le⟩

/-- **Uniform attainment of plane-wave data is equivalent to bounded frequencies.** For a family
of sine waves `gₖ = sin ⟪ξₖ, ·⟫`, all bounded by `1`, the heat flow attains the data uniformly in
the family, `sup_k ‖S(t) gₖ - gₖ‖_∞ → 0` as `t → 0⁺`, if and only if the frequencies `ξₖ` are
bounded. By `TauCeti.uniformEquicontinuous_sin_inner_iff` this is exactly when the family `gₖ` is
uniformly equicontinuous. -/
theorem tendsto_iSup_eLpNorm_heatKernel_convolution_sin_inner_sub_iff {κ : Type*} (ξ : κ → E) :
    Tendsto (fun t ↦ ⨆ k, eLpNorm (fun x ↦ (heatKernel t ⋆ fun y ↦ Real.sin ⟪ξ k, y⟫) x -
      Real.sin ⟪ξ k, x⟫) ∞ volume) (𝓝[>] 0) (𝓝 0) ↔ BddAbove (range fun k ↦ ‖ξ k‖) := by
  constructor
  · intro h
    by_contra hξ
    have h1 : Tendsto (fun t ↦ ⨆ k, eLpNorm (fun x ↦ (heatKernel t ⋆ fun y ↦ Real.sin ⟪ξ k, y⟫) x -
        Real.sin ⟪ξ k, x⟫) ∞ volume) (𝓝[>] 0) (𝓝 1) :=
      tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun (t : ℝ) (ht : t ∈ Ioi 0) ↦
        (iSup_eLpNorm_heatKernel_convolution_sin_inner_sub_eq_one hξ ht).symm)
    exact one_ne_zero (tendsto_nhds_unique h1 h)
  · rintro ⟨R, hR⟩
    -- Every member moves by at most `1 - exp (-t R²)`, which tends to `0` as `t → 0`.
    have hb : Tendsto (fun t : ℝ ↦ ENNReal.ofReal (1 - Real.exp (-(t * R ^ 2)))) (𝓝[>] 0)
        (𝓝 0) := by
      have hc : Continuous fun t : ℝ ↦ ENNReal.ofReal (1 - Real.exp (-(t * R ^ 2))) :=
        ENNReal.continuous_ofReal.comp (by fun_prop)
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
      (Eventually.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact iSup_le fun k ↦ eLpNorm_heatKernel_convolution_sin_inner_sub_le ht (hR (mem_range_self k))

/-! #### Plane waves on the line -/

/-- The frequency `1 / i`, `i ≥ 1`, of the wave `sin (x / i)` has norm at most `1`. -/
private theorem norm_inv_natCast_add_one_le_one (i : ℕ) : ‖((i : ℝ) + 1)⁻¹‖ ≤ 1 := by
  rw [norm_inv, Real.norm_of_nonneg (by positivity)]
  exact inv_le_one_of_one_le₀ (by simp)

/-- The frequencies `1 / i`, `i ≥ 1`, of the waves `sin (x / i)` are bounded. -/
private theorem bddAbove_range_norm_inv_natCast_add_one :
    BddAbove (range fun i : ℕ ↦ ‖((i : ℝ) + 1)⁻¹‖) :=
  ⟨1, forall_mem_range.2 norm_inv_natCast_add_one_le_one⟩

/-- The frequencies `i ≥ 1` of the waves `sin (i x)` are unbounded. -/
private theorem not_bddAbove_range_norm_natCast_add_one :
    ¬BddAbove (range fun i : ℕ ↦ ‖(i : ℝ) + 1‖) :=
  not_bddAbove_iff.2 fun M ↦ by
    obtain ⟨i, hi⟩ := exists_nat_gt M
    exact ⟨_, mem_range_self i, by rw [Real.norm_of_nonneg (by positivity)]; linarith⟩

/-- **The waves `sin (x / i)` have the common modulus `ω(r) = r`.** On `ℝ`, for every `i ≥ 1`,
the wave `x ↦ sin (x / i)` is `1`-Lipschitz. -/
theorem lipschitzWith_sin_div_natCast_add_one (i : ℕ) :
    LipschitzWith 1 fun x : ℝ ↦ Real.sin (x / (i + 1)) := by
  have h := (lipschitzWith_sin_inner ((i : ℝ) + 1)⁻¹).weaken (K' := 1)
    (by rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one]
        exact norm_inv_natCast_add_one_le_one i)
  simpa only [RCLike.inner_apply', conj_trivial, inv_mul_eq_div] using h

/-- **The waves `sin (x / i)` are uniformly equicontinuous.** On `ℝ`, the family
`x ↦ sin (x / i)`, `i ≥ 1`, is uniformly equicontinuous, since each member is `1`-Lipschitz
(`TauCeti.lipschitzWith_sin_div_natCast_add_one`). -/
theorem uniformEquicontinuous_sin_div_natCast_add_one :
    UniformEquicontinuous fun (i : ℕ) (x : ℝ) ↦ Real.sin (x / (i + 1)) :=
  LipschitzWith.uniformEquicontinuous _ 1 lipschitzWith_sin_div_natCast_add_one

/-- **The waves `sin (i x)` are not uniformly equicontinuous.** On `ℝ`, the family
`x ↦ sin (i x)`, `i ≥ 1`, all bounded by `1`, is not uniformly equicontinuous. -/
theorem not_uniformEquicontinuous_sin_natCast_add_one_mul :
    ¬UniformEquicontinuous fun (i : ℕ) (x : ℝ) ↦ Real.sin ((i + 1) * x) := by
  simpa only [RCLike.inner_apply', conj_trivial] using
    uniformEquicontinuous_sin_inner_iff.not.2 not_bddAbove_range_norm_natCast_add_one

/-- **The heat flow attains the waves `sin (x / i)` uniformly in `i ≥ 1`.** On `ℝ`,
`sup_{i ≥ 1} ‖S(t) gᵢ - gᵢ‖_∞ → 0` as `t → 0⁺` for `gᵢ(x) = sin (x / i)`, a uniformly
equicontinuous family (`TauCeti.uniformEquicontinuous_sin_div_natCast_add_one`). -/
theorem tendsto_iSup_eLpNorm_heatKernel_convolution_sin_div_natCast_add_one_sub :
    Tendsto (fun t ↦ ⨆ i : ℕ, eLpNorm (fun x : ℝ ↦
      (heatKernel t ⋆ fun y ↦ Real.sin (y / (i + 1))) x - Real.sin (x / (i + 1))) ∞ volume)
      (𝓝[>] 0) (𝓝 0) := by
  have h := (tendsto_iSup_eLpNorm_heatKernel_convolution_sin_inner_sub_iff
    (fun i : ℕ ↦ ((i : ℝ) + 1)⁻¹)).2 bddAbove_range_norm_inv_natCast_add_one
  simpa only [RCLike.inner_apply', conj_trivial, inv_mul_eq_div] using h

/-- **The heat flow does not attain the waves `sin (i x)` uniformly in `i ≥ 1`.** On `ℝ`, for
every `t > 0`, `sup_{i ≥ 1} ‖S(t) gᵢ - gᵢ‖_∞ = 1` for `gᵢ(x) = sin (i x)`, a family bounded by `1`
that is not uniformly equicontinuous
(`TauCeti.not_uniformEquicontinuous_sin_natCast_add_one_mul`). -/
theorem iSup_eLpNorm_heatKernel_convolution_sin_natCast_add_one_mul_sub_eq_one (ht : 0 < t) :
    ⨆ i : ℕ, eLpNorm (fun x : ℝ ↦
      (heatKernel t ⋆ fun y ↦ Real.sin ((i + 1) * y)) x - Real.sin ((i + 1) * x)) ∞ volume = 1 := by
  have h := iSup_eLpNorm_heatKernel_convolution_sin_inner_sub_eq_one
    not_bddAbove_range_norm_natCast_add_one ht
  simpa only [RCLike.inner_apply', conj_trivial] using h

end PlaneWave

end TauCeti

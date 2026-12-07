/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.HeatKernel.CauchyPotential
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.HeatKernel.HolderSmoothing
import TauCeti.Analysis.PDE.HeatKernel.TraceExamples
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The heat flow of the Lipschitz datum `min ‖x‖ 1` at positive times

Let `u(t, ·) = S(t) g` be the heat flow of the bounded, `1`-Lipschitz, uniformly continuous datum
`g(x) = min ‖x‖ 1` on a finite-dimensional real inner product space `E`, written as the Cauchy
heat potential `TauCeti.heatCauchyPotential g`. The parabolic Schauder estimate at positive times
for bounded uniformly continuous data controls the norm of `u` in `C_b^{2+α,1+α/2}` on the slab
`[δ, T] × E` after multiplication by the weight `δ^(1 + α/2)`. For this datum, this file bounds
the second-order part of that norm, checks that the weighted quantities are bounded, and shows that
the order of `‖D²u(t, ·)‖_∞` is sharp. The lower bound `c δ^(-(1 + α)/2)` on the parabolic seminorm
of `D²u` on `[δ, T] × E`, from spatial increments, is
`TauCeti.exists_le_nnHolderNorm_spatialSecondFDerivL_heatCauchyPotential_min_norm_one`; this file
shows that the time increments of `D²u(·, 0)` alone already attain that order.

* **The size of `D²u`.** `‖D²u(t, ·)‖_∞ ≤ C t^(-1/2)` for `t > 0`
  (`exists_norm_iteratedFDeriv_two_heatCauchyPotential_le`).
* **The parabolic seminorm of `D²u`.** On `t, s ≥ δ`,
  `‖D²u(t, x) - D²u(s, y)‖ ≤ C δ^(-(1 + α)/2) (‖x - y‖ + √|t - s|)^α` for `0 ≤ α ≤ 1`
  (`exists_norm_iteratedFDeriv_two_heatCauchyPotential_sub_le`).
* **The weighted quantities are bounded.** For `0 < δ ≤ T`, multiplying both by `δ^(1 + α/2)`
  gives quantities bounded independently of `δ`
  (`exists_rpow_mul_norm_iteratedFDeriv_two_heatCauchyPotential_le`): the weight `δ^(1 + α/2)`
  more than compensates the blow-up of `D²u` at the initial time.
* **The order `t^(-1/2)` is attained.** In dimension at least one, for every small `δ` some time
  `t ∈ [δ, L δ]` has `‖D²u(t, 0)‖ ≥ c δ^(-1/2)`
  (`exists_mul_rpow_le_norm_iteratedFDeriv_two_heatCauchyPotential`), so no bound
  `‖D²u(t, 0)‖ ≤ C t^(-γ)` with `γ < 1/2` holds for `0 < t ≤ 1`
  (`not_exists_norm_iteratedFDeriv_two_heatCauchyPotential_le_rpow`). Hence a weight is needed to
  bound `D²u` on `[δ, T] × E` uniformly in `δ`.
* **The order `δ^(-(1 + α)/2)` is attained by time increments.** In dimension at least one,
  for `α ≥ 0` and every small `δ` some times `s < t` in `[δ, L δ]` have
  `‖D²u(t, 0) - D²u(s, 0)‖ ≥ c δ^(-(1 + α)/2) √(t - s)^α`
  (`exists_mul_rpow_mul_sqrt_rpow_le_norm_iteratedFDeriv_two_heatCauchyPotential_sub`), so no
  bound `‖D²u(t, 0) - D²u(s, 0)‖ ≤ C δ^(-γ) √|t - s|^α` for `δ ≤ t, s ≤ 1` with
  `γ < (1 + α)/2` holds (`not_exists_norm_iteratedFDeriv_two_heatCauchyPotential_sub_le_rpow`).
  Thus for `0 ≤ α ≤ 1`, as `δ → 0`, the time increments alone give the seminorm on `[δ, T] × E`
  its exact order `δ^(-(1 + α)/2)`, already reached by the spatial increments
  (`TauCeti.exists_le_nnHolderNorm_spatialSecondFDerivL_heatCauchyPotential_min_norm_one`). The
  exponent `(1 + α)/2` is smaller than the exponent `1 + α/2` of the weight in the Schauder
  estimate.

The upper bounds are the case `m = 2`, `β = 1` of the bounds on the heat flow of Hölder data,
`TauCeti.exists_norm_iteratedFDeriv_heatKernel_convolution_le_of_holderWith` and
`TauCeti.exists_norm_iteratedFDeriv_heatKernel_convolution_sub_le_mul_rpow_of_holderWith`. For the
lower bound, `u(t, 0) = ∫ K_1(y) min (√t ‖y‖) 1 dy` lies between `√t ∫ K_1(y) min ‖y‖ 1 dy` (for
`t ≤ 1`) and `√t ∫ ‖y‖ K_1(y) dy`, so it grows by a multiple of `√δ` between the times `δ` and
`L δ`. By the mean value theorem and the heat equation `∂ₜu = Δu`, the Laplacian of `u(t, ·)` at
`0`, which is at most `dim E` times `‖D²u(t, 0)‖`, is of order `δ^(-1/2)` at some time in between.
For the time increments, `‖D²u(t, 0)‖ ≥ c δ^(-1/2)` at such a time `s ∈ [δ, L δ]`, while at the
later time `t = K δ`, for `K` large, the upper bound gives
`‖D²u(t, 0)‖ ≤ C (K δ)^(-1/2) ≤ c δ^(-1/2) / 2`. The difference of the two values is at least
`c δ^(-1/2) / 2`, over a time step `t - s ≤ K δ`.

## Main declarations

All declarations are in the namespace `TauCeti.Examples.ParabolicLipschitzDatum`.

* `exists_norm_iteratedFDeriv_two_heatCauchyPotential_le`: the bound `C t^(-1/2)` on `D²u`.
* `exists_norm_iteratedFDeriv_two_heatCauchyPotential_sub_le`: the parabolic seminorm of `D²u` on
  `t ≥ δ` is at most `C δ^(-(1 + α)/2)`.
* `exists_rpow_mul_norm_iteratedFDeriv_two_heatCauchyPotential_le`: the weighted bounds.
* `exists_mul_rpow_le_norm_iteratedFDeriv_two_heatCauchyPotential`: the lower bound
  `c δ^(-1/2)` in every window `[δ, L δ]`.
* `not_exists_norm_iteratedFDeriv_two_heatCauchyPotential_le_rpow`: the exponent `-1/2` cannot be
  improved.
* `exists_mul_rpow_mul_sqrt_rpow_le_norm_iteratedFDeriv_two_heatCauchyPotential_sub`: the lower
  bound `c δ^(-(1 + α)/2)` on the time-increment quotients of `D²u(·, 0)` in every window
  `[δ, L δ]`.
* `not_exists_norm_iteratedFDeriv_two_heatCauchyPotential_sub_le_rpow`: the exponent
  `-(1 + α)/2` cannot be improved.

## References

* A. Lunardi, *Analytic Semigroups and Optimal Regularity in Parabolic Problems*, Birkhäuser,
  1995, Chapter 3 (the heat semigroup on spaces of continuous functions, with the blow-up of its
  derivatives at `t = 0`) and Chapter 5 (Hölder estimates with weights in time near `t = 0`).
-/

public section

open MeasureTheory Filter Laplacian Module Real Set Topology
open scoped Convolution

namespace TauCeti.Examples.ParabolicLipschitzDatum

variable {E : Type*} [NormedAddCommGroup E]

private theorem lipschitzWith_min_norm_one : LipschitzWith 1 fun y : E ↦ min ‖y‖ 1 :=
  lipschitzWith_one_norm.min_const 1

private theorem norm_min_norm_one_le (y : E) : ‖min ‖y‖ 1‖ ≤ 1 := by
  rw [norm_of_nonneg (le_min (norm_nonneg y) zero_le_one)]
  exact min_le_right _ _

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **The size of `D²u`.** The second derivative of the heat flow of `min ‖x‖ 1` satisfies
`‖D²u(t, x)‖ ≤ C t^(-1/2)` for all `t > 0` and `x`. -/
theorem exists_norm_iteratedFDeriv_two_heatCauchyPotential_le :
    ∃ C ≥ 0, ∀ {t : ℝ}, 0 < t → ∀ x : E,
      ‖iteratedFDeriv ℝ 2 (heatCauchyPotential (fun y : E ↦ min ‖y‖ 1) t) x‖ ≤
        C * t ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨C, hC₀, hC⟩ := exists_norm_iteratedFDeriv_heatKernel_convolution_le_of_holderWith
    (E := E) (F := ℝ) two_ne_zero 1
  refine ⟨C, hC₀, fun ht x => ?_⟩
  rw [heatCauchyPotential_eq_convolution_fun _ ht]
  convert hC (ae_of_all _ norm_min_norm_one_le) lipschitzWith_min_norm_one.holderWith ht x
    using 2 <;> norm_num

/-- **The parabolic seminorm of `D²u`.** For `0 ≤ α ≤ 1`, the second derivative of the heat flow
of `min ‖x‖ 1` satisfies, for every `δ > 0`, all times `t, s ≥ δ` and all points `x, y`,
`‖D²u(t, x) - D²u(s, y)‖ ≤ C δ^(-(1 + α)/2) (‖x - y‖ + √|t - s|)^α`. -/
theorem exists_norm_iteratedFDeriv_two_heatCauchyPotential_sub_le {α : ℝ} (hα₀ : 0 ≤ α)
    (hα₁ : α ≤ 1) :
    ∃ C ≥ 0, ∀ {δ t s : ℝ}, 0 < δ → δ ≤ t → δ ≤ s → ∀ x y : E,
      ‖iteratedFDeriv ℝ 2 (heatCauchyPotential (fun y : E ↦ min ‖y‖ 1) t) x -
          iteratedFDeriv ℝ 2 (heatCauchyPotential (fun y : E ↦ min ‖y‖ 1) s) y‖ ≤
        C * δ ^ (-(1 + α) / 2) * (‖x - y‖ + √|t - s|) ^ α := by
  obtain ⟨C, hC₀, hC⟩ :=
    exists_norm_iteratedFDeriv_heatKernel_convolution_sub_le_mul_rpow_of_holderWith (E := E)
      (F := ℝ) two_ne_zero (β := 1) (by norm_num) hα₀ hα₁
  refine ⟨C, hC₀, fun hδ ht hs x y => ?_⟩
  rw [heatCauchyPotential_eq_convolution_fun _ (hδ.trans_le ht),
    heatCauchyPotential_eq_convolution_fun _ (hδ.trans_le hs)]
  convert hC (ae_of_all _ norm_min_norm_one_le) lipschitzWith_min_norm_one.holderWith hδ ht hs x y
    using 3
  · simp
  · congr 1
    push_cast
    ring

/-- **The weighted quantities are bounded.** For `0 ≤ α ≤ 1` and every `T` there is `C` such that
for every `0 < δ ≤ T`, all times `t, s ≥ δ` and all points `x, y`, the second derivative of the
heat flow of `min ‖x‖ 1` satisfies `δ^(1 + α/2) ‖D²u(t, x)‖ ≤ C` and
`δ^(1 + α/2) ‖D²u(t, x) - D²u(s, y)‖ ≤ C (‖x - y‖ + √|t - s|)^α`. -/
theorem exists_rpow_mul_norm_iteratedFDeriv_two_heatCauchyPotential_le {α : ℝ} (hα₀ : 0 ≤ α)
    (hα₁ : α ≤ 1) {T : ℝ} :
    ∃ C, ∀ {δ t s : ℝ}, 0 < δ → δ ≤ T → δ ≤ t → δ ≤ s → ∀ x y : E,
      δ ^ (1 + α / 2) *
          ‖iteratedFDeriv ℝ 2 (heatCauchyPotential (fun y : E ↦ min ‖y‖ 1) t) x‖ ≤ C ∧
        δ ^ (1 + α / 2) *
            ‖iteratedFDeriv ℝ 2 (heatCauchyPotential (fun y : E ↦ min ‖y‖ 1) t) x -
              iteratedFDeriv ℝ 2 (heatCauchyPotential (fun y : E ↦ min ‖y‖ 1) s) y‖ ≤
          C * (‖x - y‖ + √|t - s|) ^ α := by
  obtain ⟨C₁, hC₁, hsup⟩ := exists_norm_iteratedFDeriv_two_heatCauchyPotential_le (E := E)
  obtain ⟨C₂, hC₂, hsem⟩ := exists_norm_iteratedFDeriv_two_heatCauchyPotential_sub_le (E := E)
    hα₀ hα₁
  refine ⟨C₁ * T ^ ((1 + α) / 2) + C₂ * T ^ (1 / 2 : ℝ), fun {δ t s} hδ hδT ht hs x y => ?_⟩
  have hT : 0 < T := hδ.trans_le hδT
  refine ⟨?_, ?_⟩
  · have hδt : t ^ (-(1 / 2 : ℝ)) ≤ δ ^ (-(1 / 2 : ℝ)) :=
      rpow_le_rpow_of_nonpos hδ ht (by norm_num)
    have hw : δ ^ (1 + α / 2) * δ ^ (-(1 / 2 : ℝ)) = δ ^ ((1 + α) / 2) := by
      rw [← rpow_add hδ]
      ring_nf
    calc δ ^ (1 + α / 2) * ‖iteratedFDeriv ℝ 2 _ x‖
        ≤ δ ^ (1 + α / 2) * (C₁ * δ ^ (-(1 / 2 : ℝ))) := by
          gcongr
          exact (hsup (hδ.trans_le ht) x).trans (by gcongr)
      _ = C₁ * δ ^ ((1 + α) / 2) := by rw [← hw]; ring
      _ ≤ C₁ * T ^ ((1 + α) / 2) := by gcongr
      _ ≤ C₁ * T ^ ((1 + α) / 2) + C₂ * T ^ (1 / 2 : ℝ) := by
          have : 0 ≤ C₂ * T ^ (1 / 2 : ℝ) := by positivity
          linarith
  · have hw : δ ^ (1 + α / 2) * δ ^ (-(1 + α) / 2) = δ ^ (1 / 2 : ℝ) := by
      rw [← rpow_add hδ]
      ring_nf
    calc δ ^ (1 + α / 2) * ‖iteratedFDeriv ℝ 2 _ x - iteratedFDeriv ℝ 2 _ y‖
        ≤ δ ^ (1 + α / 2) * (C₂ * δ ^ (-(1 + α) / 2) * (‖x - y‖ + √|t - s|) ^ α) := by
          gcongr
          exact hsem hδ ht hs x y
      _ = C₂ * δ ^ (1 / 2 : ℝ) * (‖x - y‖ + √|t - s|) ^ α := by rw [← hw]; ring
      _ ≤ C₂ * T ^ (1 / 2 : ℝ) * (‖x - y‖ + √|t - s|) ^ α := by gcongr
      _ ≤ (C₁ * T ^ ((1 + α) / 2) + C₂ * T ^ (1 / 2 : ℝ)) * (‖x - y‖ + √|t - s|) ^ α := by
          have : 0 ≤ C₁ * T ^ ((1 + α) / 2) := by positivity
          gcongr
          linarith

/-! ### The lower bound -/

private theorem integrable_heatKernel_one_mul_min_norm_one :
    Integrable fun y : E ↦ heatKernel 1 y * min ‖y‖ 1 :=
  (integrable_heatKernel one_pos).mul_bdd lipschitzWith_min_norm_one.continuous.aestronglyMeasurable
    (ae_of_all _ norm_min_norm_one_le)

/-- In dimension at least one, `∫ K_1(y) min ‖y‖ 1 dy > 0`. -/
private theorem integral_heatKernel_one_mul_min_norm_one_pos [Nontrivial E] :
    0 < ∫ y : E, heatKernel 1 y * min ‖y‖ 1 := by
  refine (integral_pos_iff_support_of_nonneg (fun y => ?_)
    integrable_heatKernel_one_mul_min_norm_one).2 ?_
  · exact mul_nonneg (heatKernel_pos one_pos y).le (le_min (norm_nonneg _) zero_le_one)
  · have hsupp : ({0}ᶜ : Set E) ⊆ Function.support fun y : E ↦ heatKernel 1 y * min ‖y‖ 1 :=
      fun y hy => (mul_pos (heatKernel_pos one_pos y)
        (lt_min (norm_pos_iff.2 hy) one_pos)).ne'
    obtain ⟨y, hy⟩ := exists_ne (0 : E)
    exact (isOpen_compl_singleton.measure_pos volume ⟨y, hy⟩).trans_le (measure_mono hsupp)

/-- For `√t ≤ 1`, `u(t, 0) ≥ √t ∫ K_1(y) min ‖y‖ 1 dy`. -/
private theorem sqrt_mul_le_heatCauchyPotential_min_norm_one {t : ℝ} (ht : √t ≤ 1) :
    √t * ∫ y : E, heatKernel 1 y * min ‖y‖ 1 ≤
      heatCauchyPotential (fun y : E ↦ min ‖y‖ 1) t 0 := by
  rw [heatCauchyPotential_def, ← integral_const_mul]
  refine integral_mono (integrable_heatKernel_one_mul_min_norm_one.const_mul _)
    (integrable_heatKernel_one_smul_sub_smul_of_norm_le lipschitzWith_min_norm_one.continuous
      norm_min_norm_one_le 0 √t) fun y => ?_
  simp only [smul_eq_mul, zero_sub, norm_neg, norm_smul, norm_of_nonneg (sqrt_nonneg t)]
  have hK := (heatKernel_pos (E := E) one_pos y).le
  have h : √t * min ‖y‖ 1 ≤ min (√t * ‖y‖) 1 := by
    rw [mul_min_of_nonneg _ _ (sqrt_nonneg t), mul_one]
    exact min_le_min_left _ ht
  nlinarith

/-- For `t ≥ 0`, `u(t, 0) ≤ √t ∫ ‖y‖ K_1(y) dy`. -/
private theorem heatCauchyPotential_min_norm_one_le {t : ℝ} (ht : 0 ≤ t) :
    heatCauchyPotential (fun y : E ↦ min ‖y‖ 1) t 0 ≤ heatKernelMoment E 1 * √t := by
  have h := abs_heatCauchyPotential_min_norm_one_sub_le (E := E) ht 0
  rw [norm_zero, min_eq_left zero_le_one, sub_zero] at h
  exact (le_abs_self _).trans h

/-- The mean value step: for `λ > 1` with `λ √δ ≤ 1`, some time `s ∈ (δ, λ² δ)` has
`Δu(s, 0) ≥ (λ m₁ - M₁) √δ / ((λ² - 1) δ)`, where `m₁ = ∫ K_1(y) min ‖y‖ 1 dy` and
`M₁ = ∫ ‖y‖ K_1(y) dy`. -/
private theorem exists_mem_Ioo_le_laplacian_heatKernel_convolution_min_norm_one {lam δ : ℝ}
    (hlam : 1 < lam) (hδ : 0 < δ) (hlamδ : lam * √δ ≤ 1) :
    ∃ s ∈ Ioo δ (lam ^ 2 * δ),
      (lam * (∫ y : E, heatKernel 1 y * min ‖y‖ 1) - heatKernelMoment E 1) * √δ /
          ((lam ^ 2 - 1) * δ) ≤ Δ (heatKernel s ⋆ fun y : E ↦ min ‖y‖ 1) 0 := by
  set g : E → ℝ := fun y ↦ min ‖y‖ 1
  have hlam2 : 0 < lam ^ 2 - 1 := by nlinarith
  have hlt : δ < lam ^ 2 * δ := by nlinarith
  have hderiv : ∀ s ∈ Icc δ (lam ^ 2 * δ),
      HasDerivAt (fun s => (heatKernel s ⋆ g) 0) (Δ (heatKernel s ⋆ g) 0) s := fun s hs =>
    hasDerivAt_heatKernel_convolution (hδ.trans_le hs.1) (ae_of_all _ norm_min_norm_one_le) 0
  obtain ⟨s, hs, hslope⟩ := exists_hasDerivAt_eq_slope (fun s => (heatKernel s ⋆ g) 0)
    (fun s => Δ (heatKernel s ⋆ g) 0) hlt
    (fun s hs => (hderiv s hs).continuousAt.continuousWithinAt)
    (fun s hs => hderiv s (Ioo_subset_Icc_self hs))
  refine ⟨s, hs, ?_⟩
  -- The values at the ends of the window.
  have hsqrt : √(lam ^ 2 * δ) = lam * √δ := by
    rw [sqrt_mul (sq_nonneg lam), sqrt_sq (by linarith)]
  have hup : (heatKernel δ ⋆ g) 0 ≤ heatKernelMoment E 1 * √δ := by
    rw [← heatCauchyPotential_eq_convolution _ hδ]
    exact heatCauchyPotential_min_norm_one_le hδ.le
  have hlow : lam * √δ * ∫ y : E, heatKernel 1 y * min ‖y‖ 1 ≤
      (heatKernel (lam ^ 2 * δ) ⋆ g) 0 := by
    rw [← heatCauchyPotential_eq_convolution _ (by positivity), ← hsqrt]
    exact sqrt_mul_le_heatCauchyPotential_min_norm_one (hsqrt ▸ hlamδ)
  rw [hslope, show lam ^ 2 * δ - δ = (lam ^ 2 - 1) * δ by ring]
  exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)

/-- **The order `t^(-1/2)` is attained.** In dimension at least one there are `L ≥ 1`, `c > 0`
and `δ₀ > 0` such that for every `0 < δ ≤ δ₀` some time `t ∈ [δ, L δ]` has
`c δ^(-1/2) ≤ ‖D²u(t, 0)‖` for the heat flow `u` of `min ‖x‖ 1`. -/
theorem exists_mul_rpow_le_norm_iteratedFDeriv_two_heatCauchyPotential [Nontrivial E] :
    ∃ L ≥ 1, ∃ c > 0, ∃ δ₀ > 0, ∀ {δ : ℝ}, 0 < δ → δ ≤ δ₀ →
      ∃ t ∈ Icc δ (L * δ), c * δ ^ (-(1 / 2 : ℝ)) ≤
        ‖iteratedFDeriv ℝ 2 (heatCauchyPotential (fun y : E ↦ min ‖y‖ 1) t) 0‖ := by
  set M₁ : ℝ := (heatKernelMoment E 1 : ℝ)
  set m₁ : ℝ := ∫ y : E, heatKernel 1 y * min ‖y‖ 1
  have hM₁ : 0 ≤ M₁ := (heatKernelMoment E 1).coe_nonneg
  have hm₁ : 0 < m₁ := integral_heatKernel_one_mul_min_norm_one_pos
  -- The window `[δ, λ² δ]`, with `λ m₁ - M₁ = 2 m₁`.
  set lam : ℝ := M₁ / m₁ + 2
  have hlam : 2 ≤ lam := le_add_of_nonneg_left (div_nonneg hM₁ hm₁.le)
  have hlam_m₁ : lam * m₁ - M₁ = 2 * m₁ := by
    simp only [lam]
    field_simp
    ring
  have hL : 0 < lam ^ 2 - 1 := by nlinarith
  set n : ℝ := (finrank ℝ E : ℝ)
  have hn : 0 < n := by simp only [n]; exact_mod_cast (finrank_pos (R := ℝ) (M := E))
  refine ⟨lam ^ 2, by nlinarith, 2 * m₁ / ((lam ^ 2 - 1) * n), by positivity, lam⁻¹ ^ 2,
    by positivity, fun {δ} hδ hδ₀ => ?_⟩
  have hlamδ : lam * √δ ≤ 1 := by
    have h₁ : √δ ≤ lam⁻¹ := by
      rw [← sqrt_sq (inv_nonneg.2 (by linarith : (0 : ℝ) ≤ lam))]
      exact sqrt_le_sqrt hδ₀
    calc lam * √δ ≤ lam * lam⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ (by linarith)
  obtain ⟨s, hs, hΔ⟩ :=
    exists_mem_Ioo_le_laplacian_heatKernel_convolution_min_norm_one (E := E) (by linarith) hδ
      hlamδ
  refine ⟨s, Ioo_subset_Icc_self hs, ?_⟩
  -- The slope is `2 m₁ / (λ² - 1) δ^(-1/2)`, and `|Δu(s, 0)| ≤ n ‖D²u(s, 0)‖`.
  have hslope : (lam * m₁ - M₁) * √δ / ((lam ^ 2 - 1) * δ) = 2 * m₁ / (lam ^ 2 - 1) * (√δ)⁻¹ := by
    rw [hlam_m₁, ← sqrt_div_self]
    field_simp
  have hnorm : |Δ (heatKernel s ⋆ fun y : E ↦ min ‖y‖ 1) 0| ≤
      n * ‖iteratedFDeriv ℝ 2 (heatKernel s ⋆ fun y : E ↦ min ‖y‖ 1) 0‖ := by
    simpa only [norm_eq_abs] using
      norm_laplacian_le_norm_iteratedFDeriv_two (heatKernel s ⋆ fun y : E ↦ min ‖y‖ 1) 0
  have hrpow : δ ^ (-(1 / 2 : ℝ)) = (√δ)⁻¹ := by rw [rpow_neg hδ.le, sqrt_eq_rpow]
  rw [heatCauchyPotential_eq_convolution_fun _ (hδ.trans hs.1)]
  calc 2 * m₁ / ((lam ^ 2 - 1) * n) * δ ^ (-(1 / 2 : ℝ))
      = 2 * m₁ / (lam ^ 2 - 1) * (√δ)⁻¹ / n := by rw [hrpow]; field_simp
    _ ≤ ‖iteratedFDeriv ℝ 2 (heatKernel s ⋆ fun y : E ↦ min ‖y‖ 1) 0‖ := by
        rw [div_le_iff₀' hn]
        exact (hslope ▸ hΔ).trans ((le_abs_self _).trans hnorm)

/-- **The exponent `-1/2` cannot be improved.** In dimension at least one, for `γ < 1/2` no bound
`‖D²u(t, 0)‖ ≤ C t^(-γ)` holds for all `0 < t ≤ 1`, where `u` is the heat flow of `min ‖x‖ 1`. -/
theorem not_exists_norm_iteratedFDeriv_two_heatCauchyPotential_le_rpow [Nontrivial E] {γ : ℝ}
    (hγ : γ < 1 / 2) :
    ¬∃ C, ∀ {t : ℝ}, 0 < t → t ≤ 1 →
      ‖iteratedFDeriv ℝ 2 (heatCauchyPotential (fun y : E ↦ min ‖y‖ 1) t) 0‖ ≤ C * t ^ (-γ) := by
  rintro ⟨C, hC⟩
  obtain ⟨L, hL, c, hc, δ₀, hδ₀, hlow⟩ :=
    exists_mul_rpow_le_norm_iteratedFDeriv_two_heatCauchyPotential (E := E)
  have hC₀ : 0 ≤ C := by
    simpa using (norm_nonneg (iteratedFDeriv ℝ 2
      (heatCauchyPotential (fun y : E ↦ min ‖y‖ 1) 1) 0)).trans (hC one_pos le_rfl)
  -- For small `δ`, `c δ^(-1/2) ≤ C max 1 (L^(-γ)) δ^(-γ)`, which forces `1/2 ≤ γ`.
  suffices ∀ δ ∈ Ioc 0 (min δ₀ L⁻¹), δ ^ (-(1 / 2 : ℝ)) ≤ C * max 1 (L ^ (-γ)) / c * δ ^ (-γ) by
    linarith [le_of_forall_mem_Ioc_rpow_le_mul_rpow
      (lt_min hδ₀ (inv_pos.2 (by linarith : (0 : ℝ) < L))) this]
  rintro δ ⟨hδ, hδ₁⟩
  rw [div_mul_eq_mul_div, le_div_iff₀ hc, mul_comm _ c]
  obtain ⟨t, ht, hct⟩ := hlow hδ (hδ₁.trans (min_le_left _ _))
  have hδL : L * δ ≤ 1 := by
    have := hδ₁.trans (min_le_right _ _)
    calc L * δ ≤ L * L⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ (by linarith)
  have ht₀ : 0 < t := hδ.trans_le ht.1
  -- `t^(-γ) ≤ max 1 (L^(-γ)) δ^(-γ)` on the window `[δ, L δ]`.
  have htγ : t ^ (-γ) ≤ max 1 (L ^ (-γ)) * δ ^ (-γ) := by
    rcases le_or_gt 0 (-γ) with hγ₀ | hγ₀
    · calc t ^ (-γ) ≤ (L * δ) ^ (-γ) := rpow_le_rpow ht₀.le ht.2 hγ₀
        _ = L ^ (-γ) * δ ^ (-γ) := mul_rpow (by linarith) hδ.le
        _ ≤ max 1 (L ^ (-γ)) * δ ^ (-γ) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (rpow_nonneg hδ.le _)
    · calc t ^ (-γ) ≤ δ ^ (-γ) := rpow_le_rpow_of_nonpos hδ ht.1 hγ₀.le
        _ ≤ max 1 (L ^ (-γ)) * δ ^ (-γ) :=
          le_mul_of_one_le_left (rpow_nonneg hδ.le _) (le_max_left _ _)
  calc c * δ ^ (-(1 / 2 : ℝ)) ≤ _ := hct
    _ ≤ C * t ^ (-γ) := hC ht₀ (ht.2.trans hδL)
    _ ≤ C * (max 1 (L ^ (-γ)) * δ ^ (-γ)) := by gcongr
    _ = C * max 1 (L ^ (-γ)) * δ ^ (-γ) := by ring

/-! ### The lower bound on time increments of `D²u` -/

/-- **The order `δ^(-(1 + α)/2)` is attained by time increments.** In dimension at least
one, for `α ≥ 0` there are `L ≥ 1`, `c > 0` and `δ₀ > 0` such that for every `0 < δ ≤ δ₀` some
times `s < t` in `[δ, L δ]` have `c δ^(-(1 + α)/2) √(t - s)^α ≤ ‖D²u(t, 0) - D²u(s, 0)‖` for the
heat flow `u` of `min ‖x‖ 1`. For `α ≤ 1` this matches the upper bound
`exists_norm_iteratedFDeriv_two_heatCauchyPotential_sub_le`. This refines, in the time direction,
the lower bound on the parabolic seminorm from spatial increments,
`TauCeti.exists_le_nnHolderNorm_spatialSecondFDerivL_heatCauchyPotential_min_norm_one`. -/
theorem exists_mul_rpow_mul_sqrt_rpow_le_norm_iteratedFDeriv_two_heatCauchyPotential_sub
    [Nontrivial E] {α : ℝ} (hα₀ : 0 ≤ α) :
    ∃ L ≥ 1, ∃ c > 0, ∃ δ₀ > 0, ∀ {δ : ℝ}, 0 < δ → δ ≤ δ₀ →
      ∃ s ∈ Icc δ (L * δ), ∃ t ∈ Icc δ (L * δ), s < t ∧
        c * δ ^ (-(1 + α) / 2) * √(t - s) ^ α ≤
          ‖iteratedFDeriv ℝ 2 (heatCauchyPotential (fun y : E ↦ min ‖y‖ 1) t) 0 -
            iteratedFDeriv ℝ 2 (heatCauchyPotential (fun y : E ↦ min ‖y‖ 1) s) 0‖ := by
  obtain ⟨C, hC₀, hup⟩ := exists_norm_iteratedFDeriv_two_heatCauchyPotential_le (E := E)
  obtain ⟨L₀, hL₀, c₀, hc₀, δ₀, hδ₀, hlow⟩ :=
    exists_mul_rpow_le_norm_iteratedFDeriv_two_heatCauchyPotential (E := E)
  -- The later time is `K δ`, late enough that `‖D²u(K δ, 0)‖ ≤ c₀ δ^(-1/2) / 2`.
  set K : ℝ := max (2 * L₀) ((2 * C / c₀) ^ 2)
  have hK₀ : 0 < K := (by linarith : (0 : ℝ) < 2 * L₀).trans_le (le_max_left _ _)
  have hCK : C * K ^ (-(1 / 2 : ℝ)) ≤ c₀ / 2 := by
    have hsq : 2 * C / c₀ ≤ √K := by
      rw [← sqrt_sq (by positivity : 0 ≤ 2 * C / c₀)]
      exact sqrt_le_sqrt (le_max_right _ _)
    rw [rpow_neg hK₀.le, ← sqrt_eq_rpow, ← div_eq_mul_inv, div_le_iff₀ (sqrt_pos.2 hK₀)]
    rw [div_le_iff₀ hc₀] at hsq
    linarith
  refine ⟨K, by linarith [le_max_left (2 * L₀) ((2 * C / c₀) ^ 2)], c₀ / 2 * K ^ (-(α / 2)),
    by positivity, δ₀, hδ₀, fun {δ} hδ hδδ₀ => ?_⟩
  obtain ⟨s, hs, hcs⟩ := hlow hδ hδδ₀
  have hsK : s < K * δ :=
    hs.2.trans_lt (by nlinarith [le_max_left (2 * L₀) ((2 * C / c₀) ^ 2)])
  refine ⟨s, ⟨hs.1, hsK.le⟩, K * δ, ⟨hs.1.trans hsK.le, le_rfl⟩, hsK, ?_⟩
  -- The value at `K δ` is at most half the value at `s`.
  have hKδ : ‖iteratedFDeriv ℝ 2 (heatCauchyPotential (fun y : E ↦ min ‖y‖ 1) (K * δ)) 0‖ ≤
      c₀ / 2 * δ ^ (-(1 / 2 : ℝ)) :=
    calc _ ≤ C * (K * δ) ^ (-(1 / 2 : ℝ)) := hup (by positivity) 0
      _ = C * K ^ (-(1 / 2 : ℝ)) * δ ^ (-(1 / 2 : ℝ)) := by
          rw [mul_rpow hK₀.le hδ.le, mul_assoc]
      _ ≤ c₀ / 2 * δ ^ (-(1 / 2 : ℝ)) := by gcongr
  -- The time step is at most `K δ`, so `√(K δ - s)^α ≤ K^(α/2) δ^(α/2)`.
  have hstep : √(K * δ - s) ^ α ≤ K ^ (α / 2) * δ ^ (α / 2) := by
    rw [← mul_rpow hK₀.le hδ.le, sqrt_eq_rpow, ← rpow_mul (by linarith [hδ.trans_le hs.1]),
      one_div_mul_eq_div]
    exact rpow_le_rpow (by linarith) (by linarith [hδ.trans_le hs.1]) (by positivity)
  have hexp : K ^ (-(α / 2)) * δ ^ (-(1 + α) / 2) * (K ^ (α / 2) * δ ^ (α / 2)) =
      δ ^ (-(1 / 2 : ℝ)) := by
    rw [mul_mul_mul_comm, ← rpow_add hK₀, ← rpow_add hδ, neg_add_cancel, rpow_zero, one_mul]
    ring_nf
  calc c₀ / 2 * K ^ (-(α / 2)) * δ ^ (-(1 + α) / 2) * √(K * δ - s) ^ α
      ≤ c₀ / 2 * K ^ (-(α / 2)) * δ ^ (-(1 + α) / 2) * (K ^ (α / 2) * δ ^ (α / 2)) := by
        gcongr
    _ = c₀ * δ ^ (-(1 / 2 : ℝ)) - c₀ / 2 * δ ^ (-(1 / 2 : ℝ)) := by
        rw [mul_assoc (c₀ / 2), mul_assoc (c₀ / 2), hexp]
        ring
    _ ≤ ‖iteratedFDeriv ℝ 2 (heatCauchyPotential (fun y : E ↦ min ‖y‖ 1) s) 0‖ -
          ‖iteratedFDeriv ℝ 2 (heatCauchyPotential (fun y : E ↦ min ‖y‖ 1) (K * δ)) 0‖ := by
        gcongr
    _ ≤ _ := by
        rw [norm_sub_rev]
        exact norm_sub_norm_le _ _

/-- **The exponent `-(1 + α)/2` cannot be improved.** In dimension at least one, for `α ≥ 0` and
`γ < (1 + α)/2` no bound `‖D²u(t, 0) - D²u(s, 0)‖ ≤ C δ^(-γ) √|t - s|^α` holds for all
`0 < δ ≤ t, s ≤ 1`, where `u` is the heat flow of `min ‖x‖ 1`. -/
theorem not_exists_norm_iteratedFDeriv_two_heatCauchyPotential_sub_le_rpow [Nontrivial E]
    {α γ : ℝ} (hα₀ : 0 ≤ α) (hγ : γ < (1 + α) / 2) :
    ¬∃ C, ∀ {δ t s : ℝ}, 0 < δ → δ ≤ t → δ ≤ s → t ≤ 1 → s ≤ 1 →
      ‖iteratedFDeriv ℝ 2 (heatCauchyPotential (fun y : E ↦ min ‖y‖ 1) t) 0 -
          iteratedFDeriv ℝ 2 (heatCauchyPotential (fun y : E ↦ min ‖y‖ 1) s) 0‖ ≤
        C * δ ^ (-γ) * √|t - s| ^ α := by
  rintro ⟨C, hC⟩
  obtain ⟨L, hL, c, hc, δ₀, hδ₀, hlow⟩ :=
    exists_mul_rpow_mul_sqrt_rpow_le_norm_iteratedFDeriv_two_heatCauchyPotential_sub (E := E) hα₀
  -- For small `δ`, dividing the two bounds by `√(t - s)^α > 0` gives `c δ^(-(1+α)/2) ≤ C δ^(-γ)`,
  -- which forces `(1 + α)/2 ≤ γ`.
  suffices ∀ δ ∈ Ioc 0 (min δ₀ L⁻¹), δ ^ (-((1 + α) / 2)) ≤ C / c * δ ^ (-γ) by
    linarith [le_of_forall_mem_Ioc_rpow_le_mul_rpow
      (lt_min hδ₀ (inv_pos.2 (by linarith : (0 : ℝ) < L))) this]
  rintro δ ⟨hδ, hδ₁⟩
  obtain ⟨s, hs, t, ht, hst, hct⟩ := hlow hδ (hδ₁.trans (min_le_left _ _))
  have hδL : L * δ ≤ 1 := by
    have := hδ₁.trans (min_le_right _ _)
    calc L * δ ≤ L * L⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ (by linarith)
  have hpos : 0 < √(t - s) ^ α := rpow_pos_of_pos (sqrt_pos.2 (sub_pos.2 hst)) _
  rw [div_mul_eq_mul_div, le_div_iff₀ hc, mul_comm _ c, ← neg_div]
  refine le_of_mul_le_mul_right ?_ hpos
  calc c * δ ^ (-(1 + α) / 2) * √(t - s) ^ α ≤ _ := hct
    _ ≤ C * δ ^ (-γ) * √|t - s| ^ α :=
        hC hδ ht.1 hs.1 (ht.2.trans hδL) (hs.2.trans hδL)
    _ = C * δ ^ (-γ) * √(t - s) ^ α := by rw [abs_of_pos (sub_pos.2 hst)]

end TauCeti.Examples.ParabolicLipschitzDatum

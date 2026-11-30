/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Vortex.Energy
public import TauCeti.Analysis.PDE.Vortex.Garding
public import TauCeti.Analysis.PDE.Vortex.WeightedEstimate
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Analysis.Calculus.FDeriv.Norm
import TauCeti.Analysis.Calculus.FDeriv.Pi.Lp
import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral
import TauCeti.Analysis.PDE.Vortex.Flux.Basic
import TauCeti.Analysis.PDE.Vortex.ScalarEquation
import TauCeti.Analysis.Sobolev.Ladyzhenskaya
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.MeasureTheory.Integral.MeanInequalities

/-!
# The Gårding inequality at a plane vortex, uniformly over the moduli space

At a plane vortex `x`, the Weitzenböck formula for the gauge-fixed operator `L_x`
(`TauCeti.Vortex.integral_norm_sq_gaugeFixedOperator`) reads

`∫ |L_x y|² = ∫ (|∇b|² + |∇_a ψ|²) + ∫ V_x(y)`,

and the potential `V_x` is bounded below by `-1/8` plus a cross term
`Im ((b₁ + i b₂) conj ψ ∂_a α)` in the covariant derivative of the section. The Gårding inequality
`TauCeti.Vortex.exists_integral_gaugeFixedGradientDensity_add_mul_integral_norm_sq_le` bounds that
cross term pointwise, so its constants depend on the vortex through the supremum of `|d_a α|`. This
file removes that dependence: for every smooth vortex with the degree-`m` end framing and every
compactly supported `C²` variation `y`,

`∫ (|∇b|² + |∇_a ψ|²) ≤ 2 ∫ |L_x y|² + (1/4 + 2π m) ∫ |y|²`

(`TauCeti.Vortex.integral_gaugeFixedGradientDensity_le_of_tendsto_sectionValue_mul_inv_pow`), with
a constant depending only on the degree, over the whole noncompact moduli space, including
clusters of zeros that collide, separate or move off to infinity. The cross term is controlled in
`L²` rather than pointwise, by three facts.

* **Kinetic energy.** Integrating the covariant Bochner identity
  `Δ |α|² = 2 |d_a α|² - (1 - |α|²) |α|² / 4`
  (`TauCeti.Vortex.laplacian_normSq_of_equation_eq_zero`),
  whose Laplacian term integrates to zero
  (`TauCeti.integral_laplacian_eq_zero_of_integrable`), gives
  `∫ (|∇₁ α|² + |∇₂ α|²) = ∫ (1 - |α|²) |α|² / 8`
  (`TauCeti.Vortex.integral_norm_covariantDerivative_sq_add_eq`), at most `2π m` by the flux
  identity `∫ (1 - |α|²) = 16π m`
  (`TauCeti.Vortex.`
  `integral_norm_covariantDerivative_sq_add_le_of_tendsto_sectionValue_mul_inv_pow`).
* **Ladyzhenskaya's inequality with the covariant gradient.** The gradient of the smooth functions
  `√(|y|² + ε²)` is at most the covariant gradient of `y`, since the connection rotates the section
  components and does not change `|y|` (Kato's inequality). Ladyzhenskaya's inequality in the plane
  (`TauCeti.integral_norm_pow_four_le_of_finrank_eq_two`) then gives
  `∫ |y|⁴ ≤ (∫ |y|²) (∫ (|∇b|² + |∇_a ψ|²))`
  (`TauCeti.Vortex.integral_norm_pow_four_le_mul_integral_gaugeFixedGradientDensity`), with no
  bound on the connection coefficients.
* **Cauchy–Schwarz.** The cross term is at most `|y|² (|∇₁ α| + |∇₂ α|) / 2`, whose integral is at
  most `√(4π m)` times `‖y‖₄²`.

Multiplying the variation by a weight `w` with `|dw| ≤ |c| w` gives the weighted form
`∫ G(w y) ≤ 4 ∫ w² |L_x y|² + (4 c² + 1/4 + 2π m) ∫ w² |y|²`, where `G` is the covariant gradient
density (`TauCeti.Vortex.`
`integral_gaugeFixedGradientDensity_fun_smul_le_of_tendsto_sectionValue_mul_inv_pow`).
With the weight `exp (c Φ)` for the soft distance `Φ` to the zeros and the weighted estimate for
`L_x*` centred on the zeros
(`TauCeti.Vortex.exists_integral_exp_mul_infDist_sq_mul_norm_sq_gaugeFixedAdjoint_le_mul_integral`),
this gives the weighted covariant `H¹` estimate for the right inverse `L_x* (L_x L_x*)⁻¹` with
weights centred on the zeros, with a constant depending only on `m` and `c`
(`TauCeti.Vortex.`
`exists_integral_gaugeFixedGradientDensity_exp_mul_softMinDist_smul_gaugeFixedAdjoint_le`).
These are estimates for compactly supported classical test fields.

## Main results

All in the namespace `TauCeti.Vortex`:

* `integral_norm_covariantDerivative_sq_add_eq`: the kinetic energy of a vortex with `|α| → 1`.
* `integral_norm_covariantDerivative_sq_add_le_of_tendsto_sectionValue_mul_inv_pow`: it is at
  most `2π m` in degree `m`.
* `integral_norm_pow_four_le_mul_integral_gaugeFixedGradientDensity`: Ladyzhenskaya's inequality
  with the covariant gradient.
* `integral_gaugeFixedGradientDensity_le_of_tendsto_sectionValue_mul_inv_pow`: the Gårding
  inequality with a constant depending only on the degree.
* `integral_gaugeFixedGradientDensity_fun_smul_le_of_tendsto_sectionValue_mul_inv_pow`: its
  weighted form.
* `exists_integral_gaugeFixedGradientDensity_exp_mul_softMinDist_smul_gaugeFixedAdjoint_le`: the
  weighted covariant `H¹` estimate for `L_x*` centred on the zeros, uniformly over the moduli space.

## References

* O. A. Ladyzhenskaya, *The Mathematical Theory of Viscous Incompressible Flow*, Gordon and
  Breach, 1969, Chapter 1, Lemma 1.
* T. Kato, *Schrödinger operators with singular potentials*, Israel J. Math. 13 (1972), 135–148.
* A. Jaffe and C. H. Taubes, *Vortices and Monopoles*, Progress in Physics 2, Birkhäuser, 1980,
  Chapter III.
* C. H. Taubes, *Gr ⇒ SW: from pseudo-holomorphic curves to Seiberg–Witten solutions*,
  J. Differential Geom. 51 (1999), 203–334.
-/

public section

noncomputable section

namespace TauCeti.Vortex

open Complex MeasureTheory Filter Metric
open scoped ContDiff Laplacian Topology Real RealInnerProductSpace Gradient

variable {x y : ℂ → EuclideanSpace ℝ (Fin 4)}

/-! ### The kinetic energy of a vortex -/

/-- **The kinetic energy of a plane vortex.** For a `C²` vortex on the whole plane with
`|α| → 1` at infinity, `∫ (|∇₁ α|² + |∇₂ α|²) = ∫ (1 - |α|²) |α|² / 8`, where `∇ = d + a` is the
covariant derivative of the section `α`. -/
theorem integral_norm_covariantDerivative_sq_add_eq (hx : ContDiff ℝ 2 x)
    (hsol : ∀ z, equation x z = 0)
    (hlim : Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1)) :
    ∫ z, (‖covariantDerivative x z 1‖ ^ 2 + ‖covariantDerivative x z I‖ ^ 2) =
      ∫ z, (1 - 4 * (x z 2 ^ 2 + x z 3 ^ 2)) * (4 * (x z 2 ^ 2 + x z 3 ^ 2)) / 8 := by
  have hxi (i : Fin 4) : ContDiff ℝ 2 fun w ↦ x w i := (contDiff_piLp 2).1 hx i
  set s : ℂ → ℝ := fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)
  have hs : ContDiff ℝ 2 s := contDiff_normSq (hxi 2) (hxi 3)
  have hs1 (z : ℂ) : s z ≤ 1 := normSq_le_one_of_tendsto (hxi 2) (hxi 3) hsol hlim z
  have hsi : Integrable (fun z ↦ 1 - s z) :=
    integrable_one_sub_normSq volume (hxi 2) (hxi 3) hsol hlim
  have hK := integrable_covariantDerivative_norm_sq volume ((hxi 0).differentiable (by simp))
    ((hxi 1).differentiable (by simp)) (hxi 2) (hxi 3) hsol hlim
  -- The covariant Bochner identity `Δ s = 2 K - (1 - s) s / 4`.
  have hid (z : ℂ) := laplacian_normSq_of_equation_eq_zero
    (((hxi 0).differentiable (by simp)) z) (((hxi 1).differentiable (by simp)) z)
    (hxi 2).contDiffAt (hxi 3).contDiffAt (Eventually.of_forall hsol)
  have hprod : Integrable (fun z ↦ (1 - s z) * s z / 8) := by
    refine (hsi.div_const 8).mono' ((continuous_const.sub hs.continuous).mul
      hs.continuous |>.div_const 8 |>.aestronglyMeasurable) (ae_of_all _ fun z ↦ ?_)
    have h₀ : 0 ≤ s z := by positivity
    have h₁ := hs1 z
    rw [Real.norm_eq_abs, abs_of_nonneg (by nlinarith [h₀, h₁])]
    nlinarith [h₀, h₁]
  have hsub (z : ℂ) : Δ (fun w ↦ s w - 1) z = Δ s z := by
    rw [← Pi.sub_def, hs.contDiffAt.laplacian_sub contDiffAt_const,
      InnerProductSpace.laplacian_const, Pi.zero_apply, sub_zero]
  have hΔ : Integrable (Δ s) :=
    ((hK.const_mul 2).sub (hprod.const_mul 2)).congr (ae_of_all _ fun z ↦ by
      simp only [Pi.sub_apply, s] at hid ⊢
      rw [hid z]
      ring)
  -- The Laplacian integrates to zero.
  have h0 : ∫ z, Δ s z = 0 := by
    have := integral_laplacian_eq_zero_of_integrable (μ := volume) (hs.sub contDiff_const)
      (by simpa only [Pi.neg_def, neg_sub] using hsi.neg)
    simpa only [hsub] using this
  calc ∫ z, (‖covariantDerivative x z 1‖ ^ 2 + ‖covariantDerivative x z I‖ ^ 2)
      = ∫ z, (Δ s z / 2 + (1 - s z) * s z / 8) := by
        congr 1 with z
        simp only [s] at hid ⊢
        rw [hid z]
        ring
    _ = ∫ z, (1 - s z) * s z / 8 := by
        rw [integral_add (hΔ.div_const 2) hprod, integral_div, h0, zero_div, zero_add]

/-- **The kinetic energy of a framed plane vortex is at most `2π m`.** A `C²` vortex with the
degree-`m` end framing has `∫ (|∇₁ α|² + |∇₂ α|²) ≤ 2π m`, independently of the position of its
zeros. -/
theorem integral_norm_covariantDerivative_sq_add_le_of_tendsto_sectionValue_mul_inv_pow
    (hx : ContDiff ℝ 2 x) (hsol : ∀ z, equation x z = 0) {m : ℕ}
    (hframe : Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1)) :
    ∫ z, (‖covariantDerivative x z 1‖ ^ 2 + ‖covariantDerivative x z I‖ ^ 2) ≤ 2 * π * m := by
  have hxi (i : Fin 4) : ContDiff ℝ 2 fun w ↦ x w i := (contDiff_piLp 2).1 hx i
  have hlim := tendsto_normSq_of_tendsto_sectionValue_mul_inv_pow hframe
  set s : ℂ → ℝ := fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)
  have hsi : Integrable (fun z ↦ 1 - s z) :=
    integrable_one_sub_normSq volume (hxi 2) (hxi 3) hsol hlim
  rw [integral_norm_covariantDerivative_sq_add_eq hx hsol hlim]
  calc ∫ z, (1 - s z) * s z / 8
      ≤ ∫ z, (1 - s z) / 8 := by
        refine integral_mono_of_nonneg (ae_of_all _ fun z ↦ ?_) (hsi.div_const 8)
          (ae_of_all _ fun z ↦ ?_)
        · have := normSq_le_one_of_tendsto (hxi 2) (hxi 3) hsol hlim z
          have : 0 ≤ s z := by positivity
          dsimp only
          have : 0 ≤ 1 - s z := by linarith
          positivity
        · have := normSq_le_one_of_tendsto (hxi 2) (hxi 3) hsol hlim z
          have : 0 ≤ s z := by positivity
          dsimp only
          gcongr
          nlinarith
    _ = 2 * π * m := by
        rw [integral_div, integral_one_sub_normSq_eq_of_tendsto_sectionValue_mul_inv_pow
          (hxi 0) (hxi 1) (hxi 2) (hxi 3) hsol hframe]
        ring

/-! ### Ladyzhenskaya's inequality with the covariant gradient -/

/-- **Kato's inequality** for the regularized modulus `√(|y|² + ε²)` of a variation: its
gradient is at most the covariant gradient of `y`, since the connection of `x` rotates the
section components `(p, q)` and does not change `|y|`. -/
private theorem norm_fderiv_sqrt_sq_le_gaugeFixedGradientDensity (x : ℂ → EuclideanSpace ℝ (Fin 4))
    {z : ℂ} (hy : DifferentiableAt ℝ y z) {ε : ℝ} (hε : 0 < ε) :
    ‖fderiv ℝ (fun w ↦ √(‖y w‖ ^ 2 + ε ^ 2) - ε) z‖ ^ 2 ≤ gaugeFixedGradientDensity x y z := by
  set N : ℝ := ‖y z‖ ^ 2 + ε ^ 2
  have hN : 0 < N := by positivity
  have hd : HasFDerivAt (fun w ↦ √(‖y w‖ ^ 2 + ε ^ 2) - ε)
      ((1 / (2 * √N)) • (2 • (innerSL ℝ (y z)).comp (fderiv ℝ y z))) z :=
    ((hy.hasFDerivAt.norm_sq.add_const (ε ^ 2)).sqrt hN.ne').sub_const ε
  have happ (v : ℂ) : fderiv ℝ (fun w ↦ √(‖y w‖ ^ 2 + ε ^ 2) - ε) z v =
      (∑ i, y z i * fderiv ℝ (fun w ↦ y w i) z v) / √N := by
    rw [hd.fderiv]
    simp only [smul_apply, ContinuousLinearMap.comp_apply, coe_innerSL_apply,
      smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, fun i ↦ hy.fderiv_piLp_apply i v]
    field_simp
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hsq : √N ^ 2 = N := Real.sq_sqrt hN.le
  have hny : ‖y z‖ ^ 2 = y z 0 ^ 2 + y z 1 ^ 2 + y z 2 ^ 2 + y z 3 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
  -- Along each direction the connection terms cancel in `⟪y, ∇y⟫`, and Cauchy–Schwarz applies.
  have hdir (v : ℂ) (A : ℝ) : (fderiv ℝ (fun w ↦ √(‖y w‖ ^ 2 + ε ^ 2) - ε) z v) ^ 2 ≤
      fderiv ℝ (fun w ↦ y w 0) z v ^ 2 + fderiv ℝ (fun w ↦ y w 1) z v ^ 2 +
        (fderiv ℝ (fun w ↦ y w 2) z v - A * y z 3) ^ 2 +
        (fderiv ℝ (fun w ↦ y w 3) z v + A * y z 2) ^ 2 := by
    rw [happ, div_pow, hsq, div_le_iff₀ hN, Fin.sum_univ_four]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ y z i)
      ![fderiv ℝ (fun w ↦ y w 0) z v, fderiv ℝ (fun w ↦ y w 1) z v,
        fderiv ℝ (fun w ↦ y w 2) z v - A * y z 3, fderiv ℝ (fun w ↦ y w 3) z v + A * y z 2]
    simp only [Fin.sum_univ_four, Matrix.cons_val] at hcs
    simp only [N, hny]
    nlinarith
  have h₁ := hdir 1 (x z 0)
  have hI := hdir I (x z 1)
  have hgrad : ‖fderiv ℝ (fun w ↦ √(‖y w‖ ^ 2 + ε ^ 2) - ε) z‖ =
      ‖∇ (fun w ↦ √(‖y w‖ ^ 2 + ε ^ 2) - ε) z‖ := by
    simp [gradient]
  rw [hgrad, norm_gradient_sq_eq_fderiv_one_sq_add_fderiv_I_sq, gaugeFixedGradientDensity_def]
  linarith

/-- The `ε`-regularized form of
`integral_norm_pow_four_le_mul_integral_gaugeFixedGradientDensity`, for the modulus
`√(|y|² + ε²) - ε`. -/
private theorem integral_sqrt_sq_sub_pow_four_le (hx : Continuous x) (hy : ContDiff ℝ 1 y)
    (hyc : HasCompactSupport y) {ε : ℝ} (hε : 0 < ε) :
    ∫ z, (√(‖y z‖ ^ 2 + ε ^ 2) - ε) ^ 4 ≤
      (∫ z, ‖y z‖ ^ 2) * ∫ z, gaugeFixedGradientDensity x y z := by
  set h : ℂ → ℝ := fun w ↦ √(‖y w‖ ^ 2 + ε ^ 2) - ε
  have hpos (w : ℂ) : ‖y w‖ ^ 2 + ε ^ 2 ≠ 0 := by positivity
  have hh : ContDiff ℝ 1 h := ((hy.norm_sq ℝ).add contDiff_const).sqrt hpos |>.sub contDiff_const
  have hhc : HasCompactSupport h := hyc.mono fun w hw hzero ↦ hw (by
    simp [h, hzero, Real.sqrt_sq hε.le])
  -- `0 ≤ h ≤ |y|`.
  have hh0 (w : ℂ) : 0 ≤ h w := by
    simp only [h, sub_nonneg]
    exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖y w‖])
  have hhy (w : ℂ) : h w ≤ ‖y w‖ := by
    simp only [h, sub_le_iff_le_add]
    exact Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [norm_nonneg (y w)]⟩
  have hL := integral_norm_pow_four_le_of_finrank_eq_two Complex.finrank_real_complex hhc hh
  have hy2 : Integrable (fun w ↦ ‖y w‖ ^ 2) :=
    Continuous.integrable_of_hasCompactSupport (f := fun w ↦ ‖y w‖ ^ 2)
      (hy.continuous.norm.pow 2) (hyc.comp_left (g := fun v ↦ ‖v‖ ^ 2) (by simp))
  have hh2 : ∫ w, ‖h w‖ ^ 2 ≤ ∫ w, ‖y w‖ ^ 2 :=
    integral_mono_of_nonneg (ae_of_all _ fun w ↦ sq_nonneg _) hy2 (ae_of_all _ fun w ↦ by
      dsimp only
      rw [Real.norm_eq_abs, sq_abs]
      exact pow_le_pow_left₀ (hh0 w) (hhy w) 2)
  have hG := integrable_gaugeFixedGradientDensity (μ := volume) hx hy hyc
  have hDh : ∫ w, ‖fderiv ℝ h w‖ ^ 2 ≤ ∫ w, gaugeFixedGradientDensity x y w :=
    integral_mono_of_nonneg (ae_of_all _ fun w ↦ sq_nonneg _) hG (ae_of_all _ fun w ↦
      norm_fderiv_sqrt_sq_le_gaugeFixedGradientDensity x (hy.differentiable one_ne_zero w) hε)
  have hA : 0 ≤ ∫ w, ‖h w‖ ^ 2 := integral_nonneg fun w ↦ sq_nonneg _
  have hB : 0 ≤ ∫ w, ‖fderiv ℝ h w‖ ^ 2 := integral_nonneg fun w ↦ sq_nonneg _
  calc ∫ w, h w ^ 4 = ∫ w, ‖h w‖ ^ 4 := by
        congr 1 with w
        rw [Real.norm_eq_abs, pow_abs, abs_of_nonneg (pow_nonneg (hh0 w) 4)]
    _ ≤ (∫ w, ‖h w‖ ^ 2) * ∫ w, ‖fderiv ℝ h w‖ ^ 2 := hL
    _ ≤ (∫ w, ‖y w‖ ^ 2) * ∫ w, gaugeFixedGradientDensity x y w :=
        mul_le_mul hh2 hDh hB (hA.trans hh2)

/-- **Ladyzhenskaya's inequality with the covariant gradient.** For a continuous field `x` and a
compactly supported `C¹` variation `y`, `∫ |y|⁴ ≤ (∫ |y|²) ∫ (|∇b|² + |∇_a ψ|²)`, where the right
factor is the covariant gradient density of `y` at `x` (`gaugeFixedGradientDensity`). No bound on
the connection coefficients of `x` is assumed. -/
theorem integral_norm_pow_four_le_mul_integral_gaugeFixedGradientDensity (hx : Continuous x)
    (hy : ContDiff ℝ 1 y) (hyc : HasCompactSupport y) :
    ∫ z, ‖y z‖ ^ 4 ≤ (∫ z, ‖y z‖ ^ 2) * ∫ z, gaugeFixedGradientDensity x y z := by
  -- Let `ε → 0` along `1 / (n + 1)`, by dominated convergence with the bound `|y|⁴`.
  set ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hε (n : ℕ) : 0 < ε n := by positivity
  have hε0 : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hy4 : Integrable (fun w ↦ ‖y w‖ ^ 4) :=
    Continuous.integrable_of_hasCompactSupport (f := fun w ↦ ‖y w‖ ^ 4)
      (hy.continuous.norm.pow 4) (hyc.comp_left (g := fun v ↦ ‖v‖ ^ 4) (by simp))
  have hlim : Tendsto (fun n ↦ ∫ w, (√(‖y w‖ ^ 2 + ε n ^ 2) - ε n) ^ 4) atTop
      (𝓝 (∫ w, ‖y w‖ ^ 4)) := by
    refine tendsto_integral_of_dominated_convergence (fun w ↦ ‖y w‖ ^ 4) (fun n ↦ ?_) hy4
      (fun n ↦ ae_of_all _ fun w ↦ ?_) (ae_of_all _ fun w ↦ ?_)
    · exact (((((hy.continuous.norm.pow 2).add continuous_const).sqrt).sub
        continuous_const).pow 4).aestronglyMeasurable
    · have h0 : 0 ≤ √(‖y w‖ ^ 2 + ε n ^ 2) - ε n :=
        sub_nonneg.2 (Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖y w‖]))
      have h1 : √(‖y w‖ ^ 2 + ε n ^ 2) - ε n ≤ ‖y w‖ := sub_le_iff_le_add.2
        (Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [norm_nonneg (y w), (hε n).le]⟩)
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg h0 4)]
      exact pow_le_pow_left₀ h0 h1 4
    · have hc : Continuous fun t : ℝ ↦ (√(‖y w‖ ^ 2 + t ^ 2) - t) ^ 4 := by fun_prop
      have := (hc.tendsto 0).comp hε0
      simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg (y w))] using this
  exact le_of_tendsto' hlim fun n ↦ integral_sqrt_sq_sub_pow_four_le hx hy hyc (hε n)

/-! ### The Gårding inequality uniformly over the moduli space -/

/-- At a point where the vortex equation holds, the potential of `L_x* L_x` is at least
`-(1 / 8 + (|∇₁ α| + |∇₂ α|) / 2) |v|²`. -/
private theorem neg_mul_norm_sq_le_gaugeFixedPotential {z : ℂ} (hsol : equation x z = 0)
    (v : EuclideanSpace ℝ (Fin 4)) :
    -(1 / 8 + (‖covariantDerivative x z 1‖ + ‖covariantDerivative x z I‖) / 2) * ‖v‖ ^ 2 ≤
      gaugeFixedPotential x z v := by
  have hcurv := curvature_eq_of_equation_eq_zero hsol
  rw [← curvature_apply] at hcurv
  have hv : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
  set P : ℝ := ‖(v 0 : ℂ) + v 1 * I‖
  set Q : ℝ := ‖(v 2 : ℂ) - v 3 * I‖
  have hP : P ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
    simp only [P, Complex.sq_norm, Complex.normSq_add_mul_I]
  have hQ : Q ^ 2 = v 2 ^ 2 + v 3 ^ 2 := by
    simp only [Q, Complex.sq_norm, Complex.normSq_apply]
    simp
    ring
  -- The cross term is at most `P Q (|∇₁ α| + |∇₂ α|)`.
  have hc : ‖covariantDerivative x z 1 - I * covariantDerivative x z I‖ ≤
      ‖covariantDerivative x z 1‖ + ‖covariantDerivative x z I‖ := by
    refine (norm_sub_le _ _).trans_eq ?_
    rw [norm_mul, Complex.norm_I, one_mul]
  have him : -(P * Q * (‖covariantDerivative x z 1‖ + ‖covariantDerivative x z I‖)) ≤
      (((v 0 : ℂ) + v 1 * I) * ((v 2 : ℂ) - v 3 * I) *
        (covariantDerivative x z 1 - I * covariantDerivative x z I)).im := by
    refine neg_le_of_abs_le ((Complex.abs_im_le_norm _).trans ?_)
    rw [norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left hc (by positivity)
  have hPQ : P * Q ≤ ‖v‖ ^ 2 / 2 := by nlinarith [sq_nonneg (P - Q)]
  have hs : 0 ≤ x z 2 ^ 2 + x z 3 ^ 2 := by positivity
  have hn : 0 ≤ ‖covariantDerivative x z 1‖ + ‖covariantDerivative x z I‖ := by positivity
  rw [gaugeFixedPotential_def, hcurv]
  nlinarith [mul_le_mul_of_nonneg_right hPQ hn, mul_nonneg hs (sq_nonneg ‖v‖),
    sq_nonneg (v 2), sq_nonneg (v 3), sq_nonneg (v 0), sq_nonneg (v 1)]

/-- The cross term of the potential in `L²`: at a `C²` vortex with the degree-`m` end framing,
every compactly supported `C²` variation `y` satisfies
`∫ (|∇₁ α| + |∇₂ α|) |y|² ≤ 2π m ∫ |y|² + (1 / 2) ∫ G(y)`, by Cauchy–Schwarz, the kinetic energy
bound and Ladyzhenskaya's inequality with the covariant gradient. -/
private theorem integral_mul_norm_sq_le_of_tendsto_sectionValue_mul_inv_pow
    (hx : ContDiff ℝ 2 x) (hsol : ∀ z, equation x z = 0) {m : ℕ}
    (hframe : Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1))
    (hy : ContDiff ℝ 2 y) (hyc : HasCompactSupport y) :
    ∫ z, (‖covariantDerivative x z 1‖ + ‖covariantDerivative x z I‖) * ‖y z‖ ^ 2 ≤
      2 * π * m * (∫ z, ‖y z‖ ^ 2) + (∫ z, gaugeFixedGradientDensity x y z) / 2 := by
  have hx₁ : ContDiff ℝ 1 x := hx.of_le (by norm_num)
  set k : ℂ → ℝ := fun z ↦ ‖covariantDerivative x z 1‖ + ‖covariantDerivative x z I‖
  have hkc : Continuous k :=
    (continuous_covariantDerivative hx₁ 1).norm.add (continuous_covariantDerivative hx₁ I).norm
  have hxi (i : Fin 4) : ContDiff ℝ 2 fun w ↦ x w i := (contDiff_piLp 2).1 hx i
  have hK := integrable_covariantDerivative_norm_sq volume ((hxi 0).differentiable (by simp))
    ((hxi 1).differentiable (by simp)) (hxi 2) (hxi 3) hsol
    (tendsto_normSq_of_tendsto_sectionValue_mul_inv_pow hframe)
  have hk2 (z : ℂ) : k z ^ 2 ≤ 2 * (‖covariantDerivative x z 1‖ ^ 2 +
      ‖covariantDerivative x z I‖ ^ 2) := by
    nlinarith [sq_nonneg (‖covariantDerivative x z 1‖ - ‖covariantDerivative x z I‖)]
  have hk2i : Integrable fun z ↦ k z ^ 2 :=
    (hK.const_mul 2).mono' (hkc.pow 2).aestronglyMeasurable (ae_of_all _ fun z ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hk2 z)
  -- `∫ k² ≤ 4π m` by the kinetic energy bound.
  have hk2int : ∫ z, k z ^ 2 ≤ 4 * π * m := by
    calc ∫ z, k z ^ 2 ≤ ∫ z, 2 * (‖covariantDerivative x z 1‖ ^ 2 +
          ‖covariantDerivative x z I‖ ^ 2) := integral_mono hk2i (hK.const_mul 2) hk2
      _ ≤ 2 * (2 * π * m) := by
          rw [integral_const_mul]
          gcongr
          exact integral_norm_covariantDerivative_sq_add_le_of_tendsto_sectionValue_mul_inv_pow hx
            hsol hframe
      _ = 4 * π * m := by ring
  set A := ∫ z, ‖y z‖ ^ 2
  set B := ∫ z, gaugeFixedGradientDensity x y z
  set J := ∫ z, k z * ‖y z‖ ^ 2
  have hB : 0 ≤ B := integral_nonneg fun z ↦ gaugeFixedGradientDensity_nonneg x y z
  -- `J² ≤ (∫ k²) (∫ |y|⁴) ≤ 4π m A B`, by Cauchy–Schwarz and Ladyzhenskaya.
  have hJ2 : J ^ 2 ≤ 4 * π * m * (A * B) := by
    have hcs := sq_integral_mul_le_integral_sq_mul_integral_sq
      ((memLp_two_iff_integrable_sq hkc.aestronglyMeasurable).2 hk2i)
      (Continuous.memLp_of_hasCompactSupport (f := fun z ↦ ‖y z‖ ^ 2)
        (hy.continuous.norm.pow 2) (hyc.comp_left (g := fun v ↦ ‖v‖ ^ 2) (by simp)))
    have h4 : ∫ z, (‖y z‖ ^ 2) ^ 2 ≤ A * B := by
      simpa only [← pow_mul] using integral_norm_pow_four_le_mul_integral_gaugeFixedGradientDensity
        hx.continuous (hy.of_le (by norm_num)) hyc
    exact hcs.trans (mul_le_mul hk2int h4 (integral_nonneg fun z ↦ by positivity)
      (by positivity))
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (hJ2.trans ?_)
  nlinarith [sq_nonneg (2 * π * m * A - B / 2)]

/-- **The Gårding inequality at a framed plane vortex, uniformly over the moduli space.** Every
`C²` vortex `x` with the degree-`m` end framing and every compactly supported `C²` variation `y`
satisfy

`∫ (|∇b|² + |∇_a ψ|²) ≤ 2 ∫ |L_x y|² + (1/4 + 2π m) ∫ |y|²`,

where the left side is the covariant gradient density of `y` (`gaugeFixedGradientDensity`). The
constant depends only on `m`, not on the vortex or on the position of its zeros. -/
theorem integral_gaugeFixedGradientDensity_le_of_tendsto_sectionValue_mul_inv_pow
    (hx : ContDiff ℝ 2 x) (hsol : ∀ z, equation x z = 0) {m : ℕ}
    (hframe : Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1))
    (hy : ContDiff ℝ 2 y) (hyc : HasCompactSupport y) :
    ∫ z, gaugeFixedGradientDensity x y z ≤
      2 * (∫ z, ‖gaugeFixedOperator x y z‖ ^ 2) + (1 / 4 + 2 * π * m) * ∫ z, ‖y z‖ ^ 2 := by
  have hx₁ : ContDiff ℝ 1 x := hx.of_le (by norm_num)
  set k : ℂ → ℝ := fun z ↦ ‖covariantDerivative x z 1‖ + ‖covariantDerivative x z I‖
  have hkc : Continuous k :=
    (continuous_covariantDerivative hx₁ 1).norm.add (continuous_covariantDerivative hx₁ I).norm
  have hy2 : Integrable fun z ↦ ‖y z‖ ^ 2 :=
    Continuous.integrable_of_hasCompactSupport (f := fun z ↦ ‖y z‖ ^ 2)
      (hy.continuous.norm.pow 2) (hyc.comp_left (g := fun v ↦ ‖v‖ ^ 2) (by simp))
  have hky : Integrable fun z ↦ k z * ‖y z‖ ^ 2 :=
    (hkc.mul (hy.continuous.norm.pow 2)).integrable_of_hasCompactSupport
      (hyc.mono fun z hz hzero ↦ hz (by simp [hzero]))
  set A := ∫ z, ‖y z‖ ^ 2
  set B := ∫ z, gaugeFixedGradientDensity x y z
  set J := ∫ z, k z * ‖y z‖ ^ 2
  have hB : 0 ≤ B := integral_nonneg fun z ↦ gaugeFixedGradientDensity_nonneg x y z
  have hJ : J ≤ 2 * π * m * A + B / 2 :=
    integral_mul_norm_sq_le_of_tendsto_sectionValue_mul_inv_pow hx hsol hframe hy hyc
  -- The Weitzenböck formula, with the potential at least `-(1 / 8 + k / 2) |y|²`.
  have hW : ∫ z, ‖gaugeFixedOperator x y z‖ ^ 2 = B + ∫ z, gaugeFixedPotential x z (y z) :=
    integral_norm_sq_gaugeFixedOperator (μ := volume) hx₁ hy hyc
  have hlow : -(A / 8) - J / 2 ≤ ∫ z, gaugeFixedPotential x z (y z) := by
    have hle : ∫ z, (-(1 / 8 + k z / 2) * ‖y z‖ ^ 2) ≤ ∫ z, gaugeFixedPotential x z (y z) :=
      integral_mono ((hy2.const_mul (-(1 / 8))).sub (hky.div_const 2) |>.congr
        (ae_of_all _ fun z ↦ by simp only [Pi.sub_apply]; ring))
        (integrable_gaugeFixedPotential (μ := volume) hx₁ hy.continuous hyc)
        fun z ↦ neg_mul_norm_sq_le_gaugeFixedPotential (hsol z) _
    have heq : ∫ z, (-(1 / 8 + k z / 2) * ‖y z‖ ^ 2) = -(A / 8) - J / 2 := by
      rw [show (fun z ↦ -(1 / 8 + k z / 2) * ‖y z‖ ^ 2) =
          fun z ↦ -(1 / 8) * ‖y z‖ ^ 2 - (k z * ‖y z‖ ^ 2) / 2 from funext fun z ↦ by ring,
        integral_sub (hy2.const_mul _) (hky.div_const 2), integral_const_mul, integral_div]
      ring
    linarith
  nlinarith

/-- **The weighted Gårding inequality at a framed plane vortex, uniformly over the moduli
space.** Let `x` be a `C²` vortex with the degree-`m` end framing and `w` a `C²` weight with
`|dw| ≤ |c| |w|`. Every compactly supported `C²` variation `y` satisfies

`∫ G(w y) ≤ 4 ∫ w² |L_x y|² + (4 c² + 1/4 + 2π m) ∫ w² |y|²`,

where `G` is the covariant gradient density (`gaugeFixedGradientDensity`). The constants depend
only on `m` and `c`. -/
theorem integral_gaugeFixedGradientDensity_fun_smul_le_of_tendsto_sectionValue_mul_inv_pow
    (hx : ContDiff ℝ 2 x) (hsol : ∀ z, equation x z = 0) {m : ℕ}
    (hframe : Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1))
    {w : ℂ → ℝ} {c : ℝ} (hw : ContDiff ℝ 2 w) (hdw : ∀ z, ‖fderiv ℝ w z‖ ^ 2 ≤ c ^ 2 * w z ^ 2)
    (hy : ContDiff ℝ 2 y) (hyc : HasCompactSupport y) :
    ∫ z, gaugeFixedGradientDensity x (fun t ↦ w t • y t) z ≤
      4 * (∫ z, w z ^ 2 * ‖gaugeFixedOperator x y z‖ ^ 2) +
        (4 * c ^ 2 + 1 / 4 + 2 * π * m) * ∫ z, w z ^ 2 * ‖y z‖ ^ 2 := by
  set v : ℂ → EuclideanSpace ℝ (Fin 4) := fun t ↦ w t • y t
  have hv : ContDiff ℝ 2 v := hw.smul hy
  have hvc : HasCompactSupport v := hyc.smul_left (f := w)
  have hx₁ : ContDiff ℝ 1 x := hx.of_le (by norm_num)
  have hG := integral_gaugeFixedGradientDensity_le_of_tendsto_sectionValue_mul_inv_pow hx hsol
    hframe hv hvc
  have hLy : Continuous (gaugeFixedOperator x y) :=
    continuous_gaugeFixedOperator hx₁.continuous (hy.of_le (by norm_num))
  have hLyc : HasCompactSupport (gaugeFixedOperator x y) := hasCompactSupport_gaugeFixedOperator hyc
  have hwy := hw.continuous.integrable_sq_mul_norm_sq_of_hasCompactSupport (μ := volume)
    hy.continuous hyc
  have hwL := hw.continuous.integrable_sq_mul_norm_sq_of_hasCompactSupport (μ := volume) hLy hLyc
  have hnv : ∫ z, ‖v z‖ ^ 2 = ∫ z, w z ^ 2 * ‖y z‖ ^ 2 := by
    congr 1 with z
    simp [v, norm_smul, mul_pow]
  -- Pointwise, `|L_x (w y)|² ≤ 2 w² |L_x y|² + 2 c² w² |y|²` by the Leibniz rule.
  have hL : ∫ z, ‖gaugeFixedOperator x v z‖ ^ 2 ≤
      2 * (∫ z, w z ^ 2 * ‖gaugeFixedOperator x y z‖ ^ 2) +
        2 * c ^ 2 * ∫ z, w z ^ 2 * ‖y z‖ ^ 2 := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hwL.const_mul _)
      (hwy.const_mul _)]
    refine integral_mono ((continuous_gaugeFixedOperator hx₁.continuous
      (hv.of_le (by norm_num))).integrable_norm_sq_of_hasCompactSupport
        (hasCompactSupport_gaugeFixedOperator hvc)) ((hwL.const_mul _).add (hwy.const_mul _))
      fun z ↦ ?_
    refine (norm_sq_gaugeFixedOperator_fun_smul_le x (hw.differentiable (by norm_num) z)
      (hy.differentiable (by norm_num) z)).trans ?_
    have := mul_le_mul_of_nonneg_right (hdw z) (sq_nonneg ‖y z‖)
    nlinarith
  have hI : 0 ≤ ∫ z, w z ^ 2 * ‖y z‖ ^ 2 := integral_nonneg fun z ↦ by positivity
  rw [hnv] at hG
  nlinarith

/-! ### The weighted `H¹` estimate for `L_x*` centred on the zeros -/

/-- **The weighted covariant `H¹` estimate for `L_x*` with weights centred on the zeros,
uniformly over the moduli space.** For every degree `m` and `|c| < 1/2` there is `K` such that
every smooth plane vortex `x` with the degree-`m` end framing and zero divisor `D`, and every
compactly supported `C³` field `η`, satisfy

`∫ G(exp(c Φ) L_x* η) ≤ K ∫ exp(2c d_D(z)) |L_x L_x* η|²`,

where `G` is the covariant gradient density (`gaugeFixedGradientDensity`), `Φ` is the soft
distance `softMinDist 1 D.toFinset` to the zeros, within `1 + log m` of the distance `d_D`, and
`d_D(z)` is the distance from `z` to the zeros. The constant depends only on `m` and `c`.

With `f = L_x L_x* η`, the field `L_x* η` is the value at `f` of the right inverse
`L_x* (L_x L_x*)⁻¹` of `L_x`. Together with
`exists_integral_exp_mul_infDist_sq_mul_norm_sq_gaugeFixedAdjoint_le_mul_integral`, this bounds that
output in the weighted covariant `H¹` norm by the weighted `L²` norm of its input, with weights
that follow the zeros: unlike the origin-centred
`exists_integral_gaugeFixedGradientDensity_exp_smul_gaugeFixedAdjoint_le`, it applies to clusters
of zeros that collide, separate or move off to infinity. -/
theorem exists_integral_gaugeFixedGradientDensity_exp_mul_softMinDist_smul_gaugeFixedAdjoint_le
    (m : ℕ) {c : ℝ} (hc : |c| < 1 / 2) :
    ∃ K > 0, ∀ (x : ℂ → EuclideanSpace ℝ (Fin 4)) (D : Multiset ℂ), ContDiff ℝ ∞ x →
      (∀ z, equation x z = 0) →
      Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue x) (fun z ↦ D.count z) →
      ∀ η : ℂ → EuclideanSpace ℝ (Fin 4), ContDiff ℝ 3 η → HasCompactSupport η →
      ∫ z, gaugeFixedGradientDensity x
          (fun t ↦ Real.exp (c * softMinDist 1 D.toFinset t) • gaugeFixedAdjoint x η t) z ≤
        K * ∫ z, Real.exp (c * Metric.infDist z (D.toFinset : Set ℂ)) ^ 2 *
          ‖gaugeFixedOperator x (gaugeFixedAdjoint x η) z‖ ^ 2 := by
  obtain ⟨K₂, hK₂, hA⟩ :=
    exists_integral_exp_mul_infDist_sq_mul_norm_sq_gaugeFixedAdjoint_le_mul_integral
      (μ := volume) m hc
  -- The squared weights `exp (c Φ)²` and `exp (c d_D)²` are within the factor `E` of each other.
  set E : ℝ := Real.exp (|c| * (1 + Real.log m)) ^ 2
  set C₀ : ℝ := 4 * c ^ 2 + 1 / 4 + 2 * π * m
  have hC₀ : 0 ≤ C₀ := by positivity
  refine ⟨4 * E + C₀ * E * K₂, by positivity, fun x D hx hsol hframe hD η hη hηc ↦ ?_⟩
  set W : ℂ → ℝ := fun z ↦ Real.exp (c * softMinDist 1 D.toFinset z)
  set wD : ℂ → ℝ := fun z ↦ Real.exp (c * Metric.infDist z (D.toFinset : Set ℂ))
  set u := gaugeFixedAdjoint x η
  have hx₂ : ContDiff ℝ 2 x := hx.of_le (by simp)
  have hx₁ : ContDiff ℝ 1 x := hx.of_le (by simp)
  have hu : ContDiff ℝ 2 u := contDiff_gaugeFixedAdjoint hx₂ (hη.of_le (by norm_num))
  have huc : HasCompactSupport u := hasCompactSupport_gaugeFixedAdjoint hηc
  have hW : ContDiff ℝ 2 W := (contDiff_const.mul (contDiff_softMinDist one_pos _)).exp
  have hwD : Continuous wD := (continuous_const.mul (Metric.continuous_infDist_pt _)).rexp
  have hcard : D.toFinset.card ≤ m :=
    (Multiset.toFinset_card_le D).trans (hD.card_eq_of_tendsto_mul_inv_pow hframe).le
  have hcmp := abs_softMinDist_sub_infDist_le zero_le_one hcard
  rw [Real.sqrt_one] at hcmp
  have hWw (z : ℂ) : W z ^ 2 ≤ E * wD z ^ 2 := sq_exp_mul_le_of_abs_sub_le (hcmp z)
  -- The weighted Gårding inequality for `W u`.
  have hG := integral_gaugeFixedGradientDensity_fun_smul_le_of_tendsto_sectionValue_mul_inv_pow
    hx₂ hsol hframe hW (norm_fderiv_exp_mul_softMinDist_sq_le one_pos _ c) hu huc
  have hLu : Continuous (gaugeFixedOperator x u) :=
    continuous_gaugeFixedOperator hx₁.continuous (hu.of_le (by norm_num))
  have hLuc : HasCompactSupport (gaugeFixedOperator x u) := hasCompactSupport_gaugeFixedOperator huc
  have h₁ : ∫ z, W z ^ 2 * ‖gaugeFixedOperator x u z‖ ^ 2 ≤
      E * ∫ z, wD z ^ 2 * ‖gaugeFixedOperator x u z‖ ^ 2 :=
    integral_mul_norm_sq_le_mul_of_le (fun z ↦ sq_nonneg _) hWw
      (hwD.integrable_sq_mul_norm_sq_of_hasCompactSupport hLu hLuc)
  have h₂ : ∫ z, W z ^ 2 * ‖u z‖ ^ 2 ≤ E * ∫ z, wD z ^ 2 * ‖u z‖ ^ 2 :=
    integral_mul_norm_sq_le_mul_of_le (fun z ↦ sq_nonneg _) hWw
      (hwD.integrable_sq_mul_norm_sq_of_hasCompactSupport hu.continuous huc)
  have h₃ := hA x D hx hsol hframe hD η (hη.of_le (by norm_num)) hηc
  set IG := ∫ z, wD z ^ 2 * ‖gaugeFixedOperator x u z‖ ^ 2
  have hE : 0 ≤ E := by positivity
  calc ∫ z, gaugeFixedGradientDensity x (fun t ↦ W t • u t) z
      ≤ 4 * (∫ z, W z ^ 2 * ‖gaugeFixedOperator x u z‖ ^ 2) +
          C₀ * ∫ z, W z ^ 2 * ‖u z‖ ^ 2 := hG
    _ ≤ 4 * (E * IG) + C₀ * (E * (K₂ * IG)) :=
        add_le_add (mul_le_mul_of_nonneg_left h₁ (by norm_num))
          (mul_le_mul_of_nonneg_left (h₂.trans (mul_le_mul_of_nonneg_left h₃ hE)) hC₀)
    _ = (4 * E + C₀ * E * K₂) * IG := by ring

end TauCeti.Vortex

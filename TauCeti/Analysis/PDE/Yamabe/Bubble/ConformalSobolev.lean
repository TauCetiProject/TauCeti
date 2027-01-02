/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Analysis.PDE.Yamabe.Bubble.Basic
public import TauCeti.Analysis.PDE.Yamabe.SphereConstant
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral
import TauCeti.Analysis.PDE.Yamabe.Bubble.Energy
import TauCeti.Analysis.PDE.Yamabe.Bubble.Homogeneous
import TauCeti.Analysis.PDE.Yamabe.SharpSobolev
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# The sharp Sobolev inequality for the conformal metric of a bubble

Let `E` be a finite-dimensional real inner product space of dimension `n > 2` with Lebesgue
measure, let `U = U_{t,b}` be the Yamabe bubble of scale `t > 0` centred at `b`
(`TauCeti.Yamabe.bubble`), and write `aₙ = 4 (n - 1) / (n - 2)`
(`TauCeti.Yamabe.conformalCoefficient`), `pₙ = 2 n / (n - 2)`
(`TauCeti.Yamabe.criticalExponent`) and `Y(Sⁿ)` for the Yamabe constant of the sphere
(`TauCeti.Yamabe.sphereYamabeConstant`). This file proves the sharp Sobolev inequality for the
conformally flat metric `U ^ (4 / (n - 2)) δ`, which is the round metric of the sphere read in a
stereographic chart (`TauCeti.Yamabe.inner_mfderiv_stereographic'_symm_smul_sub`):

`Y(Sⁿ) (∫ U ^ pₙ |f| ^ pₙ) ^ (2 / pₙ) ≤ ∫ (aₙ U² ‖df‖² + n (n - 1) U ^ pₙ f²)`

for every `C¹` function `f` with `∫ U² ‖df‖² < ∞`
(`TauCeti.Yamabe.sphereYamabeConstant_mul_rpow_le_integral_bubble`).

The inequality is the sharp Euclidean Sobolev inequality applied to `U f`. For compactly supported
`f`, Green's identity and the bubble equation `aₙ (-ΔU) = n (n - 1) U ^ (pₙ - 1)`
(`TauCeti.Yamabe.conformalCoefficient_mul_neg_laplacian_bubble`) give the ground-state identity

`aₙ ∫ ‖d(U f)‖² = ∫ (aₙ U² ‖df‖² + n (n - 1) U ^ pₙ f²)`

(`TauCeti.Yamabe.conformalCoefficient_mul_integral_norm_fderiv_bubble_mul_sq`), a case of
`TauCeti.integral_norm_gradient_fun_mul_sq`. A bounded `f` is multiplied by compactly
supported cutoffs `χ_k → 1` with `U ‖dχ_k‖ ≤ C ‖dU‖` uniformly in `k`
(`TauCeti.Yamabe.exists_seq_cutoff_bubble_mul_norm_fderiv_le`), so dominated convergence passes to
the limit `k → ∞`. An unbounded `f` is replaced by its truncations `ε⁻¹ arctan (ε f)`, whose
conformal energies are at most that of `f`.

## References

* J. M. Lee and T. H. Parker, *The Yamabe problem*, Bull. Amer. Math. Soc. 17 (1987), 37–91,
  Theorem 3.3.
* T. Aubin, *Problèmes isopérimétriques et espaces de Sobolev*, J. Differential Geom. 11 (1976).
-/

public section

noncomputable section

open Filter MeasureTheory Module Set
open scoped ContDiff Gradient Laplacian InnerProductSpace Topology

namespace TauCeti.Yamabe

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### Products with cutoffs adapted to a bubble -/

/-- The product of a bounded `C¹` function `f` with a cutoff `χ` such that `U ‖dχ‖ ≤ C ‖dU‖` has
derivative, measured against the bubble, controlled by the derivatives of `f` and of the bubble. -/
private theorem bubble_mul_norm_fderiv_cutoff_mul_le {t C K : ℝ} (ht : 0 < t) {b : E} {χ : E → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχ01 : ∀ x, χ x ∈ Icc 0 1)
    (hC : ∀ x, bubble t b x * ‖fderiv ℝ χ x‖ ≤ C * ‖fderiv ℝ (bubble t b) x‖) {f : E → ℝ}
    (hf : ContDiff ℝ 1 f) (hK : ∀ x, |f x| ≤ K) (x : E) :
    bubble t b x * ‖fderiv ℝ (fun y ↦ χ y * f y) x‖ ≤
      bubble t b x * ‖fderiv ℝ f x‖ + K * (C * ‖fderiv ℝ (bubble t b) x‖) := by
  have hU := bubble_pos ht b x
  rw [fderiv_fun_mul (hχ.differentiable (by simp) x) (hf.differentiable one_ne_zero x)]
  calc bubble t b x * ‖χ x • fderiv ℝ f x + f x • fderiv ℝ χ x‖
      ≤ bubble t b x * (‖fderiv ℝ f x‖ + K * ‖fderiv ℝ χ x‖) := by
        refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ?_ ?_)) hU.le
        · rw [norm_smul, Real.norm_of_nonneg (hχ01 x).1]
          exact mul_le_of_le_one_left (norm_nonneg _) (hχ01 x).2
        · rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hK x) (norm_nonneg _)
    _ = bubble t b x * ‖fderiv ℝ f x‖ + K * (bubble t b x * ‖fderiv ℝ χ x‖) := by ring
    _ ≤ _ := add_le_add_right
          (mul_le_mul_of_nonneg_left (hC x) ((abs_nonneg _).trans (hK x))) _

/-- The conformal energy of the product of a bounded `C¹` function with a cutoff `χ` such that
`U ‖dχ‖ ≤ C ‖dU‖` is dominated by a function depending on `χ` only through `C`. -/
private theorem energy_cutoff_mul_le (hn : 2 < finrank ℝ E) {t C K : ℝ} (ht : 0 < t) {b : E}
    {χ : E → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχ01 : ∀ x, χ x ∈ Icc 0 1)
    (hC : ∀ x, bubble t b x * ‖fderiv ℝ χ x‖ ≤ C * ‖fderiv ℝ (bubble t b) x‖) {f : E → ℝ}
    (hf : ContDiff ℝ 1 f) (hK : ∀ x, |f x| ≤ K) (x : E) :
    conformalCoefficient (finrank ℝ E) * bubble t b x ^ 2 *
        ‖fderiv ℝ (fun y ↦ χ y * f y) x‖ ^ 2 +
      finrank ℝ E * (finrank ℝ E - 1) * bubble t b x ^ criticalExponent (finrank ℝ E) *
        (χ x * f x) ^ 2 ≤
    conformalCoefficient (finrank ℝ E) * (2 * (bubble t b x ^ 2 * ‖fderiv ℝ f x‖ ^ 2) +
        2 * (K * C) ^ 2 * ‖fderiv ℝ (bubble t b) x‖ ^ 2) +
      finrank ℝ E * (finrank ℝ E - 1) * K ^ 2 * bubble t b x ^ criticalExponent (finrank ℝ E) := by
  have hU0 := (bubble_pos ht b x).le
  have hc : (0 : ℝ) ≤ finrank ℝ E * (finrank ℝ E - 1) := by
    have : (1 : ℝ) ≤ finrank ℝ E := by exact_mod_cast (by omega : 1 ≤ finrank ℝ E)
    nlinarith
  have hd := bubble_mul_norm_fderiv_cutoff_mul_le ht hχ hχ01 hC hf hK x
  have hg2 : (χ x * f x) ^ 2 ≤ K ^ 2 := by
    rw [← sq_abs, abs_mul, abs_of_nonneg (hχ01 x).1]
    exact pow_le_pow_left₀ (mul_nonneg (hχ01 x).1 (abs_nonneg _))
      ((mul_le_of_le_one_left (abs_nonneg _) (hχ01 x).2).trans (hK x)) 2
  rw [mul_assoc (conformalCoefficient _)]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (conformalCoefficient_nonneg _)) ?_
  · calc bubble t b x ^ 2 * ‖fderiv ℝ (fun y ↦ χ y * f y) x‖ ^ 2
        = (bubble t b x * ‖fderiv ℝ (fun y ↦ χ y * f y) x‖) ^ 2 := by ring
      _ ≤ (bubble t b x * ‖fderiv ℝ f x‖ + K * (C * ‖fderiv ℝ (bubble t b) x‖)) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hU0 (norm_nonneg _)) hd 2
      _ ≤ _ := by
        nlinarith [sq_nonneg (bubble t b x * ‖fderiv ℝ f x‖ -
          K * (C * ‖fderiv ℝ (bubble t b) x‖))]
  · rw [mul_assoc _ (K ^ 2), mul_comm (K ^ 2), ← mul_assoc]
    exact mul_le_mul_of_nonneg_left hg2 (mul_nonneg hc (Real.rpow_nonneg hU0 _))

/-! ### Bounded truncations -/

/-- The smooth truncation `s ↦ ε⁻¹ arctan (ε s)` of the identity of `ℝ`. -/
private def truncation (ε s : ℝ) : ℝ := ε⁻¹ * Real.arctan (ε * s)

private theorem contDiff_truncation (ε : ℝ) : ContDiff ℝ 1 (truncation ε) :=
  contDiff_const.mul (Real.contDiff_arctan.comp (contDiff_const.mul contDiff_id))

private theorem abs_truncation_le_abs {ε : ℝ} (hε : 0 < ε) (s : ℝ) : |truncation ε s| ≤ |s| := by
  rw [truncation, abs_mul, abs_of_pos (inv_pos.2 hε), inv_mul_le_iff₀ hε]
  exact Real.abs_arctan_le_abs.trans_eq (by rw [abs_mul, abs_of_pos hε])

private theorem abs_truncation_le {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    |truncation ε s| ≤ ε⁻¹ * (Real.pi / 2) := by
  rw [truncation, abs_mul, abs_of_pos (inv_pos.2 hε)]
  exact mul_le_mul_of_nonneg_left (Real.abs_arctan_lt_pi_div_two _).le (inv_pos.2 hε).le

private theorem tendsto_truncation (s : ℝ) :
    Tendsto (fun ε ↦ truncation ε s) (𝓝[>] 0) (𝓝 s) := by
  have h : HasDerivAt (fun ε ↦ Real.arctan (ε * s)) s 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const s).arctan
  simpa [truncation] using h.tendsto_slope_zero_right

/-- Truncating a differentiable function does not increase the norm of its derivative. -/
private theorem norm_fderiv_truncation_comp_le {ε : ℝ} (hε : 0 < ε) {f : E → ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) :
    ‖fderiv ℝ (fun y ↦ truncation ε (f y)) x‖ ≤ ‖fderiv ℝ f x‖ := by
  have hd : HasFDerivAt (fun y ↦ truncation ε (f y))
      (ε⁻¹ • ((1 / (1 + (ε * f x) ^ 2)) • (ε • fderiv ℝ f x))) x :=
    ((hf.hasFDerivAt.const_mul ε).arctan).const_mul ε⁻¹
  have h1 : 1 / (1 + (ε * f x) ^ 2) ≤ 1 :=
    div_le_one_of_le₀ (by nlinarith [sq_nonneg (ε * f x)]) (by positivity)
  rw [hd.fderiv, smul_comm (1 / (1 + (ε * f x) ^ 2)) ε, inv_smul_smul₀ hε.ne', norm_smul,
    Real.norm_of_nonneg (by positivity)]
  exact mul_le_of_le_one_left (norm_nonneg _) h1

/-! ### The ground-state identity -/

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The **ground-state identity** of a bubble: for compactly supported `C¹` functions `f` and every
additive Haar measure, the Dirichlet energy of `U f` is the energy of `f` for the conformal metric
`U ^ (4 / (n - 2)) δ`, `aₙ ∫ ‖d(U f)‖² = ∫ (aₙ U² ‖df‖² + n (n - 1) U ^ pₙ f²)`. -/
theorem conformalCoefficient_mul_integral_norm_fderiv_bubble_mul_sq (μ : Measure E)
    [μ.IsAddHaarMeasure] (hn : finrank ℝ E ≠ 2) {t : ℝ} (ht : 0 < t) (b : E) {f : E → ℝ}
    (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) :
    conformalCoefficient (finrank ℝ E) *
        ∫ x, ‖fderiv ℝ (fun y ↦ bubble t b y * f y) x‖ ^ 2 ∂μ =
      ∫ x, (conformalCoefficient (finrank ℝ E) * bubble t b x ^ 2 * ‖fderiv ℝ f x‖ ^ 2 +
        finrank ℝ E * (finrank ℝ E - 1) * bubble t b x ^ criticalExponent (finrank ℝ E) *
          f x ^ 2) ∂μ := by
  have hU : ContDiff ℝ 2 (bubble t b) := contDiff_bubble t b
  -- The bubble equation turns the Laplacian term into the critical power of the bubble.
  have hpt (x : E) : finrank ℝ E * (finrank ℝ E - 1) *
      bubble t b x ^ criticalExponent (finrank ℝ E) * f x ^ 2 =
      -(conformalCoefficient (finrank ℝ E) * (bubble t b x * f x ^ 2 * Δ (bubble t b) x)) := by
    rw [show -(conformalCoefficient (finrank ℝ E) *
          (bubble t b x * f x ^ 2 * Δ (bubble t b) x)) =
        (conformalCoefficient (finrank ℝ E) * -Δ (bubble t b) x) * (bubble t b x * f x ^ 2) by ring,
      conformalCoefficient_mul_neg_laplacian_bubble hn ht b x,
      Real.rpow_sub_one (bubble_pos ht b x).ne']
    field_simp [(bubble_pos ht b x).ne']
  have hi₁ : Integrable (fun x ↦ bubble t b x ^ 2 * ‖∇ f x‖ ^ 2) μ :=
    ((hU.continuous.pow 2).mul ((hf.continuous_gradient one_ne_zero).norm.pow 2))
      |>.integrable_of_hasCompactSupport (hfc.gradient.mono fun x hx h0 ↦ hx (by simp [h0]))
  have hi₂ : Integrable (fun x ↦ bubble t b x * f x ^ 2 * Δ (bubble t b) x) μ :=
    ((hU.continuous.mul (hf.continuous.pow 2)).mul hU.continuous_laplacian)
      |>.integrable_of_hasCompactSupport (hfc.mono fun x hx h0 ↦ hx (by simp [h0]))
  have h := integral_norm_gradient_fun_mul_sq (μ := μ) (fun x _ ↦ hU.contDiffAt) hf hfc
  simp_rw [hpt, mul_assoc (conformalCoefficient _), ← norm_gradient_eq_norm_fderiv]
  rw [h, mul_sub, ← integral_const_mul, ← integral_const_mul,
    ← integral_sub (hi₁.const_mul _) (hi₂.const_mul _)]
  simp only [sub_eq_add_neg]

/-- The sharp Sobolev inequality for the conformal metric of a bubble, for compactly supported
functions. -/
private theorem sphereYamabeConstant_mul_rpow_le_integral_bubble_of_hasCompactSupport
    (hn : 2 < finrank ℝ E) {t : ℝ} (ht : 0 < t) (b : E) {f : E → ℝ} (hf : ContDiff ℝ 1 f)
    (hfc : HasCompactSupport f) :
    sphereYamabeConstant (finrank ℝ E) *
        (∫ x, bubble t b x ^ criticalExponent (finrank ℝ E) *
          |f x| ^ criticalExponent (finrank ℝ E)) ^ (2 / criticalExponent (finrank ℝ E)) ≤
      ∫ x, (conformalCoefficient (finrank ℝ E) * bubble t b x ^ 2 * ‖fderiv ℝ f x‖ ^ 2 +
        finrank ℝ E * (finrank ℝ E - 1) * bubble t b x ^ criticalExponent (finrank ℝ E) *
          f x ^ 2) := by
  have h := sphereYamabeConstant_mul_rpow_le_conformalCoefficient_mul_integral hn
    ((contDiff_bubble t b).mul hf) hfc.mul_left
  rw [conformalCoefficient_mul_integral_norm_fderiv_bubble_mul_sq volume hn.ne' ht b hf hfc] at h
  have heq (x : E) : |bubble t b x * f x| ^ criticalExponent (finrank ℝ E) =
      bubble t b x ^ criticalExponent (finrank ℝ E) * |f x| ^ criticalExponent (finrank ℝ E) := by
    rw [abs_mul, abs_of_pos (bubble_pos ht b x),
      Real.mul_rpow (bubble_pos ht b x).le (abs_nonneg _)]
  simpa only [heq] using h

/-- The weighted critical integrals of the products of a bounded `C¹` function with cutoffs that
are eventually one near each point converge, by dominated convergence against `K ^ pₙ U ^ pₙ`. -/
private theorem tendsto_integral_bubble_rpow_mul_cutoff_mul (hn : 2 < finrank ℝ E) {t : ℝ}
    (ht : 0 < t) (b : E) {χ : ℕ → E → ℝ} (hχ : ∀ k, ContDiff ℝ ∞ (χ k))
    (hχ01 : ∀ k x, χ k x ∈ Icc 0 1) (hχ1 : ∀ x, ∀ᶠ k in atTop, χ k =ᶠ[𝓝 x] 1)
    {f : E → ℝ} (hf : ContDiff ℝ 1 f) {K : ℝ} (hK : ∀ x, |f x| ≤ K) :
    Tendsto (fun k : ℕ ↦ ∫ x, bubble t b x ^ criticalExponent (finrank ℝ E) *
        |χ k x * f x| ^ criticalExponent (finrank ℝ E)) atTop
      (𝓝 (∫ x, bubble t b x ^ criticalExponent (finrank ℝ E) *
        |f x| ^ criticalExponent (finrank ℝ E))) := by
  have hp := criticalExponent_pos hn
  have hU0 (x : E) : 0 ≤ bubble t b x := (bubble_pos ht b x).le
  refine tendsto_integral_of_dominated_convergence
    (fun x ↦ K ^ criticalExponent (finrank ℝ E) * bubble t b x ^ criticalExponent (finrank ℝ E))
    (fun k ↦ (((contDiff_bubble (m := 0) t b).continuous.rpow_const fun _ ↦ .inr hp.le).mul
      ((((hχ k).continuous.mul hf.continuous).abs.rpow_const
        fun _ ↦ .inr hp.le))).aestronglyMeasurable)
    ((integrable_bubble_rpow_criticalExponent volume (by omega) hn.ne' ht b).const_mul _)
    (fun k ↦ .of_forall fun x ↦ ?_)
    (.of_forall fun x ↦ tendsto_const_nhds.congr'
      ((hχ1 x).mono fun k hk ↦ by simp [hk.eq_of_nhds]))
  have hgK : |χ k x * f x| ≤ K := by
    rw [abs_mul, abs_of_nonneg (hχ01 k x).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hχ01 k x).2).trans (hK x)
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (hU0 x) _)
    (Real.rpow_nonneg (abs_nonneg _) _)), mul_comm (K ^ _)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hgK hp.le)
    (Real.rpow_nonneg (hU0 x) _)

/-- The conformal energies of the products of a bounded `C¹` function of finite conformal Dirichlet
energy with cutoffs that are eventually one near each point and satisfy `U ‖dχ‖ ≤ C ‖dU‖` uniformly
converge, by dominated convergence through `energy_cutoff_mul_le`. -/
private theorem tendsto_integral_energy_cutoff_mul (hn : 2 < finrank ℝ E) {t C : ℝ}
    (ht : 0 < t) {b : E} {χ : ℕ → E → ℝ} (hχ : ∀ k, ContDiff ℝ ∞ (χ k))
    (hχ01 : ∀ k x, χ k x ∈ Icc 0 1) (hχ1 : ∀ x, ∀ᶠ k in atTop, χ k =ᶠ[𝓝 x] 1)
    (hC : ∀ k x, bubble t b x * ‖fderiv ℝ (χ k) x‖ ≤ C * ‖fderiv ℝ (bubble t b) x‖)
    {f : E → ℝ} (hf : ContDiff ℝ 1 f) {K : ℝ} (hK : ∀ x, |f x| ≤ K)
    (hdf : Integrable fun x ↦ bubble t b x ^ 2 * ‖fderiv ℝ f x‖ ^ 2) :
    Tendsto (fun k : ℕ ↦ ∫ x, (conformalCoefficient (finrank ℝ E) * bubble t b x ^ 2 *
        ‖fderiv ℝ (fun y ↦ χ k y * f y) x‖ ^ 2 +
        finrank ℝ E * (finrank ℝ E - 1) * bubble t b x ^ criticalExponent (finrank ℝ E) *
          (χ k x * f x) ^ 2)) atTop
      (𝓝 (∫ x, (conformalCoefficient (finrank ℝ E) * bubble t b x ^ 2 * ‖fderiv ℝ f x‖ ^ 2 +
        finrank ℝ E * (finrank ℝ E - 1) * bubble t b x ^ criticalExponent (finrank ℝ E) *
          f x ^ 2))) := by
  have hc : (0 : ℝ) ≤ finrank ℝ E * (finrank ℝ E - 1) := by
    have : (1 : ℝ) ≤ finrank ℝ E := by exact_mod_cast (by omega : 1 ≤ finrank ℝ E)
    nlinarith
  have ha := conformalCoefficient_nonneg (finrank ℝ E)
  have hbd : Integrable fun x ↦ conformalCoefficient (finrank ℝ E) *
      (2 * (bubble t b x ^ 2 * ‖fderiv ℝ f x‖ ^ 2) +
        2 * (K * C) ^ 2 * ‖fderiv ℝ (bubble t b) x‖ ^ 2) +
      finrank ℝ E * (finrank ℝ E - 1) * K ^ 2 * bubble t b x ^ criticalExponent (finrank ℝ E) :=
    (((hdf.const_mul 2).fun_add ((integrable_norm_fderiv_bubble_sq volume hn ht b).const_mul
      (2 * (K * C) ^ 2))).const_mul _).fun_add
      ((integrable_bubble_rpow_criticalExponent volume (by omega) hn.ne' ht b).const_mul
        ((finrank ℝ E : ℝ) * (finrank ℝ E - 1) * K ^ 2))
  have hmeas (k : ℕ) : Continuous fun x ↦ conformalCoefficient (finrank ℝ E) *
      bubble t b x ^ 2 *
        ‖fderiv ℝ (fun y ↦ χ k y * f y) x‖ ^ 2 +
      finrank ℝ E * (finrank ℝ E - 1) * bubble t b x ^ criticalExponent (finrank ℝ E) *
        (χ k x * f x) ^ 2 := by
    have hg : ContDiff ℝ 1 fun y ↦ χ k y * f y := ((hχ k).of_le (by simp)).mul hf
    have := hg.continuous_fderiv one_ne_zero
    have := (hχ k).continuous
    have := (contDiff_bubble (m := 0) t b).continuous
    have := (criticalExponent_pos hn).le
    fun_prop
  refine tendsto_integral_of_dominated_convergence _ (fun k ↦ (hmeas k).aestronglyMeasurable)
    hbd (fun k ↦ .of_forall fun x ↦ ?_)
    (.of_forall fun x ↦ tendsto_const_nhds.congr'
      ((hχ1 x).mono fun k hk ↦ by
        have hkf : (fun y ↦ χ k y * f y) =ᶠ[𝓝 x] f := by
          filter_upwards [hk] with y hy
          rw [hy, Pi.one_apply, one_mul]
        dsimp only; rw [hkf.eq_of_nhds, hkf.fderiv_eq]))
  have hUpx := Real.rpow_nonneg (bubble_pos ht b x).le (criticalExponent (finrank ℝ E))
  rw [Real.norm_of_nonneg (by positivity)]
  exact energy_cutoff_mul_le hn ht (hχ k) (hχ01 k) (hC k) hf hK x

/-- The sharp Sobolev inequality for the conformal metric of a bubble, for bounded functions of
finite conformal Dirichlet energy. -/
private theorem sphereYamabeConstant_mul_rpow_le_integral_bubble_of_bounded
    (hn : 2 < finrank ℝ E) {t : ℝ}
    (ht : 0 < t) (b : E) {f : E → ℝ} (hf : ContDiff ℝ 1 f) {K : ℝ} (hK : ∀ x, |f x| ≤ K)
    (hdf : Integrable fun x ↦ bubble t b x ^ 2 * ‖fderiv ℝ f x‖ ^ 2) :
    sphereYamabeConstant (finrank ℝ E) *
        (∫ x, bubble t b x ^ criticalExponent (finrank ℝ E) *
          |f x| ^ criticalExponent (finrank ℝ E)) ^ (2 / criticalExponent (finrank ℝ E)) ≤
      ∫ x, (conformalCoefficient (finrank ℝ E) * bubble t b x ^ 2 * ‖fderiv ℝ f x‖ ^ 2 +
        finrank ℝ E * (finrank ℝ E - 1) * bubble t b x ^ criticalExponent (finrank ℝ E) *
          f x ^ 2) := by
  -- Multiply `f` by cutoffs `χ k` adapted to the bubble, and let `k → ∞`.
  obtain ⟨χ, C, -, hχ, hχc, hχ01, hχ1, hC⟩ :=
    exists_seq_cutoff_bubble_mul_norm_fderiv_le hn ht b
  have hp := criticalExponent_pos hn
  exact le_of_tendsto_of_tendsto'
    (((tendsto_integral_bubble_rpow_mul_cutoff_mul hn ht b hχ hχ01 hχ1 hf hK).rpow_const
      (.inr (by positivity))).const_mul _)
    (tendsto_integral_energy_cutoff_mul hn ht hχ hχ01 hχ1 hC hf hK hdf) fun k ↦
      sphereYamabeConstant_mul_rpow_le_integral_bubble_of_hasCompactSupport hn ht b
        (((hχ k).of_le (by simp)).mul hf) (hχc k).mul_right

/-! ### Removing the bound on the function -/

/-- If `U ^ pₙ |f| ^ pₙ` is integrable, then so is `U ^ pₙ f²`, since `U ^ pₙ` is integrable and
`f² ≤ 1 + |f| ^ pₙ`. -/
private theorem integrable_bubble_rpow_mul_sq (hn : 2 < finrank ℝ E) {t : ℝ} (ht : 0 < t) (b : E)
    {f : E → ℝ} (hf : Continuous f)
    (hfp : Integrable fun x ↦ bubble t b x ^ criticalExponent (finrank ℝ E) *
      |f x| ^ criticalExponent (finrank ℝ E)) :
    Integrable fun x ↦ bubble t b x ^ criticalExponent (finrank ℝ E) * f x ^ 2 := by
  refine ((integrable_bubble_rpow_criticalExponent volume (by omega) hn.ne' ht b).add hfp).mono'
    (((contDiff_bubble (m := 0) t b).continuous.rpow_const
      fun _ ↦ .inr (criticalExponent_pos hn).le).mul (hf.pow 2)).aestronglyMeasurable
    (.of_forall fun x ↦ ?_)
  have hU := Real.rpow_nonneg (bubble_pos ht b x).le (criticalExponent (finrank ℝ E))
  have hsq : f x ^ 2 ≤ 1 + |f x| ^ criticalExponent (finrank ℝ E) := by
    rw [← sq_abs]
    rcases le_total |f x| 1 with h | h
    · exact (pow_le_one₀ (abs_nonneg _) h).trans
        (le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _))
    · rw [← Real.rpow_two]
      exact (Real.rpow_le_rpow_of_exponent_le h (two_lt_criticalExponent hn).le).trans
        (le_add_of_nonneg_left zero_le_one)
  rw [Real.norm_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left hsq hU).trans_eq (by rw [Pi.add_apply]; ring)

/-- The weighted critical integrals of the truncations of `f` converge to that of `f`. -/
private theorem tendsto_integral_bubble_rpow_mul_truncation (hn : 2 < finrank ℝ E) {t : ℝ}
    (ht : 0 < t) (b : E) {f : E → ℝ} (hf : Continuous f)
    (hfp : Integrable fun x ↦ bubble t b x ^ criticalExponent (finrank ℝ E) *
      |f x| ^ criticalExponent (finrank ℝ E)) :
    Tendsto (fun ε ↦ ∫ x, bubble t b x ^ criticalExponent (finrank ℝ E) *
        |truncation ε (f x)| ^ criticalExponent (finrank ℝ E)) (𝓝[>] 0)
      (𝓝 (∫ x, bubble t b x ^ criticalExponent (finrank ℝ E) *
        |f x| ^ criticalExponent (finrank ℝ E))) := by
  have hp := criticalExponent_pos hn
  refine tendsto_integral_filter_of_dominated_convergence _
    (.of_forall fun ε ↦ (((contDiff_bubble (m := 0) t b).continuous.rpow_const
      fun _ ↦ .inr hp.le).mul (((contDiff_truncation ε).continuous.comp hf).abs.rpow_const
        fun _ ↦ .inr hp.le)).aestronglyMeasurable)
    ?_ hfp (.of_forall fun x ↦ ((tendsto_truncation (f x)).abs.rpow_const
      (.inr hp.le)).const_mul _)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  refine .of_forall fun x ↦ ?_
  have hU := Real.rpow_nonneg (bubble_pos ht b x).le (criticalExponent (finrank ℝ E))
  rw [Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (abs_nonneg _) (abs_truncation_le_abs hε _) hp.le) hU

/-- The **sharp Sobolev inequality for the conformal metric of a bubble**: in dimension `n > 2`,
every `C¹` function `f` whose conformal Dirichlet energy `∫ U² ‖df‖²` is finite satisfies
`Y(Sⁿ) (∫ U ^ pₙ |f| ^ pₙ) ^ (2 / pₙ) ≤ ∫ (aₙ U² ‖df‖² + n (n - 1) U ^ pₙ f²)`, where
`U = U_{t,b}`. Through a stereographic chart this is the sharp Sobolev inequality on the round
sphere. -/
theorem sphereYamabeConstant_mul_rpow_le_integral_bubble (hn : 2 < finrank ℝ E) {t : ℝ}
    (ht : 0 < t) (b : E) {f : E → ℝ} (hf : ContDiff ℝ 1 f)
    (hdf : Integrable fun x ↦ bubble t b x ^ 2 * ‖fderiv ℝ f x‖ ^ 2) :
    sphereYamabeConstant (finrank ℝ E) *
        (∫ x, bubble t b x ^ criticalExponent (finrank ℝ E) *
          |f x| ^ criticalExponent (finrank ℝ E)) ^ (2 / criticalExponent (finrank ℝ E)) ≤
      ∫ x, (conformalCoefficient (finrank ℝ E) * bubble t b x ^ 2 * ‖fderiv ℝ f x‖ ^ 2 +
        finrank ℝ E * (finrank ℝ E - 1) * bubble t b x ^ criticalExponent (finrank ℝ E) *
          f x ^ 2) := by
  have hp := criticalExponent_pos hn
  have ha := conformalCoefficient_nonneg (finrank ℝ E)
  have hc : (0 : ℝ) ≤ finrank ℝ E * (finrank ℝ E - 1) := by
    have : (1 : ℝ) ≤ finrank ℝ E := by exact_mod_cast (by omega : 1 ≤ finrank ℝ E)
    nlinarith
  have hU (x : E) := Real.rpow_nonneg (bubble_pos ht b x).le (criticalExponent (finrank ℝ E))
  by_cases hfp : Integrable fun x ↦ bubble t b x ^ criticalExponent (finrank ℝ E) *
      |f x| ^ criticalExponent (finrank ℝ E)
  swap
  · rw [integral_undef hfp, Real.zero_rpow (by positivity), mul_zero]
    exact integral_nonneg fun x ↦ by have := hU x; positivity
  have hint := (hdf.const_mul (conformalCoefficient (finrank ℝ E))).add
    ((integrable_bubble_rpow_mul_sq hn ht b hf.continuous hfp).const_mul
      ((finrank ℝ E : ℝ) * (finrank ℝ E - 1)))
  -- Apply the bounded case to the truncations of `f`, whose energies are at most that of `f`.
  refine le_of_tendsto (((tendsto_integral_bubble_rpow_mul_truncation hn ht b hf.continuous
    hfp).rpow_const (.inr (by positivity))).const_mul _) ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hg : ContDiff ℝ 1 fun x ↦ truncation ε (f x) := (contDiff_truncation ε).comp hf
  have hd (x : E) : ‖fderiv ℝ (fun y ↦ truncation ε (f y)) x‖ ^ 2 ≤ ‖fderiv ℝ f x‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _)
      (norm_fderiv_truncation_comp_le hε (hf.differentiable one_ne_zero x)) 2
  refine (sphereYamabeConstant_mul_rpow_le_integral_bubble_of_bounded hn ht b hg
    (fun x ↦ abs_truncation_le hε (f x)) (hdf.mono'
      (((contDiff_bubble (m := 0) t b).continuous.pow 2).mul
        ((hg.continuous_fderiv one_ne_zero).norm.pow 2)).aestronglyMeasurable
      (.of_forall fun x ↦ ?_))).trans (integral_mono_of_nonneg (.of_forall fun x ↦ ?_)
        (hint.congr (.of_forall fun x ↦ ?_)) (.of_forall fun x ↦ ?_))
  · rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hd x) (sq_nonneg _)
  · have := hU x
    dsimp only [Pi.zero_apply]
    positivity
  · simp only [Pi.add_apply, mul_assoc]
  · exact add_le_add (mul_le_mul_of_nonneg_left (hd x) (by positivity))
      (mul_le_mul_of_nonneg_left (sq_le_sq.2 (abs_truncation_le_abs hε (f x)))
        (mul_nonneg hc (hU x)))

end TauCeti.Yamabe

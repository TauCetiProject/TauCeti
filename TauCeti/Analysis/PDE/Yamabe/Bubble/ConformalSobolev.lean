/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Analysis.PDE.Yamabe.Bubble.Basic
public import TauCeti.Analysis.PDE.Yamabe.SphereConstant
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral
import TauCeti.Analysis.PDE.Yamabe.Bubble.Decay
import TauCeti.Analysis.PDE.Yamabe.Bubble.Energy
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
`TauCeti.integral_norm_gradient_fun_mul_sq`. A bounded `f` is cut off along the level sets
`{U ≥ ε}` of the bubble: the cutoffs `χ_ε = 1 - φ(U / ε)` have compact support and satisfy
`U ‖dχ_ε‖ ≤ C ‖dU‖` uniformly in `ε`, so dominated convergence passes to the limit `ε → 0`. An
unbounded `f` is replaced by its truncations `ε⁻¹ arctan (ε f)`, whose conformal energies are at
most that of `f`.

## References

* J. M. Lee and T. H. Parker, *The Yamabe problem*, Bull. Amer. Math. Soc. 17 (1987), 37–91,
  Theorem 3.3.
* T. Aubin, *Problèmes isopérimétriques et espaces de Sobolev*, J. Differential Geom. 11 (1976).
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Module Set
open scoped ContDiff Gradient Laplacian InnerProductSpace Topology

namespace TauCeti.Yamabe

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### Cutoffs along the level sets of a bubble -/

/-- The bump function of `ℝ` equal to one on `[-1, 1]` and supported in `[-2, 2]`, from which the
cutoffs adapted to the level sets of a bubble are built. -/
private def levelBump : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩

/-- The cutoff `1 - φ (U / ε)` vanishing where the bubble `U` is at most `ε` and equal to one where
it exceeds `2 ε`. -/
private def levelCutoff (t : ℝ) (b : E) (ε : ℝ) (x : E) : ℝ :=
  1 - levelBump (ε⁻¹ * bubble t b x)

private theorem contDiff_levelCutoff (t : ℝ) (b : E) (ε : ℝ) :
    ContDiff ℝ ∞ (levelCutoff t b ε) :=
  contDiff_const.sub (levelBump.contDiff.comp (contDiff_const.mul (contDiff_bubble t b)))

private theorem levelCutoff_mem_Icc (t : ℝ) (b : E) (ε : ℝ) (x : E) :
    levelCutoff t b ε x ∈ Icc 0 1 :=
  ⟨sub_nonneg.2 levelBump.le_one, sub_le_self _ levelBump.nonneg⟩

private theorem levelCutoff_eq_zero {t ε : ℝ} (ht : 0 < t) (hε : 0 < ε) (b : E) {x : E}
    (hx : bubble t b x ≤ ε) : levelCutoff t b ε x = 0 := by
  have hU := bubble_pos ht b x
  rw [levelCutoff, levelBump.one_of_mem_closedBall, sub_self]
  rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_of_pos (by positivity)]
  simpa [levelBump, inv_mul_le_iff₀ hε] using hx

private theorem levelCutoff_eventuallyEq_one {t ε : ℝ} (hε : 0 < ε) (b : E) {x : E}
    (hx : 2 * ε < bubble t b x) : levelCutoff t b ε =ᶠ[𝓝 x] 1 := by
  filter_upwards [(contDiff_bubble (m := 0) t b).continuous.continuousAt.eventually
    (lt_mem_nhds hx)] with y hy
  have hs : ε⁻¹ * bubble t b y ∉ support (levelBump : ℝ → ℝ) := by
    rw [levelBump.support_eq, mem_ball, dist_zero_right, Real.norm_eq_abs, not_lt]
    refine le_abs.2 (.inl ?_)
    rw [le_inv_mul_iff₀ hε]
    exact hy.le.trans' (by simp [levelBump, mul_comm])
  rw [levelCutoff, notMem_support.1 hs, sub_zero, Pi.one_apply]

private theorem exists_norm_fderiv_levelBump_le : ∃ C, ∀ s, ‖fderiv ℝ (levelBump : ℝ → ℝ) s‖ ≤ C :=
  ((levelBump.contDiff (n := 1)).continuous_fderiv one_ne_zero).bounded_above_of_compact_support
    (levelBump.hasCompactSupport.fderiv ℝ)

/-- The derivative of the level cutoff, measured against the bubble, is controlled by the
derivative of the bubble, uniformly in the level `ε`. -/
private theorem bubble_mul_norm_fderiv_levelCutoff_le {t ε C : ℝ} (ht : 0 < t) (hε : 0 < ε)
    (hC : ∀ s, ‖fderiv ℝ (levelBump : ℝ → ℝ) s‖ ≤ C) (b x : E) :
    bubble t b x * ‖fderiv ℝ (levelCutoff t b ε) x‖ ≤ 2 * C * ‖fderiv ℝ (bubble t b) x‖ := by
  have hU := bubble_pos ht b x
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hd : HasFDerivAt (levelCutoff t b ε)
      (-((fderiv ℝ (levelBump : ℝ → ℝ) (ε⁻¹ * bubble t b x)).comp
        (ε⁻¹ • fderiv ℝ (bubble t b) x))) x :=
    (((levelBump.contDiff (n := 1)).differentiable one_ne_zero _).hasFDerivAt.comp x
      (((contDiff_bubble (m := 1) t b).differentiable one_ne_zero x).hasFDerivAt.const_mul
        ε⁻¹)).const_sub 1
  rw [hd.fderiv, norm_neg]
  by_cases h0 : fderiv ℝ (levelBump : ℝ → ℝ) (ε⁻¹ * bubble t b x) = 0
  · rw [h0, ContinuousLinearMap.zero_comp, norm_zero, mul_zero]
    positivity
  -- Off the support of the derivative of the bump, `U ≤ 2 ε`.
  have hmem : ε⁻¹ * bubble t b x ∈ closedBall (0 : ℝ) 2 := by
    have h2 : tsupport (levelBump : ℝ → ℝ) = closedBall 0 2 := levelBump.tsupport_eq
    exact h2 ▸ support_fderiv_subset ℝ (fun h ↦ h0 h)
  rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_of_pos (by positivity),
    inv_mul_le_iff₀ hε] at hmem
  calc bubble t b x * ‖(fderiv ℝ (levelBump : ℝ → ℝ) (ε⁻¹ * bubble t b x)).comp
        (ε⁻¹ • fderiv ℝ (bubble t b) x)‖
      ≤ bubble t b x * (C * (ε⁻¹ * ‖fderiv ℝ (bubble t b) x‖)) := by
        refine mul_le_mul_of_nonneg_left ((ContinuousLinearMap.opNorm_comp_le _ _).trans ?_)
          hU.le
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hε.le)]
        exact mul_le_mul_of_nonneg_right (hC _) (by positivity)
    _ = (ε⁻¹ * bubble t b x) * C * ‖fderiv ℝ (bubble t b) x‖ := by ring
    _ ≤ 2 * C * ‖fderiv ℝ (bubble t b) x‖ := by
        gcongr
        rwa [inv_mul_le_iff₀ hε]

/-- The product of a bounded `C¹` function with the level cutoff has derivative, measured against
the bubble, controlled by the derivatives of the function and of the bubble. -/
private theorem bubble_mul_norm_fderiv_levelCutoff_mul_le {t ε C K : ℝ} (ht : 0 < t)
    (hε : 0 < ε) (hC : ∀ s, ‖fderiv ℝ (levelBump : ℝ → ℝ) s‖ ≤ C) (b : E) {f : E → ℝ}
    (hf : ContDiff ℝ 1 f) (hK : ∀ x, |f x| ≤ K) (x : E) :
    bubble t b x * ‖fderiv ℝ (fun y ↦ levelCutoff t b ε y * f y) x‖ ≤
      bubble t b x * ‖fderiv ℝ f x‖ + K * (2 * C * ‖fderiv ℝ (bubble t b) x‖) := by
  have hU := bubble_pos ht b x
  have hχ := levelCutoff_mem_Icc t b ε x
  rw [fderiv_fun_mul (((contDiff_levelCutoff t b ε).of_le (by simp)).differentiable
    one_ne_zero x) (hf.differentiable one_ne_zero x)]
  calc bubble t b x * ‖levelCutoff t b ε x • fderiv ℝ f x + f x • fderiv ℝ (levelCutoff t b ε) x‖
      ≤ bubble t b x * (‖fderiv ℝ f x‖ + K * ‖fderiv ℝ (levelCutoff t b ε) x‖) := by
        refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ?_ ?_)) hU.le
        · rw [norm_smul, Real.norm_of_nonneg hχ.1]
          exact mul_le_of_le_one_left (norm_nonneg _) hχ.2
        · rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hK x) (norm_nonneg _)
    _ = bubble t b x * ‖fderiv ℝ f x‖ + K * (bubble t b x * ‖fderiv ℝ (levelCutoff t b ε) x‖) := by
        ring
    _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_left
          (bubble_mul_norm_fderiv_levelCutoff_le ht hε hC b x) ((abs_nonneg _).trans (hK x))) _


/-- The conformal energy of the product of a bounded `C¹` function with a level cutoff is
dominated, uniformly in the level, by an integrable function. -/
private theorem energy_levelCutoff_mul_le (hn : 2 < finrank ℝ E) {t ε C K : ℝ} (ht : 0 < t)
    (hε : 0 < ε) (hC : ∀ s, ‖fderiv ℝ (levelBump : ℝ → ℝ) s‖ ≤ C) (b : E) {f : E → ℝ}
    (hf : ContDiff ℝ 1 f) (hK : ∀ x, |f x| ≤ K) (x : E) :
    conformalCoefficient (finrank ℝ E) * bubble t b x ^ 2 *
        ‖fderiv ℝ (fun y ↦ levelCutoff t b ε y * f y) x‖ ^ 2 +
      finrank ℝ E * (finrank ℝ E - 1) * bubble t b x ^ criticalExponent (finrank ℝ E) *
        (levelCutoff t b ε x * f x) ^ 2 ≤
    conformalCoefficient (finrank ℝ E) * (2 * (bubble t b x ^ 2 * ‖fderiv ℝ f x‖ ^ 2) +
        2 * (K * (2 * C)) ^ 2 * ‖fderiv ℝ (bubble t b) x‖ ^ 2) +
      finrank ℝ E * (finrank ℝ E - 1) * K ^ 2 * bubble t b x ^ criticalExponent (finrank ℝ E) := by
  have hU0 := (bubble_pos ht b x).le
  have hc : (0 : ℝ) ≤ finrank ℝ E * (finrank ℝ E - 1) := by
    have : (1 : ℝ) ≤ finrank ℝ E := by exact_mod_cast (by omega : 1 ≤ finrank ℝ E)
    nlinarith
  have hd := bubble_mul_norm_fderiv_levelCutoff_mul_le ht hε hC b hf hK x
  have hg2 : (levelCutoff t b ε x * f x) ^ 2 ≤ K ^ 2 := by
    have hχ := levelCutoff_mem_Icc t b ε x
    rw [← sq_abs, abs_mul, abs_of_nonneg hχ.1]
    exact pow_le_pow_left₀ (mul_nonneg hχ.1 (abs_nonneg _))
      ((mul_le_of_le_one_left (abs_nonneg _) hχ.2).trans (hK x)) 2
  rw [mul_assoc (conformalCoefficient _)]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (conformalCoefficient_nonneg _)) ?_
  · calc bubble t b x ^ 2 * ‖fderiv ℝ (fun y ↦ levelCutoff t b ε y * f y) x‖ ^ 2
        = (bubble t b x * ‖fderiv ℝ (fun y ↦ levelCutoff t b ε y * f y) x‖) ^ 2 := by ring
      _ ≤ (bubble t b x * ‖fderiv ℝ f x‖ + K * (2 * C * ‖fderiv ℝ (bubble t b) x‖)) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hU0 (norm_nonneg _)) hd 2
      _ ≤ _ := by
        nlinarith [sq_nonneg (bubble t b x * ‖fderiv ℝ f x‖ -
          K * (2 * C * ‖fderiv ℝ (bubble t b) x‖))]
  · rw [mul_assoc _ (K ^ 2), mul_comm (K ^ 2), ← mul_assoc]
    exact mul_le_mul_of_nonneg_left hg2 (mul_nonneg hc (Real.rpow_nonneg hU0 _))


/-- Near each point, the products of `f` with the level cutoffs of level `1 / (k + 1)` eventually
agree with `f`. -/
private theorem eventually_levelCutoff_mul_eventuallyEq {t : ℝ} (ht : 0 < t) (b : E) (f : E → ℝ)
    (x : E) : ∀ᶠ k : ℕ in atTop,
      (fun y ↦ levelCutoff t b (1 / ((k : ℝ) + 1)) y * f y) =ᶠ[𝓝 x] f := by
  have hlim : Tendsto (fun k : ℕ ↦ 2 * (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
  filter_upwards [hlim.eventually (gt_mem_nhds (bubble_pos ht b x))] with k hk
  filter_upwards [levelCutoff_eventuallyEq_one (by positivity) b hk] with y hy
  rw [hy, Pi.one_apply, one_mul]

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

/-! ### Compact support of the cutoffs -/

variable [FiniteDimensional ℝ E]

/-- In dimension `n > 2` the level cutoffs of positive level have compact support, since the
bubble tends to zero at infinity. -/
private theorem hasCompactSupport_levelCutoff (hn : 2 < finrank ℝ E) {t ε : ℝ} (ht : 0 < t)
    (hε : 0 < ε) (b : E) : HasCompactSupport (levelCutoff t b ε) := by
  have hd : (0 : ℝ) < finrank ℝ E - 2 := by
    rw [sub_pos]; exact_mod_cast hn
  have hlim : Tendsto (fun R : ℝ ↦ (2 * t) ^ (((finrank ℝ E : ℝ) - 2) / 2) *
      R ^ (2 - (finrank ℝ E : ℝ))) atTop (𝓝 0) := by
    simpa [neg_sub] using (tendsto_rpow_neg_atTop hd).const_mul
      ((2 * t) ^ (((finrank ℝ E : ℝ) - 2) / 2))
  obtain ⟨R, hRε, hR⟩ := ((hlim.eventually (gt_mem_nhds hε)).and (eventually_gt_atTop 0)).exists
  refine HasCompactSupport.intro (isCompact_closedBall b R) fun x hx ↦ ?_
  rw [mem_closedBall, dist_eq_norm, not_le] at hx
  exact levelCutoff_eq_zero ht hε b
    ((bubble_le_of_le_norm_sub hn.le ht hR hx.le).trans hRε.le)

/-! ### The ground-state identity -/

variable [MeasurableSpace E] [BorelSpace E]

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

/-- The weighted critical integrals of the products of a bounded `C¹` function with the level
cutoffs converge, by dominated convergence against `K ^ pₙ U ^ pₙ`. -/
private theorem tendsto_integral_bubble_rpow_mul_levelCutoff_mul (hn : 2 < finrank ℝ E) {t : ℝ}
    (ht : 0 < t) (b : E) {f : E → ℝ} (hf : ContDiff ℝ 1 f) {K : ℝ} (hK : ∀ x, |f x| ≤ K) :
    Tendsto (fun k : ℕ ↦ ∫ x, bubble t b x ^ criticalExponent (finrank ℝ E) *
        |levelCutoff t b (1 / ((k : ℝ) + 1)) x * f x| ^ criticalExponent (finrank ℝ E)) atTop
      (𝓝 (∫ x, bubble t b x ^ criticalExponent (finrank ℝ E) *
        |f x| ^ criticalExponent (finrank ℝ E))) := by
  have hp := criticalExponent_pos hn
  have hU0 (x : E) : 0 ≤ bubble t b x := (bubble_pos ht b x).le
  refine tendsto_integral_of_dominated_convergence
    (fun x ↦ K ^ criticalExponent (finrank ℝ E) * bubble t b x ^ criticalExponent (finrank ℝ E))
    (fun k ↦ (((contDiff_bubble (m := 0) t b).continuous.rpow_const fun _ ↦ .inr hp.le).mul
      ((((contDiff_levelCutoff t b _).continuous.mul hf.continuous).abs.rpow_const
        fun _ ↦ .inr hp.le))).aestronglyMeasurable)
    ((integrable_bubble_rpow_criticalExponent volume (by omega) hn.ne' ht b).const_mul _)
    (fun k ↦ .of_forall fun x ↦ ?_)
    (.of_forall fun x ↦ tendsto_const_nhds.congr'
      ((eventually_levelCutoff_mul_eventuallyEq ht b f x).mono fun k hk ↦ by
        dsimp only; rw [hk.eq_of_nhds]))
  have hχ := levelCutoff_mem_Icc t b (1 / ((k : ℝ) + 1)) x
  have hgK : |levelCutoff t b (1 / ((k : ℝ) + 1)) x * f x| ≤ K := by
    rw [abs_mul, abs_of_nonneg hχ.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hχ.2).trans (hK x)
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (hU0 x) _)
    (Real.rpow_nonneg (abs_nonneg _) _)), mul_comm (K ^ _)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hgK hp.le)
    (Real.rpow_nonneg (hU0 x) _)

/-- The conformal energies of the products of a bounded `C¹` function of finite conformal Dirichlet
energy with the level cutoffs converge, by dominated convergence through
`energy_levelCutoff_mul_le`. -/
private theorem tendsto_integral_energy_levelCutoff_mul (hn : 2 < finrank ℝ E) {t : ℝ}
    (ht : 0 < t) (b : E) {f : E → ℝ} (hf : ContDiff ℝ 1 f) {K : ℝ} (hK : ∀ x, |f x| ≤ K)
    (hdf : Integrable fun x ↦ bubble t b x ^ 2 * ‖fderiv ℝ f x‖ ^ 2) :
    Tendsto (fun k : ℕ ↦ ∫ x, (conformalCoefficient (finrank ℝ E) * bubble t b x ^ 2 *
        ‖fderiv ℝ (fun y ↦ levelCutoff t b (1 / ((k : ℝ) + 1)) y * f y) x‖ ^ 2 +
        finrank ℝ E * (finrank ℝ E - 1) * bubble t b x ^ criticalExponent (finrank ℝ E) *
          (levelCutoff t b (1 / ((k : ℝ) + 1)) x * f x) ^ 2)) atTop
      (𝓝 (∫ x, (conformalCoefficient (finrank ℝ E) * bubble t b x ^ 2 * ‖fderiv ℝ f x‖ ^ 2 +
        finrank ℝ E * (finrank ℝ E - 1) * bubble t b x ^ criticalExponent (finrank ℝ E) *
          f x ^ 2))) := by
  obtain ⟨C, hC⟩ := exists_norm_fderiv_levelBump_le
  have hc : (0 : ℝ) ≤ finrank ℝ E * (finrank ℝ E - 1) := by
    have : (1 : ℝ) ≤ finrank ℝ E := by exact_mod_cast (by omega : 1 ≤ finrank ℝ E)
    nlinarith
  have ha := conformalCoefficient_nonneg (finrank ℝ E)
  have hbd : Integrable fun x ↦ conformalCoefficient (finrank ℝ E) *
      (2 * (bubble t b x ^ 2 * ‖fderiv ℝ f x‖ ^ 2) +
        2 * (K * (2 * C)) ^ 2 * ‖fderiv ℝ (bubble t b) x‖ ^ 2) +
      finrank ℝ E * (finrank ℝ E - 1) * K ^ 2 * bubble t b x ^ criticalExponent (finrank ℝ E) :=
    (((hdf.const_mul 2).fun_add ((integrable_norm_fderiv_bubble_sq volume hn ht b).const_mul
      (2 * (K * (2 * C)) ^ 2))).const_mul _).fun_add
      ((integrable_bubble_rpow_criticalExponent volume (by omega) hn.ne' ht b).const_mul
        ((finrank ℝ E : ℝ) * (finrank ℝ E - 1) * K ^ 2))
  have hmeas (k : ℕ) : Continuous fun x ↦ conformalCoefficient (finrank ℝ E) *
      bubble t b x ^ 2 *
        ‖fderiv ℝ (fun y ↦ levelCutoff t b (1 / ((k : ℝ) + 1)) y * f y) x‖ ^ 2 +
      finrank ℝ E * (finrank ℝ E - 1) * bubble t b x ^ criticalExponent (finrank ℝ E) *
        (levelCutoff t b (1 / ((k : ℝ) + 1)) x * f x) ^ 2 := by
    have hg : ContDiff ℝ 1 fun y ↦ levelCutoff t b (1 / ((k : ℝ) + 1)) y * f y :=
      ((contDiff_levelCutoff t b _).of_le (by simp)).mul hf
    have := hg.continuous_fderiv one_ne_zero
    have := (contDiff_levelCutoff t b (1 / ((k : ℝ) + 1))).continuous
    have := (contDiff_bubble (m := 0) t b).continuous
    have := (criticalExponent_pos hn).le
    fun_prop
  refine tendsto_integral_of_dominated_convergence _ (fun k ↦ (hmeas k).aestronglyMeasurable)
    hbd (fun k ↦ .of_forall fun x ↦ ?_)
    (.of_forall fun x ↦ tendsto_const_nhds.congr'
      ((eventually_levelCutoff_mul_eventuallyEq ht b f x).mono fun k hk ↦ by
        dsimp only; rw [hk.eq_of_nhds, hk.fderiv_eq]))
  have hUpx := Real.rpow_nonneg (bubble_pos ht b x).le (criticalExponent (finrank ℝ E))
  rw [Real.norm_of_nonneg (by positivity)]
  exact energy_levelCutoff_mul_le hn ht (by positivity) hC b hf hK x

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
  -- Cut `f` off along the level sets `{U ≥ 1 / (k + 1)}` of the bubble, and let `k → ∞`.
  have hp := criticalExponent_pos hn
  exact le_of_tendsto_of_tendsto'
    (((tendsto_integral_bubble_rpow_mul_levelCutoff_mul hn ht b hf hK).rpow_const
      (.inr (by positivity))).const_mul _)
    (tendsto_integral_energy_levelCutoff_mul hn ht b hf hK hdf) fun k ↦
      sphereYamabeConstant_mul_rpow_le_integral_bubble_of_hasCompactSupport hn ht b
        (((contDiff_levelCutoff t b _).of_le (by simp)).mul hf)
        ((hasCompactSupport_levelCutoff hn ht (by positivity) b).mul_right)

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

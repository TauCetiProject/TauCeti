/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convolution
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Basic
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.Calculus.FDeriv.Add
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Convolution.LocallyIntegrable
import TauCeti.Analysis.Sobolev.WeakDeriv.IntegrationByParts
import TauCeti.Analysis.Sobolev.WeakDeriv.NormRpow
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# The radial fundamental solution of the divergence

Let `E` be a finite-dimensional real inner product space of dimension `d` with an additive Haar
measure `μ`. The *divergence kernel* is the radial field

`G x = x / (d μ(B(0, 1)) ‖x‖ᵈ)`

(`TauCeti.divergenceKernel`), the gradient of the fundamental solution of the Laplacian. It is
locally integrable, of size `‖x‖ ^ (1 - d)`, and for `d ≥ 1` it satisfies, in the sense of
distributions,

* `div G = δ₀` (`TauCeti.integral_inner_divergenceKernel_gradient`), and
* `∂_b ⟪G, a⟫ = ∂_a ⟪G, b⟫`, so that `G` is curl free
  (`TauCeti.integral_fderiv_mul_inner_divergenceKernel_comm`).

The definition is uniform in the dimension, although the fundamental solution itself is
logarithmic in the plane and a power of the norm otherwise.

## Main results

* `TauCeti.inner_fderiv_convolution_divergenceKernel_comm`,
  `TauCeti.trace_fderiv_convolution_divergenceKernel`: for a compactly supported `C¹` function
  `φ`, the potential `φ ⋆ G` has a symmetric derivative with trace `φ`.
* `TauCeti.exists_norm_convolution_divergenceKernel_le`: `φ ⋆ G = O(‖y‖ ^ (1 - d))` at infinity.
* `MeasureTheory.Integrable.integral_smul_convolution_divergenceKernel`: for an integrable `f`,
  the convolution `f ⋆ G` for a continuous bilinear map `L` is paired with a test function by
  `∫ φ • (f ⋆ G) = -∫ L (f y) ((φ ⋆ G) y) dy`.
* `MeasureTheory.Integrable.hasWeakDivergenceOn_convolution_divergenceKernel`,
  `MeasureTheory.Integrable.integral_fderiv_mul_inner_convolution_divergenceKernel_comm`: for an
  integrable scalar `h`, the field `h ⋆ G` has weak divergence `h` and is curl free.

The kernel is curl free because the fields `‖x‖ ^ s • x` with `s > -d`, which have a weak
derivative, are curl free, and their pairings with a test function converge as `s` decreases to
`-d`.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Section 4.1 (the gradient of the Newtonian potential).
-/

public section

open MeasureTheory Metric Set Module Filter Topology
open scoped ENNReal NNReal InnerProductSpace Gradient Convolution ContDiff

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  {μ : Measure E}

/-- The **divergence kernel** `G x = x / (d μ(B(0, 1)) ‖x‖ᵈ)`, where `d` is the dimension; its
value at `0` is `0`. For `d ≥ 1` it is the radial solution of `div G = δ₀`, the gradient of the
fundamental solution of the Laplacian. -/
noncomputable def divergenceKernel (μ : Measure E) (x : E) : E :=
  ((finrank ℝ E : ℝ) * μ.real (ball (0 : E) 1))⁻¹ • ‖x‖ ^ (-(finrank ℝ E : ℝ)) • x

theorem divergenceKernel_apply (μ : Measure E) (x : E) :
    divergenceKernel μ x =
      ((finrank ℝ E : ℝ) * μ.real (ball (0 : E) 1))⁻¹ • ‖x‖ ^ (-(finrank ℝ E : ℝ)) • x :=
  (rfl)

@[simp]
theorem divergenceKernel_zero (μ : Measure E) : divergenceKernel μ 0 = 0 := by
  simp [divergenceKernel_apply]

/-- The divergence kernel is odd. -/
@[simp]
theorem divergenceKernel_neg (μ : Measure E) (x : E) :
    divergenceKernel μ (-x) = -divergenceKernel μ x := by
  simp [divergenceKernel_apply]

@[fun_prop]
theorem measurable_divergenceKernel [BorelSpace E] (μ : Measure E) :
    Measurable (divergenceKernel μ) := by
  rw [funext (divergenceKernel_apply μ)]
  exact ((measurable_norm.pow_const _).smul measurable_id).const_smul _

/-- Away from the origin the divergence kernel has norm `(d μ(B(0, 1)))⁻¹ ‖x‖ ^ (1 - d)`. -/
theorem norm_divergenceKernel (μ : Measure E) {x : E} (hx : x ≠ 0) :
    ‖divergenceKernel μ x‖ =
      ((finrank ℝ E : ℝ) * μ.real (ball (0 : E) 1))⁻¹ * ‖x‖ ^ (1 - (finrank ℝ E : ℝ)) := by
  have hx' : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  rw [divergenceKernel_apply, norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity), ← Real.rpow_add_one hx', neg_add_eq_sub]

/-- The divergence kernel has norm at most `(d μ(B(0, 1)))⁻¹ ‖x‖ ^ (1 - d)`. -/
theorem norm_divergenceKernel_le (μ : Measure E) (x : E) :
    ‖divergenceKernel μ x‖ ≤
      ((finrank ℝ E : ℝ) * μ.real (ball (0 : E) 1))⁻¹ * ‖x‖ ^ (1 - (finrank ℝ E : ℝ)) := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [divergenceKernel_zero, norm_zero]
    positivity
  · exact (norm_divergenceKernel μ hx).le

/-- Off the unit ball the divergence kernel is bounded. -/
theorem norm_divergenceKernel_le_of_one_le (μ : Measure E) [FiniteDimensional ℝ E] {x : E}
    (hx : 1 ≤ ‖x‖) :
    ‖divergenceKernel μ x‖ ≤ ((finrank ℝ E : ℝ) * μ.real (ball (0 : E) 1))⁻¹ := by
  have : Nontrivial E := ⟨x, 0, norm_pos_iff.1 (one_pos.trans_le hx)⟩
  have hd : (1 : ℝ) ≤ finrank ℝ E := Nat.one_le_cast.2 finrank_pos
  exact (norm_divergenceKernel_le μ x).trans <| mul_le_of_le_one_right (by positivity)
    (Real.rpow_le_one_of_one_le_of_nonpos hx (by linarith))

variable [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure]

variable (μ) in
/-- The divergence kernel is locally integrable. -/
theorem locallyIntegrable_divergenceKernel : LocallyIntegrable (divergenceKernel μ) μ := by
  rcases subsingleton_or_nontrivial E with _ | _
  · rw [Subsingleton.elim (divergenceKernel μ) 0]
    exact locallyIntegrable_zero
  · refine locallyIntegrable_of_norm_le_rpow (μ := μ) finrank_pos
      (C := ((finrank ℝ E : ℝ) * μ.real (ball (0 : E) 1))⁻¹)
      (α := (finrank ℝ E : ℝ) - 1) (by linarith) (ae_of_all _ fun x ↦ ?_)
      (measurable_divergenceKernel μ).aestronglyMeasurable
    rw [neg_sub]
    exact norm_divergenceKernel_le μ x

/-- **The divergence of the kernel is the Dirac mass at `0`**: `∫ ⟪G, ∇φ⟫ = -φ(0)` for every
compactly supported `C¹` function `φ`. -/
theorem integral_inner_divergenceKernel_gradient [Nontrivial E] {φ : E → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) :
    ∫ x, ⟪divergenceKernel μ x, ∇ φ x⟫_ℝ ∂μ = -φ 0 := by
  have hvol : 0 < μ.real (ball (0 : E) 1) :=
    ENNReal.toReal_pos (measure_ball_pos μ 0 one_pos).ne' measure_ball_lt_top.ne
  have hd : (0 : ℝ) < finrank ℝ E := by exact_mod_cast finrank_pos
  simp only [divergenceKernel_apply, inner_gradient_right, conj_trivial, map_smul, smul_eq_mul]
  rw [integral_const_mul, integral_norm_rpow_neg_finrank_mul_fderiv_apply_self hφ hφc]
  field_simp

/-- For `-d < s` the field `‖x‖ ^ s • x` has symmetric distributional derivatives. -/
private theorem integral_fderiv_mul_norm_rpow_mul_inner_comm {s : ℝ}
    (hs : -(finrank ℝ E : ℝ) < s) {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hφc : HasCompactSupport φ) (a b : E) :
    ∫ x, fderiv ℝ φ x b * (‖x‖ ^ s * ⟪x, a⟫_ℝ) ∂μ =
      ∫ x, fderiv ℝ φ x a * (‖x‖ ^ s * ⟪x, b⟫_ℝ) ∂μ := by
  have h (v w : E) := ((hasWeakFDerivOn_norm_rpow_mul_inner (μ := μ) hs v ⊤).hasWeakLineDerivOn
    w).integral_fderiv_smul_eq_neg_integral_smul hφ hφc (by simp)
  simp only [smul_eq_mul] at h
  rw [h a b, h b a]
  simp only [add_apply, smul_apply, innerSL_apply_apply, smul_eq_mul]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [real_inner_comm b a]
  ring

/-- The pairings of the fields `‖x‖ ^ s • x` with the derivative of a test function converge as
`s` decreases to the critical exponent `-d`. -/
private theorem tendsto_integral_fderiv_mul_norm_rpow_mul_inner {φ : E → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) (v w : E) :
    Tendsto (fun s ↦ ∫ x, fderiv ℝ φ x w * (‖x‖ ^ s * ⟪x, v⟫_ℝ) ∂μ)
      (𝓝[>] (-(finrank ℝ E : ℝ)))
      (𝓝 (∫ x, fderiv ℝ φ x w * (‖x‖ ^ (-(finrank ℝ E : ℝ)) * ⟪x, v⟫_ℝ) ∂μ)) := by
  set d : ℝ := (finrank ℝ E : ℝ)
  have hw : Continuous fun x ↦ fderiv ℝ φ x w :=
    (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hloc : LocallyIntegrable (fun x : E ↦ ‖x‖ ^ (1 - d)) μ := by
    simpa using locallyIntegrable_norm_sub_rpow (mu := μ) (s := 1 - d) (by simp [d]) (0 : E)
  have hbound : Integrable
      (fun x ↦ ‖x‖ ^ (1 - d) * (|fderiv ℝ φ x w| * (‖v‖ * (1 + ‖x‖)))) μ :=
    hloc.integrable_smul_right_of_hasCompactSupport
      (hw.abs.mul (continuous_const.mul (continuous_const.add continuous_norm)))
      ((hφc.fderiv_apply (𝕜 := ℝ) w).abs.mul_right)
  refine tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall fun s ↦
    hw.aestronglyMeasurable.mul
      ((measurable_norm.pow_const _).mul (by fun_prop)).aestronglyMeasurable) ?_ hbound
    (ae_of_all _ fun x ↦ ?_)
  · filter_upwards [Ioo_mem_nhdsGT (show -d < 1 - d by linarith)] with s hs
    refine ae_of_all _ fun x ↦ ?_
    rcases eq_or_ne x 0 with rfl | hx
    · simp only [inner_zero_left, mul_zero, norm_zero]
      positivity
    have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
    have hpow : ‖x‖ ^ (s + 1) ≤ ‖x‖ ^ (1 - d) * (1 + ‖x‖) := by
      rw [mul_one_add, ← Real.rpow_add_one hx'.ne']
      rcases le_total ‖x‖ 1 with h1 | h1
      · exact (Real.rpow_le_rpow_of_exponent_ge hx' h1 (by linarith [hs.1])).trans
          (le_add_of_nonneg_right (by positivity))
      · exact (Real.rpow_le_rpow_of_exponent_le h1 (by linarith [hs.2])).trans
          (le_add_of_nonneg_left (by positivity))
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_left_comm (‖x‖ ^ (1 - d)),
      mul_left_comm (‖x‖ ^ (1 - d))]
    gcongr
    exact (abs_norm_rpow_mul_inner_le s v x).trans (by gcongr)
  · rcases eq_or_ne x 0 with rfl | hx
    · simp
    exact ((((Real.continuous_const_rpow (norm_ne_zero_iff.2 hx)).tendsto (-d)).mono_left
      nhdsWithin_le_nhds).mul_const _).const_mul _

/-- **The divergence kernel is curl free**: `∂_b ⟪G, a⟫ = ∂_a ⟪G, b⟫` in the sense of
distributions, for all directions `a` and `b`. -/
theorem integral_fderiv_mul_inner_divergenceKernel_comm {φ : E → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) (a b : E) :
    ∫ x, fderiv ℝ φ x b * ⟪divergenceKernel μ x, a⟫_ℝ ∂μ =
      ∫ x, fderiv ℝ φ x a * ⟪divergenceKernel μ x, b⟫_ℝ ∂μ := by
  rcases subsingleton_or_nontrivial E with _ | _
  · rw [Subsingleton.elim a b]
  -- The fields `‖x‖ ^ s • x` have symmetric derivatives for `s > -d`; let `s` decrease to `-d`.
  have heq := tendsto_nhds_unique
    (tendsto_integral_fderiv_mul_norm_rpow_mul_inner (μ := μ) hφ hφc a b)
    ((tendsto_integral_fderiv_mul_norm_rpow_mul_inner hφ hφc b a).congr' <| by
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact integral_fderiv_mul_norm_rpow_mul_inner_comm hs hφ hφc b a)
  simp only [divergenceKernel_apply, real_inner_smul_left, mul_left_comm (fderiv ℝ φ _ _)]
  rw [integral_const_mul, integral_const_mul]
  congr 1
  simpa only [mul_left_comm (fderiv ℝ φ _ _)] using heq

/-! ### Potentials of test functions -/

section Potential

variable {φ : E → ℝ}

/-- The derivative of the potential `φ ⋆ G` in the direction `w` is the potential of `∂_w φ`. -/
theorem fderiv_convolution_divergenceKernel_apply (hφ : ContDiff ℝ 1 φ)
    (hφc : HasCompactSupport φ) (y w : E) :
    fderiv ℝ (φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] divergenceKernel μ) y w =
      ((fun x ↦ fderiv ℝ φ x w) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] divergenceKernel μ) y := by
  have hG := locallyIntegrable_divergenceKernel μ
  have hex : Integrable (fun t ↦ (ContinuousLinearMap.lsmul ℝ ℝ).precompL E (fderiv ℝ φ t)
      (divergenceKernel μ (y - t))) μ :=
    (hφc.fderiv ℝ).convolutionExists_left _ (hφ.continuous_fderiv one_ne_zero) hG y
  rw [(hφc.hasFDerivAt_convolution_left _ hφ hG y).fderiv, convolution_def,
    ContinuousLinearMap.integral_apply hex, convolution_def]
  simp

/-- The derivative of the potential `φ ⋆ G`, paired with a vector, as a pairing of the kernel with
the derivative of the reflected translate `z ↦ φ (y - z)`. -/
private theorem inner_fderiv_convolution_divergenceKernel (hφ : ContDiff ℝ 1 φ)
    (hφc : HasCompactSupport φ) (y v w : E) :
    ⟪fderiv ℝ (φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] divergenceKernel μ) y w, v⟫_ℝ =
      -∫ z, fderiv ℝ (fun z ↦ φ (y - z)) z w * ⟪divergenceKernel μ z, v⟫_ℝ ∂μ := by
  have hex : Integrable (fun t ↦ fderiv ℝ φ t w • divergenceKernel μ (y - t)) μ :=
    (hφc.fderiv_apply (𝕜 := ℝ) w).convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
      ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const)
      (locallyIntegrable_divergenceKernel μ) y
  rw [fderiv_convolution_divergenceKernel_apply hφ hφc, convolution_lsmul, real_inner_comm,
    ← integral_inner hex, ← integral_neg, ← integral_sub_left_eq_self _ μ y]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  simp [fderiv_comp_const_sub, real_inner_smul_right, real_inner_comm v]

/-- **The derivative of the potential `φ ⋆ G` is symmetric.** -/
theorem inner_fderiv_convolution_divergenceKernel_comm (hφ : ContDiff ℝ 1 φ)
    (hφc : HasCompactSupport φ) (y v w : E) :
    ⟪fderiv ℝ (φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] divergenceKernel μ) y w, v⟫_ℝ =
      ⟪fderiv ℝ (φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] divergenceKernel μ) y v, w⟫_ℝ := by
  have hψ : ContDiff ℝ 1 fun z ↦ φ (y - z) := hφ.comp (contDiff_const.sub contDiff_id)
  rw [inner_fderiv_convolution_divergenceKernel hφ hφc,
    inner_fderiv_convolution_divergenceKernel hφ hφc,
    integral_fderiv_mul_inner_divergenceKernel_comm hψ
      (hφc.comp_homeomorph (Homeomorph.subLeft y))]

/-- **The divergence of the potential `φ ⋆ G` is `φ`.** -/
theorem trace_fderiv_convolution_divergenceKernel [Nontrivial E] (hφ : ContDiff ℝ 1 φ)
    (hφc : HasCompactSupport φ) (y : E) :
    LinearMap.trace ℝ E
      (fderiv ℝ (φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] divergenceKernel μ) y) = φ y := by
  set b := stdOrthonormalBasis ℝ E
  set ψ : E → ℝ := fun z ↦ φ (y - z)
  have hψ : ContDiff ℝ 1 ψ := hφ.comp (contDiff_const.sub contDiff_id)
  have hψc : HasCompactSupport ψ := hφc.comp_homeomorph (Homeomorph.subLeft y)
  have hint (i) : Integrable (fun z ↦ fderiv ℝ ψ z (b i) * ⟪divergenceKernel μ z, b i⟫_ℝ) μ := by
    exact ((locallyIntegrable_divergenceKernel μ).inner_const (𝕜 := ℝ)
      (b i)).integrable_smul_left_of_hasCompactSupport
      ((hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const)
      (hψc.fderiv_apply (𝕜 := ℝ) (b i))
  have hsum (z : E) : ∑ i, fderiv ℝ ψ z (b i) * ⟪divergenceKernel μ z, b i⟫_ℝ =
      ⟪divergenceKernel μ z, ∇ ψ z⟫_ℝ := by
    rw [← b.sum_inner_mul_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_gradient_right, conj_trivial, mul_comm]
  rw [LinearMap.trace_eq_sum_inner _ b]
  simp only [ContinuousLinearMap.coe_coe, real_inner_comm _ (b _),
    inner_fderiv_convolution_divergenceKernel hφ hφc]
  rw [Finset.sum_neg_distrib, ← integral_finsetSum _ fun i _ ↦ hint i]
  simp only [hsum, integral_inner_divergenceKernel_gradient hψ hψc, neg_neg, ψ, sub_zero]

/-- **Decay of the potential `φ ⋆ G`**: it is `O(‖y‖ ^ (1 - d))` at infinity. -/
theorem exists_norm_convolution_divergenceKernel_le (μ : Measure E) [μ.IsAddHaarMeasure]
    [Nontrivial E] (hφ : Continuous φ) (hφc : HasCompactSupport φ) :
    ∃ C R : ℝ, 0 ≤ C ∧ 0 < R ∧ ∀ y, R ≤ ‖y‖ →
      ‖(φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] divergenceKernel μ) y‖ ≤
        C * ‖y‖ ^ (1 - (finrank ℝ E : ℝ)) := by
  set d : ℝ := (finrank ℝ E : ℝ)
  set c : ℝ := (d * μ.real (ball (0 : E) 1))⁻¹
  have hd : 1 ≤ d := Nat.one_le_cast.2 finrank_pos
  obtain ⟨R, hR0, hR⟩ := hφc.isBounded.exists_pos_norm_le
  refine ⟨c * 2 ^ (d - 1) * ∫ t, ‖φ t‖ ∂μ, 2 * R, by positivity, by positivity, fun y hy ↦ ?_⟩
  have hy0 : 0 < ‖y‖ := by linarith
  have hle (t : E) : ‖φ t • divergenceKernel μ (y - t)‖ ≤
      c * 2 ^ (d - 1) * ‖y‖ ^ (1 - d) * ‖φ t‖ := by
    by_cases ht : t ∈ tsupport φ
    · have hyt : ‖y‖ / 2 ≤ ‖y - t‖ := by linarith [norm_sub_norm_le y t, hR t ht]
      rw [norm_smul, mul_comm]
      gcongr
      calc ‖divergenceKernel μ (y - t)‖ ≤ c * ‖y - t‖ ^ (1 - d) := norm_divergenceKernel_le μ _
        _ ≤ c * (‖y‖ / 2) ^ (1 - d) := by
            gcongr c * ?_
            exact Real.rpow_le_rpow_of_nonpos (by positivity) hyt (by linarith)
        _ = c * 2 ^ (d - 1) * ‖y‖ ^ (1 - d) := by
            rw [Real.div_rpow hy0.le zero_le_two, div_eq_mul_inv, ← Real.rpow_neg zero_le_two,
              neg_sub]
            ring
    · simp [image_eq_zero_of_notMem_tsupport ht]
  calc ‖(φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] divergenceKernel μ) y‖
      ≤ ∫ t, c * 2 ^ (d - 1) * ‖y‖ ^ (1 - d) * ‖φ t‖ ∂μ := by
        rw [convolution_lsmul]
        exact norm_integral_le_of_norm_le
          ((hφ.integrable_of_hasCompactSupport hφc).norm.const_mul _) (ae_of_all _ hle)
    _ = c * 2 ^ (d - 1) * (∫ t, ‖φ t‖ ∂μ) * ‖y‖ ^ (1 - d) := by
        rw [integral_const_mul]
        ring

/-- The potential `φ ⋆ G` is bounded. -/
theorem exists_forall_norm_convolution_divergenceKernel_le (μ : Measure E) [μ.IsAddHaarMeasure]
    (hφ : Continuous φ) (hφc : HasCompactSupport φ) :
    ∃ C, ∀ y, ‖(φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] divergenceKernel μ) y‖ ≤ C := by
  obtain ⟨M, hM⟩ := hφ.bounded_above_of_compact_support hφc
  obtain ⟨C, hC⟩ :=
    (locallyIntegrable_divergenceKernel μ).exists_forall_integral_norm_mul_norm_sub_le
      (fun _ ↦ norm_divergenceKernel_le_of_one_le μ) (hφ.integrable_of_hasCompactSupport hφc) hM
  refine ⟨C, fun y ↦ ?_⟩
  rw [convolution_lsmul]
  refine (norm_integral_le_of_norm_le (hC y).1 (ae_of_all _ fun t ↦ ?_)).trans (hC y).2
  rw [norm_smul, ← neg_sub t y, divergenceKernel_neg, norm_neg]

end Potential

/-! ### Potentials of integrable functions -/

section Integrable

variable {F H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H]
  [NormedSpace ℝ H] {f : E → F}

/-- The convolution of an integrable function with the divergence kernel is locally integrable. -/
theorem _root_.MeasureTheory.Integrable.locallyIntegrable_convolution_divergenceKernel
    (hf : Integrable f μ) (L : F →L[ℝ] E →L[ℝ] H) :
    LocallyIntegrable (f ⋆[L, μ] divergenceKernel μ) μ :=
  hf.locallyIntegrable_convolution_of_norm_le L (locallyIntegrable_divergenceKernel μ)
    fun _ ↦ norm_divergenceKernel_le_of_one_le μ

/-- **The pairing of `f ⋆ G` with a test function** is minus the pairing of `f` with the potential
of the test function: `∫ φ • (f ⋆ G) = -∫ L (f y) ((φ ⋆ G) y) dy`. The sign appears because the
kernel `G` is odd. -/
theorem _root_.MeasureTheory.Integrable.integral_smul_convolution_divergenceKernel
    (hf : Integrable f μ) (L : F →L[ℝ] E →L[ℝ] H) {φ : E → ℝ} (hφ : Continuous φ)
    (hφc : HasCompactSupport φ) :
    ∫ x, φ x • (f ⋆[L, μ] divergenceKernel μ) x ∂μ =
      -∫ y, L (f y) ((φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] divergenceKernel μ) y) ∂μ := by
  obtain ⟨M, hM⟩ := hφ.bounded_above_of_compact_support hφc
  rw [hf.integral_smul_convolution_eq L (locallyIntegrable_divergenceKernel μ)
    (fun _ ↦ norm_divergenceKernel_le_of_one_le μ) (hφ.integrable_of_hasCompactSupport hφc) hM,
    ← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  simp only [convolution_lsmul, ← map_neg, ← integral_neg, ← smul_neg,
    ← divergenceKernel_neg, neg_sub]

/-- The integrand on the right-hand side of
`MeasureTheory.Integrable.integral_smul_convolution_divergenceKernel` is integrable. -/
theorem _root_.MeasureTheory.Integrable.integrable_clm_apply_convolution_divergenceKernel
    (hf : Integrable f μ) (L : F →L[ℝ] E →L[ℝ] H) {φ : E → ℝ} (hφ : Continuous φ)
    (hφc : HasCompactSupport φ) :
    Integrable (fun y ↦
      L (f y) ((φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] divergenceKernel μ) y)) μ := by
  obtain ⟨C, hC⟩ := exists_forall_norm_convolution_divergenceKernel_le μ hφ hφc
  refine (hf.norm.const_mul (‖L‖ * C)).mono' (L.aestronglyMeasurable_comp₂
    hf.aestronglyMeasurable (hφc.continuous_convolution_left _ hφ
      (locallyIntegrable_divergenceKernel μ)).aestronglyMeasurable) (ae_of_all _ fun y ↦ ?_)
  calc ‖L (f y) ((φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] divergenceKernel μ) y)‖
      ≤ ‖L‖ * ‖f y‖ * C := (L.le_opNorm₂ _ _).trans (by gcongr; exact hC y)
    _ = ‖L‖ * C * ‖f y‖ := by ring

variable {h φ : E → ℝ}

/-- The pairing of `h ⋆ G` with a partial derivative of a test function. -/
private theorem integral_fderiv_mul_inner_convolution_divergenceKernel (hh : Integrable h μ)
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) (v w : E) :
    ∫ x, fderiv ℝ φ x w *
        ⟪(h ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] divergenceKernel μ) x, v⟫_ℝ ∂μ =
      -∫ y, h y *
        ⟪fderiv ℝ (φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] divergenceKernel μ) y w, v⟫_ℝ ∂μ := by
  have hw : Continuous fun x ↦ fderiv ℝ φ x w :=
    (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hwc : HasCompactSupport fun x ↦ fderiv ℝ φ x w := hφc.fderiv_apply (𝕜 := ℝ) w
  have key := hh.integral_smul_convolution_divergenceKernel (ContinuousLinearMap.lsmul ℝ ℝ) hw hwc
  have h₁ : Integrable (fun x ↦ fderiv ℝ φ x w •
      (h ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] divergenceKernel μ) x) μ :=
    (hh.locallyIntegrable_convolution_divergenceKernel
      (ContinuousLinearMap.lsmul ℝ ℝ)).integrable_smul_left_of_hasCompactSupport hw hwc
  have h₂ := hh.integrable_clm_apply_convolution_divergenceKernel
    (ContinuousLinearMap.lsmul ℝ ℝ) hw hwc
  simp only [ContinuousLinearMap.lsmul_apply] at key h₂
  simpa only [← integral_inner h₁, ← integral_inner h₂, inner_neg_right, real_inner_smul_right,
    real_inner_comm, fderiv_convolution_divergenceKernel_apply hφ hφc] using
    congrArg (fun z ↦ ⟪v, z⟫_ℝ) key

/-- **The convolution of an integrable function with the divergence kernel is curl free**: its
distributional derivatives are symmetric. -/
theorem _root_.MeasureTheory.Integrable.integral_fderiv_mul_inner_convolution_divergenceKernel_comm
    (hh : Integrable h μ) (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) (a b : E) :
    ∫ x, fderiv ℝ φ x b *
        ⟪(h ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] divergenceKernel μ) x, a⟫_ℝ ∂μ =
      ∫ x, fderiv ℝ φ x a *
        ⟪(h ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] divergenceKernel μ) x, b⟫_ℝ ∂μ := by
  simp only [integral_fderiv_mul_inner_convolution_divergenceKernel hh hφ hφc,
    inner_fderiv_convolution_divergenceKernel_comm hφ hφc _ a b]

/-- **The convolution `h ⋆ G` of an integrable function `h` with the divergence kernel has weak
divergence `h`.** -/
theorem _root_.MeasureTheory.Integrable.hasWeakDivergenceOn_convolution_divergenceKernel
    [Nontrivial E] (hh : Integrable h μ) :
    HasWeakDivergenceOn μ ⊤ (h ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] divergenceKernel μ) h := by
  set g := h ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] divergenceKernel μ
  have hg : LocallyIntegrable g μ := hh.locallyIntegrable_convolution_divergenceKernel _
  refine hasWeakDivergenceOn_iff.2 ⟨hg.locallyIntegrableOn _,
    hh.locallyIntegrable.locallyIntegrableOn _, fun φ ↦ ?_⟩
  have hφ : ContDiff ℝ 1 (φ : E → ℝ) := φ.contDiff.of_le (by simp)
  have hφc : HasCompactSupport (φ : E → ℝ) := φ.hasCompactSupport
  set b := stdOrthonormalBasis ℝ E
  have hw (i) : Continuous fun x ↦ fderiv ℝ (φ : E → ℝ) x (b i) :=
    (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hwc (i) : HasCompactSupport fun x ↦ fderiv ℝ (φ : E → ℝ) x (b i) :=
    hφc.fderiv_apply (𝕜 := ℝ) (b i)
  have h₁ (i) : Integrable (fun x ↦ fderiv ℝ (φ : E → ℝ) x (b i) * ⟪g x, b i⟫_ℝ) μ :=
    (hg.inner_const (𝕜 := ℝ) (b i)).integrable_smul_left_of_hasCompactSupport (hw i) (hwc i)
  have h₂ (i) : Integrable (fun y ↦ h y * ⟪fderiv ℝ
      ((φ : E → ℝ) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] divergenceKernel μ) y (b i), b i⟫_ℝ) μ := by
    have := (hh.integrable_clm_apply_convolution_divergenceKernel
      (ContinuousLinearMap.lsmul ℝ ℝ) (hw i) (hwc i)).inner_const (𝕜 := ℝ) (b i)
    simpa only [ContinuousLinearMap.lsmul_apply, real_inner_smul_left,
      fderiv_convolution_divergenceKernel_apply hφ hφc] using this
  calc ∫ x, ⟪g x, ∇ (φ : E → ℝ) x⟫_ℝ ∂μ
      = ∫ x, ∑ i, fderiv ℝ (φ : E → ℝ) x (b i) * ⟪g x, b i⟫_ℝ ∂μ := by
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        dsimp only
        rw [← b.sum_inner_mul_inner]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [inner_gradient_right, conj_trivial, mul_comm]
    _ = -∫ y, ∑ i, h y * ⟪fderiv ℝ
          ((φ : E → ℝ) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] divergenceKernel μ) y (b i), b i⟫_ℝ
          ∂μ := by
        rw [integral_finsetSum _ fun i _ ↦ h₁ i, integral_finsetSum _ fun i _ ↦ h₂ i,
          ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ ↦
          integral_fderiv_mul_inner_convolution_divergenceKernel hh hφ hφc _ _
    _ = -∫ y, φ y * h y ∂μ := by
        congr 1
        refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
        dsimp only
        rw [← Finset.mul_sum, mul_comm, ← trace_fderiv_convolution_divergenceKernel (μ := μ) hφ hφc,
          LinearMap.trace_eq_sum_inner _ b]
        simp only [ContinuousLinearMap.coe_coe, real_inner_comm]

end Integrable

end TauCeti

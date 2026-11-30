/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convolution
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.UrysohnsLemma

/-!
# Convolution of an integrable function with a kernel bounded off a ball

Let `K` be a locally integrable kernel on a proper normed group that is bounded off a ball, that
is, the sum of an integrable and a bounded kernel. Typical examples are the kernels
`‖x‖ ^ (1 - d)` of potential theory in dimension `d ≥ 1`, which need not be integrable. For an
integrable `f` this file proves:

* `MeasureTheory.Integrable.ae_convolutionExistsAt_of_norm_le`: the convolution `f ⋆ K` exists
  almost everywhere;
* `MeasureTheory.Integrable.locallyIntegrable_convolution_of_norm_le`: it is locally integrable;
* `MeasureTheory.Integrable.integral_smul_convolution_eq`: it is paired with a bounded integrable
  scalar function `φ` by moving the integral onto the kernel,
  `∫ φ • (f ⋆ K) = ∫ L (f y) (∫ φ x • K (x - y) dx) dy`.
-/

public section

open Metric Set
open scoped Convolution

namespace MeasureTheory

variable {G V F H : Type*} [NormedAddCommGroup G] [ProperSpace G] [MeasurableSpace G]
  [BorelSpace G] {μ : Measure G} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup V] [NormedAddCommGroup F] [NormedAddCommGroup H]
  {K : G → V} {f : G → F} {φ : G → ℝ} {R c M : ℝ}

/-- Let the kernel `K` be locally integrable and bounded off a ball. The integrals of
`‖φ x‖ ‖K (x - y)‖` in `x`, for a bounded integrable `φ`, converge and are bounded uniformly in
the pole `y`. -/
theorem LocallyIntegrable.exists_forall_integral_norm_mul_norm_sub_le
    (hK : LocallyIntegrable K μ) (hKc : ∀ x, R ≤ ‖x‖ → ‖K x‖ ≤ c) (hφ : Integrable φ μ)
    (hφM : ∀ x, ‖φ x‖ ≤ M) :
    ∃ C, ∀ y, Integrable (fun x ↦ ‖φ x‖ * ‖K (x - y)‖) μ ∧
      ∫ x, ‖φ x‖ * ‖K (x - y)‖ ∂μ ≤ C := by
  -- The kernel near the origin.
  set k : G → ℝ := (ball (0 : G) R).indicator fun x ↦ ‖K x‖
  have hk : Integrable k μ := (integrable_indicator_iff measurableSet_ball).2
    ((hK.integrableOn_isCompact (isCompact_closedBall 0 R)).mono_set ball_subset_closedBall).norm
  have hle (x y : G) : ‖φ x‖ * ‖K (x - y)‖ ≤ M * k (x - y) + |c| * ‖φ x‖ := by
    by_cases hxy : x - y ∈ ball (0 : G) R
    · simp only [k, indicator_of_mem hxy]
      exact (mul_le_mul_of_nonneg_right (hφM x) (norm_nonneg _)).trans
        (le_add_of_nonneg_right (by positivity))
    · simp only [k, indicator_of_notMem hxy, mul_zero, zero_add]
      rw [mul_comm]
      gcongr
      exact (hKc _ (by simpa using hxy)).trans (le_abs_self c)
  have hint (y : G) : Integrable (fun x ↦ M * k (x - y) + |c| * ‖φ x‖) μ :=
    ((hk.comp_sub_right y).const_mul M).add (hφ.norm.const_mul |c|)
  refine ⟨M * ∫ x, k x ∂μ + |c| * ∫ x, ‖φ x‖ ∂μ, fun y ↦ ?_⟩
  have hi : Integrable (fun x ↦ ‖φ x‖ * ‖K (x - y)‖) μ :=
    (hint y).mono' (hφ.aestronglyMeasurable.norm.mul
      (hK.aestronglyMeasurable.comp_measurePreserving
        (measurePreserving_sub_right μ y)).norm) (.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (by positivity)]
      exact hle x y)
  refine ⟨hi, (integral_mono hi (hint y) fun x ↦ hle x y).trans_eq ?_⟩
  rw [integral_add ((hk.comp_sub_right y).const_mul M) (hφ.norm.const_mul |c|),
    integral_const_mul, integral_const_mul, integral_sub_right_eq_self k]

variable [NormedSpace ℝ V] [NormedSpace ℝ F] [NormedSpace ℝ H] (L : F →L[ℝ] V →L[ℝ] H)

/-- The integrand of the pairing of `f ⋆ K` with `φ` is integrable on the product. -/
private theorem Integrable.integrable_prod_smul_convolution_integrand (hf : Integrable f μ)
    (hK : LocallyIntegrable K μ) (hKc : ∀ x, R ≤ ‖x‖ → ‖K x‖ ≤ c) (hφ : Integrable φ μ)
    (hφM : ∀ x, ‖φ x‖ ≤ M) :
    Integrable (fun p : G × G ↦ φ p.1 • L (f p.2) (K (p.1 - p.2))) (μ.prod μ) := by
  obtain ⟨C, hC⟩ := hK.exists_forall_integral_norm_mul_norm_sub_le hKc hφ hφM
  have hm : AEStronglyMeasurable (fun p : G × G ↦ φ p.1 • L (f p.2) (K (p.1 - p.2)))
      (μ.prod μ) := hφ.aestronglyMeasurable.comp_fst.smul
    (hf.aestronglyMeasurable.convolution_integrand L hK.aestronglyMeasurable)
  have hle (x y : G) : ‖φ x • L (f y) (K (x - y))‖ ≤
      ‖L‖ * ‖f y‖ * (‖φ x‖ * ‖K (x - y)‖) := by
    rw [norm_smul]
    calc ‖φ x‖ * ‖L (f y) (K (x - y))‖ ≤ ‖φ x‖ * (‖L‖ * ‖f y‖ * ‖K (x - y)‖) := by
          gcongr
          exact L.le_opNorm₂ _ _
      _ = _ := by ring
  have hsec : ∀ᵐ y ∂μ, Integrable (fun x ↦ φ x • L (f y) (K (x - y))) μ := by
    filter_upwards [hm.prodMk_right] with y hy
    exact ((hC y).1.const_mul (‖L‖ * ‖f y‖)).mono' hy (.of_forall fun x ↦ hle x y)
  refine (integrable_prod_iff' hm).2 ⟨hsec, ?_⟩
  refine (hf.norm.const_mul (‖L‖ * C)).mono' hm.norm.prod_swap.integral_prod_right' ?_
  filter_upwards [hsec] with y hy
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
  calc ∫ x, ‖φ x • L (f y) (K (x - y))‖ ∂μ
      ≤ ∫ x, ‖L‖ * ‖f y‖ * (‖φ x‖ * ‖K (x - y)‖) ∂μ :=
        integral_mono hy.norm ((hC y).1.const_mul _) fun x ↦ hle x y
    _ ≤ ‖L‖ * ‖f y‖ * C := by
        rw [integral_const_mul]
        gcongr
        exact (hC y).2
    _ = ‖L‖ * C * ‖f y‖ := by ring

/-- **Fubini for the convolution with a kernel bounded off a ball.** For an integrable `f` and a
bounded integrable scalar function `φ`, the pairing of `f ⋆ K` with `φ` is obtained by pairing
the translates of the kernel with `φ`. -/
theorem Integrable.integral_smul_convolution_eq [CompleteSpace V] (hf : Integrable f μ)
    (hK : LocallyIntegrable K μ) (hKc : ∀ x, R ≤ ‖x‖ → ‖K x‖ ≤ c) (hφ : Integrable φ μ)
    (hφM : ∀ x, ‖φ x‖ ≤ M) :
    ∫ x, φ x • (f ⋆[L, μ] K) x ∂μ = ∫ y, L (f y) (∫ x, φ x • K (x - y) ∂μ) ∂μ := by
  by_cases hH : CompleteSpace H
  swap
  · simp [integral_of_not_completeSpace hH]
  obtain ⟨C, hC⟩ := hK.exists_forall_integral_norm_mul_norm_sub_le hKc hφ hφM
  have hint (y : G) : Integrable (fun x ↦ φ x • K (x - y)) μ :=
    (hC y).1.mono' (hφ.aestronglyMeasurable.smul (hK.aestronglyMeasurable.comp_measurePreserving
      (measurePreserving_sub_right μ y))) (.of_forall fun x ↦ (norm_smul _ _).le)
  calc ∫ x, φ x • (f ⋆[L, μ] K) x ∂μ = ∫ x, ∫ y, φ x • L (f y) (K (x - y)) ∂μ ∂μ := by
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        exact (MeasureTheory.integral_smul (φ x) _).symm
    _ = ∫ y, ∫ x, φ x • L (f y) (K (x - y)) ∂μ ∂μ := integral_integral_swap <| by
        simpa only [Function.uncurry_def] using
          hf.integrable_prod_smul_convolution_integrand L hK hKc hφ hφM
    _ = ∫ y, L (f y) (∫ x, φ x • K (x - y) ∂μ) ∂μ := by
        simp only [← ContinuousLinearMap.integral_comp_comm _ (hint _), map_smul]

/-- A continuous compactly supported function equal to `1` on a given compact set. -/
private theorem exists_continuous_one_on_compact {k : Set G} (hk : IsCompact k) :
    ∃ φ : G → ℝ, Integrable φ μ ∧ (∀ x, ‖φ x‖ ≤ 1) ∧ ∀ x ∈ k, φ x = 1 := by
  obtain ⟨φ, h1, -, hc, h01⟩ :=
    exists_continuous_one_zero_of_isCompact hk isClosed_empty (disjoint_empty k)
  refine ⟨φ, φ.continuous.integrable_of_hasCompactSupport hc, fun x ↦ ?_, fun x hx ↦ h1 hx⟩
  rw [Real.norm_of_nonneg (h01 x).1]
  exact (h01 x).2

/-- **The convolution of an integrable function with a kernel that is locally integrable and
bounded off a ball is locally integrable.** -/
theorem Integrable.locallyIntegrable_convolution_of_norm_le (hf : Integrable f μ)
    (hK : LocallyIntegrable K μ) (hKc : ∀ x, R ≤ ‖x‖ → ‖K x‖ ≤ c) :
    LocallyIntegrable (f ⋆[L, μ] K) μ := by
  refine (locallyIntegrable_iff (μ := μ)).2 fun k hk ↦ ?_
  obtain ⟨φ, hφ, hφ1, h1⟩ := exists_continuous_one_on_compact (μ := μ) hk
  have h := (hf.integrable_prod_smul_convolution_integrand L hK hKc hφ hφ1).integral_prod_left
  refine (h.integrableOn (s := k)).congr_fun (fun x hx ↦ ?_) hk.measurableSet
  simp [h1 x hx, convolution_def]

/-- **The convolution of an integrable function with a kernel that is locally integrable and
bounded off a ball exists almost everywhere.** -/
theorem Integrable.ae_convolutionExistsAt_of_norm_le (hf : Integrable f μ)
    (hK : LocallyIntegrable K μ) (hKc : ∀ x, R ≤ ‖x‖ → ‖K x‖ ≤ c) :
    ∀ᵐ x ∂μ, ConvolutionExistsAt f K x L μ := by
  have h (n : ℕ) : ∀ᵐ x ∂μ, x ∈ closedBall (0 : G) n → ConvolutionExistsAt f K x L μ := by
    obtain ⟨φ, hφ, hφ1, h1⟩ :=
      exists_continuous_one_on_compact (μ := μ) (isCompact_closedBall (0 : G) n)
    filter_upwards [(hf.integrable_prod_smul_convolution_integrand L hK hKc hφ
      hφ1).prod_right_ae] with x hx hxn
    simpa [ConvolutionExistsAt, h1 x hxn] using hx
  filter_upwards [ae_all_iff.2 h] with x hx
  obtain ⟨n, hn⟩ := exists_nat_ge ‖x‖
  exact hx n (mem_closedBall_zero_iff.2 hn)

end MeasureTheory

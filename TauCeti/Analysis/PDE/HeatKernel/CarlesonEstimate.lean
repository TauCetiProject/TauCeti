/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.HeatKernel.Basic
import TauCeti.Analysis.Convolution.ProductVariance
import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.PDE.HeatKernel.ApproximateIdentity
import TauCeti.Analysis.PDE.HeatKernel.Bounds
import TauCeti.Analysis.PDE.HeatKernel.OffDiagonal
import TauCeti.Analysis.PDE.HeatKernel.Smoothing
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# A Carleson estimate for the heat flow of a bounded function

Let `g` be a function bounded by `M`, with values in a real Hilbert space, and let `f ∈ L²`. At the
dyadic scale `2^{-k}` the difference `K_{(3/4) 4^{-k}} ⋆ g - K_{4^{-k}} ⋆ g` of two heat averages
of `g` is a piece of `g` with frequencies of size about `2^k`. These pieces are bounded, but their
squares need not be summable over `k` in `L²`. They are summable against the averages of `f` at
the same scales: with `d` the dimension,

`∑ₖ ∫ ‖K_{4^{-k}} ⋆ f‖² ‖K_{(3/4) 4^{-k}} ⋆ g - K_{4^{-k}} ⋆ g‖² ≤ 18 (3/2)^{d/2} M² ‖f‖₂²`

(`TauCeti.sum_integral_norm_heatKernel_convolution_sq_mul_norm_sub_sq_le`). This is the endpoint
estimate behind the `L²` bounds for paraproducts and resonant products with a bounded factor at
total regularity zero, where the terms of the series are only square-summable.

The usual proof combines the Carleson measure property of the pieces of `g` with the Carleson
embedding theorem and the Hardy–Littlewood maximal function of `f`. Here the estimate comes from
averaging alone. From the time `4^{-(k+1)}` to the time `4^{-k}` both functions are averaged
against the same kernel, and the loss of mass of `|K_t ⋆ f|² ‖K_t ⋆ g‖²`, corrected by `8 M²`
times that of `|K_t ⋆ f|²`, controls the `k`-th term
(`MeasureTheory.integral_sq_convolution_mul_norm_convolution_sub_sq_le`). These losses telescope.

## References

* L. Carleson, *Interpolations by bounded analytic functions and the corona problem*, Ann. of
  Math. (2) **76** (1962), 547–559 (Carleson measures).
* R. R. Coifman and Y. Meyer, *Au delà des opérateurs pseudo-différentiels*, Astérisque **57**
  (1978) (paraproducts with a bounded factor).
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Real Module
open scoped Convolution

variable {E F H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- One scale of the Carleson estimate: the loss of mass from the time `t / 4` to the time `t`
controls the difference of the heat averages of `g` at the times `3 t / 4` and `t`. -/
private theorem integral_sq_heatKernel_convolution_mul_norm_sub_sq_le {f : E → ℝ}
    (hf : MemLp f 2 volume) {g : E → H} {M : ℝ} (hg : MemLp g ⊤ volume)
    (hM : ∀ᵐ y, ‖g y‖ ≤ M) {t : ℝ} (ht : 0 < t) :
    ∫ x, (heatKernel t ⋆ f) x ^ 2 *
        ‖(heatKernel (3 / 4 * t) ⋆ g) x - (heatKernel t ⋆ g) x‖ ^ 2 ≤
      2 * (3 / 2) ^ ((finrank ℝ E : ℝ) / 2) *
        ((∫ x, (heatKernel (1 / 4 * t) ⋆ f) x ^ 2 * ‖(heatKernel (1 / 4 * t) ⋆ g) x‖ ^ 2) -
          (∫ x, (heatKernel t ⋆ f) x ^ 2 * ‖(heatKernel t ⋆ g) x‖ ^ 2) +
          8 * M ^ 2 * ((∫ x, (heatKernel (1 / 4 * t) ⋆ f) x ^ 2) -
            ∫ x, (heatKernel t ⋆ f) x ^ 2)) := by
  have h₄ : 0 < 1 / 4 * t := by positivity
  have h := integral_sq_convolution_mul_norm_convolution_sub_sq_le (μ := (volume : Measure E))
    (γ := heatKernel (3 / 4 * t)) (ρ := heatKernel (1 / 2 * t))
    (C := (3 / 2) ^ ((finrank ℝ E : ℝ) / 2))
    (fun x ↦ (heatKernel_pos (by positivity) x).le) (integral_heatKernel (by positivity))
    (fun x ↦ (heatKernel_pos (by positivity) x).le) (integral_heatKernel (by positivity))
    (fun x ↦ by
      have h := heatKernel_le_mul_heatKernel (by positivity : 0 < 1 / 2 * t)
        (by linarith : 1 / 2 * t ≤ 3 / 4 * t) x
      rwa [mul_div_mul_right _ _ ht.ne', show (3 / 4 : ℝ) / (1 / 2) = 3 / 2 by norm_num] at h)
    ((integrable_heatKernel h₄).aestronglyMeasurable.convolution (.lsmul ℝ ℝ)
      hg.aestronglyMeasurable)
    (.of_forall (norm_heatKernel_convolution_le h₄ hM))
    ((integrable_heatKernel h₄).memLp_convolution (.lsmul ℝ ℝ) hf one_le_two)
  rw [heatKernel_convolution_heatKernel_convolution (by positivity) h₄ one_le_two hf,
    heatKernel_convolution_heatKernel_convolution (by positivity) h₄ le_top hg,
    heatKernel_convolution_heatKernel_convolution (by positivity) h₄ le_top hg,
    show 3 / 4 * t + 1 / 4 * t = t by ring, show 1 / 2 * t + 1 / 4 * t = 3 / 4 * t by ring] at h
  exact h

/-- The Carleson estimate with a real-valued weight. -/
private theorem sum_integral_sq_heatKernel_convolution_mul_norm_sub_sq_le {f : E → ℝ}
    (hf : MemLp f 2 volume) {g : E → H} {M : ℝ} (hg : MemLp g ⊤ volume)
    (hM : ∀ᵐ y, ‖g y‖ ≤ M) (n : ℕ) :
    ∑ k ∈ Finset.range n, ∫ x, (heatKernel ((1 / 4) ^ k) ⋆ f) x ^ 2 *
        ‖(heatKernel (3 / 4 * (1 / 4) ^ k) ⋆ g) x - (heatKernel ((1 / 4) ^ k) ⋆ g) x‖ ^ 2 ≤
      18 * (3 / 2) ^ ((finrank ℝ E : ℝ) / 2) * M ^ 2 * ∫ x, f x ^ 2 := by
  set C : ℝ := (3 / 2) ^ ((finrank ℝ E : ℝ) / 2)
  set V : ℕ → E → ℝ := fun k ↦ heatKernel ((1 / 4) ^ k) ⋆ f
  set U : ℕ → E → H := fun k ↦ heatKernel ((1 / 4) ^ k) ⋆ g
  have ht (k : ℕ) : (0 : ℝ) < (1 / 4) ^ k := by positivity
  have hVL (k : ℕ) : MemLp (V k) 2 volume :=
    (integrable_heatKernel (ht k)).memLp_convolution _ hf one_le_two
  -- The masses `A k` at the times `4^{-k}` increase with `k`, and their increments control the sum.
  set A : ℕ → ℝ := fun k ↦ (∫ x, V k x ^ 2 * ‖U k x‖ ^ 2) + 8 * M ^ 2 * ∫ x, V k x ^ 2
  have hstep (k : ℕ) : ∫ x, V k x ^ 2 *
        ‖(heatKernel (3 / 4 * (1 / 4) ^ k) ⋆ g) x - U k x‖ ^ 2 ≤ 2 * C * (A (k + 1) - A k) := by
    refine (integral_sq_heatKernel_convolution_mul_norm_sub_sq_le hf hg hM (ht k)).trans_eq ?_
    simp only [A, V, U, pow_succ', C]
    ring
  have hV (k : ℕ) : ∫ x, V k x ^ 2 ≤ ∫ x, f x ^ 2 := by
    simp_rw [← sq_abs (f _), ← sq_abs (V k _), ← norm_eq_abs]
    rw [integral_norm_sq_eq_toReal_eLpNorm_sq (hVL k).aestronglyMeasurable,
      integral_norm_sq_eq_toReal_eLpNorm_sq hf.aestronglyMeasurable]
    gcongr
    · exact hf.eLpNorm_ne_top
    · simpa only [sub_self, mul_zero, rpow_zero, ENNReal.ofReal_one, one_mul] using
        eLpNorm_heatKernel_convolution_le (ht k) one_le_two le_rfl hf.aestronglyMeasurable
  have hVU (k : ℕ) : ∫ x, V k x ^ 2 * ‖U k x‖ ^ 2 ≤ M ^ 2 * ∫ x, V k x ^ 2 := by
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (.of_forall fun x ↦ by positivity)
      ((hVL k).integrable_sq.const_mul _) (.of_forall fun x ↦ ?_)
    dsimp only
    rw [mul_comm]
    gcongr
    exact norm_heatKernel_convolution_le (ht k) hM x
  have hA0 : 0 ≤ A 0 := add_nonneg (integral_nonneg fun x ↦ by positivity)
    (mul_nonneg (by positivity) (integral_nonneg fun x ↦ sq_nonneg _))
  calc _ ≤ ∑ k ∈ Finset.range n, 2 * C * (A (k + 1) - A k) := Finset.sum_le_sum fun k _ ↦ hstep k
    _ = 2 * C * (A n - A 0) := by rw [← Finset.mul_sum, Finset.sum_range_sub]
    _ ≤ 2 * C * (9 * M ^ 2 * ∫ x, f x ^ 2) := by
      gcongr
      nlinarith [hVU n, mul_le_mul_of_nonneg_left (hV n) (sq_nonneg M)]
    _ = _ := by ring

/-- **A Carleson estimate for the heat flow.** Let `f ∈ L²` and let `g`, with values in a real
Hilbert space, satisfy `‖g‖ ≤ M` almost everywhere. Weighted by the heat averages of `f` at the
same scales, the differences of heat averages of `g` at the scales `2^{-k}` are square-summable:
for every `n`, with `d` the dimension,
`∑_{k < n} ∫ ‖K_{4^{-k}} ⋆ f‖² ‖K_{(3/4) 4^{-k}} ⋆ g - K_{4^{-k}} ⋆ g‖²` is at most
`18 (3/2)^{d/2} M² ∫ ‖f‖²`. -/
theorem sum_integral_norm_heatKernel_convolution_sq_mul_norm_sub_sq_le {f : E → F}
    (hf : MemLp f 2 volume) {g : E → H} {M : ℝ} (hg : AEStronglyMeasurable g volume)
    (hM : ∀ᵐ y, ‖g y‖ ≤ M) (n : ℕ) :
    ∑ k ∈ Finset.range n, ∫ x, ‖(heatKernel ((1 / 4) ^ k) ⋆ f) x‖ ^ 2 *
        ‖(heatKernel (3 / 4 * (1 / 4) ^ k) ⋆ g) x - (heatKernel ((1 / 4) ^ k) ⋆ g) x‖ ^ 2 ≤
      18 * (3 / 2) ^ ((finrank ℝ E : ℝ) / 2) * M ^ 2 * ∫ x, ‖f x‖ ^ 2 := by
  have hg' : MemLp g ⊤ volume := memLp_top_of_bound hg M hM
  refine (Finset.sum_le_sum fun k _ ↦ ?_).trans
    (sum_integral_sq_heatKernel_convolution_mul_norm_sub_sq_le hf.norm hg' hM n)
  have ht : (0 : ℝ) < (1 / 4) ^ k := by positivity
  have hK (x : E) : ‖(heatKernel ((1 / 4) ^ k) ⋆ f) x‖ ≤
      (heatKernel ((1 / 4) ^ k) ⋆ fun y ↦ ‖f y‖) x := by
    refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (.of_forall fun y ↦ ?_))
    simp only [ContinuousLinearMap.lsmul_apply, norm_smul, smul_eq_mul,
      norm_of_nonneg (heatKernel_pos ht y).le]
  have hV : MemLp (heatKernel ((1 / 4) ^ k) ⋆ fun y ↦ ‖f y‖ : E → ℝ) 2 volume :=
    (integrable_heatKernel ht).memLp_convolution _ hf.norm one_le_two
  have hU {t : ℝ} (ht : 0 < t) : AEStronglyMeasurable (heatKernel t ⋆ g : E → H) volume :=
    (integrable_heatKernel ht).aestronglyMeasurable.convolution _ hg
  refine integral_mono_of_nonneg (.of_forall fun x ↦ by positivity)
    (hV.integrable_sq.mul_bdd (c := (M + M) ^ 2)
      (((hU (by positivity)).sub (hU ht)).norm.pow 2) (.of_forall fun x ↦ ?_))
    (.of_forall fun x ↦ ?_)
  · rw [norm_pow, norm_norm]
    gcongr
    exact (norm_sub_le _ _).trans <| add_le_add
      (norm_heatKernel_convolution_le (by positivity) hM x)
      (norm_heatKernel_convolution_le ht hM x)
  · dsimp only
    gcongr
    exact hK x

end TauCeti

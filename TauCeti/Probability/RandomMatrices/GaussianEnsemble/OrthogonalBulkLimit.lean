/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Pfaffian.SineKernel
public import TauCeti.Probability.RandomMatrices.GaussianEnsemble.Pfaffian
import TauCeti.Analysis.Calculus.UniformLimitsDeriv.Interpolation
import TauCeti.Analysis.Matrix.DeterminantBound.Pfaffian
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Bulk
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Primitive
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Sinc
import TauCeti.Probability.Pfaffian.Convergence
import TauCeti.Probability.RandomMatrices.GaussianEnsemble.BulkLimit
import TauCeti.Topology.UniformSpace.UniformConvergence.Bounded

/-!
# The bulk scaling limit of the Gaussian orthogonal ensemble

The eigenvalues of the Gaussian orthogonal ensemble (GOE) of even size `N = 2m` are a Pfaffian
point process with the matrix kernel `TauCeti.Probability.goeKernel m`. Near a point `E` of the
bulk, `|E| < 2`, the semicircle law has density `ρ(E) = √(4 - E²) / (2π)`, so that neighbouring
eigenvalues are at distance of order `h = (N ρ(E))⁻¹ = 2π / (N √(4 - E²))`. The rescaled eigenvalues
`N ρ(E) (λᵢ - E)` have the matrix kernel `TauCeti.Probability.goeRescaledKernel m E h`. This file
proves that these kernels converge, locally uniformly as `m → ∞`, to the matrix sine kernel
`TauCeti.goeSineKernel`

`K(x, y) = !![-S'(t), S(t); -S(t), ∫₀ᵗ S(u) du - sign(t) / 2]`, `S(t) = sin (π t) / (π t)`,
`t = x - y`,

which does not depend on `E`. Consequently the correlation functions of the rescaled eigenvalues
converge to the Pfaffians `pf [K(xᵢ, xⱼ)]`, and the probability that no rescaled eigenvalue lies in
a bounded set converges to the Fredholm Pfaffian of `K` on this set.

The upper right entry of the kernel is the kernel of the Hermite functions, whose limit is the sine
kernel (`TauCeti.Probability.tendstoLocallyUniformly_hermiteKernel_bulk`), plus the correction
`m φ₂ₘ₋₁(x) (ε φ₂ₘ)(y)`. In the bulk the Hermite functions `φ₂ₘ₋₁` of the ensemble are bounded, and
the primitive `ε φ₂ₘ` is `O(1 / m)` by the oscillation of `φ₂ₘ`; so the correction is bounded and
disappears after multiplication by `h`. The lower right entry is a primitive of the upper right one.
The upper left entry contains the derivative of the kernel of the Hermite functions. It converges
because the kernels themselves converge and their second derivatives, which the Hermite equation
expresses in terms of the kernels, are bounded after rescaling.

## Main results

* `TauCeti.Probability.tendstoLocallyUniformly_goeRescaledKernel_bulk`: the limit of the matrix
  kernels.
* `TauCeti.Probability.tendstoLocallyUniformly_kernelPfaffian_goeRescaledKernel_bulk`: the limit of
  the correlation functions, uniformly on compact sets.
* `TauCeti.Probability.tendsto_lintegral_sum_embedding_orderedEigenvalues_goeMeasure_bulk`: the
  limit of the expected sums of a function over the `k`-tuples of distinct rescaled eigenvalues.
* `TauCeti.Probability.tendsto_lintegral_particleCount_orderedEigenvalues_goeMeasure_bulk`: the
  expected number of rescaled eigenvalues in a bounded set tends to its Lebesgue measure.
* `TauCeti.Probability.tendsto_measureReal_goeMeasure_particleCount_bulk_eq_zero`,
  `TauCeti.Probability.tendsto_measureReal_forall_eigenvalues_gaussianEnsemble_one_bulk_notMem`:
  the limit of the gap probabilities, under the GOE measure and for GOE matrices in Gaussian
  coordinates.
* `TauCeti.Probability.kernelPfaffian_goeSineKernel_nonneg`: the Pfaffians of the matrix sine kernel
  are nonnegative.

## References

* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*,
  Cambridge University Press (2010), Theorem 3.1.6 and §3.9.
* M. L. Mehta, *Random Matrices*, 3rd ed., Pure and Applied Mathematics 142, Elsevier (2004),
  Chapter 7.
* C. A. Tracy, H. Widom, *Correlation functions, cluster functions, and spacing distributions for
  random matrices*, J. Statist. Phys. 92 (1998), 809–835.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set Real Function Matrix selfAdjoint
open scoped ENNReal NNReal

namespace TauCeti.Probability

variable {E : ℝ}

/-! ### The scale -/

/-- The step `h = 2π / (N √(4 - E²))` of the eigenvalue variable per unit of mean spacing at `E`,
for the size `N = 2m`. -/
private def goeStep (E : ℝ) (m : ℕ) : ℝ := 2 * π / ((2 * m : ℕ) * √(4 - E ^ 2))

private theorem goeStep_def (E : ℝ) (m : ℕ) :
    goeStep E m = 2 * π / ((2 * m : ℕ) * √(4 - E ^ 2)) := rfl

private theorem sqrt_four_sub_sq_pos (hE : |E| < 2) : 0 < √(4 - E ^ 2) :=
  sqrt_pos.2 (by nlinarith [abs_nonneg E, sq_abs E])

private theorem goeStep_nonneg (E : ℝ) (m : ℕ) : 0 ≤ goeStep E m := by
  rw [goeStep]
  positivity

private theorem goeStep_pos (hE : |E| < 2) {m : ℕ} (hm : 1 ≤ m) : 0 < goeStep E m := by
  have := sqrt_four_sub_sq_pos hE
  rw [goeStep]
  positivity

/-- `h m = π / √(4 - E²)` does not depend on `m`. -/
private theorem goeStep_mul {m : ℕ} (hm : 1 ≤ m) : goeStep E m * m = π / √(4 - E ^ 2) := by
  have hm' : (m : ℝ) ≠ 0 := by positivity
  rw [goeStep, Nat.cast_mul, Nat.cast_ofNat, mul_assoc, mul_div_mul_left _ _ two_ne_zero,
    div_mul_eq_mul_div, mul_comm (m : ℝ), mul_div_mul_right _ _ hm']

private theorem tendsto_goeStep (E : ℝ) : Tendsto (goeStep E) atTop (𝓝 0) := by
  have h : Tendsto (fun m : ℕ ↦ π / √(4 - E ^ 2) * (m : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_nhds_zero_nat.const_mul (π / √(4 - E ^ 2))
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm' : (m : ℝ) ≠ 0 := by positivity
  rw [← goeStep_mul hm, mul_inv_cancel_right₀ hm']

/-- The rescaled windows `E + h [-R, R]` lie in every neighbourhood `[-b, b]` of `E`. -/
private theorem eventually_abs_add_goeStep_mul_le {b : ℝ} (hb : |E| < b) (R : ℝ) :
    ∀ᶠ m : ℕ in atTop, ∀ u, |u| ≤ R → |E + goeStep E m * u| ≤ b := by
  have h : Tendsto (fun m ↦ |E| + goeStep E m * R) atTop (𝓝 |E|) := by
    simpa using ((tendsto_goeStep E).mul_const R).const_add |E|
  filter_upwards [h.eventually (gt_mem_nhds hb)] with m hm u hu
  refine (abs_add_le _ _).trans ((add_le_add_right ?_ _).trans hm.le)
  rw [abs_mul, abs_of_nonneg (goeStep_nonneg E m)]
  exact mul_le_mul_of_nonneg_left hu (goeStep_nonneg E m)

/-- The chain rule for the affine change of variables `v ↦ E + h v`. -/
private theorem hasDerivAt_comp_add_goeStep_mul {f : ℝ → ℝ} {f' v : ℝ} (m : ℕ)
    (hf : HasDerivAt f f' (E + goeStep E m * v)) :
    HasDerivAt (fun v ↦ f (E + goeStep E m * v)) (goeStep E m * f') v :=
  (hf.comp v (((hasDerivAt_id v).const_mul (goeStep E m)).const_add E)).congr_deriv
    (by rw [mul_one, mul_comm])

/-! ### Uniform bounds for the Hermite functions of the ensemble -/

private theorem sqrt_two_mul_div_two (m : ℕ) : √((2 * m : ℕ) / 2) = √m := by
  rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_cancel_left₀ _ two_ne_zero]

/-- For `b < 2`, the points `√m y`, `|y| ≤ b`, lie in the bulk of `ψₖ` for `k ≥ 2m - 1`. -/
private theorem exists_eventually_abs_sqrt_mul_le {b : ℝ} (hb : b < 2) :
    ∃ c < 1, ∀ᶠ m : ℕ in atTop, ∀ k : ℕ, 2 * m ≤ k + 1 → ∀ y, |y| ≤ b →
      |√m * y| ≤ c * √(2 * k + 1) := by
  refine ⟨(b + 2) / 4, by linarith, ?_⟩
  obtain ⟨M, hM⟩ := exists_nat_gt (((b + 2) / 4) ^ 2 / (((b + 2) / 2) ^ 2 - b ^ 2))
  filter_upwards [eventually_ge_atTop M] with m hm k hk y hy
  have hb0 : 0 ≤ b := (abs_nonneg y).trans hy
  have hpos : 0 < ((b + 2) / 2) ^ 2 - b ^ 2 := by nlinarith
  have hmM : ((b + 2) / 4) ^ 2 ≤ m * (((b + 2) / 2) ^ 2 - b ^ 2) :=
    ((div_lt_iff₀ hpos).1 hM).le.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hm) hpos.le)
  have hk' : 4 * (m : ℝ) - 1 ≤ 2 * k + 1 := by
    have : (2 * m : ℝ) ≤ k + 1 := by exact_mod_cast hk
    linarith
  rw [abs_mul, abs_of_nonneg (sqrt_nonneg _)]
  refine (mul_le_mul_of_nonneg_left hy (sqrt_nonneg _)).trans
    ((sq_le_sq₀ (by positivity) (by positivity)).1 ?_)
  rw [mul_pow, mul_pow, sq_sqrt (Nat.cast_nonneg m), sq_sqrt (by positivity)]
  nlinarith [sq_nonneg ((b + 2) / 4)]

/-- **The Hermite functions of the ensemble are bounded in the bulk**: for `b < 2`, the functions
`φₖ` of the size `2m` ensemble with `k ≥ 2m - 1` are bounded on `[-b, b]`, uniformly in `m`. -/
private theorem exists_eventually_sq_hermiteEnsembleFunction_le {b : ℝ} (hb : b < 2) :
    ∃ C, ∀ᶠ m : ℕ in atTop, ∀ k : ℕ, 2 * m ≤ k + 1 → ∀ y, |y| ≤ b →
      hermiteEnsembleFunction (2 * m) k y ^ 2 ≤ C := by
  obtain ⟨c, hc, hbulk⟩ := exists_eventually_abs_sqrt_mul_le hb
  obtain ⟨C, hC⟩ := exists_eventually_forall_sqrt_mul_hermiteFunction_sq_add_le hc
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 hC
  refine ⟨C, ?_⟩
  filter_upwards [hbulk, eventually_ge_atTop (k₀ + 1)] with m hm hmk k hk y hy
  have h := hk₀ k (by omega) _ (hm k hk y hy)
  rw [hermiteEnsembleFunction_def, sqrt_two_mul_div_two, mul_pow, sq_sqrt (sqrt_nonneg _)]
  have hmk' : (m : ℝ) ≤ 2 * k + 1 := by exact_mod_cast (by omega : m ≤ 2 * k + 1)
  exact ((mul_le_mul_of_nonneg_right (sqrt_le_sqrt hmk') (sq_nonneg _)).trans
    (le_add_of_nonneg_right (by positivity))).trans h

/-- The mean primitive of `φ₂ₘ` as an integral of the Hermite function `ψ₂ₘ`. -/
private theorem meanPrimitive_hermiteEnsembleFunction_eq {m : ℕ} (hm : 1 ≤ m) (y : ℝ) :
    meanPrimitive (hermiteEnsembleFunction (2 * m) (2 * m)) y =
      √√m * ((√m)⁻¹ * ∫ t in (0)..(√m * y), hermiteFunction (2 * m) t) := by
  have hs : √(m : ℝ) ≠ 0 := (sqrt_pos.2 (by positivity)).ne'
  rw [hermiteEnsembleFunction_eq_dilatedHermiteFunction, sqrt_two_mul_div_two,
    meanPrimitive_eq_intervalIntegral_of_even (integrable_dilatedHermiteFunction _ _) fun x ↦ by
      rw [dilatedHermiteFunction_neg, (even_two_mul m).neg_one_pow, one_mul]]
  simp only [dilatedHermiteFunction_def]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (hermiteFunction (2 * m)) hs, mul_zero, smul_eq_mul]

/-- **The mean primitive of `φ₂ₘ` is `O(1 / m)` in the bulk.** -/
private theorem exists_eventually_mul_abs_meanPrimitive_le {b : ℝ} (hb : b < 2) :
    ∃ C, ∀ᶠ m : ℕ in atTop, ∀ y, |y| ≤ b →
      m * |meanPrimitive (hermiteEnsembleFunction (2 * m) (2 * m)) y| ≤ C := by
  obtain ⟨c, hc, hbulk⟩ := exists_eventually_abs_sqrt_mul_le hb
  obtain ⟨C, hC⟩ := exists_eventually_forall_abs_integral_hermiteFunction_le hc
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 hC
  refine ⟨C, ?_⟩
  filter_upwards [hbulk, eventually_ge_atTop (k₀ + 1)] with m hm hmk y hy
  have hm1 : 1 ≤ m := by omega
  have h := hk₀ (2 * m) (by omega) _ (hm (2 * m) (by omega) y hy)
  rw [meanPrimitive_hermiteEnsembleFunction_eq hm1]
  set I := ∫ t in (0)..(√m * y), hermiteFunction (2 * m) t
  set s : ℝ := 2 * (2 * m : ℕ) + 1
  have hs0 : 0 < s := by positivity
  have hms : (m : ℝ) ≤ s := by
    have : (m : ℝ) ≤ 2 * (2 * m : ℕ) + 1 := by exact_mod_cast (by omega : m ≤ 2 * (2 * m) + 1)
    exact this
  have hq : 0 < √√s := sqrt_pos.2 (sqrt_pos.2 hs0)
  have hq4 : √√s * √√s * (√√s * √√s) = s := by
    rw [mul_self_sqrt (sqrt_nonneg _), mul_self_sqrt hs0.le]
  have hsm : 0 < √(m : ℝ) := sqrt_pos.2 (by positivity)
  have hms' : √(m : ℝ) ≤ √√s * √√s := by
    rw [mul_self_sqrt (sqrt_nonneg _)]
    exact sqrt_le_sqrt hms
  calc (m : ℝ) * |√√m * ((√m)⁻¹ * I)| = √m * √√m * |I| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (sqrt_nonneg _), abs_of_pos (inv_pos.2 hsm)]
        nth_rw 1 [← mul_self_sqrt (Nat.cast_nonneg (α := ℝ) m)]
        field_simp
    _ ≤ √√s * √√s * √√s * |I| := by
        have h2 : √√(m : ℝ) ≤ √√s := sqrt_le_sqrt (sqrt_le_sqrt hms)
        gcongr
    _ ≤ C := by
        refine le_of_mul_le_mul_right ?_ hq
        calc √√s * √√s * √√s * |I| * √√s = s * |I| := by linear_combination |I| * hq4
          _ ≤ C * √√s := h

/-- The rank-one corrections in the entries of the GOE kernel are bounded in the bulk. -/
private theorem exists_eventually_abs_rankOne_le {b : ℝ} (hb : b < 2) :
    ∃ C, ∀ᶠ m : ℕ in atTop, ∀ x y, |x| ≤ b → |y| ≤ b →
      |m * hermiteEnsembleFunction (2 * m) (2 * m - 1) x *
          meanPrimitive (hermiteEnsembleFunction (2 * m) (2 * m)) y| ≤ C ∧
        |hermiteEnsembleFunction (2 * m) (2 * m - 1) x *
          hermiteEnsembleFunction (2 * m) (2 * m) y| ≤ C := by
  obtain ⟨C₁, h₁⟩ := exists_eventually_sq_hermiteEnsembleFunction_le hb
  obtain ⟨C₂, h₂⟩ := exists_eventually_mul_abs_meanPrimitive_le hb
  refine ⟨max (√C₁ * C₂) (√C₁ * √C₁), ?_⟩
  filter_upwards [h₁, h₂] with m hm₁ hm₂ x y hx hy
  have hφ {k : ℕ} (hk : 2 * m ≤ k + 1) {z : ℝ} (hz : |z| ≤ b) :
      |hermiteEnsembleFunction (2 * m) k z| ≤ √C₁ := abs_le_sqrt (hm₁ k hk z hz)
  constructor
  · rw [mul_assoc, mul_left_comm, abs_mul, abs_mul, Nat.abs_cast]
    exact (mul_le_mul (hφ (by omega) hx) (hm₂ y hy) (by positivity) (sqrt_nonneg _)).trans
      (le_max_left _ _)
  · rw [abs_mul]
    exact (mul_le_mul (hφ (by omega) hx) (hφ (by omega) hy) (abs_nonneg _) (sqrt_nonneg _)).trans
      (le_max_right _ _)

/-! ### The Hermite kernel -/

/-- The bulk limit of the Hermite kernel along the even sizes, uniformly on boxes. -/
private theorem eventually_abs_goeStep_mul_hermiteKernel_sub_le (hE : |E| < 2) (R : ℝ) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ m : ℕ in atTop, ∀ u v, |u| ≤ R → |v| ≤ R →
      |goeStep E m * hermiteKernel (2 * m) (E + goeStep E m * u) (E + goeStep E m * v) -
        sineKernel u v| ≤ ε := by
  have hK := (tendstoLocallyUniformly_iff_forall_isCompact.1
    (tendstoLocallyUniformly_hermiteKernel_bulk hE)) (Icc (-R) R ×ˢ Icc (-R) R)
    (isCompact_Icc.prod isCompact_Icc)
  have hn : Tendsto (fun m : ℕ ↦ 2 * m - 1) atTop atTop :=
    tendsto_atTop_mono (fun m ↦ (by omega : m - 1 ≤ 2 * m - 1)) (tendsto_sub_atTop_nat 1)
  filter_upwards [hn.eventually (Metric.tendstoUniformlyOn_iff.1 hK ε hε), eventually_ge_atTop 1]
    with m hm hm1 u v hu hv
  have h := hm (u, v) ⟨abs_le.1 hu, abs_le.1 hv⟩
  have hsize : 2 * m - 1 + 1 = 2 * m := by omega
  have hcast : ((2 * m - 1 : ℕ) : ℝ) + 1 = (2 * m : ℕ) := by
    rw [← Nat.cast_add_one, hsize]
  simp only [uncurry_apply_pair, hcast, hsize, ← goeStep_def] at h
  rw [dist_comm, Real.dist_eq] at h
  exact h.le

/-- Second derivatives of the Hermite kernel: for `y² ≤ 4`,
`|∑_{k < 2m} φₖ(x) φₖ''(y)| ≤ 4 m² √K(x, x) √K(y, y)`, by the Hermite equation and the
Cauchy–Schwarz inequality. -/
private theorem abs_sum_hermiteEnsembleFunction_mul_le (m : ℕ) (x : ℝ) {y : ℝ} (hy : |y| ≤ 2) :
    |∑ k ∈ Finset.range (2 * m), hermiteEnsembleFunction (2 * m) k x *
        (m * (m * y ^ 2 - (2 * k + 1)) * hermiteEnsembleFunction (2 * m) k y)| ≤
      4 * m ^ 2 * (√(hermiteKernel (2 * m) x x) * √(hermiteKernel (2 * m) y y)) := by
  have hy2 : y ^ 2 ≤ 4 := by nlinarith [abs_nonneg y, sq_abs y]
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.range (2 * m))
    (fun k ↦ |hermiteEnsembleFunction (2 * m) k x|)
    fun k ↦ |hermiteEnsembleFunction (2 * m) k y|
  simp only [pow_two, abs_mul_abs_self, ← hermiteKernel_eq_sum] at hcs
  have h4 := mul_le_mul_of_nonneg_left hcs (by positivity : 0 ≤ 4 * (m : ℝ) ^ 2)
  rw [Finset.mul_sum] at h4
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k hk ↦ ?_).trans h4)
  have hk' : (k : ℝ) + 1 ≤ 2 * m := by exact_mod_cast Finset.mem_range.1 hk
  have hcoef : |m * (m * y ^ 2 - (2 * k + 1))| ≤ 4 * (m : ℝ) ^ 2 := by
    rw [abs_mul, Nat.abs_cast, show 4 * (m : ℝ) ^ 2 = m * (4 * m) by ring]
    refine mul_le_mul_of_nonneg_left (abs_le.2 ⟨?_, ?_⟩) (Nat.cast_nonneg m)
    · nlinarith [sq_nonneg y, Nat.cast_nonneg (α := ℝ) m]
    · nlinarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) k]
  rw [abs_mul, abs_mul, mul_left_comm]
  exact mul_le_mul_of_nonneg_right hcoef (by positivity)

/-! ### The entries of the rescaled kernel -/

/-- The upper right entry of the rescaled GOE kernel tends to the sine kernel, uniformly on
boxes. -/
private theorem eventually_abs_goeRescaledKernel_zero_one_sub_le (hE : |E| < 2) (R : ℝ) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ m : ℕ in atTop, ∀ u v, |u| ≤ R → |v| ≤ R →
      |goeStep E m * goeKernel m (E + goeStep E m * u) (E + goeStep E m * v) 0 1 -
        sineKernel u v| ≤ ε := by
  obtain ⟨b, hEb, hb⟩ := exists_between hE
  obtain ⟨C, hC⟩ := exists_eventually_abs_rankOne_le hb
  have hlim : Tendsto (fun m ↦ goeStep E m * C) atTop (𝓝 0) := by
    simpa using (tendsto_goeStep E).mul_const C
  filter_upwards [eventually_abs_goeStep_mul_hermiteKernel_sub_le hE R (half_pos hε), hC,
    eventually_abs_add_goeStep_mul_le hEb R, hlim.eventually (gt_mem_nhds (half_pos hε))]
    with m hK hr hm hsmall u v hu hv
  have h1 := abs_le.1 (hK u v hu hv)
  have h2 : |goeStep E m * (m * hermiteEnsembleFunction (2 * m) (2 * m - 1) (E + goeStep E m * u) *
      meanPrimitive (hermiteEnsembleFunction (2 * m) (2 * m)) (E + goeStep E m * v))| ≤ ε / 2 := by
    rw [abs_mul, abs_of_nonneg (goeStep_nonneg E m)]
    exact (mul_le_mul_of_nonneg_left (hr _ _ (hm u hu) (hm v hv)).1 (goeStep_nonneg E m)).trans
      hsmall.le
  have h2' := abs_le.1 h2
  rw [goeKernel_apply_zero_one, mul_add]
  exact abs_le.2 ⟨by linarith [h1.1, h2'.1], by linarith [h1.2, h2'.2]⟩

/-- The integrated lower right entry of the rescaled GOE kernel tends to `∫₀^{u - v} S`, uniformly
on boxes. -/
private theorem eventually_abs_goeKernel_one_one_sub_le (hE : |E| < 2) {R : ℝ} (hR : 0 < R)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ m : ℕ in atTop, ∀ u v, |u| ≤ R → |v| ≤ R →
      |goeKernel m (E + goeStep E m * u) (E + goeStep E m * v) 1 1 - goeSineKernel u v 1 1| ≤
        ε := by
  filter_upwards [eventually_abs_goeRescaledKernel_zero_one_sub_le hE R
    (div_pos hε (mul_pos two_pos hR)), eventually_ge_atTop 1] with m hm hm1 u v hu hv
  have hh := goeStep_pos hE hm1
  -- both entries are primitives of the upper right entries, with the same jump on the diagonal
  have hsign : SignType.sign (E + goeStep E m * u - (E + goeStep E m * v)) =
      SignType.sign (u - v) := by
    rw [add_sub_add_left_eq_sub, ← mul_sub, sign_mul, sign_pos hh, one_mul]
  have hcv : ∫ t in (E + goeStep E m * v)..(E + goeStep E m * u),
      goeKernel m t (E + goeStep E m * v) 0 1 =
        ∫ s in v..u, goeStep E m * goeKernel m (E + goeStep E m * s) (E + goeStep E m * v) 0 1 := by
    rw [intervalIntegral.integral_const_mul]
    exact (intervalIntegral.smul_integral_comp_add_mul
      (fun t ↦ goeKernel m t (E + goeStep E m * v) 0 1) _ _).symm
  have hS : ∫ t in (0)..(u - v), sinc (π * t) = ∫ s in v..u, sineKernel s v := by
    simp only [sineKernel_def]
    rw [intervalIntegral.integral_comp_sub_right (fun t ↦ sinc (π * t)) v, sub_self]
  have hF : Continuous fun s ↦
      goeStep E m * goeKernel m (E + goeStep E m * s) (E + goeStep E m * v) 0 1 := by
    simp only [goeKernel_apply_zero_one, hermiteKernel_eq_sum]
    fun_prop
  have hS' : Continuous fun s ↦ sineKernel s v :=
    continuous_sineKernel.comp (continuous_id.prodMk continuous_const)
  rw [goeKernel_apply_one_one_eq_integral, goeSineKernel_apply_one_one, hsign, hcv, hS,
    sub_sub_sub_cancel_right,
    ← intervalIntegral.integral_sub (hF.intervalIntegrable _ _) (hS'.intervalIntegrable _ _)]
  have hbox {s : ℝ} (hs : s ∈ uIoc v u) : |s| ≤ R :=
    abs_le.2 (uIcc_subset_Icc (abs_le.1 hv) (abs_le.1 hu) (uIoc_subset_uIcc hs))
  have huv : |u - v| ≤ 2 * R := (abs_sub _ _).trans (by linarith)
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := v) (b := u)
    (f := fun s ↦ goeStep E m * goeKernel m (E + goeStep E m * s) (E + goeStep E m * v) 0 1 -
      sineKernel s v) fun s hs ↦ (Real.norm_eq_abs _).trans_le (hm s v (hbox hs) hv)
  rw [Real.norm_eq_abs] at hint
  refine hint.trans ?_
  calc ε / (2 * R) * |u - v| ≤ ε / (2 * R) * (2 * R) := by gcongr
    _ = ε := div_mul_cancel₀ _ (by positivity)

/-- The function whose limit gives the upper left entry: the difference of the rescaled Hermite
kernel and the sine kernel. -/
private def hermiteDefect (E : ℝ) (m : ℕ) (p : ℝ × ℝ) : ℝ :=
  goeStep E m * hermiteKernel (2 * m) (E + goeStep E m * p.1) (E + goeStep E m * p.2) -
    sineKernel p.1 p.2

/-- The derivative of `hermiteDefect` in the second variable. -/
private def hermiteDefectDeriv (E : ℝ) (m : ℕ) (p : ℝ × ℝ) : ℝ :=
  goeStep E m ^ 2 * ∑ k ∈ Finset.range (2 * m),
      hermiteEnsembleFunction (2 * m) k (E + goeStep E m * p.1) *
        deriv (hermiteEnsembleFunction (2 * m) k) (E + goeStep E m * p.2) +
    deriv (fun t ↦ sinc (π * t)) (p.1 - p.2)

private theorem contDiff_sinc_pi_mul {n : WithTop ℕ∞} : ContDiff ℝ n fun t ↦ sinc (π * t) := by
  fun_prop

private theorem hasDerivAt_hermiteDefect (E : ℝ) (m : ℕ) (u v : ℝ) :
    HasDerivAt (fun v ↦ hermiteDefect E m (u, v)) (hermiteDefectDeriv E m (u, v)) v := by
  have hφ (k : ℕ) : HasDerivAt
      (fun v ↦ hermiteEnsembleFunction (2 * m) k (E + goeStep E m * v))
      (goeStep E m * deriv (hermiteEnsembleFunction (2 * m) k) (E + goeStep E m * v)) v := by
    have hd : DifferentiableAt ℝ (hermiteEnsembleFunction (2 * m) k) (E + goeStep E m * v) := by
      rw [hermiteEnsembleFunction_eq_dilatedHermiteFunction]
      exact (hasDerivAt_dilatedHermiteFunction _ k _).differentiableAt
    exact hasDerivAt_comp_add_goeStep_mul m hd.hasDerivAt
  have hS : HasDerivAt (fun v ↦ sineKernel u v) (-deriv (fun t ↦ sinc (π * t)) (u - v)) v := by
    simp only [sineKernel_def]
    exact ((contDiff_sinc_pi_mul.differentiable one_ne_zero) (u - v)).hasDerivAt.comp_const_sub u v
  simp only [hermiteDefect, hermiteKernel_eq_sum]
  refine (((HasDerivAt.fun_sum fun k _ ↦ (hφ k).const_mul _).const_mul _).sub hS).congr_deriv ?_
  rw [hermiteDefectDeriv, sub_neg_eq_add, pow_two, mul_assoc]
  simp only [Finset.mul_sum, mul_left_comm (goeStep E m)]

/-- The derivative of `hermiteDefectDeriv` in the second variable, by the Hermite equation. -/
private theorem hasDerivAt_hermiteDefectDeriv (E : ℝ) (m : ℕ) (u v : ℝ) :
    HasDerivAt (fun v ↦ hermiteDefectDeriv E m (u, v))
      (goeStep E m ^ 3 * ∑ k ∈ Finset.range (2 * m),
          hermiteEnsembleFunction (2 * m) k (E + goeStep E m * u) *
            (m * (m * (E + goeStep E m * v) ^ 2 - (2 * k + 1)) *
              hermiteEnsembleFunction (2 * m) k (E + goeStep E m * v)) -
        deriv (deriv fun t ↦ sinc (π * t)) (u - v)) v := by
  have hφ (k : ℕ) : HasDerivAt
      (fun v ↦ deriv (hermiteEnsembleFunction (2 * m) k) (E + goeStep E m * v))
      (goeStep E m * (m * (m * (E + goeStep E m * v) ^ 2 - (2 * k + 1)) *
        hermiteEnsembleFunction (2 * m) k (E + goeStep E m * v))) v := by
    have hd := hasDerivAt_deriv_dilatedHermiteFunction √m k (E + goeStep E m * v)
    rw [mul_pow, sq_sqrt (Nat.cast_nonneg m), ← sqrt_two_mul_div_two,
      ← hermiteEnsembleFunction_eq_dilatedHermiteFunction] at hd
    exact hasDerivAt_comp_add_goeStep_mul m hd
  have hS : HasDerivAt (fun v ↦ deriv (fun t ↦ sinc (π * t)) (u - v))
      (-deriv (deriv fun t ↦ sinc (π * t)) (u - v)) v :=
    (contDiff_sinc_pi_mul.differentiable_deriv_two (u - v)).hasDerivAt.comp_const_sub u v
  simp only [hermiteDefectDeriv]
  refine (((HasDerivAt.fun_sum fun k _ ↦ (hφ k).const_mul _).const_mul _).add hS).congr_deriv ?_
  rw [← sub_eq_add_neg, pow_succ (goeStep E m) 2, mul_assoc]
  simp only [Finset.mul_sum, mul_left_comm (goeStep E m)]

/-- The second derivatives of the rescaled Hermite kernels are bounded on boxes. -/
private theorem exists_eventually_abs_second_deriv_le (hE : |E| < 2) (R : ℝ) :
    ∃ C, ∀ᶠ m : ℕ in atTop, ∀ u v, |u| ≤ R → |v| ≤ R →
      |goeStep E m ^ 3 * ∑ k ∈ Finset.range (2 * m),
          hermiteEnsembleFunction (2 * m) k (E + goeStep E m * u) *
            (m * (m * (E + goeStep E m * v) ^ 2 - (2 * k + 1)) *
              hermiteEnsembleFunction (2 * m) k (E + goeStep E m * v))| ≤ C := by
  refine ⟨4 * (π / √(4 - E ^ 2)) ^ 2 * 2, ?_⟩
  filter_upwards [eventually_abs_goeStep_mul_hermiteKernel_sub_le hE R one_pos,
    eventually_abs_add_goeStep_mul_le hE R, eventually_ge_atTop 1] with m hK hm hm1 u v hu hv
  have hh := goeStep_nonneg E m
  -- the rescaled kernel is at most `2` on the diagonal
  have hdiag {w : ℝ} (hw : |w| ≤ R) : √(goeStep E m) *
      √(hermiteKernel (2 * m) (E + goeStep E m * w) (E + goeStep E m * w)) ≤ √2 := by
    rw [← sqrt_mul hh]
    refine sqrt_le_sqrt ?_
    have h := (abs_le.1 (hK w w hw hw)).2
    rw [sineKernel_self] at h
    linarith
  rw [abs_mul, abs_of_nonneg (pow_nonneg hh 3)]
  refine (mul_le_mul_of_nonneg_left (abs_sum_hermiteEnsembleFunction_mul_le m _ (hm v hv))
    (pow_nonneg hh 3)).trans ?_
  rw [← goeStep_mul hm1]
  calc _ = 4 * (goeStep E m * m) ^ 2 * (√(goeStep E m) * √(goeStep E m) *
        (√(hermiteKernel (2 * m) (E + goeStep E m * u) (E + goeStep E m * u)) *
          √(hermiteKernel (2 * m) (E + goeStep E m * v) (E + goeStep E m * v)))) := by
        rw [mul_self_sqrt hh]
        ring
    _ ≤ 4 * (goeStep E m * m) ^ 2 * (√2 * √2) := by
        rw [mul_mul_mul_comm (√(goeStep E m))]
        gcongr
        · exact hdiag hu
        · exact hdiag hv
    _ = _ := by rw [mul_self_sqrt zero_le_two]

/-- The derivatives of the rescaled Hermite kernels converge locally uniformly: the kernels do,
and their second derivatives are locally bounded. -/
private theorem tendstoLocallyUniformly_hermiteDefectDeriv (hE : |E| < 2) :
    TendstoLocallyUniformly (hermiteDefectDeriv E) 0 atTop := by
  refine TendstoLocallyUniformly.hasDerivAt_zero_of_holderOnWith one_pos ?_
    (.of_forall fun m ↦ hasDerivAt_hermiteDefect E m) fun p ↦ ?_
  · rw [Metric.tendstoLocallyUniformly_iff]
    refine fun ε hε p ↦ ⟨_, Metric.closedBall_mem_nhds p one_pos, ?_⟩
    filter_upwards [eventually_abs_goeStep_mul_hermiteKernel_sub_le hE (‖p‖ + 1) (half_pos hε)]
      with m hm q hq
    have hq' : ‖q‖ ≤ ‖p‖ + 1 := norm_le_norm_add_const_of_dist_le hq
    rw [Pi.zero_apply, dist_comm, dist_zero_right, Real.norm_eq_abs]
    exact (hm q.1 q.2 ((norm_fst_le q).trans hq') ((norm_snd_le q).trans hq')).trans_lt
      (half_lt_self hε)
  · obtain ⟨C, hC⟩ := exists_eventually_abs_second_deriv_le hE (‖p‖ + 1)
    obtain ⟨C', hC'⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Icc (-(2 * (‖p‖ + 1))) (2 * (‖p‖ + 1)))
      ((contDiff_sinc_pi_mul (n := 1 + 1)).deriv'.continuous_deriv le_rfl).continuousOn
    refine ⟨(C + C').toNNReal, _, Metric.closedBall_mem_nhds p one_pos, ?_⟩
    filter_upwards [hC] with m hm x
    rcases le_or_gt |x| (‖p‖ + 1) with hx | hx
    · have hsub : {y | (x, y) ∈ Metric.closedBall p 1} ⊆ Icc (-(‖p‖ + 1)) (‖p‖ + 1) := fun y hy ↦
        abs_le.1 ((norm_snd_le (x, y)).trans (norm_le_norm_add_const_of_dist_le hy))
      refine (LipschitzOnWith.holderOnWith ?_).mono hsub
      refine (convex_Icc _ _).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
        (fun v _ ↦ (hasDerivAt_hermiteDefectDeriv E m x v).hasDerivWithinAt) fun v hv ↦ ?_
      have hv' : |v| ≤ ‖p‖ + 1 := abs_le.2 hv
      rw [← NNReal.coe_le_coe, coe_nnNorm]
      refine le_trans ?_ (Real.le_coe_toNNReal _)
      refine (norm_sub_le _ _).trans (add_le_add (hm x v hx hv') (hC' _ (abs_le.1 ?_)))
      exact (abs_sub _ _).trans (by linarith)
    · exact fun y hy ↦ absurd ((norm_fst_le (x, y)).trans (norm_le_norm_add_const_of_dist_le hy))
        (not_le.2 hx)

/-- The upper left entry of the rescaled GOE kernel tends to `-S'(u - v)`, uniformly on boxes. -/
private theorem eventually_abs_goeRescaledKernel_zero_zero_sub_le (hE : |E| < 2) (R : ℝ) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ m : ℕ in atTop, ∀ u v, |u| ≤ R → |v| ≤ R →
      |goeStep E m ^ 2 * goeKernel m (E + goeStep E m * u) (E + goeStep E m * v) 0 0 -
        goeSineKernel u v 0 0| ≤ ε := by
  obtain ⟨b, hEb, hb⟩ := exists_between hE
  obtain ⟨C, hC⟩ := exists_eventually_abs_rankOne_le hb
  have hlim : Tendsto (fun m ↦ goeStep E m * (π / √(4 - E ^ 2) * C)) atTop (𝓝 0) := by
    simpa using (tendsto_goeStep E).mul_const (π / √(4 - E ^ 2) * C)
  have hD := (tendstoLocallyUniformly_iff_forall_isCompact.1
    (tendstoLocallyUniformly_hermiteDefectDeriv hE)) (Icc (-R) R ×ˢ Icc (-R) R)
    (isCompact_Icc.prod isCompact_Icc)
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hD (ε / 2) (half_pos hε), hC,
    eventually_abs_add_goeStep_mul_le hEb R, hlim.eventually (gt_mem_nhds (half_pos hε)),
    eventually_ge_atTop 1] with m hD hr hm hsmall hm1 u v hu hv
  have h1 := hD (u, v) ⟨abs_le.1 hu, abs_le.1 hv⟩
  rw [Pi.zero_apply, dist_comm, dist_zero_right, Real.norm_eq_abs, hermiteDefectDeriv] at h1
  have h2 : |goeStep E m ^ 2 * (m * hermiteEnsembleFunction (2 * m) (2 * m - 1)
      (E + goeStep E m * u) * hermiteEnsembleFunction (2 * m) (2 * m) (E + goeStep E m * v))| ≤
        ε / 2 := by
    have h := (hr _ _ (hm u hu) (hm v hv)).2
    have h0 : 0 ≤ π / √(4 - E ^ 2) := by positivity
    rw [show goeStep E m ^ 2 * (m * hermiteEnsembleFunction (2 * m) (2 * m - 1)
        (E + goeStep E m * u) * hermiteEnsembleFunction (2 * m) (2 * m) (E + goeStep E m * v)) =
        goeStep E m * (goeStep E m * m * (hermiteEnsembleFunction (2 * m) (2 * m - 1)
          (E + goeStep E m * u) * hermiteEnsembleFunction (2 * m) (2 * m)
            (E + goeStep E m * v))) by ring, goeStep_mul hm1, abs_mul, abs_mul,
      abs_of_nonneg (goeStep_nonneg E m), abs_of_nonneg h0]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h h0)
      (goeStep_nonneg E m)).trans hsmall.le
  have h1' := abs_le.1 h1.le
  have h2' := abs_le.1 h2
  rw [goeKernel_apply_zero_zero, goeSineKernel_apply_zero_zero, mul_add]
  exact abs_le.2 ⟨by linarith [h1'.1, h2'.1], by linarith [h1'.2, h2'.2]⟩

/-! ### The limit theorems -/

/-- **The bulk scaling limit of the matrix kernel of the GOE** (Anderson–Guionnet–Zeitouni,
§3.9). For `|E| < 2`, the matrix kernels of the GOE of even size `N = 2m`, rescaled about `E` by
the semicircle density, with step `h = 2π / (N √(4 - E²)) = (N ρ_sc(E))⁻¹`, converge to the matrix
sine kernel `TauCeti.goeSineKernel`: every entry converges uniformly on compact subsets of `ℝ²`.
The limit does not depend on `E`. -/
theorem tendstoLocallyUniformly_goeRescaledKernel_bulk (hE : |E| < 2) (σ τ : Fin 2) :
    TendstoLocallyUniformly (fun (m : ℕ) (p : ℝ × ℝ) ↦
      goeRescaledKernel m E (2 * π / ((2 * m : ℕ) * √(4 - E ^ 2))) p.1 p.2 σ τ)
      (fun p ↦ goeSineKernel p.1 p.2 σ τ) atTop := by
  simp only [← goeStep_def, goeRescaledKernel_apply]
  rw [Metric.tendstoLocallyUniformly_iff]
  refine fun ε hε p ↦ ⟨_, Metric.closedBall_mem_nhds p one_pos, ?_⟩
  have hR : 0 < ‖p‖ + 1 := by positivity
  suffices h : ∀ᶠ m : ℕ in atTop, ∀ u v, |u| ≤ ‖p‖ + 1 → |v| ≤ ‖p‖ + 1 →
      |![goeStep E m, 1] σ * goeKernel m (E + goeStep E m * u) (E + goeStep E m * v) σ τ *
        ![goeStep E m, 1] τ - goeSineKernel u v σ τ| ≤ ε / 2 by
    filter_upwards [h] with m hm q hq
    have hq' : ‖q‖ ≤ ‖p‖ + 1 := norm_le_norm_add_const_of_dist_le hq
    rw [dist_comm, Real.dist_eq]
    exact (hm q.1 q.2 ((norm_fst_le q).trans hq') ((norm_snd_le q).trans hq')).trans_lt
      (half_lt_self hε)
  have h01 := eventually_abs_goeRescaledKernel_zero_one_sub_le hE (‖p‖ + 1) (half_pos hε)
  fin_cases σ <;> fin_cases τ
  · filter_upwards [eventually_abs_goeRescaledKernel_zero_zero_sub_le hE (‖p‖ + 1) (half_pos hε)]
      with m hm u v hu hv
    simpa [pow_two, mul_right_comm] using hm u v hu hv
  · filter_upwards [h01] with m hm u v hu hv
    simpa [goeSineKernel_apply_zero_one] using hm u v hu hv
  · filter_upwards [h01] with m hm u v hu hv
    have h := hm v u hv hu
    have hsk := congrFun₂ (goeKernel_transpose m (E + goeStep E m * v) (E + goeStep E m * u)) 0 1
    rw [transpose_apply, Matrix.neg_apply] at hsk
    rw [← abs_neg] at h
    simp only [Fin.mk_one, Fin.zero_eta, cons_val_zero, cons_val_one, one_mul, hsk,
      goeSineKernel_apply_one_zero, sineKernel_comm u v]
    refine le_of_eq_of_le (congrArg _ ?_) h
    ring
  · filter_upwards [eventually_abs_goeKernel_one_one_sub_le hE hR (half_pos hε)]
      with m hm u v hu hv
    simpa using hm u v hu hv

/-- The rescaled kernels converge uniformly on `[-R, R]²`. -/
private theorem tendstoUniformlyOn_goeRescaledKernel_bulk (hE : |E| < 2) (R : ℝ) (σ τ : Fin 2) :
    TendstoUniformlyOn (fun (m : ℕ) (p : ℝ × ℝ) ↦
      goeRescaledKernel m E (2 * π / ((2 * m : ℕ) * √(4 - E ^ 2))) p.1 p.2 σ τ)
      (fun p ↦ goeSineKernel p.1 p.2 σ τ) atTop (Icc (-R) R ×ˢ Icc (-R) R) :=
  tendstoLocallyUniformly_iff_forall_isCompact.1 (tendstoLocallyUniformly_goeRescaledKernel_bulk
    hE σ τ) _ (isCompact_Icc.prod isCompact_Icc)

/-- The matrix sine kernel is bounded on `[-R, R]²`. -/
private theorem exists_forall_norm_goeSineKernel_le (R : ℝ) :
    ∃ C, ∀ x ∈ Icc (-R) R, ∀ y ∈ Icc (-R) R, ∀ σ τ, ‖goeSineKernel x y σ τ‖ ≤ C := by
  obtain ⟨C, hC⟩ := exists_forall_abs_goeSineKernel_le (2 * R)
  exact ⟨C, fun x hx y hy ↦ hC x y ((abs_sub _ _).trans
    (by linarith [abs_le.2 hx, abs_le.2 hy]))⟩

/-- The correlation functions converge uniformly on `[-R, R]ᵏ`. -/
private theorem tendstoUniformlyOn_kernelPfaffian_goeRescaledKernel_bulk (hE : |E| < 2) (R : ℝ)
    (k : ℕ) :
    TendstoUniformlyOn (fun (m : ℕ) (x : Fin k → ℝ) ↦
      kernelPfaffian (goeRescaledKernel m E (2 * π / ((2 * m : ℕ) * √(4 - E ^ 2)))) x)
      (kernelPfaffian goeSineKernel) atTop (univ.pi fun _ ↦ Icc (-R) R) := by
  obtain ⟨C, hC⟩ := exists_forall_norm_goeSineKernel_le R
  exact tendstoUniformlyOn_kernelPfaffian hC (tendstoUniformlyOn_goeRescaledKernel_bulk hE R)

/-- **The bulk scaling limit of the correlation functions of the GOE** (Anderson–Guionnet–Zeitouni,
§3.9). For `|E| < 2`, the `k`-point correlation functions `pf [L(xᵢ, xⱼ)]` of the eigenvalues of
the GOE of size `N = 2m`, rescaled about `E` with step `h = 2π / (N √(4 - E²))`, converge to the
Pfaffians `pf [K(xᵢ, xⱼ)]` of the matrix sine kernel, uniformly on compact subsets of `ℝᵏ`. That
these Pfaffians are the correlation functions is
`TauCeti.Probability.lintegral_sum_embedding_comp_rescaled_orderedEigenvalues_goeMeasure`. -/
theorem tendstoLocallyUniformly_kernelPfaffian_goeRescaledKernel_bulk (hE : |E| < 2) (k : ℕ) :
    TendstoLocallyUniformly (fun (m : ℕ) (x : Fin k → ℝ) ↦
      kernelPfaffian (goeRescaledKernel m E (2 * π / ((2 * m : ℕ) * √(4 - E ^ 2)))) x)
      (kernelPfaffian goeSineKernel) atTop := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro Q hQ
  obtain ⟨R, hR⟩ := hQ.isBounded.exists_norm_le
  exact (tendstoUniformlyOn_kernelPfaffian_goeRescaledKernel_bulk hE R k).mono
    fun x hx i _ ↦ abs_le.1 ((norm_le_pi_norm x i).trans (hR x hx))

/-- The correlation functions of the rescaled GOE eigenvalues converge at every point. -/
private theorem tendsto_kernelPfaffian_goeRescaledKernel_bulk (hE : |E| < 2) {k : ℕ}
    (x : Fin k → ℝ) : Tendsto (fun m : ℕ ↦
      kernelPfaffian (goeRescaledKernel m E (2 * π / ((2 * m : ℕ) * √(4 - E ^ 2)))) x)
      atTop (𝓝 (kernelPfaffian goeSineKernel x)) :=
  (tendstoLocallyUniformlyOn_univ.2
    (tendstoLocallyUniformly_kernelPfaffian_goeRescaledKernel_bulk hE k)).tendsto_at (mem_univ x)

/-- The Pfaffians of the matrix sine kernel are nonnegative, being limits of correlation
functions of the GOE. -/
theorem kernelPfaffian_goeSineKernel_nonneg {k : ℕ} (x : Fin k → ℝ) :
    0 ≤ kernelPfaffian goeSineKernel x :=
  ge_of_tendsto (tendsto_kernelPfaffian_goeRescaledKernel_bulk (E := 0) (by simp) x)
    (.of_forall fun m ↦ kernelPfaffian_goeRescaledKernel_nonneg m 0
      (goeStep_def 0 m ▸ goeStep_nonneg 0 m) x)

/-- The scale `N ρ_sc(E)` is the inverse of the step. -/
private theorem goeRate_eq_inv (E : ℝ) (m : ℕ) :
    (2 * m : ℕ) * √(4 - E ^ 2) / (2 * π) = (2 * π / ((2 * m : ℕ) * √(4 - E ^ 2)))⁻¹ :=
  (inv_div _ _).symm

/-- **The bulk gap probability of the GOE** (Anderson–Guionnet–Zeitouni, §3.9). For `|E| < 2` and a
bounded measurable `A`, the probability that no eigenvalue of the GOE of size `N = 2m`, rescaled
about `E` by `N ρ_sc(E) = N √(4 - E²) / (2π)`, lies in `A` tends to the Fredholm Pfaffian of the
matrix sine kernel on `A`, the series `∑ₖ (-1)ᵏ / k! ∫_{Aᵏ} pf [K(xᵢ, xⱼ)] dx`. -/
theorem tendsto_measureReal_goeMeasure_particleCount_bulk_eq_zero (hE : |E| < 2) {A : Set ℝ}
    (hA : MeasurableSet A) (hAb : Bornology.IsBounded A) :
    Tendsto (fun m : ℕ ↦ (goeMeasure (2 * m)).real {H | particleCount
      (fun i ↦ (2 * m : ℕ) * √(4 - E ^ 2) / (2 * π) * (orderedEigenvalues H i - E)) A = 0})
      atTop (𝓝 (fredholmPfaffian goeSineKernel (volume.restrict A))) := by
  obtain ⟨R, hR⟩ := hAb.exists_norm_le
  have : IsFiniteMeasure (volume.restrict A) :=
    isFiniteMeasure_restrict.2 (hAb.measure_lt_top (μ := volume)).ne
  obtain ⟨C, hC⟩ := exists_forall_norm_goeSineKernel_le R
  have h := tendsto_fredholmPfaffian_of_tendstoUniformlyOn (μ := volume.restrict A)
    (Kᵢ := fun m : ℕ ↦ goeRescaledKernel m E (2 * π / ((2 * m : ℕ) * √(4 - E ^ 2))))
    ((ae_restrict_mem hA).mono fun x hx ↦ abs_le.1 (hR x hx))
    (.of_forall fun m x _ y _ ↦ goeRescaledKernel_transpose m E _ x y)
    (.of_forall fun m ↦ measurable_goeRescaledKernel m E _) hC
    (tendstoUniformlyOn_goeRescaledKernel_bulk hE R)
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  rw [goeRate_eq_inv]
  exact (measureReal_goeMeasure_particleCount_rescaled_orderedEigenvalues_eq_zero E
    (goeStep_def E m ▸ goeStep_pos hE hm) hA).symm

/-- **The bulk limit of the correlation functions of the GOE, tested against functions.** For
`|E| < 2` and a measurable `f ≥ 0` on `ℝᵏ` with finite integral and bounded support, the expected
sum of `f` over the `k`-tuples of distinct eigenvalues of the GOE of size `N = 2m`, rescaled about
`E` by `N ρ_sc(E) = N √(4 - E²) / (2π)`, tends to `∫ f(y) pf [K(yᵢ, yⱼ)] dy` for the matrix sine
kernel `K`. -/
theorem tendsto_lintegral_sum_embedding_orderedEigenvalues_goeMeasure_bulk (hE : |E| < 2) {k : ℕ}
    {f : (Fin k → ℝ) → ℝ≥0∞} (hf : Measurable f) (hfi : ∫⁻ y, f y ≠ ∞)
    (hfs : Bornology.IsBounded (support f)) :
    Tendsto (fun m : ℕ ↦ ∫⁻ H, ∑ a : Fin k ↪ Fin (2 * m),
      f (fun i ↦ (2 * m : ℕ) * √(4 - E ^ 2) / (2 * π) * (orderedEigenvalues H (a i) - E))
        ∂goeMeasure (2 * m))
      atTop (𝓝 (∫⁻ y, f y * ENNReal.ofReal (kernelPfaffian goeSineKernel y))) := by
  obtain ⟨R, hR⟩ := hfs.exists_norm_le
  obtain ⟨C, hC⟩ := exists_forall_norm_goeSineKernel_le R
  have hbox {y : Fin k → ℝ} (hy : y ∈ support f) : y ∈ univ.pi fun _ ↦ Icc (-R) R :=
    fun i _ ↦ abs_le.1 ((norm_le_pi_norm y i).trans (hR y hy))
  have hu := tendstoUniformlyOn_kernelPfaffian_goeRescaledKernel_bulk hE R k
  have hb (y : Fin k → ℝ) (hy : y ∈ univ.pi fun _ ↦ Icc (-R) R) :
      ‖kernelPfaffian goeSineKernel y‖ ≤ (√(2 * k : ℝ) * C) ^ k := by
    simpa using norm_kernelPfaffian_le (x := y) (fun i j ↦ goeSineKernel_transpose _ _)
      fun i j ↦ hC _ (hy i (mem_univ _)) _ (hy j (mem_univ _))
  -- the correlation functions are eventually bounded on the support of `f`
  obtain ⟨C', hC'⟩ : ∃ C', ∀ᶠ m : ℕ in atTop, ∀ y ∈ support f, kernelPfaffian
      (goeRescaledKernel m E (2 * π / ((2 * m : ℕ) * √(4 - E ^ 2)))) y ≤ C' := by
    refine ⟨(√(2 * k : ℝ) * C) ^ k + 1, ?_⟩
    filter_upwards [hu.eventually_forall_norm_le_add_one hb] with m hm y hy
    exact (le_abs_self _).trans (hm y (hbox hy))
  have hlim : Tendsto (fun m : ℕ ↦ ∫⁻ y, f y * ENNReal.ofReal (kernelPfaffian
      (goeRescaledKernel m E (2 * π / ((2 * m : ℕ) * √(4 - E ^ 2)))) y))
      atTop (𝓝 (∫⁻ y, f y * ENNReal.ofReal (kernelPfaffian goeSineKernel y))) := by
    refine tendsto_lintegral_filter_of_dominated_convergence (fun y ↦ f y * ENNReal.ofReal C')
      (.of_forall fun m ↦ hf.mul
        (measurable_kernelPfaffian (measurable_goeRescaledKernel m E _)).ennreal_ofReal)
      (hC'.mono fun m hm ↦ .of_forall fun y ↦ ?_) ?_ ((ae_lt_top hf hfi).mono fun y hy ↦ ?_)
    · by_cases hy : y ∈ support f
      · exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (hm y hy)) _
      · rw [notMem_support.1 hy, zero_mul, zero_mul]
    · rw [lintegral_mul_const _ hf]
      exact ENNReal.mul_ne_top hfi ENNReal.ofReal_ne_top
    · exact ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal
        (tendsto_kernelPfaffian_goeRescaledKernel_bulk hE y))
        (.inr hy.ne)
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  simp only [goeRate_eq_inv]
  exact (lintegral_sum_embedding_comp_rescaled_orderedEigenvalues_goeMeasure E
    (goeStep_def E m ▸ goeStep_pos hE hm) hf).symm

/-- **The rescaled eigenvalues of the GOE have asymptotic density one in the bulk.** For `|E| < 2`
and a bounded measurable `B`, the expected number of eigenvalues of the GOE of size `N = 2m`,
rescaled about `E` by `N ρ_sc(E) = N √(4 - E²) / (2π)`, in `B` tends to the Lebesgue measure
of `B`. -/
theorem tendsto_lintegral_particleCount_orderedEigenvalues_goeMeasure_bulk (hE : |E| < 2)
    {B : Set ℝ} (hB : MeasurableSet B) (hBb : Bornology.IsBounded B) :
    Tendsto (fun m : ℕ ↦ ∫⁻ H, particleCount
      (fun i ↦ (2 * m : ℕ) * √(4 - E ^ 2) / (2 * π) * (orderedEigenvalues H i - E)) B
        ∂goeMeasure (2 * m)) atTop (𝓝 (volume B)) := by
  obtain ⟨R, hR⟩ := hBb.exists_norm_le
  have hu := tendstoUniformlyOn_goeRescaledKernel_bulk hE R 0 1
  have hdiag {y : ℝ} (hy : y ∈ B) : (y, y) ∈ Icc (-R) R ×ˢ Icc (-R) R :=
    ⟨abs_le.1 (hR y hy), abs_le.1 (hR y hy)⟩
  have hlim : Tendsto (fun m : ℕ ↦ ∫⁻ y in B, ENNReal.ofReal
      (goeRescaledKernel m E (2 * π / ((2 * m : ℕ) * √(4 - E ^ 2))) y y 0 1))
      atTop (𝓝 (∫⁻ _ in B, 1)) := by
    refine tendsto_lintegral_filter_of_dominated_convergence (fun _ ↦ ENNReal.ofReal (1 + 1))
      (.of_forall fun m ↦ ((measurable_goeRescaledKernel m E _ 0 1).comp
        (measurable_id.prodMk measurable_id)).ennreal_ofReal) ?_ ?_ ?_
    · filter_upwards [hu.eventually_forall_norm_le_add_one (c := 1)
        fun p _ ↦ by
          rw [goeSineKernel_apply_zero_one, Real.norm_eq_abs]
          exact abs_sineKernel_le_one p.1 p.2] with m hm
      exact (ae_restrict_mem hB).mono fun y hy ↦
        ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hm _ (hdiag hy)))
    · rw [setLIntegral_const]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hBb.measure_lt_top (μ := volume)).ne
    · refine (ae_restrict_mem hB).mono fun y hy ↦ ?_
      simpa [goeSineKernel_apply_zero_one] using ENNReal.tendsto_ofReal (hu.tendsto_at (hdiag hy))
  rw [setLIntegral_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  simp only [goeRate_eq_inv]
  exact (lintegral_particleCount_rescaled_orderedEigenvalues_goeMeasure E
    (goeStep_def E m ▸ goeStep_pos hE hm) hB).symm

/-- **The bulk gap probability of the GOE, in Gaussian coordinates** (Anderson–Guionnet–Zeitouni,
§3.9). Let `G m`, on a probability space `Ω m` that may depend on `m`, have independent standard
Gaussian coordinates, so that `gaussianEnsemble 1 (2 * m) (G m)` is a GOE matrix of size `N = 2m`.
For `|E| < 2` and bounded measurable `A`, the probability that none of its eigenvalues, rescaled
about `E` by `N ρ_sc(E) = N √(4 - E²) / (2π)`, lies in `A` tends to the Fredholm Pfaffian of the
matrix sine kernel on `A`. -/
theorem tendsto_measureReal_forall_eigenvalues_gaussianEnsemble_one_bulk_notMem {Ω : ℕ → Type*}
    [∀ m, MeasurableSpace (Ω m)] {P : ∀ m, Measure (Ω m)}
    {G : ∀ m : ℕ, Ω m → Fin (2 * m) × Fin (2 * m) → ℝ}
    (hG : ∀ m, HasLaw (G m) (Measure.pi fun _ ↦ gaussianReal 0 1) (P m)) (hE : |E| < 2)
    {A : Set ℝ} (hA : MeasurableSet A) (hAb : Bornology.IsBounded A) :
    Tendsto (fun m : ℕ ↦ (P m).real {ω | ∀ i, (2 * m : ℕ) * √(4 - E ^ 2) / (2 * π) *
        ((isHermitian_gaussianEnsemble 1 (2 * m) (G m ω)).eigenvalues i - E) ∉ A})
      atTop (𝓝 (fredholmPfaffian goeSineKernel (volume.restrict A))) := by
  refine (tendsto_measureReal_goeMeasure_particleCount_bulk_eq_zero hE hA hAb).congr fun m ↦ ?_
  set c := (2 * m : ℕ) * √(4 - E ^ 2) / (2 * π)
  have hF : Measurable fun x : Fin (2 * m) → ℝ ↦ particleCount (fun i ↦ c * (x i - E)) A :=
    (measurable_particleCount hA).comp (by fun_prop)
  have h := (hG m).measureReal_comp_eigenvalues_gaussianEnsemble_one_mem hF
    (fun σ x ↦ particleCount_comp_equiv σ (fun i ↦ c * (x i - E)) A)
    (measurableSet_singleton 0)
  simp only [mem_singleton_iff, particleCount_eq_zero_iff] at h ⊢
  exact h.symm

end TauCeti.Probability

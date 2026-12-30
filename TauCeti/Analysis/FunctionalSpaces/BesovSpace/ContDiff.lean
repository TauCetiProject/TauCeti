/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Embedding
public import TauCeti.Analysis.Holder.Iterated
public import TauCeti.MeasureTheory.Function.Lp.BoundedContinuous
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.Calculus.SmoothSeries
import TauCeti.Analysis.Distribution.SchwartzSpace.Cutoff
import TauCeti.Analysis.Distribution.TemperedDistribution.Convolution
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Topology.MetricSpace.Holder

/-!
# The critical embedding of Besov spaces into the bounded `C^k` functions

Let `n` be the dimension of `E`. For every real `s`, `1 ≤ p ≤ ∞` and `k : ℕ` with `k ≤ s - n / p`,
where `n / ∞ = 0`, every element `u` of the Besov space `B^s_{p,1}(E, F)` is the tempered
distribution of a `C^k` function `f` with bounded derivatives through order `k`, and

`∑_{m ≤ k} ‖D^m f‖_∞ ≤ C ‖u‖_{B^s_{p,1}}`.

The critical case is `s = k + n / p`. There the fine index `1` is what makes the series of blocks
converge in `C^k`; the Hölder embeddings of `B^s_{p,q}` for general `q`
(`TauCeti.BesovSpace.toCkHolderSpace`) need `k + α ≤ s - n / p` for some `α > 0`.

## The argument

By the Bernstein embedding `B^s_{p,1} ⊆ B^{s - n / p}_{∞,1}` it is enough to treat `B^k_{∞,1}`. Each
block `Δⱼ u` has spectrum in the ball of radius `2^j φ.rOut`, so it is reproduced by the low-pass
multiplier `φ (2^{-(j + n₀)} ·)`, which equals one there once `φ.rOut ≤ 2^{n₀} φ.rIn`. That
multiplier is convolution with the `L¹`-normalised dilate `Kⱼ = 2^{(j + n₀) n} K (2^{j + n₀} ·)` of
the Schwartz kernel `K = 𝓕⁻ φ`, so `Gⱼ = Kⱼ ⋆ Δⱼ u` is a smooth, everywhere-defined representative
of the block. Its derivatives are convolutions of `Δⱼ u` with the derivatives of `Kⱼ`, and
`‖D^m Kⱼ‖₁ = 2^{(j + n₀) m} ‖D^m K‖₁`, so

`‖D^m Gⱼ‖_∞ ≤ 2^{(j + n₀) m} ‖D^m K‖₁ ‖Δⱼ u‖_∞`.

For `m ≤ k` the right-hand sides have a sum of at most `C_m ∑ⱼ 2^{jk} ‖Δⱼ u‖_∞ = C_m ‖u‖`. So
`f = ∑ⱼ Gⱼ` is `C^k` with `D^m f = ∑ⱼ D^m Gⱼ`. The partial sums of the blocks converge to `f` in
`L^∞` and to `u` in `𝓢'`, so `f` represents `u`.

## Main declarations

* `TauCeti.exists_contDiff_ae_eq_and_norm_iteratedFDeriv_le_of_littlewoodPaleyBlock_eq`: smooth
  representatives of bounded Littlewood–Paley blocks, with bounds on their derivatives.
* `TauCeti.BesovSpace.exists_toLpTop_eq_and_contDiff_and_iteratedFDeriv_eq_tsum`: a distribution is
  the sum of `C^k` representatives of its blocks if their derivatives have summable bounds.
* `TauCeti.BesovSpace.exists_toLpTop_eq_and_contDiff_and_norm_iteratedFDeriv_le`:
  `B^k_{∞,1} ⊆ C^k_b`, with a norm bound.
* `TauCeti.BesovSpace.toCkHolderSpaceExponentZero`: the embedding `B^s_{p,1} → C^k_b` for
  `k ≤ s - n / p`, as a continuous linear map, characterised by
  `TauCeti.BesovSpace.toCkHolderSpaceExponentZero_eq_iff` and
  `TauCeti.BesovSpace.coe_toCkHolderSpaceExponentZero_eq_of_toDistr_eq`.
* `TemperedDistribution.MemBesov.exists_ckHolderSpace_exponent_zero_eq`: the unbundled form.

## References

* J. Bergh and J. Löfström, *Interpolation Spaces: An Introduction*, Springer, 1976, Theorem 6.5.1.
* H. Bahouri, J.-Y. Chemin and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Grundlehren der mathematischen Wissenschaften 343, Springer, 2011, Sections 2.1
  and 2.7 (Bernstein's inequalities and inhomogeneous Besov spaces).
* H. Triebel, *Theory of Function Spaces*, Birkhäuser, 1983, Section 2.7.1.
-/

public section

noncomputable section

open MeasureTheory FourierTransform TemperedDistribution ContinuousLinearMap Module Filter
open scoped ENNReal NNReal SchwartzMap Convolution Topology ContDiff

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

namespace TauCeti

section Kernel

variable (φ : ContDiffBump (0 : E))

/-- The Schwartz kernel `𝓕⁻ (φ (2^{-N} ·))` of the low-pass multiplier at scale `2^N`. -/
private def kernel (N : ℕ) : 𝓢(E, ℂ) :=
  𝓕⁻ (φ.lowPassSchwartz (pow_ne_zero N two_ne_zero))

private theorem coe_kernel (N : ℕ) :
    ⇑(kernel φ N) = 𝓕⁻ (⇑(φ.lowPassSchwartz (pow_ne_zero N two_ne_zero))) :=
  SchwartzMap.fourierInv_coe _

/-- The derivatives of the kernel at scale `2^N`:
`‖D^m K_N y‖ = 2^{N n} 2^{N m} ‖D^m K₀ (2^N y)‖`. -/
private theorem norm_iteratedFDeriv_kernel (N m : ℕ) (y : E) :
    ‖iteratedFDeriv ℝ m (kernel φ N) y‖ = ((2 : ℝ) ^ N) ^ finrank ℝ E *
      (((2 : ℝ) ^ N) ^ m * ‖iteratedFDeriv ℝ m (kernel φ 0) (((2 : ℝ) ^ N) • y)‖) := by
  have hK : ContDiff ℝ m (kernel φ 0) := ((kernel φ 0).smooth ⊤).of_le (by exact_mod_cast le_top)
  have hdil : ⇑(kernel φ N) =
      fun y ↦ (((2 : ℝ) ^ N) ^ finrank ℝ E) • kernel φ 0 (((2 : ℝ) ^ N) • y) := by
    funext y
    rw [coe_kernel, φ.fourierInv_lowPassSchwartz_apply (pow_pos two_pos N), coe_kernel]
    simp only [pow_zero]
  rw [hdil, iteratedFDeriv_const_smul_apply' (f := fun y ↦ kernel φ 0 (((2 : ℝ) ^ N) • y))
      (hK.comp (contDiff_const_smul _)).contDiffAt,
    iteratedFDeriv_comp_const_smul _ hK, norm_smul, norm_smul, norm_pow, norm_pow,
    Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]

/-- `‖D^m K_N‖₁ = 2^{N m} ‖D^m K₀‖₁`. -/
private theorem integral_norm_iteratedFDeriv_kernel (N m : ℕ) :
    ∫ y, ‖iteratedFDeriv ℝ m (kernel φ N) y‖ =
      ((2 : ℝ) ^ N) ^ m * ∫ y, ‖iteratedFDeriv ℝ m (kernel φ 0) y‖ := by
  simp_rw [norm_iteratedFDeriv_kernel φ N m]
  rw [integral_const_mul, integral_const_mul,
    Measure.integral_comp_smul volume (fun z ↦ ‖iteratedFDeriv ℝ m (kernel φ 0) z‖), smul_eq_mul,
    abs_of_pos (by positivity)]
  field_simp

omit [MeasurableSpace E] [BorelSpace E] in
/-- On the support of `ψⱼ` the low-pass symbol at scale `2^{j + n₀}` equals one, once
`φ.rOut ≤ 2^{n₀} φ.rIn`. -/
private theorem inhomogeneousLittlewoodPaley_mul_lowPass {n₀ : ℕ}
    (hn₀ : φ.rOut ≤ 2 ^ n₀ * φ.rIn) (j : ℕ) :
    (fun ξ ↦ (φ.inhomogeneousLittlewoodPaley j ξ : ℂ)) *
        ⇑(φ.lowPassSchwartz (pow_ne_zero (j + n₀) two_ne_zero)) =
      fun ξ ↦ (φ.inhomogeneousLittlewoodPaley j ξ : ℂ) := by
  refine φ.mul_lowPassSchwartz_of_support_subset (by positivity) <| (subset_tsupport _).trans <|
    (tsupport_comp_subset Complex.ofReal_zero _).trans <|
      (φ.tsupport_inhomogeneousLittlewoodPaley_subset_closedBall j).trans <|
        Metric.closedBall_subset_closedBall ?_
  rw [pow_add, mul_assoc]
  gcongr

/-- The smoothing `Kⱼ ⋆ g` of an `L^∞` function by the kernel `Kⱼ = 𝓕⁻ (φ (2^{-(j + n₀)} ·))`,
an everywhere-defined function. -/
private def smoothBlock (n₀ j : ℕ) (g : Lp F ∞ (volume : Measure E)) : E → F :=
  ⇑(kernel φ (j + n₀)) ⋆[lsmul ℝ ℂ] (g : E → F)

omit [CompleteSpace F] in
/-- The smoothing of an `L^∞` function is smooth. -/
private theorem contDiff_smoothBlock (n₀ j : ℕ) (g : Lp F ∞ (volume : Measure E)) :
    ContDiff ℝ (⊤ : ℕ∞) (smoothBlock φ n₀ j g) :=
  contDiff_convolution_left_of_dominated _ ((kernel φ (j + n₀)).smooth ⊤)
    (fun n _ ↦ (kernel φ (j + n₀)).exists_integrable_norm_iteratedFDeriv_add_le n)
    (Lp.aestronglyMeasurable g) (Lp.ae_norm_le_norm_top g)

omit [CompleteSpace F] in
/-- The derivatives of the smoothing of `g` at scale `2^{j + n₀}`:
`‖D^m (Kⱼ ⋆ g)‖ ≤ ‖D^m K₀‖₁ 2^{(j + n₀) m} ‖g‖_∞`. -/
private theorem norm_iteratedFDeriv_smoothBlock_le (n₀ j m : ℕ)
    (g : Lp F ∞ (volume : Measure E)) (x : E) :
    ‖iteratedFDeriv ℝ m (smoothBlock φ n₀ j g) x‖ ≤
      (∫ y, ‖iteratedFDeriv ℝ m (kernel φ 0) y‖) * ((2 : ℝ) ^ (j + n₀)) ^ m * ‖g‖ := by
  -- The bilinear map of the differentiated convolution, `(A, b) ↦ (v ↦ A v • b)`, is bounded by
  -- the product of the norms.
  set L := ((compContinuousMultilinearMapL ℝ (fun _ : Fin m ↦ E) ℂ F).comp
    (lsmul ℝ ℂ : ℂ →L[ℝ] F →L[ℝ] F).flip).flip
  have hL : ∀ A b, ‖L A b‖ ≤ ‖A‖ * ‖b‖ := fun A b ↦ by
    simp only [L, flip_apply, comp_apply, compContinuousMultilinearMapL_apply]
    calc ‖((lsmul ℝ ℂ : ℂ →L[ℝ] F →L[ℝ] F).flip b).compContinuousMultilinearMap A‖
        ≤ ‖(lsmul ℝ ℂ : ℂ →L[ℝ] F →L[ℝ] F).flip b‖ * ‖A‖ :=
          norm_compContinuousMultilinearMap_le _ _
      _ ≤ ‖b‖ * ‖A‖ := by
          gcongr
          exact opNorm_le_bound _ (norm_nonneg b) fun a ↦ by
            rw [flip_apply, lsmul_apply, norm_smul, mul_comm]
      _ = ‖A‖ * ‖b‖ := mul_comm _ _
  have hK : Integrable (iteratedFDeriv ℝ m (kernel φ (j + n₀))) :=
    (integrable_norm_iff (((kernel φ (j + n₀)).smooth ⊤).continuous_iteratedFDeriv
      (by exact_mod_cast le_top)).aestronglyMeasurable).1
      ((kernel φ (j + n₀)).integrable_norm_iteratedFDeriv m)
  rw [smoothBlock, iteratedFDeriv_convolution_left_of_dominated _ ((kernel φ (j + n₀)).smooth ⊤)
    (fun n _ ↦ (kernel φ (j + n₀)).exists_integrable_norm_iteratedFDeriv_add_le n)
    (Lp.aestronglyMeasurable g) (Lp.ae_norm_le_norm_top g) (by exact_mod_cast le_top),
    mul_comm (∫ y, _), ← integral_norm_iteratedFDeriv_kernel]
  refine (norm_convolution_le_integral_norm_mul_norm L hK g x).trans ?_
  rw [mul_assoc]
  exact mul_le_of_le_one_left (by positivity)
    (opNorm_le_bound₂ L zero_le_one fun A b ↦ by rw [one_mul]; exact hL A b)

/-- **Reproducing a block.** An `L^∞` Littlewood–Paley block `g = Δⱼ v` is almost everywhere its
own smoothing at scale `2^{j + n₀}`, once `φ.rOut ≤ 2^{n₀} φ.rIn`. -/
private theorem ae_eq_smoothBlock {n₀ : ℕ} (hn₀ : φ.rOut ≤ 2 ^ n₀ * φ.rIn) {j : ℕ}
    {v : 𝓢'(E, F)} {g : Lp F ∞ (volume : Measure E)} (hg : littlewoodPaleyBlock F φ j v = g) :
    g =ᵐ[volume] smoothBlock φ n₀ j g := by
  have hrep : fourierMultiplierCLM F (φ.lowPassSchwartz (pow_ne_zero (j + n₀) two_ne_zero))
      (g : 𝓢'(E, F)) = g := by
    rw [← hg, littlewoodPaleyBlock_apply, fourierMultiplierCLM_fourierMultiplierCLM_apply
      (φ.hasTemperateGrowth_ofReal_inhomogeneousLittlewoodPaley j)
      (φ.lowPassSchwartz (pow_ne_zero (j + n₀) two_ne_zero)).hasTemperateGrowth,
      inhomogeneousLittlewoodPaley_mul_lowPass φ hn₀]
  have hconv : 𝓕⁻ (⇑(φ.lowPassSchwartz (pow_ne_zero (j + n₀) two_ne_zero))) ⋆[lsmul ℂ ℂ]
      (g : E → F) = smoothBlock φ n₀ j g := by
    ext x
    simp only [smoothBlock, coe_kernel, convolution_def, lsmul_apply]
  exact hconv ▸ ae_eq_fourierInv_convolution_of_fourierMultiplierCLM_eq hrep

variable (F) in
/-- **Smooth representatives of the Littlewood–Paley blocks.** There are constants `C m`, depending
only on the bump function `φ`, such that every `L^∞` function `g` which is a block `Δⱼ v` of a
tempered distribution is almost everywhere equal to a smooth function `G` with
`‖D^m G‖_∞ ≤ C m 2^{jm} ‖g‖_∞` for every order `m`. -/
theorem exists_contDiff_ae_eq_and_norm_iteratedFDeriv_le_of_littlewoodPaleyBlock_eq :
    ∃ C : ℕ → ℝ≥0, ∀ {j : ℕ} {v : 𝓢'(E, F)} {g : Lp F ∞ (volume : Measure E)},
      littlewoodPaleyBlock F φ j v = g → ∃ G : E → F, g =ᵐ[volume] G ∧ ContDiff ℝ ∞ G ∧
        ∀ m x, ‖iteratedFDeriv ℝ m G x‖ ≤ C m * ((2 : ℝ) ^ j) ^ m * ‖g‖ := by
  obtain ⟨n₀, hn₀⟩ := φ.exists_rOut_lt_two_pow_mul_rIn
  refine ⟨fun m ↦ ((∫ y, ‖iteratedFDeriv ℝ m (kernel φ 0) y‖) * ((2 : ℝ) ^ n₀) ^ m).toNNReal,
    fun {j v g} hg ↦ ⟨smoothBlock φ n₀ j g, ae_eq_smoothBlock φ hn₀.le hg,
      contDiff_smoothBlock φ n₀ j g, fun m x ↦ ?_⟩⟩
  refine (norm_iteratedFDeriv_smoothBlock_le φ n₀ j m g x).trans_eq ?_
  rw [Real.coe_toNNReal _ (mul_nonneg (integral_nonneg fun _ ↦ norm_nonneg _) (by positivity)),
    pow_add, mul_pow]
  ring

end Kernel

namespace BesovSpace

open BoundedContinuousFunction

variable (φ : ContDiffBump (0 : E))

/-- **Representing a distribution by a uniform limit.** If the `L^∞` blocks of `u` have
everywhere-defined representatives `Gⱼ` whose partial sums converge uniformly to a bounded
continuous `f`, then `f` is the tempered distribution `u`: the partial sums of the blocks converge
to `f` in `L^∞` and to `u` in `𝓢'`. -/
private theorem toLpTop_eq_toDistr_of_tendsto {s : ℝ} {q : ℝ≥0∞} {u : BesovSpace F φ s ∞ q}
    {G : ℕ → E → F} (hG : ∀ j, (u.block j : E → F) =ᵐ[volume] G j) {f : E →ᵇ F} {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0))
    (htail : ∀ N x, ‖∑ j ∈ Finset.range N, G j x - f x‖ ≤ ε N) :
    (toLpTop volume ℂ f : 𝓢'(E, F)) = u.toDistr := by
  have hL : Tendsto (fun N ↦ ∑ j ∈ Finset.range N, u.block j) atTop
      (𝓝 (toLpTop volume ℂ f)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) hε
    refine Lp.norm_le_of_ae_bound_top ((norm_nonneg _).trans (htail N 0)) ?_
    filter_upwards [Lp.coeFn_sub (∑ j ∈ Finset.range N, u.block j) (toLpTop volume ℂ f),
      Lp.coeFn_finsetSum (Finset.range N) u.block, coeFn_toLpTop (𝕜 := ℂ) volume f,
      ae_all_iff.2 hG] with x h₁ h₂ h₃ h₄
    rw [h₁, Pi.sub_apply, h₂, h₃, Finset.sum_apply]
    simp_rw [h₄]
    exact htail N x
  refine tendsto_nhds_unique (((Lp.toTemperedDistributionCLM F volume ∞).continuous.tendsto _).comp
    hL) ?_
  simpa [Function.comp_def, map_sum] using tendsto_sum_littlewoodPaleyBlock φ u.toDistr

variable {φ} in
/-- **Summing smooth representatives of the blocks.** Let `u` be an element of `B^s_{∞,q}` whose
blocks `Δⱼ u` have `C^k` representatives `Gⱼ`, and suppose that for every `m ≤ k` the derivatives
`D^m Gⱼ` are bounded by the terms of a summable series. Then `u` is the tempered distribution of a
bounded `C^k` function, whose derivatives through order `k` are the sums of those of the `Gⱼ`. -/
theorem exists_toLpTop_eq_and_contDiff_and_iteratedFDeriv_eq_tsum {s : ℝ} {q : ℝ≥0∞} {k : ℕ}
    {u : BesovSpace F φ s ∞ q} {G : ℕ → E → F}
    (hG : ∀ j, (u.block j : E → F) =ᵐ[volume] G j) (hGk : ∀ j, ContDiff ℝ k (G j))
    {v : ℕ → ℕ → ℝ} (hv : ∀ m ≤ k, Summable (v m))
    (hGv : ∀ m ≤ k, ∀ j x, ‖iteratedFDeriv ℝ m (G j) x‖ ≤ v m j) :
    ∃ f : E →ᵇ F, (toLpTop volume ℂ f : 𝓢'(E, F)) = u.toDistr ∧ ContDiff ℝ k f ∧
      ∀ m ≤ k, iteratedFDeriv ℝ m f = fun x ↦ ∑' j, iteratedFDeriv ℝ m (G j) x := by
  have hv' (m : ℕ) (hm : (m : ℕ∞) ≤ k) : Summable (v m) := hv m (by exact_mod_cast hm)
  have hGv' (m j : ℕ) (x : E) (hm : (m : ℕ∞) ≤ k) : ‖iteratedFDeriv ℝ m (G j) x‖ ≤ v m j :=
    hGv m (by exact_mod_cast hm) j x
  have h0 (j : ℕ) (x : E) : ‖G j x‖ ≤ v 0 j := by
    simpa only [norm_iteratedFDeriv_zero] using hGv 0 k.zero_le j x
  have hsum (x : E) : Summable fun j ↦ G j x := .of_norm_bounded (hv 0 k.zero_le) (h0 · x)
  have hk : ContDiff ℝ k fun x ↦ ∑' j, G j x := contDiff_tsum hGk hv' hGv'
  refine ⟨ofNormedAddCommGroup _ hk.continuous (∑' j, v 0 j) fun x ↦
    tsum_of_norm_bounded (hv 0 k.zero_le).hasSum (h0 · x), ?_, hk, fun m hm ↦
      iteratedFDeriv_tsum hGk hv' hGv' (by exact_mod_cast hm)⟩
  refine toLpTop_eq_toDistr_of_tendsto φ hG (tendsto_sum_nat_add (v 0)) fun N x ↦ ?_
  rw [coe_ofNormedAddCommGroup, norm_sub_rev, ← (hsum x).sum_add_tsum_nat_add N,
    add_sub_cancel_left]
  exact tsum_of_norm_bounded ((summable_nat_add_iff N).2 (hv 0 k.zero_le)).hasSum
    fun j ↦ h0 (j + N) x

variable (F) in
/-- **`B^k_{∞,1}` consists of bounded `C^k` functions.** There is a constant `C`, depending only on
`k` and `φ`, such that every `u ∈ B^k_{∞,1}` is the tempered distribution of a bounded continuous
`C^k` function whose derivatives through order `k` are bounded by `C ‖u‖`. -/
theorem exists_toLpTop_eq_and_contDiff_and_norm_iteratedFDeriv_le (k : ℕ) :
    ∃ C : ℝ≥0, ∀ u : BesovSpace F φ k ∞ 1, ∃ f : E →ᵇ F,
      (toLpTop volume ℂ f : 𝓢'(E, F)) = u.toDistr ∧ ContDiff ℝ k f ∧
        ∀ m ≤ k, ∀ x, ‖iteratedFDeriv ℝ m f x‖ ≤ C * ‖u‖ := by
  obtain ⟨C, hC⟩ :=
    exists_contDiff_ae_eq_and_norm_iteratedFDeriv_le_of_littlewoodPaleyBlock_eq F φ
  refine ⟨(Finset.range (k + 1)).sup C, fun u ↦ ?_⟩
  -- The norm of `u` is the sum of the weighted blocks `2^{jk} ‖Δⱼ u‖`, and these bound the
  -- derivatives through order `k` of the smooth representatives `Gⱼ` of the blocks.
  choose G hG hGs hGC using fun j ↦ hC (u.coe_block j).symm
  have hu : HasSum (fun j : ℕ ↦ ((2 : ℝ) ^ j) ^ k * ‖u.block j‖) ‖u‖ := by
    simpa [← Real.rpow_natCast, ← Real.rpow_mul, mul_comm] using hasSum_norm ENNReal.one_ne_top u
  have hbound (m : ℕ) (hm : m ≤ k) (j : ℕ) (x : E) :
      ‖iteratedFDeriv ℝ m (G j) x‖ ≤ C m * (((2 : ℝ) ^ j) ^ k * ‖u.block j‖) := by
    refine (hGC j m x).trans ?_
    rw [mul_assoc]
    gcongr
    exact one_le_pow₀ one_le_two
  obtain ⟨f, hf, hfk, hfD⟩ := exists_toLpTop_eq_and_contDiff_and_iteratedFDeriv_eq_tsum hG
    (fun j ↦ (hGs j).of_le (by exact_mod_cast le_top))
    (fun m _ ↦ hu.summable.mul_left (C m : ℝ)) hbound
  refine ⟨f, hf, hfk, fun m hm x ↦ ?_⟩
  rw [hfD m hm]
  refine (tsum_of_norm_bounded (hu.mul_left (C m : ℝ)) (hbound m hm · x)).trans ?_
  gcongr
  exact Finset.le_sup (Finset.mem_range_succ_iff.2 hm)

/-! ### The embedding as a bounded operator -/

section Operator

variable {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℕ}

/-- **The critical embedding, elementwise.** There is `C` such that every `u ∈ B^s_{p,1}`,
`k ≤ s - n / p`, is represented by some `f` in `C^k_b` with `‖f‖ ≤ C ‖u‖`. -/
private theorem exists_ckHolderSpace_exponent_zero_eq (h : k ≤ s - finrank ℝ E / p.toReal) :
    ∃ C : ℝ, ∀ u : BesovSpace F φ s p 1, ∃ f : CkHolderSpace k 0 E F,
      (toLpTop volume ℂ f.toBoundedContinuousFunction : 𝓢'(E, F)) = u.toDistr ∧
        ‖f‖ ≤ C * ‖u‖ := by
  obtain ⟨C, hC⟩ := exists_toLpTop_eq_and_contDiff_and_norm_iteratedFDeriv_le F φ k
  -- The Bernstein embedding `B^s_{p,1} ⊆ B^{s - n / p}_{∞,1}`, followed by the inclusion in
  -- `B^k_{∞,1}`.
  let S : BesovSpace F φ s p 1 →L[ℂ] BesovSpace F φ k ∞ 1 :=
    inclusion F φ ∞ (h.trans_eq (by simp [div_eq_mul_inv])) le_rfl ∘L
      inclusionOfExponentLE F φ 1 le_top
  refine ⟨(k + 3) * C * ‖S‖, fun u ↦ ?_⟩
  obtain ⟨f, hf, hfk, hfC⟩ := hC (S u)
  have hH : HolderWith (2 * (C * ‖S u‖₊)) 0 (iteratedFDeriv ℝ k f) :=
    holderWith_zero_of_nnnorm_le fun x ↦ hfC k le_rfl x
  refine ⟨.ofContDiff f hfk (fun m hm ↦ ⟨_, hfC m hm⟩) hH.memHolder, ?_, ?_⟩
  · rw [show (CkHolderSpace.ofContDiff f hfk (fun m hm ↦ ⟨_, hfC m hm⟩)
      hH.memHolder).toBoundedContinuousFunction = f from BoundedContinuousFunction.ext fun x ↦ by
        rw [CkHolderSpace.coe_toBoundedContinuousFunction, CkHolderSpace.coe_ofContDiff], hf]
    exact (toDistr_inclusion _ _ _).trans (toDistr_inclusionOfExponentLE _ _)
  · refine (CkHolderSpace.norm_le_of_norm_iteratedFDeriv_le_of_holderWith (M := C * ‖S u‖)
      (fun m hm x ↦ by rw [CkHolderSpace.coe_ofContDiff]; exact hfC m hm x)
      (by rw [CkHolderSpace.coe_ofContDiff]; exact hH)).trans ?_
    calc _ = (k + 3) * C * ‖S u‖ := by push_cast; ring
      _ ≤ (k + 3) * C * (‖S‖ * ‖u‖) := by gcongr; exact S.le_opNorm u
      _ = _ := by ring

variable (F) in
/-- **The critical embedding `B^s_{p,1} ⊆ C^k_b`**, for `k ≤ s - n / p`, where `n` is the dimension
of `E` and `n / ∞ = 0`: the bounded operator sending an element of the Besov space `B^s_{p,1}` to
the `C^k` function with bounded derivatives through order `k` representing it
(`TauCeti.BesovSpace.toLpTop_toCkHolderSpaceExponentZero`). The space `C^k_b` is
`CkHolderSpace k 0`, whose norm is equivalent to the sum of the supremum norms of the derivatives
through order `k`. -/
def toCkHolderSpaceExponentZero (h : k ≤ s - finrank ℝ E / p.toReal) :
    BesovSpace F φ s p 1 →L[ℝ] CkHolderSpace k 0 E F :=
  have hinj {f g : CkHolderSpace k 0 E F}
      (hfg : (toLpTop volume ℂ f.toBoundedContinuousFunction : 𝓢'(E, F)) =
        toLpTop volume ℂ g.toBoundedContinuousFunction) : f = g :=
    CkHolderSpace.toBoundedContinuousFunction_injective
      (toTemperedDistribution_toLpTop_injective hfg)
  have hf := (exists_ckHolderSpace_exponent_zero_eq (F := F) φ h).choose_spec
  LinearMap.mkContinuous
    { toFun u := (hf u).choose
      map_add' u v := hinj <| by
        rw [(hf _).choose_spec.1, CkHolderSpace.toBoundedContinuousFunction_add, map_add,
          Lp.toTemperedDistribution_add, (hf u).choose_spec.1, (hf v).choose_spec.1, toDistr_add]
      map_smul' c u := hinj <| by
        rw [(hf _).choose_spec.1, RingHom.id_apply, CkHolderSpace.toBoundedContinuousFunction_smul,
          ← Complex.coe_smul c, ← Complex.coe_smul c, map_smul, Lp.toTemperedDistribution_smul,
          (hf u).choose_spec.1, toDistr_smul] }
    (exists_ckHolderSpace_exponent_zero_eq (F := F) φ h).choose fun u ↦ (hf u).choose_spec.2

variable {φ} {h : k ≤ s - finrank ℝ E / p.toReal}

/-- The `C^k` function `toCkHolderSpaceExponentZero F φ h u` represents `u`: its tempered
distribution is `u`. -/
@[simp]
theorem toLpTop_toCkHolderSpaceExponentZero (u : BesovSpace F φ s p 1) :
    (toLpTop volume ℂ (toCkHolderSpaceExponentZero F φ h u).toBoundedContinuousFunction :
      𝓢'(E, F)) = u.toDistr :=
  ((exists_ckHolderSpace_exponent_zero_eq (F := F) φ h).choose_spec u).choose_spec.1

/-- Any bounded continuous function whose tempered distribution is `u` is the function
`toCkHolderSpaceExponentZero F φ h u`. -/
theorem coe_toCkHolderSpaceExponentZero_eq_of_toDistr_eq {u : BesovSpace F φ s p 1} {f : E →ᵇ F}
    (hf : (toLpTop volume ℂ f : 𝓢'(E, F)) = u.toDistr) :
    ⇑(toCkHolderSpaceExponentZero F φ h u) = f := by
  rw [← CkHolderSpace.coe_toBoundedContinuousFunction]
  exact congrArg DFunLike.coe <| toTemperedDistribution_toLpTop_injective (μ := volume) <|
    (toLpTop_toCkHolderSpaceExponentZero u).trans hf.symm

/-- `toCkHolderSpaceExponentZero F φ h u` is the only element of `C^k_b` representing `u`. -/
theorem toCkHolderSpaceExponentZero_eq_iff {u : BesovSpace F φ s p 1} {f : CkHolderSpace k 0 E F} :
    toCkHolderSpaceExponentZero F φ h u = f ↔
      (toLpTop volume ℂ f.toBoundedContinuousFunction : 𝓢'(E, F)) = u.toDistr :=
  ⟨fun hf ↦ hf ▸ toLpTop_toCkHolderSpaceExponentZero u, fun hf ↦ CkHolderSpace.ext fun x ↦ by
    rw [coe_toCkHolderSpaceExponentZero_eq_of_toDistr_eq hf,
      CkHolderSpace.coe_toBoundedContinuousFunction]⟩

end Operator

end BesovSpace

end TauCeti

/-- **Distributions in `B^s_{p,1}` are `C^k` functions**, for `k ≤ s - n / p`: such a tempered
distribution is a `C^k` function with bounded derivatives through order `k`. -/
theorem TemperedDistribution.MemBesov.exists_ckHolderSpace_exponent_zero_eq
    {φ : ContDiffBump (0 : E)} {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {u : 𝓢'(E, F)}
    (hu : u.MemBesov φ s p 1) {k : ℕ} (h : k ≤ s - finrank ℝ E / p.toReal) :
    ∃ f : TauCeti.CkHolderSpace k 0 E F,
      (BoundedContinuousFunction.toLpTop volume ℂ f.toBoundedContinuousFunction : 𝓢'(E, F)) = u :=
  ⟨TauCeti.BesovSpace.toCkHolderSpaceExponentZero F φ h hu.toBesovSpace, by
    rw [TauCeti.BesovSpace.toLpTop_toCkHolderSpaceExponentZero, hu.toDistr_toBesovSpace]⟩

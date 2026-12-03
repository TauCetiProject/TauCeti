/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Homogeneous.Basic
public import TauCeti.Analysis.Fourier.LittlewoodPaley
import Mathlib.Order.Filter.AtTopBot.Interval
import TauCeti.Analysis.Normed.Lp.DiscreteConvolution
import TauCeti.Analysis.SpecificLimits.DyadicSum
import TauCeti.MeasureTheory.Function.Lp.Integral.Functional
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Function.Lp.MixedNorm.Series
import TauCeti.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# Evolution of data in the homogeneous Sobolev space `\dot H^σ` by dyadic series

Let `V` be a finite-dimensional real inner product space, let `Pⱼ`, `j ∈ ℤ`, be the homogeneous
Littlewood–Paley blocks built from a bump function `φ`, and let `T(b)`, `b ∈ β`, be a measurable
family of bounded operators on `L²(V, F)`, such as the propagators `T(t)` of a dispersive equation.
For `2 ≤ q` and `2 ≤ r < ∞` the Littlewood–Paley square function improves the frequency-localized
Strichartz estimates of an operator family commuting with the blocks to the square-sum bound

`‖T(·) f‖_{L^q_b L^r_x} ≤ C (∑ⱼ 2^{2jσ} ‖Pⱼ f‖₂²)^{1/2}` for every `f ∈ L²`

(`ContDiffBump.exists_eLpNorm_eLpNorm_le_tsum_sq_rpow_of_littlewoodPaley_le`), whose right side is
the norm of `f` in the homogeneous Sobolev space `\dot H^σ = \dot B^σ_{2,2}`, written through its
blocks. This file takes such a bound as its hypothesis and treats data in `\dot B^σ_{2,2}`
(`TauCeti.HomogeneousBesovSpace`), a space of tempered distributions modulo those with spectrum
at the origin, on which `T(b)` has no meaning a priori. The blocks `Pⱼ u` of such a datum `u` are
`L²` functions, so each term of the dyadic series

`∑ⱼ T(b) Pⱼ u`

is defined. The file builds no evolution operator on `\dot H^σ`; it shows that this series
converges (`ContDiffBump.exists_tendsto_eLpNorm_eLpNorm_sub_sum_apply_block_of_le_tsum_sq_rpow`):
there is `U : β → L^r` such that the partial sums `∑_{j ∈ s} T(·) Pⱼ u` converge to `U` in the
mixed norm `L^q_b L^r_x` along the finite sets `s` of scales, with the Strichartz estimate

`‖U‖_{L^q_b L^r_x} ≤ C ‖u‖_{\dot H^σ}`,

and, when `u` is an `L²` function `f`, `U(b) = T(b) f` for almost every `b`, so the series extends
the evolution of `L²`. This is the `ℓ²` counterpart of
`ContDiffBump.exists_tendsto_eLpNorm_eLpNorm_sub_sum_apply_block`, which treats
`\dot B^σ_{2,1}`; that space is contained in `\dot B^σ_{2,2}`, and for it the series converges
absolutely in mixed norm and in `L^r` at almost every `b`. For `\dot B^σ_{2,2}` the mixed norms of
the pieces need not be summable, and the convergence is only in mixed norm.

## The argument

The partial sum `x_t = ∑_{j ∈ t} Pⱼ u` over a finite set `t` of scales is an `L²` function, and its
block `Pₖ x_t` only involves the scales `j ∈ t` with `|k - j| < L`, since far blocks of `Pⱼ u`
vanish
(`TemperedDistribution.exists_fourierMultiplierCLM_eq_zero_of_eq_homogeneousLittlewoodPaleyBlock`),
and `Pₖ` has norm at most `1` on `L²`. So the weighted block norms of `x_t` are dominated by the
discrete convolution of the weighted block norms of `u` over `t` with the kernel `2^{dσ}`,
`|d| < L`, and Young's inequality (`DiscreteConvolution.tsum_addRingConvolution_sq_le'`) turns the
square-sum bound into

`‖T(·) x_t‖_{L^q_b L^r_x} ≤ C' (∑_{j ∈ t} 2^{2jσ} ‖Pⱼ u‖₂²)^{1/2}`.

When `t` avoids a finite set `s`, the right side is at most the tail `τ(s)` of the `\dot H^σ` norm
outside `s`, which tends to `0` as `s` grows. The partial sums are thus Cauchy in mixed norm. Along
an increasing sequence of finite sets `s_k` with `τ(s_k) ≤ 2^{-k}` the increments have summable
mixed norms, so the series of increments converges at almost every `b` in `L^r`
(`MeasureTheory.exists_tendsto_eLpNorm_eLpNorm_sub_sum_of_tsum_ne_top`), to some `U(b)`. Fatou's
lemma in `b` (`TauCeti.eLpNorm_ennreal_le_of_ae_tendsto`) then bounds the mixed norm of
`U - T(·) x_s` by `C' τ(s)` for every finite `s`, which gives both the convergence and, at
`s = ∅`, the Strichartz estimate. For an `L²` datum `f` the same domination, now by the blocks of
`f` outside `s`, bounds the mixed norm of `T(·) (f - x_s)` by `C' τ(s)`, so `U = T(·) f` almost
everywhere.

## Main declarations

* `ContDiffBump.exists_tendsto_eLpNorm_eLpNorm_sub_sum_apply_block_of_le_tsum_sq_rpow`: the
  dyadic series of the evolution of a datum in `\dot H^σ` converges in mixed norm, with the
  Strichartz estimate, and agrees with the evolution of `L²` on `L²` data.

## References

* T. Tao, *Nonlinear Dispersive Equations: Local and Global Analysis*, CBMS Regional Conference
  Series in Mathematics 106, AMS, 2006, Theorem 2.6 and its proof.
* H. Bahouri, J.-Y. Chemin and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Springer, 2011, Sections 2.2 and 2.4.
-/

public section

open Filter MeasureTheory Topology TemperedDistribution
open scoped ENNReal NNReal SchwartzMap DiscreteConvolution

namespace ContDiffBump

variable {V F : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F] (φ : ContDiffBump (0 : V))
  {β : Type*} {mβ : MeasurableSpace β} {ρ : Measure β}

/-! ### Partial sums of the blocks -/

/-- Let `y : ℤ → L²` and let `t` be a finite set of scales, contained in `A`, such that `Pₖ (y j)`
vanishes for `j ∈ t` with `|k - j| ≥ L`. Then the weighted block
`2^{kσ} ‖Pₖ ∑_{j ∈ t} y j‖₂` is at most the discrete convolution at `k` of the kernel `2^{dσ}`,
`|d| < L`, with the weighted norms `2^{jσ} ‖y j‖₂`, `j ∈ A`. -/
private theorem ofReal_mul_enorm_sum_le_addRingConvolution {σ : ℝ}
    {m : Lp ℂ ∞ (volume : Measure V)} {k : ℤ}
    (hm : m =ᵐ[volume] fun ξ ↦ (φ.littlewoodPaley k ξ : ℂ)) (L : ℕ)
    (y : ℤ → Lp F 2 (volume : Measure V)) (t : Finset ℤ) {A : Set ℤ} (htA : (t : Set ℤ) ⊆ A)
    (hvan : ∀ j ∈ t, k - j ∉ Finset.Ioo (-(L : ℤ)) L → Lp.fourierMultiplierCLM F m (y j) = 0) :
    ENNReal.ofReal (((2 : ℝ) ^ k) ^ σ) * ‖∑ j ∈ t, Lp.fourierMultiplierCLM F m (y j)‖ₑ ≤
      (((Finset.Ioo (-(L : ℤ)) L : Finset ℤ) : Set ℤ).indicator
          (fun d ↦ ENNReal.ofReal (((2 : ℝ) ^ d) ^ σ)) ⋆ᵣ₊
        A.indicator (fun j ↦ ENNReal.ofReal (((2 : ℝ) ^ j) ^ σ) * ‖y j‖ₑ)) k := by
  rw [DiscreteConvolution.addRingConvolution_eq_tsum_sub]
  calc ENNReal.ofReal (((2 : ℝ) ^ k) ^ σ) * ‖∑ j ∈ t, Lp.fourierMultiplierCLM F m (y j)‖ₑ
      ≤ ∑ j ∈ t, ENNReal.ofReal (((2 : ℝ) ^ k) ^ σ) * ‖Lp.fourierMultiplierCLM F m (y j)‖ₑ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_right (eNorm_sum_le _ _) _
    _ = ∑' j, (t : Set ℤ).indicator
          (fun j ↦ ENNReal.ofReal (((2 : ℝ) ^ k) ^ σ) * ‖Lp.fourierMultiplierCLM F m (y j)‖ₑ) j :=
        sum_eq_tsum_indicator _ _
    _ ≤ _ := tsum_le_tsum fun j ↦ ?_
  by_cases hj : j ∈ t
  · rw [Set.indicator_of_mem (Finset.mem_coe.2 hj), Set.indicator_of_mem (htA hj)]
    by_cases hd : k - j ∈ Finset.Ioo (-(L : ℤ)) L
    · rw [Set.indicator_of_mem (Finset.mem_coe.2 hd), ← mul_assoc,
        ← TauCeti.ofReal_zpow_add_rpow two_pos, sub_add_cancel]
      gcongr
      calc ‖Lp.fourierMultiplierCLM F m (y j)‖ₑ
          ≤ ‖Lp.fourierMultiplierCLM (E := V) F m‖ₑ * ‖y j‖ₑ :=
            ContinuousLinearMap.le_opENorm _ _
        _ ≤ 1 * ‖y j‖ₑ := by
            gcongr
            rw [← ofReal_norm, ← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal (φ.norm_fourierMultiplierCLM_littlewoodPaley_le hm)
        _ = _ := one_mul _
    · simp [hvan j hj hd]
  · rw [Set.indicator_of_notMem (by exact_mod_cast hj)]
    exact zero_le

/-- Under the square-sum bound `‖T(·) f‖_{L^q_b L^r_x} ≤ C (∑ₖ 2^{2kσ} ‖Pₖ f‖₂²)^{1/2}`, an `L²`
function `x` whose weighted blocks are dominated by a discrete convolution,
`2^{kσ} ‖Pₖ x‖₂ ≤ (c ⋆ a) k`, satisfies `‖T(·) x‖_{L^q_b L^r_x} ≤ C (∑ c) (∑ⱼ a j ²)^{1/2}`, by
Young's inequality. -/
private theorem eLpNorm_eLpNorm_apply_le_of_le_addRingConvolution {σ : ℝ} {q r : ℝ≥0∞}
    {T : β → Lp F 2 (volume : Measure V) →L[ℂ] Lp F 2 (volume : Measure V)}
    {m : ℤ → Lp ℂ ∞ (volume : Measure V)} {C : ℝ≥0}
    (hC : ∀ f : Lp F 2 (volume : Measure V),
      eLpNorm (fun b ↦ eLpNorm (T b f) r volume) q ρ ≤
        C * (∑' j : ℤ, (ENNReal.ofReal (((2 : ℝ) ^ j) ^ σ) *
          ‖Lp.fourierMultiplierCLM F (m j) f‖ₑ) ^ 2) ^ (2⁻¹ : ℝ))
    {x : Lp F 2 (volume : Measure V)} {c a : ℤ → ℝ≥0∞}
    (hx : ∀ k, ENNReal.ofReal (((2 : ℝ) ^ k) ^ σ) * ‖Lp.fourierMultiplierCLM F (m k) x‖ₑ ≤
      (c ⋆ᵣ₊ a) k) :
    eLpNorm (fun b ↦ eLpNorm (T b x) r volume) q ρ ≤
      C * (∑' d, c d) * (∑' j, a j ^ 2) ^ (2⁻¹ : ℝ) := by
  have hY : (∑' k, (c ⋆ᵣ₊ a) k ^ 2) ^ (2⁻¹ : ℝ) ≤ (∑' d, c d) * (∑' j, a j ^ 2) ^ (2⁻¹ : ℝ) := by
    refine (ENNReal.rpow_le_rpow (DiscreteConvolution.tsum_addRingConvolution_sq_le' c a)
      (by norm_num)).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
    congr 1
    exact_mod_cast ENNReal.pow_rpow_inv_natCast two_ne_zero _
  calc eLpNorm (fun b ↦ eLpNorm (T b x) r volume) q ρ
      ≤ C * (∑' k, (c ⋆ᵣ₊ a) k ^ 2) ^ (2⁻¹ : ℝ) := by
        refine (hC x).trans ?_
        gcongr with k
        exact hx k
    _ ≤ C * ((∑' d, c d) * (∑' j, a j ^ 2) ^ (2⁻¹ : ℝ)) := by gcongr
    _ = _ := (mul_assoc ..).symm

/-- If `u ∈ \dot B^σ_{2,2}` is an `L²` function `f`, and the cutoffs whose indices differ by at
least `L` have disjoint supports, then `Pₖ (f - ∑_{j ∈ s} Pⱼ u)` is the sum of `Pₖ Pⱼ u` over the
scales `j ∉ s` with `|k - j| < L`. -/
private theorem fourierMultiplierCLM_sub_sum_block_eq {σ : ℝ}
    {m : ℤ → Lp ℂ ∞ (volume : Measure V)}
    (hm : ∀ j, m j =ᵐ[volume] fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) {L : ℕ}
    (hL : ∀ j k : ℤ, j + L ≤ k → ∀ ξ : V, φ.littlewoodPaley j ξ * φ.littlewoodPaley k ξ = 0)
    {u : TauCeti.HomogeneousBesovSpace F φ σ 2 2} {f : Lp F 2 (volume : Measure V)}
    (hf : u.toDistr = f) (k : ℤ) (s : Finset ℤ) :
    Lp.fourierMultiplierCLM F (m k) (f - ∑ j ∈ s, u.block j) =
      ∑ j ∈ Finset.Ioo (k - L) (k + L) \ s, Lp.fourierMultiplierCLM F (m k) (u.block j) := by
  set W := Finset.Ioo (k - L) (k + L)
  have hfb (j : ℤ) : u.block j = Lp.fourierMultiplierCLM F (m j) f :=
    TauCeti.HomogeneousBesovSpace.block_eq_fourierMultiplierCLM hf (hm j)
  -- `Pₖ f` is the sum of `Pⱼ Pₖ f = Pₖ (Pⱼ u)` over the scales `j ∈ W`, and the other blocks
  -- `Pₖ (Pⱼ u)` vanish.
  have hrep : Lp.fourierMultiplierCLM F (m k) f =
      ∑ j ∈ W, Lp.fourierMultiplierCLM F (m k) (u.block j) := by
    rw [← φ.sum_fourierMultiplierCLM_fourierMultiplierCLM_littlewoodPaley hL hm k f]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hfb j, Lp.fourierMultiplierCLM_fourierMultiplierCLM_comm]
  have hs : ∑ j ∈ s, Lp.fourierMultiplierCLM F (m k) (u.block j) =
      ∑ j ∈ W ∩ s, Lp.fourierMultiplierCLM F (m k) (u.block j) := by
    refine (Finset.sum_subset Finset.inter_subset_right fun j hjs hj ↦ ?_).symm
    rw [hfb j]
    refine φ.fourierMultiplierCLM_fourierMultiplierCLM_littlewoodPaley_eq_zero hL hm ?_ f
    simp only [W, Finset.mem_inter, Finset.mem_Ioo] at hj
    rw [le_abs']
    by_contra h
    exact hj ⟨⟨by omega, by omega⟩, hjs⟩
  rw [map_sub, map_sum, hrep, hs, ← Finset.sum_sdiff_eq_sub Finset.inter_subset_left,
    Finset.sdiff_inter_self_left]

/-- **The partial sums of the blocks.** Under the square-sum bound
`‖T(·) f‖_{L^q_b L^r_x} ≤ C (∑ₖ 2^{2kσ} ‖Pₖ f‖₂²)^{1/2}`, there is `K < ∞` such that for every
`u ∈ \dot B^σ_{2,2}` the partial sum `x_t = ∑_{j ∈ t} Pⱼ u` over a finite set `t` of scales
satisfies `‖T(·) x_t‖_{L^q_b L^r_x} ≤ K (∑_{j ∈ t} 2^{2jσ} ‖Pⱼ u‖₂²)^{1/2}`, and, if `u` is an `L²`
function `f`, `‖T(·) (f - x_s)‖_{L^q_b L^r_x} ≤ K (∑_{j ∉ s} 2^{2jσ} ‖Pⱼ u‖₂²)^{1/2}`. -/
private theorem exists_eLpNorm_eLpNorm_apply_sum_block_le {σ : ℝ} {q r : ℝ≥0∞}
    (T : β → Lp F 2 (volume : Measure V) →L[ℂ] Lp F 2 (volume : Measure V))
    (hsq : ∃ C : ℝ≥0, ∀ m : ℤ → Lp ℂ ∞ (volume : Measure V),
      (∀ j, m j =ᵐ[volume] fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) →
      ∀ f : Lp F 2 (volume : Measure V),
        eLpNorm (fun b ↦ eLpNorm (T b f) r volume) q ρ ≤
          C * (∑' j : ℤ, (ENNReal.ofReal (((2 : ℝ) ^ j) ^ σ) *
            ‖Lp.fourierMultiplierCLM F (m j) f‖ₑ) ^ 2) ^ (2⁻¹ : ℝ)) :
    ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ u : TauCeti.HomogeneousBesovSpace F φ σ 2 2,
      (∀ t : Finset ℤ, eLpNorm (fun b ↦ eLpNorm (T b (∑ j ∈ t, u.block j)) r volume) q ρ ≤
        K * (∑' j, (t : Set ℤ).indicator (fun j ↦ ‖u.weightedBlocks j‖ₑ) j ^ 2) ^ (2⁻¹ : ℝ)) ∧
      ∀ f : Lp F 2 (volume : Measure V), u.toDistr = f → ∀ s : Finset ℤ,
        eLpNorm (fun b ↦ eLpNorm (T b (f - ∑ j ∈ s, u.block j)) r volume) q ρ ≤
          K * (∑' j, ((s : Set ℤ)ᶜ).indicator (fun j ↦ ‖u.weightedBlocks j‖ₑ) j ^ 2) ^
            (2⁻¹ : ℝ) := by
  obtain ⟨C, hC⟩ := hsq
  set m : ℤ → Lp ℂ ∞ (volume : Measure V) := fun j ↦ (φ.memLp_ofReal_littlewoodPaley j ∞).toLp _
  have hm (j : ℤ) : m j =ᵐ[volume] fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ) :=
    (φ.memLp_ofReal_littlewoodPaley j ∞).coeFn_toLp
  obtain ⟨L₁, hL₁⟩ :=
    exists_fourierMultiplierCLM_eq_zero_of_eq_homogeneousLittlewoodPaleyBlock (G := F) φ
  obtain ⟨L₂, hL₂⟩ := φ.exists_littlewoodPaley_mul_eq_zero φ
  set L := max L₁ L₂
  have hL₁L : (L₁ : ℤ) ≤ L := by exact_mod_cast le_max_left L₁ L₂
  have hL₂L : (L₂ : ℤ) ≤ L := by exact_mod_cast le_max_right L₁ L₂
  set S := Finset.Ioo (-(L : ℤ)) L
  set c : ℤ → ℝ≥0∞ := (S : Set ℤ).indicator fun d ↦ ENNReal.ofReal (((2 : ℝ) ^ d) ^ σ)
  -- The block `Pₖ` vanishes on the blocks `Pⱼ u` with `k - j ∉ S`.
  have hblock (u : TauCeti.HomogeneousBesovSpace F φ σ 2 2) (k j : ℤ) (hkj : k - j ∉ S) :
      Lp.fourierMultiplierCLM F (m k) (u.block j) = 0 :=
    hL₁ j k (by simp only [S, Finset.mem_Ioo] at hkj ⊢; omega) (hm k) (u.block j) u.toDistr
      (TauCeti.HomogeneousBesovSpace.coe_block u j)
  have hw (u : TauCeti.HomogeneousBesovSpace F φ σ 2 2) :
      (fun j ↦ ENNReal.ofReal (((2 : ℝ) ^ j) ^ σ) * ‖u.block j‖ₑ) =
        fun j ↦ ‖u.weightedBlocks j‖ₑ :=
    funext u.ofReal_mul_eNorm_block
  refine ⟨C * ∑' d, c d, ENNReal.mul_ne_top ENNReal.coe_ne_top ?_,
    fun u ↦ ⟨fun t ↦ ?_, fun f hf s ↦ ?_⟩⟩
  · rw [← sum_eq_tsum_indicator]
    exact ENNReal.sum_ne_top.2 fun _ _ ↦ ENNReal.ofReal_ne_top
  · refine eLpNorm_eLpNorm_apply_le_of_le_addRingConvolution (c := c)
      (a := (t : Set ℤ).indicator fun j ↦ ‖u.weightedBlocks j‖ₑ) (hC m hm) fun k ↦ ?_
    rw [map_sum, ← hw]
    exact φ.ofReal_mul_enorm_sum_le_addRingConvolution (hm k) L u.block t subset_rfl
      fun j _ ↦ hblock u k j
  · refine eLpNorm_eLpNorm_apply_le_of_le_addRingConvolution (c := c)
      (a := ((s : Set ℤ)ᶜ).indicator fun j ↦ ‖u.weightedBlocks j‖ₑ) (hC m hm) fun k ↦ ?_
    rw [← hw]
    rw [φ.fourierMultiplierCLM_sub_sum_block_eq hm (fun j k h ↦ hL₂ j k (by omega)) hf k s]
    refine φ.ofReal_mul_enorm_sum_le_addRingConvolution (hm k) L u.block _
      (fun j hj ↦ (Finset.mem_sdiff.1 hj).2) fun j hj hd ↦ absurd ?_ hd
    simp only [Finset.mem_sdiff, Finset.mem_Ioo] at hj ⊢
    omega

/-! ### Convergence of the dyadic series -/

/-- Let `y : ℤ → L²` and let `τ` be a function of finite sets of scales tending to `0`, with
`τ ∅ < ∞`, bounding the partial sums over sets `t` disjoint from `s`:
`‖T(·) ∑_{j ∈ t} y j‖_{L^q_b L^r_x} ≤ τ s`. Then along some increasing sequence of finite sets `s k`
exhausting `ℤ`, the partial sums `T(b) ∑_{j ∈ s k} y j` converge in `L^r` at almost every `b`. -/
private theorem exists_ae_tendsto_eLpNorm_sub_apply_sum {q r : ℝ≥0∞} [Fact (1 ≤ r)]
    (hq : 1 ≤ q) {T : β → Lp F 2 (volume : Measure V) →L[ℂ] Lp F 2 (volume : Measure V)}
    (hT : ∀ x, AEStronglyMeasurable (fun b ↦ T b x) ρ) {y : ℤ → Lp F 2 (volume : Measure V)}
    {τ : Finset ℤ → ℝ≥0∞} (hτ : Tendsto τ atTop (𝓝 0)) (hτ₀ : τ ∅ ≠ ∞)
    (hdisj : ∀ t s : Finset ℤ, Disjoint t s →
      eLpNorm (fun b ↦ eLpNorm (T b (∑ j ∈ t, y j)) r volume) q ρ ≤ τ s) :
    ∃ (s : ℕ → Finset ℤ) (U : β → Lp F r (volume : Measure V)), Tendsto s atTop atTop ∧
      ∀ᵐ b ∂ρ, Tendsto (fun k ↦ eLpNorm (⇑(U b) - ⇑(T b (∑ j ∈ s k, y j))) r volume) atTop
        (𝓝 0) := by
  -- An increasing sequence of sets `s k`, exhausting `ℤ`, with `τ (s k) ≤ 2^{-k}`.
  have hev (k : ℕ) : ∀ᶠ n : ℕ in atTop, τ (Finset.Ioc (-(n : ℤ)) n) ≤ (2⁻¹ : ℝ≥0∞) ^ k :=
    (hτ.comp Finset.tendsto_Ioc_neg).eventually
      (ge_mem_nhds (ENNReal.pow_pos (ENNReal.inv_pos.2 ENNReal.ofNat_ne_top) k))
  obtain ⟨N, hN, hNτ⟩ := Filter.extraction_forall_of_eventually hev
  set s : ℕ → Finset ℤ := fun k ↦ Finset.Ioc (-(N k : ℤ)) (N k)
  have hs_mono : Monotone s := fun k l hkl ↦ by
    have : (N k : ℤ) ≤ N l := by exact_mod_cast hN.monotone hkl
    exact Finset.Ioc_subset_Ioc (by omega) this
  -- The increments `g k = T(·) ∑_{j ∈ s k \ s (k - 1)} y j` have summable mixed norms.
  set prev : ℕ → Finset ℤ := fun k ↦ if k = 0 then ∅ else s (k - 1)
  set g : ℕ → β → Lp F 2 (volume : Measure V) := fun k b ↦ T b (∑ j ∈ s k \ prev k, y j)
  have hg_le (k : ℕ) : eLpNorm (fun b ↦ eLpNorm (g k b) r volume) q ρ ≤
      (τ ∅ + 2) * (2⁻¹ : ℝ≥0∞) ^ k := by
    refine (hdisj _ (prev k) Finset.sdiff_disjoint).trans ?_
    rcases k with _ | k
    · simp only [prev, ↓reduceIte, pow_zero, mul_one]
      exact le_self_add
    · simp only [prev, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      calc τ (s k) ≤ (2⁻¹ : ℝ≥0∞) ^ k := hNτ k
        _ = 2 * (2⁻¹ : ℝ≥0∞) ^ (k + 1) := by
          rw [pow_succ, mul_comm, mul_assoc, ENNReal.inv_mul_cancel two_ne_zero
            ENNReal.ofNat_ne_top, mul_one]
        _ ≤ (τ ∅ + 2) * (2⁻¹ : ℝ≥0∞) ^ (k + 1) := by gcongr; exact le_add_self
  have hsum : ∑' k, eLpNorm (fun b ↦ eLpNorm (g k b) r volume) q ρ ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hg_le)
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    exact ENNReal.mul_ne_top (ENNReal.add_ne_top.2 ⟨hτ₀, ENNReal.ofNat_ne_top⟩)
      (ENNReal.inv_ne_top.2 (by norm_num))
  have hpartial (k : ℕ) (b : β) : ∑ i ∈ Finset.range (k + 1), g i b = T b (∑ j ∈ s k, y j) := by
    induction k with
    | zero => simp [g, prev]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      simp only [g, prev, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, ← map_add]
      rw [add_comm, Finset.sum_sdiff (hs_mono k.le_succ)]
  obtain ⟨U, hae, -, -⟩ :=
    exists_tendsto_eLpNorm_eLpNorm_sub_sum_of_tsum_ne_top (r := r) hq (fun k ↦ hT _) hsum
  refine ⟨s, U, Finset.tendsto_Ioc_neg.comp hN.tendsto_atTop, ?_⟩
  filter_upwards [hae] with b hb
  exact ((hb.comp tendsto_finset_range).comp (tendsto_add_atTop_nat 1)).congr fun k ↦
    congrArg (fun z : Lp F 2 (volume : Measure V) ↦ eLpNorm (⇑(U b) - ⇑z) r volume)
      (hpartial k b)

omit [CompleteSpace F] in
/-- Under the hypotheses of `exists_ae_tendsto_eLpNorm_sub_apply_sum`, the limit `U` along the
exhausting sequence `s k` satisfies `‖U - T(·) ∑_{j ∈ s₀} y j‖_{L^q_b L^r_x} ≤ τ s₀` for every
finite set `s₀`, by Fatou's lemma. -/
private theorem eLpNorm_eLpNorm_sub_apply_sum_le {q r : ℝ≥0∞} [Fact (1 ≤ r)]
    {T : β → Lp F 2 (volume : Measure V) →L[ℂ] Lp F 2 (volume : Measure V)}
    (hT : ∀ x, AEStronglyMeasurable (fun b ↦ T b x) ρ) {y : ℤ → Lp F 2 (volume : Measure V)}
    {τ : Finset ℤ → ℝ≥0∞}
    (hdisj : ∀ t s : Finset ℤ, Disjoint t s →
      eLpNorm (fun b ↦ eLpNorm (T b (∑ j ∈ t, y j)) r volume) q ρ ≤ τ s)
    {s : ℕ → Finset ℤ} {U : β → Lp F r (volume : Measure V)} (hs : Tendsto s atTop atTop)
    (hU : ∀ᵐ b ∂ρ, Tendsto (fun k ↦ eLpNorm (⇑(U b) - ⇑(T b (∑ j ∈ s k, y j))) r volume) atTop
      (𝓝 0)) (s₀ : Finset ℤ) :
    eLpNorm (fun b ↦ eLpNorm (⇑(U b) - ⇑(T b (∑ j ∈ s₀, y j))) r volume) q ρ ≤ τ s₀ := by
  refine TauCeti.eLpNorm_ennreal_le_of_ae_tendsto
    (f := fun k b ↦ eLpNorm (T b (∑ j ∈ s k \ s₀, y j)) r volume) (u := atTop)
    (fun k ↦ (hT _).aemeasurable_eLpNorm_Lp .rfl r) ?_
    (Eventually.frequently (.of_forall fun k ↦ hdisj _ _ Finset.sdiff_disjoint))
  filter_upwards [hU] with b hb
  refine (TauCeti.tendsto_eLpNorm_sub_of_tendsto_eLpNorm_sub Fact.out hb).congr' ?_
  filter_upwards [hs.eventually (eventually_ge_atTop s₀)] with k hk
  rw [← Finset.sum_sdiff hk, map_add]
  refine eLpNorm_congr_ae ?_
  filter_upwards [Lp.coeFn_add (T b (∑ j ∈ s k \ s₀, y j)) (T b (∑ j ∈ s₀, y j))] with a ha
  simp only [Pi.sub_apply, ha, Pi.add_apply, add_sub_cancel_right]

omit [CompleteSpace F] in
/-- If `U` is the almost everywhere limit of `T(·) ∑_{j ∈ s k} y j` along an exhausting sequence,
and both `‖U - T(·) ∑_{j ∈ s₀} y j‖_{L^q_b L^r_x}` and `‖T(·) (f - ∑_{j ∈ s₀} y j)‖_{L^q_b L^r_x}`
are bounded by `τ s₀ → 0`, then `U(b) = T(b) f` for almost every `b`. -/
private theorem ae_ae_eq_apply_of_forall_eLpNorm_eLpNorm_le {q r : ℝ≥0∞} [Fact (1 ≤ r)]
    (hq : 1 ≤ q) {T : β → Lp F 2 (volume : Measure V) →L[ℂ] Lp F 2 (volume : Measure V)}
    (hT : ∀ x, AEStronglyMeasurable (fun b ↦ T b x) ρ) {y : ℤ → Lp F 2 (volume : Measure V)}
    {f : Lp F 2 (volume : Measure V)} {τ : Finset ℤ → ℝ≥0∞} (hτ : Tendsto τ atTop (𝓝 0))
    {s : ℕ → Finset ℤ} {U : β → Lp F r (volume : Measure V)}
    (hU : ∀ᵐ b ∂ρ, Tendsto (fun k ↦ eLpNorm (⇑(U b) - ⇑(T b (∑ j ∈ s k, y j))) r volume) atTop
      (𝓝 0))
    (hfin : ∀ s₀ : Finset ℤ,
      eLpNorm (fun b ↦ eLpNorm (⇑(U b) - ⇑(T b (∑ j ∈ s₀, y j))) r volume) q ρ ≤ τ s₀)
    (hL2 : ∀ s₀ : Finset ℤ,
      eLpNorm (fun b ↦ eLpNorm (T b (f - ∑ j ∈ s₀, y j)) r volume) q ρ ≤ τ s₀) :
    ∀ᵐ b ∂ρ, ⇑(U b) =ᵐ[volume] ⇑(T b f) := by
  -- `‖U - T(·) f‖ ≤ ‖U - T(·) ∑_{j ∈ s₀} y j‖ + ‖T(·) (f - ∑_{j ∈ s₀} y j)‖ ≤ 2 τ s₀`.
  set H : β → ℝ≥0∞ := fun b ↦ eLpNorm (⇑(U b) - ⇑(T b f)) r volume
  have hH_meas : AEMeasurable H ρ := ENNReal.aemeasurable_of_tendsto
    (f := fun k b ↦ eLpNorm (⇑(T b (∑ j ∈ s k, y j)) - ⇑(T b f)) r volume)
    (fun k ↦ ((hT (∑ j ∈ s k, y j - f)).aemeasurable_eLpNorm_Lp .rfl r).congr <|
      .of_forall fun b ↦ by
        simp only [map_sub]
        exact eLpNorm_congr_ae (Lp.coeFn_sub _ _))
    (by filter_upwards [hU] with b hb using
      TauCeti.tendsto_eLpNorm_sub_of_tendsto_eLpNorm_sub Fact.out hb)
  have hH : eLpNorm H q ρ = 0 := by
    refine le_antisymm (ge_of_tendsto' (by simpa using hτ.add hτ) fun s₀ ↦ ?_) zero_le
    calc eLpNorm H q ρ
        ≤ eLpNorm ((fun b ↦ eLpNorm (⇑(U b) - ⇑(T b (∑ j ∈ s₀, y j))) r volume) +
            fun b ↦ eLpNorm (T b (f - ∑ j ∈ s₀, y j)) r volume) q ρ := by
          refine eLpNorm_mono_eNorm hH_meas.aestronglyMeasurable fun b ↦ ?_
          simp only [eNorm_eq_self, Pi.add_apply, H]
          calc eLpNorm (⇑(U b) - ⇑(T b f)) r volume
              = eLpNorm ((⇑(U b) - ⇑(T b (∑ j ∈ s₀, y j))) +
                  (⇑(T b (∑ j ∈ s₀, y j)) - ⇑(T b f))) r volume := by
                rw [sub_add_sub_cancel]
            _ ≤ eLpNorm (⇑(U b) - ⇑(T b (∑ j ∈ s₀, y j))) r volume +
                eLpNorm (⇑(T b (∑ j ∈ s₀, y j)) - ⇑(T b f)) r volume :=
                eLpNorm_add_le Fact.out
            _ = _ := by
                rw [eLpNorm_sub_comm (⇑(T b (∑ j ∈ s₀, y j))), map_sub]
                exact congrArg _ (eLpNorm_congr_ae (Lp.coeFn_sub _ _).symm)
      _ ≤ τ s₀ + τ s₀ := (eLpNorm_add_le hq).trans (add_le_add (hfin s₀) (hL2 s₀))
  filter_upwards [(eLpNorm_eq_zero_iff (zero_lt_one.trans_le hq).ne').1 hH] with b hb
  have hb' : eLpNorm (⇑(U b) - ⇑(T b f)) r volume = 0 := hb
  filter_upwards [(eLpNorm_eq_zero_iff (zero_lt_one.trans_le Fact.out).ne').1 hb'] with a ha
  exact sub_eq_zero.1 ha

/-- The `\dot B^σ_{2,2}` seminorm is the `ℓ²` norm of the weighted block norms, as an extended real
number. -/
private theorem tsum_eNorm_weightedBlocks_sq_rpow {σ : ℝ}
    (u : TauCeti.HomogeneousBesovSpace F φ σ 2 2) :
    (∑' j, ‖u.weightedBlocks j‖ₑ ^ 2) ^ (2⁻¹ : ℝ) = ‖u‖ₑ := by
  have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by simp
  have hsum : Summable fun j ↦ ‖u.weightedBlocks j‖ ^ (2 : ℝ≥0∞).toReal :=
    (memℓp_gen_iff h2).1 u.weightedBlocks.prop
  rw [← ofReal_norm, ← TauCeti.HomogeneousBesovSpace.norm_weightedBlocks, lp.norm_eq_tsum_rpow h2,
    ← ENNReal.ofReal_rpow_of_nonneg (tsum_nonneg fun _ ↦ by positivity) (by simp),
    ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum]
  simp only [ENNReal.toReal_ofNat, one_div]
  congr 1
  refine tsum_congr fun j ↦ ?_
  rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two, ofReal_norm, ENNReal.rpow_two]

/-- The tail `(∑_{j ∉ s} w j ²)^{1/2}` of a square-summable family in `[0, ∞]` tends to `0` as the
finite set `s` grows. -/
private theorem tendsto_tsum_indicator_compl_sq_rpow {w : ℤ → ℝ≥0∞} (hw : ∑' j, w j ^ 2 ≠ ∞) :
    Tendsto (fun s : Finset ℤ ↦ (∑' j, ((s : Set ℤ)ᶜ).indicator w j ^ 2) ^ (2⁻¹ : ℝ)) atTop
      (𝓝 0) := by
  have hind (A : Set ℤ) (j : ℤ) : A.indicator w j ^ 2 = A.indicator (fun j ↦ w j ^ 2) j := by
    by_cases h : j ∈ A <;> simp [h]
  have h0 : Tendsto (fun s : Finset ℤ ↦ ∑' j, ((s : Set ℤ)ᶜ).indicator w j ^ 2) atTop (𝓝 0) :=
    (ENNReal.tendsto_tsum_compl_atTop_zero hw).congr fun s ↦ by
      simp_rw [hind]
      exact tsum_subtype ((s : Set ℤ)ᶜ) fun j ↦ w j ^ 2
  have h := ((ENNReal.continuous_rpow_const (y := (2⁻¹ : ℝ))).tendsto 0).comp h0
  rwa [ENNReal.zero_rpow_of_pos (by norm_num)] at h

/-- **The dyadic series of the evolution of a datum in `\dot H^σ`.** Let `1 ≤ q`, `1 ≤ r`, let
`Pⱼ` be the homogeneous Littlewood–Paley blocks built from `φ`, and let `T(b)`, `b ∈ β`, be bounded
operators on `L²(V, F)` such that `b ↦ T(b) x` is almost everywhere strongly measurable for every
`x`, with the square-sum Strichartz estimate

`‖T(·) f‖_{L^q_b L^r_x} ≤ C (∑ⱼ 2^{2jσ} ‖Pⱼ f‖₂²)^{1/2}` for every `f ∈ L²`,

as given by `ContDiffBump.exists_eLpNorm_eLpNorm_le_tsum_sq_rpow_of_littlewoodPaley_le`. Then there
is `C'` such that for every `u ∈ \dot H^σ = \dot B^σ_{2,2}` the series `∑ⱼ T(·) Pⱼ u` converges:
there is `U : β → L^r` such that the partial sums `∑_{j ∈ s} T(·) Pⱼ u` converge to `U` in
`L^q_b L^r_x` along the finite sets `s` of scales, and `‖U‖_{L^q_b L^r_x} ≤ C' ‖u‖_{\dot H^σ}`.
If `u` is an `L²` function `f`, then `U(b) = T(b) f` for almost every `b`. The constant `C'`
depends only on `φ`, `σ` and the constant of the square-sum estimate. -/
theorem exists_tendsto_eLpNorm_eLpNorm_sub_sum_apply_block_of_le_tsum_sq_rpow {q r : ℝ≥0∞}
    [Fact (1 ≤ r)] (hq : 1 ≤ q) (σ : ℝ)
    (T : β → Lp F 2 (volume : Measure V) →L[ℂ] Lp F 2 (volume : Measure V))
    (hT : ∀ x, AEStronglyMeasurable (fun b ↦ T b x) ρ)
    (hsq : ∃ C : ℝ≥0, ∀ m : ℤ → Lp ℂ ∞ (volume : Measure V),
      (∀ j, m j =ᵐ[volume] fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) →
      ∀ f : Lp F 2 (volume : Measure V),
        eLpNorm (fun b ↦ eLpNorm (T b f) r volume) q ρ ≤
          C * (∑' j : ℤ, (ENNReal.ofReal (((2 : ℝ) ^ j) ^ σ) *
            ‖Lp.fourierMultiplierCLM F (m j) f‖ₑ) ^ 2) ^ (2⁻¹ : ℝ)) :
    ∃ C : ℝ≥0, ∀ u : TauCeti.HomogeneousBesovSpace F φ σ 2 2,
      ∃ U : β → Lp F r (volume : Measure V),
        Tendsto (fun s : Finset ℤ ↦
          eLpNorm (fun b ↦ eLpNorm (⇑(U b) - ⇑(∑ j ∈ s, T b (u.block j))) r volume) q ρ) atTop
            (𝓝 0) ∧
        eLpNorm (fun b ↦ ‖U b‖ₑ) q ρ ≤ C * ‖u‖ₑ ∧
        ∀ f : Lp F 2 (volume : Measure V), u.toDistr = f →
          ∀ᵐ b ∂ρ, ⇑(U b) =ᵐ[volume] ⇑(T b f) := by
  obtain ⟨K, hK, hKu⟩ := φ.exists_eLpNorm_eLpNorm_apply_sum_block_le T hsq
  refine ⟨K.toNNReal, fun u ↦ ?_⟩
  obtain ⟨hpart, hL2⟩ := hKu u
  rw [ENNReal.coe_toNNReal hK]
  -- `τ s` bounds the partial sums over sets of scales avoiding `s`: `K` times the tail of the
  -- `\dot H^σ` norm of `u` outside `s`.
  set w : ℤ → ℝ≥0∞ := fun j ↦ ‖u.weightedBlocks j‖ₑ
  set τ : Finset ℤ → ℝ≥0∞ := fun s ↦ K * (∑' j, ((s : Set ℤ)ᶜ).indicator w j ^ 2) ^ (2⁻¹ : ℝ)
  have hτ_empty : τ ∅ = K * ‖u‖ₑ := by
    simp only [τ, Finset.coe_empty, Set.compl_empty, Set.indicator_univ]
    rw [φ.tsum_eNorm_weightedBlocks_sq_rpow u]
  have hw : ∑' j, w j ^ 2 ≠ ∞ := fun h ↦ by
    have := φ.tsum_eNorm_weightedBlocks_sq_rpow u
    rw [show ∑' j, ‖u.weightedBlocks j‖ₑ ^ 2 = ∞ from h, ENNReal.top_rpow_of_pos (by norm_num)]
      at this
    exact eNorm_ne_top this.symm
  have hτ : Tendsto τ atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul (tendsto_tsum_indicator_compl_sq_rpow hw) (Or.inr hK)
  have hdisj (t s : Finset ℤ) (h : Disjoint t s) :
      eLpNorm (fun b ↦ eLpNorm (T b (∑ j ∈ t, u.block j)) r volume) q ρ ≤ τ s := by
    refine (hpart t).trans (mul_le_mul_right ?_ K)
    have hsub : (t : Set ℤ) ⊆ (s : Set ℤ)ᶜ := fun j hj hjs ↦ Finset.disjoint_left.1 h hj hjs
    exact ENNReal.rpow_le_rpow (tsum_le_tsum fun j ↦ pow_le_pow_left₀ zero_le
      (Set.indicator_le_indicator_of_subset hsub (fun _ ↦ zero_le) j) 2) (by norm_num)
  obtain ⟨s, U, hs, hU⟩ := exists_ae_tendsto_eLpNorm_sub_apply_sum hq hT hτ
    (by rw [hτ_empty]; exact ENNReal.mul_ne_top hK eNorm_ne_top) hdisj
  have hfin := eLpNorm_eLpNorm_sub_apply_sum_le hT hdisj hs hU
  refine ⟨U, ?_, ?_, fun f hf ↦ ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hτ
      (fun _ ↦ zero_le) fun s₀ ↦ ?_
    simpa only [map_sum] using hfin s₀
  · refine le_of_eq_of_le ?_ ((hfin ∅).trans_eq hτ_empty)
    congr 1
    ext b
    rw [Lp.eNorm_def]
    refine eLpNorm_congr_ae ?_
    filter_upwards with a
    simp
  · exact ae_ae_eq_apply_of_forall_eLpNorm_eLpNorm_le hq hT hτ hU hfin (hL2 f hf)

end ContDiffBump

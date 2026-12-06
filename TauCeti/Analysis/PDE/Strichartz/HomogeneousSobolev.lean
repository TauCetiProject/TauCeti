/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Homogeneous.Basic
public import TauCeti.Analysis.Fourier.LittlewoodPaley
import TauCeti.Analysis.Normed.Lp.DiscreteConvolution
import TauCeti.Analysis.SpecificLimits.DyadicSum
import TauCeti.MeasureTheory.Function.Lp.MixedNorm.Series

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
`|d| < L`, and Young's inequality (`DiscreteConvolution.tsum_addRingConvolution_sq_rpow_le'`) turns
the square-sum bound into

`‖T(·) x_t‖_{L^q_b L^r_x} ≤ C' (∑_{j ∈ t} 2^{2jσ} ‖Pⱼ u‖₂²)^{1/2}`.

When `t` avoids a finite set `s`, the right side is at most the tail `τ(s)` of the `\dot H^σ` norm
outside `s`, which tends to `0` as `s` grows. The partial sums are thus Cauchy in mixed norm, so
they converge in mixed norm to some `U`, with `‖U - T(·) x_s‖_{L^q_b L^r_x} ≤ C' τ(s)` for every
finite `s` (`MeasureTheory.exists_tendsto_eLpNorm_eLpNorm_sub_sum_of_le_tsum_sq_rpow`); at
`s = ∅` this is the Strichartz estimate. For an `L²` datum `f` the same domination, now by the
blocks of `f` outside `s` (`ContDiffBump.fourierMultiplierCLM_sub_sum_eq_sum_sdiff`), bounds the
mixed norm of `T(·) (f - x_s)` by `C' τ(s)`, so `U = T(·) f` almost everywhere.

## Main declarations

* `ContDiffBump.exists_tendsto_eLpNorm_eLpNorm_sub_sum_apply_block_of_le_tsum_sq_rpow`: the
  dyadic series of the evolution of a datum in `\dot H^σ` converges in mixed norm, with the
  Strichartz estimate, and agrees with the evolution of `L²` on `L²` data.
* `ContDiffBump.fourierMultiplierCLM_sub_sum_eq_sum_sdiff`: the blocks of `f - ∑_{j ∈ s} Pⱼ f`
  are those of the `Pⱼ f` with `j ∉ s`.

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
  have hY := DiscreteConvolution.tsum_addRingConvolution_sq_rpow_le' c a
  calc eLpNorm (fun b ↦ eLpNorm (T b x) r volume) q ρ
      ≤ C * (∑' k, (c ⋆ᵣ₊ a) k ^ 2) ^ (2⁻¹ : ℝ) := by
        refine (hC x).trans ?_
        gcongr with k
        exact hx k
    _ ≤ C * ((∑' d, c d) * (∑' j, a j ^ 2) ^ (2⁻¹ : ℝ)) := by gcongr
    _ = _ := (mul_assoc ..).symm

/-- **Tails of the blocks of an `L²` function.** Let `y j = Pⱼ f` be the `L²` blocks of `f`, and let
the cutoffs whose indices differ by at least `L` have disjoint supports. Then
`Pₖ (f - ∑_{j ∈ s} y j)` is the sum of `Pₖ (y j)` over the scales `j ∉ s` with `|k - j| < L`. -/
theorem fourierMultiplierCLM_sub_sum_eq_sum_sdiff {m : ℤ → Lp ℂ ∞ (volume : Measure V)}
    (hm : ∀ j, m j =ᵐ[volume] fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) {L : ℕ}
    (hL : ∀ j k : ℤ, j + L ≤ k → ∀ ξ : V, φ.littlewoodPaley j ξ * φ.littlewoodPaley k ξ = 0)
    {f : Lp F 2 (volume : Measure V)} {y : ℤ → Lp F 2 (volume : Measure V)}
    (hy : ∀ j, y j = Lp.fourierMultiplierCLM F (m j) f) (k : ℤ) (s : Finset ℤ) :
    Lp.fourierMultiplierCLM F (m k) (f - ∑ j ∈ s, y j) =
      ∑ j ∈ Finset.Ioo (k - L) (k + L) \ s, Lp.fourierMultiplierCLM F (m k) (y j) := by
  set W := Finset.Ioo (k - L) (k + L)
  -- `Pₖ f` is the sum of `Pⱼ Pₖ f = Pₖ (y j)` over the scales `j ∈ W`, and the other blocks
  -- `Pₖ (y j)` vanish.
  have hrep : Lp.fourierMultiplierCLM F (m k) f =
      ∑ j ∈ W, Lp.fourierMultiplierCLM F (m k) (y j) := by
    rw [← φ.sum_fourierMultiplierCLM_fourierMultiplierCLM_littlewoodPaley hL hm k f]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hy j, Lp.fourierMultiplierCLM_fourierMultiplierCLM_comm]
  have hs : ∑ j ∈ s, Lp.fourierMultiplierCLM F (m k) (y j) =
      ∑ j ∈ W ∩ s, Lp.fourierMultiplierCLM F (m k) (y j) := by
    refine (Finset.sum_subset Finset.inter_subset_right fun j hjs hj ↦ ?_).symm
    rw [hy j]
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
    rw [φ.fourierMultiplierCLM_sub_sum_eq_sum_sdiff hm (fun j k h ↦ hL₂ j k (by omega))
      (fun j ↦ TauCeti.HomogeneousBesovSpace.block_eq_fourierMultiplierCLM hf (hm j)) k s]
    refine φ.ofReal_mul_enorm_sum_le_addRingConvolution (hm k) L u.block _
      (fun j hj ↦ (Finset.mem_sdiff.1 hj).2) fun j hj hd ↦ absurd ?_ hd
    simp only [Finset.mem_sdiff, Finset.mem_Ioo] at hj ⊢
    omega

/-! ### Convergence of the dyadic series -/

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
  have hnorm : (∑' j, ‖u.weightedBlocks j‖ₑ ^ 2) ^ (2⁻¹ : ℝ) = ‖u‖ₑ := by
    simp [u.eNorm_eq_tsum_rpow ENNReal.ofNat_ne_top]
  have hw : ∑' j, ‖u.weightedBlocks j‖ₑ ^ 2 ≠ ∞ :=
    ((ENNReal.rpow_lt_top_iff_of_pos (by norm_num)).1 (hnorm ▸ eNorm_lt_top)).ne
  obtain ⟨U, hlim, hle, hU⟩ := exists_tendsto_eLpNorm_eLpNorm_sub_sum_of_le_tsum_sq_rpow hq
    (g := fun j b ↦ T b (u.block j)) (fun j ↦ hT _) hK hw
    fun t ↦ by simpa only [map_sum] using hpart t
  refine ⟨U, by simpa only [map_sum] using hlim, hnorm ▸ hle, fun f hf ↦ hU _ (hT f) fun s₀ ↦ ?_⟩
  simpa only [map_sub, map_sum] using hL2 f hf s₀

end ContDiffBump

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Homogeneous.Basic
public import TauCeti.Analysis.Fourier.LittlewoodPaley
import Mathlib.MeasureTheory.Function.LpSeminorm.Count
import TauCeti.Analysis.PDE.Strichartz.HomogeneousBesov
import TauCeti.Analysis.Fourier.LittlewoodPaley.Tail
import TauCeti.Analysis.Normed.Lp.DiscreteConvolution
import TauCeti.Analysis.SpecificLimits.DyadicSum
import TauCeti.MeasureTheory.Function.Lp.MixedNorm.Series
import TauCeti.MeasureTheory.Function.LpSeminorm.SquareSum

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

When the square-sum estimate holds at every `b` of a topological space,
`‖T(b) f‖_r ≤ C (∑ⱼ 2^{2jσ} ‖Pⱼ f‖₂²)^{1/2}`, and each `b ↦ T(b) Pₖ x` is continuous for the `L^r`
distance, the series converges in `L^r` uniformly in `b`, to a continuous `U : β → L^r`
(`ContDiffBump.exists_continuous_tendsto_iSup_eLpNorm_sub_sum_apply_block_of_le_tsum_sq_rpow`).
For an evolution in time this is the statement that the solution is continuous with values in
`L^r`; it is the `ℓ²` counterpart of
`ContDiffBump.exists_continuous_tendsto_iSup_eLpNorm_sub_sum_apply_block`.

## The argument

The partial sum `x_t = ∑_{j ∈ t} Pⱼ u` over a finite set `t` of scales is an `L²` function, and its
block `Pₖ x_t` only involves the scales `j ∈ t` with `|k - j| < L`, since far blocks of `Pⱼ u`
vanish
(`TemperedDistribution.exists_fourierMultiplierCLM_eq_zero_of_eq_fourierMultiplierCLM`),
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

The same domination, applied at a single `b` to the norm `‖T(b) ·‖_r`, bounds the partial sums
over the sets `t` avoiding `s` by `C' τ(s)` at every `b` at once. So at every `b` the series
converges in `L^r`, to within `C' τ(s)` of its partial sum over `s`
(`MeasureTheory.exists_eLpNorm_eLpNorm_sub_sum_le_of_disjoint` over a one-point space), and the
convergence is uniform in `b`. The pieces `b ↦ T(b) Pⱼ u` are continuous
(`ContDiffBump.tendsto_eLpNorm_apply_block_sub`), hence so is the uniform limit.

## Main declarations

* `ContDiffBump.exists_tendsto_eLpNorm_eLpNorm_sub_sum_apply_block_of_le_tsum_sq_rpow`: the
  dyadic series of the evolution of a datum in `\dot H^σ` converges in mixed norm, with the
  Strichartz estimate, and agrees with the evolution of `L²` on `L²` data.
* `ContDiffBump.exists_continuous_tendsto_iSup_eLpNorm_sub_sum_apply_block_of_le_tsum_sq_rpow`:
  under the square-sum estimate at every `b`, it converges uniformly to a continuous limit.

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
  -- `Pₖ` has norm at most `1` on `L²`.
  have hP (j : ℤ) : ‖Lp.fourierMultiplierCLM F m (y j)‖ₑ ≤ 1 * ‖y j‖ₑ :=
    calc ‖Lp.fourierMultiplierCLM F m (y j)‖ₑ
        ≤ ‖Lp.fourierMultiplierCLM (E := V) F m‖ₑ * ‖y j‖ₑ := ContinuousLinearMap.le_opENorm _ _
      _ ≤ 1 * ‖y j‖ₑ := by
          gcongr
          rw [← ofReal_norm, ← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (φ.norm_fourierMultiplierCLM_littlewoodPaley_le hm)
  refine (mul_le_mul_right (eNorm_sum_le _ _) _).trans ?_
  simpa only [one_mul] using DiscreteConvolution.mul_sum_le_addRingConvolution (K := 1)
    (w := fun j ↦ ENNReal.ofReal (((2 : ℝ) ^ j) ^ σ)) htA
    (fun j _ _ ↦ le_of_eq (by rw [← TauCeti.ofReal_zpow_add_rpow two_pos, sub_add_cancel]))
    (fun j _ _ ↦ hP j) fun j hj hd ↦ by simp [hvan j hj hd]

/-- Under a square-sum bound `N f ≤ C (∑ₖ 2^{2kσ} ‖Pₖ f‖₂²)^{1/2}` for a function `N` on `L²`, such
as the mixed norm `‖T(·) f‖_{L^q_b L^r_x}` or the norm `‖T(b) f‖_r` at a single `b`, an `L²`
function `x` whose weighted blocks are dominated by a discrete convolution,
`2^{kσ} ‖Pₖ x‖₂ ≤ (c ⋆ a) k`, satisfies `N x ≤ C (∑ c) (∑ⱼ a j ²)^{1/2}`, by Young's inequality. -/
private theorem le_mul_tsum_mul_tsum_sq_rpow_of_le_addRingConvolution {σ : ℝ}
    {N : Lp F 2 (volume : Measure V) → ℝ≥0∞} {m : ℤ → Lp ℂ ∞ (volume : Measure V)} {C : ℝ≥0}
    (hC : ∀ f : Lp F 2 (volume : Measure V),
      N f ≤ C * (∑' j : ℤ, (ENNReal.ofReal (((2 : ℝ) ^ j) ^ σ) *
        ‖Lp.fourierMultiplierCLM F (m j) f‖ₑ) ^ 2) ^ (2⁻¹ : ℝ))
    {x : Lp F 2 (volume : Measure V)} {c a : ℤ → ℝ≥0∞}
    (hx : ∀ k, ENNReal.ofReal (((2 : ℝ) ^ k) ^ σ) * ‖Lp.fourierMultiplierCLM F (m k) x‖ₑ ≤
      (c ⋆ᵣ₊ a) k) :
    N x ≤ C * (∑' d, c d) * (∑' j, a j ^ 2) ^ (2⁻¹ : ℝ) := by
  have hY := DiscreteConvolution.tsum_addRingConvolution_sq_rpow_le' c a
  calc N x
      ≤ C * (∑' k, (c ⋆ᵣ₊ a) k ^ 2) ^ (2⁻¹ : ℝ) := by
        refine (hC x).trans ?_
        gcongr with k
        exact hx k
    _ ≤ C * ((∑' d, c d) * (∑' j, a j ^ 2) ^ (2⁻¹ : ℝ)) := by gcongr
    _ = _ := (mul_assoc ..).symm

/-- **The partial sums of the blocks.** There is `K < ∞`, depending only on `φ` and `σ`, with the
following property. Let `N` be a function on `L²`, such as the mixed norm
`‖T(·) f‖_{L^q_b L^r_x}` or the norm `‖T(b) f‖_r` at a single `b`, with the square-sum bound
`N f ≤ C (∑ₖ 2^{2kσ} ‖Pₖ f‖₂²)^{1/2}`. Then for every `u ∈ \dot B^σ_{2,2}` the partial sum
`x_t = ∑_{j ∈ t} Pⱼ u` over a finite set `t` of scales satisfies
`N x_t ≤ C K (∑_{j ∈ t} 2^{2jσ} ‖Pⱼ u‖₂²)^{1/2}`, and, if `u` is an `L²` function `f`,
`N (f - x_s) ≤ C K (∑_{j ∉ s} 2^{2jσ} ‖Pⱼ u‖₂²)^{1/2}`. -/
private theorem exists_apply_sum_block_le (σ : ℝ) :
    ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ (N : Lp F 2 (volume : Measure V) → ℝ≥0∞) (C : ℝ≥0),
      (∀ m : ℤ → Lp ℂ ∞ (volume : Measure V),
        (∀ j, m j =ᵐ[volume] fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) →
        ∀ f : Lp F 2 (volume : Measure V),
          N f ≤ C * (∑' j : ℤ, (ENNReal.ofReal (((2 : ℝ) ^ j) ^ σ) *
            ‖Lp.fourierMultiplierCLM F (m j) f‖ₑ) ^ 2) ^ (2⁻¹ : ℝ)) →
      ∀ u : TauCeti.HomogeneousBesovSpace F φ σ 2 2,
        (∀ t : Finset ℤ, N (∑ j ∈ t, u.block j) ≤
          C * K * (∑' j, (t : Set ℤ).indicator (fun j ↦ ‖u.weightedBlocks j‖ₑ) j ^ 2) ^
            (2⁻¹ : ℝ)) ∧
        ∀ f : Lp F 2 (volume : Measure V), u.toDistr = f → ∀ s : Finset ℤ,
          N (f - ∑ j ∈ s, u.block j) ≤
            C * K * (∑' j, ((s : Set ℤ)ᶜ).indicator (fun j ↦ ‖u.weightedBlocks j‖ₑ) j ^ 2) ^
              (2⁻¹ : ℝ) := by
  set m : ℤ → Lp ℂ ∞ (volume : Measure V) := fun j ↦
    (φ.memLp_ofReal_littlewoodPaley j ∞ ENNReal.top_ne_zero).toLp _
  have hm (j : ℤ) : m j =ᵐ[volume] fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ) :=
    (φ.memLp_ofReal_littlewoodPaley j ∞ ENNReal.top_ne_zero).coeFn_toLp
  obtain ⟨L₁, hL₁⟩ :=
    exists_fourierMultiplierCLM_eq_zero_of_eq_fourierMultiplierCLM (G := F) φ
      φ.isHomogeneousDyadicPartition_littlewoodPaley.toIsHomogeneousDyadicFamily
  simp only [← homogeneousLittlewoodPaleyBlock_apply] at hL₁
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
  refine ⟨∑' d, c d, ?_, fun N C hC u ↦ ⟨fun t ↦ ?_, fun f hf s ↦ ?_⟩⟩
  · rw [← sum_eq_tsum_indicator]
    exact ENNReal.sum_ne_top.2 fun _ _ ↦ ENNReal.ofReal_ne_top
  · refine le_mul_tsum_mul_tsum_sq_rpow_of_le_addRingConvolution (c := c)
      (a := (t : Set ℤ).indicator fun j ↦ ‖u.weightedBlocks j‖ₑ) (hC m hm) fun k ↦ ?_
    rw [map_sum, ← hw]
    exact φ.ofReal_mul_enorm_sum_le_addRingConvolution (hm k) L u.block t subset_rfl
      fun j _ ↦ hblock u k j
  · refine le_mul_tsum_mul_tsum_sq_rpow_of_le_addRingConvolution (c := c)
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
  obtain ⟨C, hC⟩ := hsq
  obtain ⟨K, hK, hKu⟩ := φ.exists_apply_sum_block_le (F := F) σ
  have hCK : (C : ℝ≥0∞) * K ≠ ∞ := ENNReal.mul_ne_top ENNReal.coe_ne_top hK
  refine ⟨(C * K).toNNReal, fun u ↦ ?_⟩
  obtain ⟨hpart, hL2⟩ := hKu (fun f ↦ eLpNorm (fun b ↦ eLpNorm (T b f) r volume) q ρ) C hC u
  rw [ENNReal.coe_toNNReal hCK]
  have hnorm : (∑' j, ‖u.weightedBlocks j‖ₑ ^ 2) ^ (2⁻¹ : ℝ) = ‖u‖ₑ := by
    simp [u.eNorm_eq_tsum_rpow ENNReal.ofNat_ne_top]
  have hw : ∑' j, ‖u.weightedBlocks j‖ₑ ^ 2 ≠ ∞ :=
    ((ENNReal.rpow_lt_top_iff_of_pos (by norm_num)).1 (hnorm ▸ eNorm_lt_top)).ne
  obtain ⟨U, hlim, hle, hU⟩ := exists_tendsto_eLpNorm_eLpNorm_sub_sum_of_le_tsum_sq_rpow hq
    (g := fun j b ↦ T b (u.block j)) (fun j ↦ hT _) hCK hw
    fun t ↦ by simpa only [map_sum] using hpart t
  refine ⟨U, by simpa only [map_sum] using hlim, hnorm ▸ hle, fun f hf ↦ hU _ (hT f) fun s₀ ↦ ?_⟩
  simpa only [map_sub, map_sum] using hL2 f hf s₀

/-! ### Uniform limits of the partial sums -/

/-- If each `b ↦ T(b) Pₖ x` is continuous for the `L^r` distance, then a function `U : ι → L^r`
that the partial sums `∑_{j ∈ s} T(b) Pⱼ u` of a datum `u ∈ \dot B^σ_{2,q}` approximate within
`τ s` at every `b`, with `τ s → 0`, is continuous: it is a uniform limit of continuous functions. -/
private theorem continuous_of_eLpNorm_sub_sum_block_le {r q : ℝ≥0∞} [Fact (1 ≤ r)] {ι : Type*}
    [TopologicalSpace ι] {σ : ℝ}
    (T : ι → Lp F 2 (volume : Measure V) →L[ℂ] Lp F 2 (volume : Measure V))
    (hcont : ∀ (j : ℤ) (m : Lp ℂ ∞ (volume : Measure V)),
      m =ᵐ[volume] (fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) →
        ∀ (x : Lp F 2 (volume : Measure V)) (b₀ : ι),
          Tendsto (fun b ↦ eLpNorm (⇑(T b (Lp.fourierMultiplierCLM F m x)) -
            ⇑(T b₀ (Lp.fourierMultiplierCLM F m x))) r volume) (𝓝 b₀) (𝓝 0))
    (u : TauCeti.HomogeneousBesovSpace F φ σ 2 q) {τ : Finset ℤ → ℝ≥0∞}
    (hτ : Tendsto τ atTop (𝓝 0)) {U : ι → Lp F r (volume : Measure V)}
    (hU : ∀ b s, eLpNorm (⇑(U b) - ⇑(∑ j ∈ s, T b (u.block j))) r volume ≤ τ s) :
    Continuous U := by
  refine continuous_iff_continuousAt.2 fun b₀ ↦ tendsto_iff_edist_tendsto_0.2 <|
    ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_
  -- Choose the scales `s` with `τ s ≤ ε / 3`; near `b₀` the partial sums over `s` move by at most
  -- `ε / 3`, and `U` stays within `ε / 3` of them at `b` and at `b₀`.
  have hε3 : 0 < ε / 3 := ENNReal.div_pos hε.ne' (by norm_num)
  obtain ⟨s, hs⟩ := (ENNReal.tendsto_nhds_zero.1 hτ _ hε3).exists
  set S : ι → Lp F 2 (volume : Measure V) := fun b ↦ ∑ j ∈ s, T b (u.block j)
  have hsum : Tendsto (fun b ↦ ∑ j ∈ s,
      eLpNorm (⇑(T b (u.block j)) - ⇑(T b₀ (u.block j))) r volume) (𝓝 b₀) (𝓝 0) := by
    simpa using tendsto_finsetSum s fun j _ ↦ φ.tendsto_eLpNorm_apply_block_sub T hcont u j b₀
  filter_upwards [ENNReal.tendsto_nhds_zero.1 hsum _ hε3] with b hb
  have hS : eLpNorm (⇑(S b) - ⇑(S b₀)) r volume ≤ ε / 3 := by
    refine le_trans ?_ hb
    calc eLpNorm (⇑(S b) - ⇑(S b₀)) r volume
        = eLpNorm (⇑(∑ j ∈ s, (T b (u.block j) - T b₀ (u.block j)))) r volume := by
          rw [Finset.sum_sub_distrib]
          exact eLpNorm_congr_ae (Lp.coeFn_sub _ _).symm
      _ ≤ ∑ j ∈ s, eLpNorm (⇑(T b (u.block j) - T b₀ (u.block j))) r volume := by
          rw [eLpNorm_congr_ae (Lp.coeFn_finsetSum _ _)]
          exact eLpNorm_sum_le Fact.out
      _ = _ := Finset.sum_congr rfl fun j _ ↦ eLpNorm_congr_ae (Lp.coeFn_sub _ _)
  have hsplit : ⇑(U b) - ⇑(U b₀) =
      (⇑(U b) - ⇑(S b)) + ((⇑(S b) - ⇑(S b₀)) + (⇑(S b₀) - ⇑(U b₀))) := by
    abel
  rw [Lp.edist_def, hsplit, ← ENNReal.add_thirds ε, add_assoc]
  refine (eLpNorm_add_le Fact.out).trans (add_le_add ((hU b s).trans hs) ?_)
  refine (eLpNorm_add_le Fact.out).trans (add_le_add hS ?_)
  rw [eLpNorm_sub_comm]
  exact (hU b₀ s).trans hs

/-! ### Uniform convergence of the dyadic series -/

/-- **The dyadic series of an evolution of a datum in `\dot H^σ`, uniformly in the parameter.** Let
`1 ≤ r`, let `Pⱼ` be the homogeneous Littlewood–Paley blocks built from `φ`, and let `T(b)`,
`b ∈ ι`, be bounded operators on `L²(V, F)` indexed by a topological space, with the square-sum
estimate at every `b`,

`‖T(b) f‖_r ≤ C (∑ⱼ 2^{2jσ} ‖Pⱼ f‖₂²)^{1/2}` for every `b ∈ ι` and `f ∈ L²`,

as given by `ContDiffBump.exists_forall_eLpNorm_le_tsum_sq_rpow_of_littlewoodPaley_le`, and such
that each `b ↦ T(b) Pₖ x` is continuous for the `L^r` distance. Then there is `C'` such that for
every `u ∈ \dot H^σ = \dot B^σ_{2,2}` the series `∑ⱼ T(b) Pⱼ u` converges in `L^r` uniformly in
`b`: there is a continuous `U : ι → L^r` such that `sup_b ‖U(b) - ∑_{j ∈ s} T(b) Pⱼ u‖_r` tends to
`0` along the finite sets `s` of scales, and `‖U(b)‖_r ≤ C' ‖u‖_{\dot H^σ}` for every `b`. This is
the `ℓ²` counterpart of `ContDiffBump.exists_continuous_tendsto_iSup_eLpNorm_sub_sum_apply_block`,
which treats `\dot B^σ_{2,1}`. The constant `C'` depends only on `φ`, `σ` and the constant of the
square-sum estimate. -/
theorem exists_continuous_tendsto_iSup_eLpNorm_sub_sum_apply_block_of_le_tsum_sq_rpow
    {r : ℝ≥0∞} [Fact (1 ≤ r)] {ι : Type*} [TopologicalSpace ι] (σ : ℝ)
    (T : ι → Lp F 2 (volume : Measure V) →L[ℂ] Lp F 2 (volume : Measure V))
    (hsq : ∃ C : ℝ≥0, ∀ m : ℤ → Lp ℂ ∞ (volume : Measure V),
      (∀ j, m j =ᵐ[volume] fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) →
      ∀ (b : ι) (f : Lp F 2 (volume : Measure V)),
        eLpNorm (T b f) r volume ≤
          C * (∑' j : ℤ, (ENNReal.ofReal (((2 : ℝ) ^ j) ^ σ) *
            ‖Lp.fourierMultiplierCLM F (m j) f‖ₑ) ^ 2) ^ (2⁻¹ : ℝ))
    (hcont : ∀ (j : ℤ) (m : Lp ℂ ∞ (volume : Measure V)),
      m =ᵐ[volume] (fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) →
        ∀ (x : Lp F 2 (volume : Measure V)) (b₀ : ι),
          Tendsto (fun b ↦ eLpNorm (⇑(T b (Lp.fourierMultiplierCLM F m x)) -
            ⇑(T b₀ (Lp.fourierMultiplierCLM F m x))) r volume) (𝓝 b₀) (𝓝 0)) :
    ∃ C : ℝ≥0, ∀ u : TauCeti.HomogeneousBesovSpace F φ σ 2 2,
      ∃ U : ι → Lp F r (volume : Measure V), Continuous U ∧
        Tendsto (fun s : Finset ℤ ↦
          ⨆ b, eLpNorm (⇑(U b) - ⇑(∑ j ∈ s, T b (u.block j))) r volume) atTop (𝓝 0) ∧
        ∀ b, ‖U b‖ₑ ≤ C * ‖u‖ₑ := by
  obtain ⟨C, hC⟩ := hsq
  obtain ⟨K, hK, hKu⟩ := φ.exists_apply_sum_block_le (F := F) σ
  have hCK : (C : ℝ≥0∞) * K ≠ ∞ := ENNReal.mul_ne_top ENNReal.coe_ne_top hK
  refine ⟨(C * K).toNNReal, fun u ↦ ?_⟩
  rw [ENNReal.coe_toNNReal hCK]
  -- `τ s` bounds by the tail of the `\dot H^σ` norm outside `s`, the same bound at every `b`.
  set a : ℤ → ℝ≥0∞ := fun j ↦ ‖u.weightedBlocks j‖ₑ
  set τ : Finset ℤ → ℝ≥0∞ := fun s ↦
    C * K * (∑' j, ((s : Set ℤ)ᶜ).indicator a j ^ 2) ^ (2⁻¹ : ℝ)
  have hnorm : (∑' j, a j ^ 2) ^ (2⁻¹ : ℝ) = ‖u‖ₑ := by
    simp [a, u.eNorm_eq_tsum_rpow ENNReal.ofNat_ne_top]
  have hτ_empty : τ ∅ = C * K * ‖u‖ₑ := by
    simp only [τ, Finset.coe_empty, Set.compl_empty, Set.indicator_univ, hnorm]
  have ha : ∑' j, a j ^ 2 ≠ ∞ :=
    ((ENNReal.rpow_lt_top_iff_of_pos (by norm_num)).1 (hnorm ▸ eNorm_lt_top)).ne
  have hτ : Tendsto τ atTop (𝓝 0) := by
    simpa using
      ENNReal.Tendsto.const_mul (ENNReal.tendsto_tsum_indicator_compl_sq_rpow ha) (Or.inr hCK)
  -- At every `b`, the partial sums over the finite sets `t` disjoint from `s` are at most `τ s`.
  have hdisj (b : ι) (t s : Finset ℤ) (h : Disjoint t s) :
      eLpNorm (⇑(∑ j ∈ t, T b (u.block j))) r volume ≤ τ s := by
    have hpart := (hKu (fun f ↦ eLpNorm (T b f) r volume) C (fun m hm f ↦ hC m hm b f) u).1 t
    rw [map_sum] at hpart
    refine hpart.trans (mul_le_mul_right ?_ _)
    have hsub : (t : Set ℤ) ⊆ (s : Set ℤ)ᶜ := fun i hi his ↦ Finset.disjoint_left.1 h hi his
    exact ENNReal.rpow_le_rpow (tsum_le_tsum fun i ↦ pow_le_pow_left₀ zero_le
      (Set.indicator_le_indicator_of_subset hsub (fun _ ↦ zero_le) i) 2) (by norm_num)
  -- So at every `b` the series converges in `L^r`, to within `τ s` of its partial sum over `s`:
  -- this is the mixed-norm statement over the one-point space `Unit`.
  have hpoint (b : ι) : ∃ v : Lp F r (volume : Measure V), ∀ s : Finset ℤ,
      eLpNorm (⇑v - ⇑(∑ j ∈ s, T b (u.block j))) r volume ≤ τ s := by
    obtain ⟨U, hU, -⟩ := MeasureTheory.exists_eLpNorm_eLpNorm_sub_sum_le_of_disjoint
      (ρ := Measure.dirac ()) (q := 1) le_rfl (g := fun j (_ : Unit) ↦ T b (u.block j))
      (fun _ ↦ aestronglyMeasurable_const) hτ (by rw [hτ_empty]; finiteness) fun t s h ↦ by
        rw [eLpNorm_dirac _ _ one_ne_zero, eNorm_eq_self]
        exact hdisj b t s h
    refine ⟨U (), fun s ↦ ?_⟩
    simpa only [eLpNorm_dirac _ _ one_ne_zero, eNorm_eq_self] using hU s
  choose U hU using hpoint
  refine ⟨U, ?_, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hτ
    (fun _ ↦ zero_le) fun s ↦ iSup_le fun b ↦ hU b s, fun b ↦ ?_⟩
  · exact φ.continuous_of_eLpNorm_sub_sum_block_le T hcont u hτ hU
  · calc ‖U b‖ₑ = eLpNorm (⇑(U b) - ⇑(∑ j ∈ (∅ : Finset ℤ), T b (u.block j))) r volume := by
          rw [Lp.eNorm_def, Finset.sum_empty]
          refine eLpNorm_congr_ae ?_
          filter_upwards [Lp.coeFn_zero F 2 (volume : Measure V)] with x hx
          rw [Pi.sub_apply, hx, Pi.zero_apply, sub_zero]
      _ ≤ τ ∅ := hU b ∅
      _ = _ := hτ_empty

end ContDiffBump

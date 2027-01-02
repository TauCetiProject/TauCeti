/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Distribution.FourierMultiplier
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.Fourier.FourierTransform
public import TauCeti.Analysis.Calculus.BumpFunction.LatticePartition
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import TauCeti.Analysis.Calculus.BumpFunction.Basic
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.BumpFunction.Translates
import TauCeti.Analysis.Calculus.ContDiff.Scaling
import TauCeti.Analysis.Calculus.IteratedFDeriv.Cutoff
import TauCeti.Analysis.Calculus.IteratedFDeriv.Flat
import TauCeti.Analysis.Distribution.TemperateGrowth
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Normed.Module.Ball

/-!
# Cutting off a Schwartz function

Let `χ : E → ℝ` be a smooth compactly supported function that equals `1` near the origin. For a
Schwartz function `f`, the truncations `x ↦ χ (R⁻¹ • x) • f x` are smooth and compactly supported,
and they converge to `f` in the Schwartz topology as `R → ∞`. Mathlib's
`SchwartzMap.dense_hasCompactSupport` gives the resulting density of compactly supported
functions in `𝓢(E, F)` when `E` is finite-dimensional.

This is how a statement proved for smooth compactly supported test functions is passed to Schwartz
test functions: any quantity controlled by finitely many Schwartz seminorms (for instance a
weighted sup norm of the Fourier transform) is approximated by its values on the truncations.

The estimate is explicit. If `h` is smooth with bounded derivatives and vanishes on the ball of
radius `ρ`, then every Schwartz seminorm of `h • f` is `O(ρ⁻¹)`: expand the derivatives of `h • f`
by the Leibniz rule; they vanish where `‖x‖ < ρ`, and where `‖x‖ ≥ ρ` trading one power of `‖x‖`
against `ρ⁻¹` bounds each term by a `(k + 1, ·)` seminorm of `f` divided by `ρ`. Suppose `χ = 1` on
the ball of radius `r` and `R ≥ 1`. The difference `f - χ (R⁻¹ • ·) • f` is
`(1 - χ (R⁻¹ • ·)) • f`, where `1 - χ (R⁻¹ • ·)` vanishes on the ball of radius `r R` and its
derivatives are bounded independently of `R`, so its `(k, n)` seminorm is `O(R⁻¹)`.

## Main results

* `SchwartzMap.seminorm_le_of_eq_smul_of_eq_zero`: the bound `seminorm k j (h • f) ≤ K / ρ` for a
  smooth `h` with bounded derivatives vanishing on the ball of radius `ρ`.
* `SchwartzMap.seminorm_le_mul_of_eq_smul_of_iteratedFDeriv_eq_zero`: the bound
  `seminorm k n (h • f) ≤ K ε` for a smooth `h` with scale-invariant derivative bounds vanishing on
  the annulus `ε < ‖y‖ < ε⁻¹` and a Schwartz function `f` flat at the origin.
* `SchwartzMap.seminorm_sub_smulLeftCLM_comp_inv_smul_le`: the explicit bound
  `seminorm k n (f - χ (R⁻¹ • ·) • f) ≤ K / (r R)` for `R ≥ 1`.
* `SchwartzMap.tendsto_smulLeftCLM_comp_inv_smul_atTop`: the truncations converge to `f` in
  `𝓢(E, F)`.
* `SchwartzMap.tendsto_smulLeftCLM_comp_inv_smul_of_tendsto`: the truncations of a convergent
  family `g a → f` converge to `f` as the scales tend to `∞`, since the truncation operators are
  equicontinuous for `R ≥ 1`.
* `SchwartzMap.tendsto_fourierMultiplierCLM_comp_inv_smul_smulLeftCLM`: truncating in space and then
  applying the low-pass Fourier multiplier `χ (R⁻¹ • ·)` also converges to `f` as `R → ∞`. For a
  compactly supported `χ` this multiplier is convolution with an approximate identity, so these are
  the smoothed truncations used to regularize tempered distributions.
* `SchwartzMap.hasCompactSupport_smulLeftCLM_comp_inv_smul`: the truncations are compactly
  supported.
* `SchwartzMap.tendsto_seminorm_smulLeftCLM_comp_smul_sub_atTop_of_iteratedFDeriv_eq_zero`: if the
  derivatives of `f` of order at most `N` vanish at `x`, the seminorms of order at most `N` of the
  products `φ (t • (· - x)) • f` with shrinking cutoffs tend to zero as `t → ∞`.
* `SchwartzMap.tendsto_smulLeftCLM_contDiffBump`: the truncations `φ (R⁻¹ ·) • f` by a
  `ContDiffBump` converge to `f` as `R → ∞`, for complex-valued multipliers, and
  `SchwartzMap.tendsto_seminorm_smulLeftCLM_contDiffBump_of_iteratedFDeriv_eq_zero`: as `R → 0⁺`
  their seminorms of order at most `N` tend to zero when `f` is flat to order `N` at the origin.
* `ContDiffBump.lowPassSchwartz`: the low-pass symbol `φ (R⁻¹ ·)` of a `ContDiffBump`, as a
  complex Schwartz function, and `ContDiffBump.mul_lowPassSchwartz_of_support_subset`: it fixes
  every symbol supported in the closed ball of radius `R φ.rIn`.
  `ContDiffBump.support_lowPassSchwartz_subset`: it is supported in the closed ball of radius
  `|R| φ.rOut`.
  `ContDiffBump.tsupport_lowPassSchwartz_sub_one_subset_compl_ball`: it equals `1` off a closed set
  disjoint from the open ball of radius `R φ.rIn`.
* `ContDiffBump.cutoffAt`: the translated and scaled cutoff `φ (s⁻¹ • (· - y))` as a complex
  Schwartz function (reducing to `ContDiffBump.lowPassSchwartz` at center `0`), with its
  translation/dilation covariance (`ContDiffBump.coe_cutoffAt_eq_comp`); for `0 < s`
  it equals `1` on `closedBall y (s * φ.rIn)` and is supported in `closedBall y (s * φ.rOut)`,
  its values have norm at most `1`, and its `m`-th iterated derivative is bounded by
  `M * s ^ (-m)` uniformly in `y`, `s` and the point
  (`ContDiffBump.exists_norm_iteratedFDeriv_cutoffAt_le`).
* `ContDiffBump.fourierInv_lowPassSchwartz_apply`: the kernel of the low-pass symbol is the
  `L¹`-normalised dilate `R^n 𝓕⁻ φ (R ·)` of the kernel at scale `1`.
* `ContDiffBump.integrable_fourierInv` and `ContDiffBump.integral_fourierInv`: the scale-one kernel
  is integrable and has integral one; `ContDiffBump.fourier_fourierInv`: its Fourier transform is
  the bump function.
* Mathlib's `SchwartzMap.dense_hasCompactSupport`: compactly supported functions are dense in
  `𝓢(E, F)` for finite-dimensional `E`.
* `IsCompact.exists_schwartzMap_cutoff_norm_le_one`: a compact subset `K` of an open set `U` has a
  compactly supported Schwartz cutoff `χ : 𝓢(E, ℂ)` with support in `U`, equal to `1` near `K` and
  at most `1` in norm; `IsCompact.exists_schwartzMap_cutoff` is the same without the norm bound.
* `SchwartzMap.exists_hasCompactSupport_norm_le_one_eq_one_on_ball`: every ball has a compactly
  supported Schwartz cutoff that is `1` on the ball and at most `1` in norm.
* `SchwartzMap.eq_zero_or_finiteDimensional_of_tsupport_subset_ball`: a Schwartz function whose
  topological support lies in `ball x r` is zero, or the space is finite-dimensional, as soon as
  there is a compactly supported Schwartz function equal to `1` on `ball x (2 * r)`.
* `IsCompact.exists_schwartzMap_support_subset_ball_and_eq_one`: for compact sets `K` and `L`
  there is a Schwartz function supported in a ball about `0` and equal to `1` on the differences
  `K - L`.
* `SchwartzMap.hasSum_smulLeftCLM_of_sum_eq_one`: a partition of unity `∑ⱼ χⱼ = 1` whose partial
  sums equal `1` on large balls and have derivatives bounded independently of the finite set of
  indices cuts a Schwartz function into pieces whose series converges to it in `𝓢(E, F)`. The
  partial sums are `f` times `∑_{j ∈ t} χⱼ`, so the same estimate as for the truncations applies.
* `SchwartzMap.hasSum_smulLeftCLM_latticeBump_sub`: the case of the partition of unity
  `∑ⱼ χ(· - j) = 1` by the integer translates of `TauCeti.latticeBump n` on `ℝⁿ`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, Section 7.1.
-/

public section

open Filter Metric Set
open scoped ContDiff Topology SchwartzMap

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

namespace SchwartzMap

variable {χ : E → ℝ}

/-- The truncation `χ (R⁻¹ • ·) • f` of a Schwartz function by a cutoff of temperate growth,
evaluated pointwise. -/
@[simp]
theorem smulLeftCLM_comp_inv_smul_apply (hχ : χ.HasTemperateGrowth) (R : ℝ) (f : 𝓢(E, F))
    (x : E) : smulLeftCLM F (fun y ↦ χ (R⁻¹ • y)) f x = χ (R⁻¹ • x) • f x :=
  smulLeftCLM_apply_apply (hχ.comp (R⁻¹ • ContinuousLinearMap.id ℝ E).hasTemperateGrowth) f x

/-- A truncation of a Schwartz function by a compactly supported cutoff is compactly supported. -/
theorem hasCompactSupport_smulLeftCLM_comp_inv_smul
    (hsupp : HasCompactSupport χ) {R : ℝ} (hR : R ≠ 0) (f : 𝓢(E, F)) :
    HasCompactSupport (smulLeftCLM F (fun y ↦ χ (R⁻¹ • y)) f) :=
  (hsupp.comp_smul (inv_ne_zero hR)).isCompact.of_isClosed_subset (isClosed_tsupport _)
    ((tsupport_smulLeftCLM_subset _ f).trans Set.inter_subset_right)

/-- Multiplying a Schwartz function by the shifted and dilated cutoff `φ (t • (· - x))`, for a
smooth compactly supported `φ` and `t ≠ 0`, is pointwise multiplication. -/
theorem smulLeftCLM_comp_smul_sub_apply {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) {t : ℝ} (ht : t ≠ 0) (x : E) (f : 𝓢(E, F)) :
    smulLeftCLM F (fun y ↦ φ (t • (y - x))) f = fun y ↦ φ (t • (y - x)) • f y :=
  smulLeftCLM_apply ((hφc.comp_homeomorph
    ((Homeomorph.subRight x).trans (Homeomorph.smulOfNeZero t ht))).hasTemperateGrowth
    (hφ.comp ((contDiff_const_smul t).comp (contDiff_id.sub contDiff_const)))) f

/-- Where `‖x‖ ≥ ρ > 0`, one power of `‖x‖` can be traded for `ρ⁻¹` against the next seminorm. -/
private lemma pow_mul_norm_iteratedFDeriv_le_div (f : 𝓢(E, F)) (k j : ℕ) {ρ : ℝ} (hρ : 0 < ρ)
    {x : E} (hx : ρ ≤ ‖x‖) :
    ‖x‖ ^ k * ‖iteratedFDeriv ℝ j f x‖ ≤ SchwartzMap.seminorm ℝ (k + 1) j f / ρ := by
  rw [le_div_iff₀ hρ]
  calc ‖x‖ ^ k * ‖iteratedFDeriv ℝ j f x‖ * ρ ≤ ‖x‖ ^ k * ‖iteratedFDeriv ℝ j f x‖ * ‖x‖ :=
        mul_le_mul_of_nonneg_left hx (by positivity)
    _ = ‖x‖ ^ (k + 1) * ‖iteratedFDeriv ℝ j f x‖ := by ring
    _ ≤ SchwartzMap.seminorm ℝ (k + 1) j f := le_seminorm ℝ (k + 1) j f x

/-- **The Leibniz estimate for multipliers.** Let `h` be smooth and vanish on an open set `U`. If
off `U` each term `‖y‖ ^ k ‖D^i h(y)‖ ‖D^{n - i} f(y)‖`, `i ≤ n`, of the Leibniz expansion of the
`n`-th derivative of `h • f` is at most `c i`, then the `(k, n)` seminorm of `h • f` is at most
`∑ᵢ (n choose i) c i`. -/
private lemma seminorm_le_sum_choose_mul_of_eq_smul {h : E → ℝ} (hh : ContDiff ℝ ∞ h) {U : Set E}
    (hU : IsOpen U) (h0 : ∀ y ∈ U, h y = 0) {f g : 𝓢(E, F)} (hg : ∀ y, g y = h y • f y)
    (k n : ℕ) {c : ℕ → ℝ} (hc0 : ∀ i, 0 ≤ c i)
    (hc : ∀ y ∉ U, ∀ i ≤ n,
      ‖y‖ ^ k * (‖iteratedFDeriv ℝ i h y‖ * ‖iteratedFDeriv ℝ (n - i) f y‖) ≤ c i) :
    SchwartzMap.seminorm ℝ k n g ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * c i := by
  have hK : 0 ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * c i :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (hc0 i)
  refine seminorm_le_bound ℝ k n g hK fun y ↦ ?_
  rw [show ⇑g = fun y ↦ h y • f y from funext hg]
  by_cases hy : y ∈ U
  · -- Near a point of `U` the product vanishes.
    have hzero : (fun y ↦ h y • f y) =ᶠ[𝓝 y] 0 := by
      filter_upwards [hU.mem_nhds hy] with z hz
      simp [h0 z hz]
    rwa [(hzero.iteratedFDeriv ℝ n).eq_of_nhds, iteratedFDeriv_zero, Pi.zero_apply, norm_zero,
      mul_zero]
  refine (mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_smul_le hh (f.smooth ⊤) y
    (by exact_mod_cast le_top)) (by positivity)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  calc ‖y‖ ^ k * ((n.choose i : ℝ) * ‖iteratedFDeriv ℝ i h y‖ * ‖iteratedFDeriv ℝ (n - i) f y‖)
      = (n.choose i : ℝ) *
          (‖y‖ ^ k * (‖iteratedFDeriv ℝ i h y‖ * ‖iteratedFDeriv ℝ (n - i) f y‖)) := by ring
    _ ≤ (n.choose i : ℝ) * c i := mul_le_mul_of_nonneg_left
        (hc y hy i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))) (Nat.cast_nonneg _)

/-- A Schwartz function times a smooth function `h` with bounded derivatives that vanishes on the
ball of radius `ρ` about the origin has Schwartz seminorms of size `O(ρ⁻¹)`. -/
theorem seminorm_le_of_eq_smul_of_eq_zero {h : E → ℝ} (hh : ContDiff ℝ ∞ h)
    {B : ℕ → ℝ} (hB : ∀ i y, ‖iteratedFDeriv ℝ i h y‖ ≤ B i) {ρ : ℝ} (hρ : 0 < ρ)
    (h0 : ∀ y, ‖y‖ < ρ → h y = 0) {f g : 𝓢(E, F)} (hg : ∀ y, g y = h y • f y)
    (k j : ℕ) :
    SchwartzMap.seminorm ℝ k j g ≤ (∑ i ∈ Finset.range (j + 1),
      (j.choose i : ℝ) * B i * SchwartzMap.seminorm ℝ (k + 1) (j - i) f) / ρ := by
  have hB0 : ∀ i, 0 ≤ B i := fun i ↦ (norm_nonneg _).trans (hB i 0)
  rw [Finset.sum_div]
  refine (seminorm_le_sum_choose_mul_of_eq_smul hh isOpen_ball
    (fun y hy ↦ h0 y (mem_ball_zero_iff.1 hy)) hg k j
    (c := fun i ↦ B i * (SchwartzMap.seminorm ℝ (k + 1) (j - i) f / ρ))
    (fun i ↦ by have := hB0 i; positivity) fun y hy i _ ↦ ?_).trans_eq
    (Finset.sum_congr rfl fun i _ ↦ by ring)
  -- Away from the ball, one power of `‖y‖` is traded for `ρ⁻¹`.
  rw [mul_left_comm]
  exact mul_le_mul (hB i y) (pow_mul_norm_iteratedFDeriv_le_div f k (j - i) hρ
    (not_lt.1 (mt mem_ball_zero_iff.2 hy))) (by positivity) (hB0 i)

/-- One term of the Leibniz expansion of `h • f`, off the annulus `ε < ‖y‖ < ε⁻¹`, for a multiplier
`h` with a scale-invariant bound on its derivative of order `i` and a Schwartz function `f` flat to
order `N` at the origin. -/
private lemma pow_mul_norm_iteratedFDeriv_mul_le {h : E → ℝ} {B ε : ℝ} {i k n N : ℕ} {y : E}
    (hB : ‖y‖ ^ i * ‖iteratedFDeriv ℝ i h y‖ ≤ B) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hy : ‖y‖ ≤ ε ∨ ε⁻¹ ≤ ‖y‖) (f : 𝓢(E, F)) (hf : ∀ l ≤ N, iteratedFDeriv ℝ l f 0 = 0)
    (hin : i ≤ n) (hn : n ≤ N) :
    ‖y‖ ^ k * (‖iteratedFDeriv ℝ i h y‖ * ‖iteratedFDeriv ℝ (n - i) f y‖) ≤
      B * ((SchwartzMap.seminorm ℝ 0 (N + 1) f + SchwartzMap.seminorm ℝ (k + 1) (n - i) f) *
        ε) := by
  have hB0 : 0 ≤ B := (by positivity : (0 : ℝ) ≤ _).trans hB
  rcases hy with hyε | hyε
  · -- Near the origin the flatness of `f` gains `i + 1` powers of `‖y‖`.
    have hy1 : ‖y‖ ≤ 1 := hyε.trans hε1
    have hfy : ‖iteratedFDeriv ℝ (n - i) f y‖ ≤
        SchwartzMap.seminorm ℝ 0 (N + 1) f * (‖y‖ ^ i * ε) := by
      have hflat := TauCeti.norm_iteratedFDeriv_sub_le_of_iteratedFDeriv_eq_zero (f := f) (x := 0)
        (k := N) (s := Set.univ) (fun z _ ↦ (f.smooth _).contDiffAt) convex_univ (Set.mem_univ _)
        (fun z _ ↦ f.norm_iteratedFDeriv_le_seminorm ℝ (N + 1) z) (j := N - (n - i)) (by omega)
        (fun l _ hl ↦ hf l hl) (Set.mem_univ y)
      rw [Nat.sub_sub_self (by omega), hf (n - i) (by omega), sub_zero, sub_zero] at hflat
      refine hflat.trans ?_
      gcongr
      calc ‖y‖ ^ (N - (n - i) + 1) ≤ ‖y‖ ^ (i + 1) :=
            pow_le_pow_of_le_one (norm_nonneg y) hy1 (by omega)
        _ ≤ ‖y‖ ^ i * ε := by rw [pow_succ]; gcongr
    calc ‖y‖ ^ k * (‖iteratedFDeriv ℝ i h y‖ * ‖iteratedFDeriv ℝ (n - i) f y‖)
        ≤ 1 * (‖iteratedFDeriv ℝ i h y‖ *
            (SchwartzMap.seminorm ℝ 0 (N + 1) f * (‖y‖ ^ i * ε))) := by
          gcongr; exact pow_le_one₀ (norm_nonneg y) hy1
      _ = (‖y‖ ^ i * ‖iteratedFDeriv ℝ i h y‖) * (SchwartzMap.seminorm ℝ 0 (N + 1) f * ε) := by ring
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (apply_nonneg _ _)
  · -- Far from the origin the decay of `f` gains a factor `ε`.
    have hy1 : 1 ≤ ‖y‖ := ((one_le_inv₀ hε).2 hε1).trans hyε
    have hfy := pow_mul_norm_iteratedFDeriv_le_div f k (n - i) (inv_pos.2 hε) hyε
    rw [div_inv_eq_mul] at hfy
    calc ‖y‖ ^ k * (‖iteratedFDeriv ℝ i h y‖ * ‖iteratedFDeriv ℝ (n - i) f y‖)
        = ‖iteratedFDeriv ℝ i h y‖ * (‖y‖ ^ k * ‖iteratedFDeriv ℝ (n - i) f y‖) := by ring
      _ ≤ (‖y‖ ^ i * ‖iteratedFDeriv ℝ i h y‖) *
            (SchwartzMap.seminorm ℝ (k + 1) (n - i) f * ε) :=
          mul_le_mul (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ hy1)) hfy
            (by positivity) (by positivity)
      _ ≤ _ := mul_le_mul hB (mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_left (apply_nonneg _ _)) hε.le) (by positivity) hB0

/-- **Multipliers vanishing on a large annulus.** Let `f` be a Schwartz function flat to order `N`
at the origin, and let `h` be smooth with the scale-invariant bounds `‖y‖ ^ i * ‖D^i h y‖ ≤ B i`. If
`h` vanishes on the annulus `ε < ‖y‖ < ε⁻¹`, where `0 < ε ≤ 1`, then the Schwartz seminorms of
`h • f` with `n ≤ N` derivatives are `O(ε)`, with a constant depending only on `B` and on seminorms
of `f`. -/
theorem seminorm_le_mul_of_eq_smul_of_iteratedFDeriv_eq_zero {h : E → ℝ} (hh : ContDiff ℝ ∞ h)
    {B : ℕ → ℝ} (hB : ∀ i y, ‖y‖ ^ i * ‖iteratedFDeriv ℝ i h y‖ ≤ B i) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) (h0 : ∀ y, ε < ‖y‖ → ‖y‖ < ε⁻¹ → h y = 0) {f g : 𝓢(E, F)}
    (hg : ∀ y, g y = h y • f y) {N : ℕ} (hf : ∀ i ≤ N, iteratedFDeriv ℝ i f 0 = 0) (k : ℕ) {n : ℕ}
    (hn : n ≤ N) :
    SchwartzMap.seminorm ℝ k n g ≤ (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * B i *
      (SchwartzMap.seminorm ℝ 0 (N + 1) f + SchwartzMap.seminorm ℝ (k + 1) (n - i) f)) * ε := by
  rw [Finset.sum_mul]
  refine (seminorm_le_sum_choose_mul_of_eq_smul hh (U := {y | ε < ‖y‖} ∩ {y | ‖y‖ < ε⁻¹})
    ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const))
    (fun y hy ↦ h0 y hy.1 hy.2) hg k n
    (c := fun i ↦ B i * ((SchwartzMap.seminorm ℝ 0 (N + 1) f +
      SchwartzMap.seminorm ℝ (k + 1) (n - i) f) * ε)) (fun i ↦ ?_) fun y hy i hi ↦ ?_).trans_eq
    (Finset.sum_congr rfl fun i _ ↦ by ring)
  · have : 0 ≤ B i := (by positivity : (0 : ℝ) ≤ _).trans (hB i 0)
    positivity
  · rw [mem_inter_iff, not_and_or, mem_ofPred_eq, mem_ofPred_eq, not_lt, not_lt] at hy
    exact pow_mul_norm_iteratedFDeriv_mul_le (hB i y) hε hε1 hy f hf hi hn

/-- For `R ≥ 1`, the derivatives of `1 - χ (R⁻¹ • ·)` are bounded by `1 + B i` when those of `χ`
are bounded by `B i`. -/
private lemma norm_iteratedFDeriv_one_sub_comp_inv_smul_le {B : ℕ → ℝ}
    (hB : ∀ i x, ‖iteratedFDeriv ℝ i χ x‖ ≤ B i) {R : ℝ} (hR : 1 ≤ R) (i : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ i (fun y ↦ 1 - χ (R⁻¹ • y)) x‖ ≤ 1 + B i := by
  have hB0 : 0 ≤ B i := (norm_nonneg _).trans (hB i 0)
  rcases eq_or_ne i 0 with rfl | hi
  · rw [norm_iteratedFDeriv_zero]
    refine (norm_sub_le _ _).trans ?_
    have := hB 0 (R⁻¹ • x)
    rw [norm_iteratedFDeriv_zero] at this
    simpa using this
  · have heq : (fun y ↦ 1 - χ (R⁻¹ • y)) = -(fun y ↦ χ (R⁻¹ • y) - 1) := by
      funext y
      exact (neg_sub _ _).symm
    rw [heq, iteratedFDeriv_neg_apply (𝕜 := ℝ), norm_neg]
    refine (TauCeti.norm_iteratedFDeriv_comp_inv_smul_sub_const_le hi (hB i) hR 1 x).trans ?_
    exact (div_le_self hB0 hR).trans (le_add_of_nonneg_left zero_le_one)

/-- **The truncation estimate.** Let `χ` be smooth with `‖D^i χ‖ ≤ B i` for every `i`, and equal
to `1` on the ball of radius `r > 0`. For `R ≥ 1` the `(k, n)` seminorm of `f - χ (R⁻¹ • ·) • f`
is at most `K / (r R)`, where `K` depends on `χ`, `f`, `k` and `n` but not on `R`. -/
theorem seminorm_sub_smulLeftCLM_comp_inv_smul_le (hχ : ContDiff ℝ ∞ χ)
    {B : ℕ → ℝ} (hB : ∀ i x, ‖iteratedFDeriv ℝ i χ x‖ ≤ B i)
    {r : ℝ} (hr : 0 < r) (hχ1 : ∀ y, ‖y‖ < r → χ y = 1) (f : 𝓢(E, F)) (k n : ℕ) {R : ℝ}
    (hR : 1 ≤ R) :
    SchwartzMap.seminorm ℝ k n (f - smulLeftCLM F (fun y ↦ χ (R⁻¹ • y)) f) ≤
      (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (1 + B i) *
        SchwartzMap.seminorm ℝ (k + 1) (n - i) f) / (r * R) := by
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hχt : χ.HasTemperateGrowth := .of_norm_iteratedFDeriv_le hχ fun i ↦ ⟨B i, hB i⟩
  refine seminorm_le_of_eq_smul_of_eq_zero (h := fun y ↦ 1 - χ (R⁻¹ • y))
    (contDiff_const.sub (hχ.comp (contDiff_const_smul _)))
    (norm_iteratedFDeriv_one_sub_comp_inv_smul_le hB hR) (mul_pos hr hR0) (fun y hy ↦ ?_)
    (fun y ↦ ?_) k n
  · -- Near the origin the truncation agrees with `f`.
    have hy' : ‖R⁻¹ • y‖ < r := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hR0.le, inv_mul_lt_iff₀ hR0]
      linarith
    simp [hχ1 _ hy']
  · simp [smulLeftCLM_comp_inv_smul_apply hχt R f y, sub_smul]

/-- **Truncations converge jointly.** Let `χ` be smooth with every derivative bounded and equal to
`1` near the origin. If `g a → f` in `𝓢(E, F)` and the scales `R a` tend to `∞`, then the
truncations `χ ((R a)⁻¹ • ·) • g a` converge to `f`. For `R ≥ 1`, by
`SchwartzMap.seminorm_sub_smulLeftCLM_comp_inv_smul_le`, each seminorm of `h - χ (R⁻¹ • ·) • h` is
at most `K h / (r R)`, where `K` is a finite combination of seminorms; `K (g a)` tends to `K f`. -/
theorem tendsto_smulLeftCLM_comp_inv_smul_of_tendsto (hχ : ContDiff ℝ ∞ χ)
    (hbdd : ∀ i, ∃ B, ∀ x, ‖iteratedFDeriv ℝ i χ x‖ ≤ B) (hχ1 : χ =ᶠ[𝓝 0] 1) {α : Type*}
    {l : Filter α} {R : α → ℝ} (hR : Tendsto R l atTop) {g : α → 𝓢(E, F)} {f : 𝓢(E, F)}
    (hg : Tendsto g l (𝓝 f)) :
    Tendsto (fun a ↦ smulLeftCLM F (fun y ↦ χ ((R a)⁻¹ • y)) (g a)) l (𝓝 f) := by
  choose B hB using hbdd
  obtain ⟨r, hr, hχr⟩ := Metric.eventually_nhds_iff.1 hχ1
  have hχ1' : ∀ y, ‖y‖ < r → χ y = 1 := fun y hy ↦ hχr (by rwa [dist_zero_right])
  have herr : Tendsto (fun a ↦ g a - smulLeftCLM F (fun y ↦ χ ((R a)⁻¹ • y)) (g a)) l
      (𝓝 0) := by
    rw [(schwartz_withSeminorms ℝ E F).tendsto_nhds]
    rintro ⟨k, n⟩ ε hε
    set K : 𝓢(E, F) → ℝ := fun h ↦ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (1 + B i) *
      SchwartzMap.seminorm ℝ (k + 1) (n - i) h
    have hK : Continuous K := continuous_finsetSum _ fun i _ ↦
      continuous_const.mul ((schwartz_withSeminorms ℝ E F).continuous_seminorm (k + 1, n - i))
    have hlim : Tendsto (fun a ↦ K (g a) * (r * R a)⁻¹) l (𝓝 0) := by
      simpa using ((hK.tendsto f).comp hg).mul
        (tendsto_inv_atTop_zero.comp (hR.const_mul_atTop hr))
    filter_upwards [hR.eventually_ge_atTop 1, hlim.eventually (gt_mem_nhds hε)] with a ha hKa
    rw [schwartzSeminormFamily_apply, sub_zero]
    exact (seminorm_sub_smulLeftCLM_comp_inv_smul_le hχ hB hr hχ1' _ k n ha).trans_lt
      (by rwa [div_eq_mul_inv])
  simpa using hg.sub herr

/-- **Truncations converge in the Schwartz topology.** If `χ` is smooth with every derivative
bounded (for instance, if `χ` is compactly supported) and equal to `1` near the origin, then
`χ (R⁻¹ • ·) • f → f` in `𝓢(E, F)` as `R → ∞`. -/
theorem tendsto_smulLeftCLM_comp_inv_smul_atTop (hχ : ContDiff ℝ ∞ χ)
    (hbdd : ∀ i, ∃ B, ∀ x, ‖iteratedFDeriv ℝ i χ x‖ ≤ B) (hχ1 : χ =ᶠ[𝓝 0] 1) (f : 𝓢(E, F)) :
    Tendsto (fun R : ℝ ↦ smulLeftCLM F (fun y ↦ χ (R⁻¹ • y)) f) atTop (𝓝 f) :=
  tendsto_smulLeftCLM_comp_inv_smul_of_tendsto hχ hbdd hχ1 tendsto_id tendsto_const_nhds

section ShrinkingCutoff

variable [FiniteDimensional ℝ E]

/-- **Shrinking cutoffs at a flat point.** If the derivatives of `f` of order at most `N` vanish
at `x`, the Schwartz seminorms of order `n ≤ N` of the products of `f` with the shrinking cutoffs
`φ (t • (· - x))` tend to zero as `t → ∞`: by `TauCeti.exists_norm_iteratedFDeriv_smul_le_mul`
their derivatives of order at most `N` are `O(t⁻¹)`, and they are supported in
`closedBall x t⁻¹`. -/
theorem tendsto_seminorm_smulLeftCLM_comp_smul_sub_atTop_of_iteratedFDeriv_eq_zero {φ : E → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφs : tsupport φ ⊆ closedBall 0 1) (f : 𝓢(E, F)) {x : E} {N : ℕ}
    (hf : ∀ i ≤ N, iteratedFDeriv ℝ i f x = 0) (k : ℕ) {n : ℕ} (hn : n ≤ N) :
    Tendsto (fun t : ℝ ↦ (smulLeftCLM F (fun y ↦ φ (t • (y - x))) f).seminorm ℝ k n)
      atTop (𝓝 0) := by
  have hφc : HasCompactSupport φ :=
    (isCompact_closedBall 0 1).of_isClosed_subset (isClosed_tsupport φ) hφs
  obtain ⟨C₀, hC₀, hC₀f⟩ := TauCeti.exists_norm_iteratedFDeriv_smul_le_mul (F := F) (r := N)
    (hφ.of_le (mod_cast le_top)) hφs
  set C := C₀ * f.seminorm ℝ 0 (N + 1)
  have hC := hC₀f (f.smooth _) hf fun z _ ↦ f.norm_iteratedFDeriv_le_seminorm ℝ (N + 1) z
  have hC0 : 0 ≤ C := mul_nonneg hC₀ (apply_nonneg _ _)
  refine squeeze_zero' (g := fun t : ℝ ↦ (‖x‖ + 1) ^ k * C * t⁻¹)
    (.of_forall fun _ ↦ apply_nonneg _ _) ?_
    (by simpa using tendsto_inv_atTop_zero.const_mul ((‖x‖ + 1) ^ k * C))
  filter_upwards [eventually_ge_atTop 1] with t ht
  have ht0 : 0 < t := one_pos.trans_le ht
  have ht1 : t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht
  refine seminorm_le_bound ℝ k n _ (by positivity) fun y ↦ ?_
  have hy := (hC t⁻¹ (inv_pos.2 ht0) ht1 n hn y).trans <| mul_le_mul_of_nonneg_left
    (pow_le_of_le_one (inv_nonneg.2 ht0.le) ht1 (by omega)) hC0
  have hsupp := TauCeti.tsupport_comp_inv_smul_sub_subset_closedBall hφs (inv_pos.2 ht0) x
  simp only [inv_inv, mul_one] at hy hsupp
  rw [smulLeftCLM_comp_smul_sub_apply hφ hφc ht0.ne']
  by_cases hyx : y ∈ closedBall x t⁻¹
  · have hy1 : ‖y‖ ≤ ‖x‖ + 1 := by
      calc ‖y‖ = ‖x + (y - x)‖ := by simp
        _ ≤ ‖x‖ + ‖y - x‖ := norm_add_le _ _
        _ ≤ ‖x‖ + 1 := by gcongr; exact (mem_closedBall_iff_norm.1 hyx).trans ht1
    calc ‖y‖ ^ k * ‖iteratedFDeriv ℝ n (fun y ↦ φ (t • (y - x)) • f y) y‖
        ≤ (‖x‖ + 1) ^ k * (C * t⁻¹) := by gcongr
      _ = (‖x‖ + 1) ^ k * C * t⁻¹ := by ring
  · -- Away from `closedBall x t⁻¹` the product vanishes near `y`.
    have hy0 : y ∉ tsupport fun y ↦ φ (t • (y - x)) • f y :=
      fun h ↦ hyx (hsupp (tsupport_smul_subset_left _ _ h))
    rw [Function.notMem_support.mp fun h ↦ hy0 (support_iteratedFDeriv_subset n h), norm_zero,
      mul_zero]
    positivity

end ShrinkingCutoff

section Truncation

variable [FiniteDimensional ℝ E] {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]

/-- The low-pass truncations `φ (R⁻¹ ·) • f` of a Schwartz function by a `ContDiffBump`, for
complex-valued multipliers, converge to `f` in the Schwartz topology along any family of scales
`R → ∞`. -/
theorem tendsto_smulLeftCLM_contDiffBump {α : Type*} {l : Filter α} {R : α → ℝ}
    (hR : Tendsto R l atTop) (φ : ContDiffBump (0 : E)) (f : 𝓢(E, G)) :
    Tendsto (fun a ↦ smulLeftCLM G (fun ξ ↦ (φ ((R a)⁻¹ • ξ) : ℂ)) f) l (𝓝 f) := by
  have hφ : (⇑φ).HasTemperateGrowth := φ.hasCompactSupport.hasTemperateGrowth φ.contDiff
  have h := (tendsto_smulLeftCLM_comp_smul (𝕜 := ℝ) f
    (g := φ.hasCompactSupport.toSchwartzMap φ.contDiff) φ.eventuallyEq_one.eq_of_nhds).comp
    (tendsto_inv_atTop_zero.comp hR)
  refine h.congr fun a ↦ ?_
  have hc : (fun ξ ↦ φ ((R a)⁻¹ • ξ)).HasTemperateGrowth := by fun_prop
  simp only [Function.comp_apply, HasCompactSupport.toSchwartzMap_toFun]
  rw [← smulLeftCLM_ofReal ℂ hc,
    RCLike.ofReal_eq_complex_ofReal]

/-- **Shrinking low-pass cutoffs at a flat point.** If the derivatives of `f` of order at most `N`
vanish at the origin, the Schwartz seminorms of order `n ≤ N` of the products `φ (R⁻¹ ·) • f` with
a `ContDiffBump`, for complex-valued multipliers, tend to zero along any family of scales
`R → 0⁺`. -/
theorem tendsto_seminorm_smulLeftCLM_contDiffBump_of_iteratedFDeriv_eq_zero {α : Type*}
    {l : Filter α} {R : α → ℝ} (hR : Tendsto R l (𝓝[>] 0)) (φ : ContDiffBump (0 : E))
    (f : 𝓢(E, G)) {N : ℕ} (hf : ∀ i ≤ N, iteratedFDeriv ℝ i f 0 = 0) (k : ℕ) {n : ℕ}
    (hn : n ≤ N) :
    Tendsto (fun a ↦ (smulLeftCLM G (fun ξ ↦ (φ ((R a)⁻¹ • ξ) : ℂ)) f).seminorm ℝ k n) l
      (𝓝 0) := by
  -- The rescaled bump `χ = φ (φ.rOut • ·)` is supported in the closed unit ball, and
  -- `φ (R⁻¹ • ξ) = χ ((R φ.rOut)⁻¹ • ξ)`.
  set χ : E → ℝ := fun z ↦ φ (φ.rOut • z)
  have hχ : ContDiff ℝ ∞ χ := φ.contDiff.comp (contDiff_const_smul _)
  have hχs : tsupport χ ⊆ closedBall 0 1 := by
    refine closure_minimal (fun z hz ↦ ?_) isClosed_closedBall
    have h : φ.rOut • z ∈ ball (0 : E) φ.rOut := φ.support_eq ▸ hz
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg φ.rOut_pos.le] at h
    exact mem_closedBall_zero_iff.2 ((mul_lt_iff_lt_one_right φ.rOut_pos).1 h).le
  have hRr := tendsto_nhdsWithin_iff.1 hR
  have ht : Tendsto (fun a ↦ (R a * φ.rOut)⁻¹) l atTop := by
    refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · simpa using hRr.1.mul_const φ.rOut
    · filter_upwards [hRr.2] with a ha using mul_pos ha φ.rOut_pos
  refine ((tendsto_seminorm_smulLeftCLM_comp_smul_sub_atTop_of_iteratedFDeriv_eq_zero hχ hχs f
    hf k hn).comp ht).congr fun a ↦ ?_
  have hφ : (⇑φ).HasTemperateGrowth := φ.hasCompactSupport.hasTemperateGrowth φ.contDiff
  have hc : (fun ξ ↦ φ ((R a)⁻¹ • ξ)).HasTemperateGrowth := by fun_prop
  have hχR : (fun y ↦ χ ((R a * φ.rOut)⁻¹ • (y - 0))) = fun ξ ↦ φ ((R a)⁻¹ • ξ) := by
    funext ξ
    simp only [χ, sub_zero, smul_smul]
    congr 2
    field_simp [φ.rOut_pos.ne']
  rw [Function.comp_apply, hχR, ← smulLeftCLM_ofReal ℂ hc, RCLike.ofReal_eq_complex_ofReal]

end Truncation

section FourierMultiplier

open FourierTransform

variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]

/-- **Smoothed truncations converge in the Schwartz topology.** Let `χ` and `η` be smooth real
functions with every derivative bounded, both equal to `1` near the origin. Along scales
`R → ∞`, first truncating a Schwartz function `f` in space by `η (R⁻¹ • ·)` and then applying the
low-pass Fourier multiplier with symbol `χ (R⁻¹ • ·)` gives functions converging to `f` in
`𝓢(E, G)`. When `χ` is compactly supported the multiplier is convolution with the Schwartz kernel
`𝓕⁻ (χ (R⁻¹ • ·))` (`SchwartzMap.fourierMultiplierCLM_eq_convolution`), an approximate identity. -/
theorem tendsto_fourierMultiplierCLM_comp_inv_smul_smulLeftCLM {χ η : E → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχb : ∀ i, ∃ B, ∀ x, ‖iteratedFDeriv ℝ i χ x‖ ≤ B)
    (hχ1 : χ =ᶠ[𝓝 0] 1) (hη : ContDiff ℝ ∞ η) (hηb : ∀ i, ∃ B, ∀ x, ‖iteratedFDeriv ℝ i η x‖ ≤ B)
    (hη1 : η =ᶠ[𝓝 0] 1) {α : Type*} {l : Filter α} {R : α → ℝ} (hR : Tendsto R l atTop)
    (f : 𝓢(E, G)) :
    Tendsto (fun a ↦ fourierMultiplierCLM G (fun ξ ↦ (χ ((R a)⁻¹ • ξ) : ℂ))
      (smulLeftCLM G (fun x ↦ η ((R a)⁻¹ • x)) f)) l (𝓝 f) := by
  -- Truncate in space, pass to the Fourier side, truncate there, and transform back.
  have hspace := (tendsto_smulLeftCLM_comp_inv_smul_atTop hη hηb hη1 f).comp hR
  have hfreq := tendsto_smulLeftCLM_comp_inv_smul_of_tendsto hχ hχb hχ1 hR
    (((fourierCLM ℂ 𝓢(E, G)).continuous.tendsto f).comp hspace)
  have h := ((fourierInvCLM ℂ 𝓢(E, G)).continuous.tendsto _).comp hfreq
  rw [fourierInvCLM_apply, fourierCLM_apply, fourierInv_fourier_eq] at h
  refine h.congr fun a ↦ ?_
  have hχt : χ.HasTemperateGrowth := .of_norm_iteratedFDeriv_le hχ hχb
  have hc : (fun ξ ↦ χ ((R a)⁻¹ • ξ)).HasTemperateGrowth :=
    hχt.comp ((R a)⁻¹ • ContinuousLinearMap.id ℝ E).hasTemperateGrowth
  simp only [Function.comp_apply, fourierCLM_apply, fourierInvCLM_apply,
    fourierMultiplierCLM_apply, ← smulLeftCLM_ofReal ℂ hc, RCLike.ofReal_eq_complex_ofReal]

end FourierMultiplier

section PartitionOfUnity

/-- **Partitions of unity converge in Schwartz space.** Let `χ : ι → E → ℝ` be a family of smooth
functions whose finite partial sums `∑_{j ∈ t} χⱼ - 1` have derivatives bounded independently of the
finite set `t`, and such that for every radius `R` the partial sums eventually equal `1` on the ball
of radius `R`. Then for every Schwartz function `f` the series `∑ⱼ χⱼ f` converges unconditionally
to `f` in `𝓢(E, F)`. -/
theorem hasSum_smulLeftCLM_of_sum_eq_one {ι : Type*} {χ : ι → E → ℝ}
    (hχ : ∀ j, ContDiff ℝ ∞ (χ j)) {B : ℕ → ℝ}
    (hB : ∀ (t : Finset ι) (i : ℕ) (y : E),
      ‖iteratedFDeriv ℝ i (fun y ↦ ∑ j ∈ t, χ j y - 1) y‖ ≤ B i)
    (h1 : ∀ R : ℝ, ∀ᶠ t in atTop, ∀ y : E, ‖y‖ < R → ∑ j ∈ t, χ j y = 1) (f : 𝓢(E, F)) :
    HasSum (fun j ↦ smulLeftCLM F (χ j) f) f := by
  have hB0 (i : ℕ) : 0 ≤ B i := (norm_nonneg _).trans (hB ∅ i 0)
  -- Each `χⱼ` has bounded derivatives of positive order, the partial sum over `t = {j}`.
  have hχt (j : ι) : (χ j).HasTemperateGrowth :=
    .of_norm_iteratedFDeriv_le_of_pos (hχ j) fun i hi ↦ ⟨B i, fun y ↦ by
      simpa [iteratedFDeriv_sub_const_apply hi] using hB {j} i y⟩
  rw [HasSum, (schwartz_withSeminorms ℝ E F).tendsto_nhds]
  rintro ⟨k, n⟩ ε hε
  set K := ∑ i ∈ Finset.range (n + 1),
    (n.choose i : ℝ) * B i * SchwartzMap.seminorm ℝ (k + 1) (n - i) f
  have hK : 0 ≤ K := Finset.sum_nonneg fun i _ ↦ by have := hB0 i; positivity
  have hρ : 0 < K / ε + 1 := by positivity
  filter_upwards [h1 (K / ε + 1)] with t ht
  -- The partial sum minus `f` is `f` times `∑_{j ∈ t} χⱼ - 1`, which vanishes on a large ball.
  refine (seminorm_le_of_eq_smul_of_eq_zero (h := fun y ↦ ∑ j ∈ t, χ j y - 1)
    ((ContDiff.sum fun j _ ↦ hχ j).sub contDiff_const) (hB t) hρ
    (fun y hy ↦ by rw [ht y hy, sub_self]) (f := f) (fun y ↦ ?_) k n).trans_lt ?_
  · simp [smulLeftCLM_apply_apply (hχt _), Finset.sum_smul, sub_smul]
  · rw [div_lt_iff₀ hρ]
    calc K = ε * (K / ε) := by field_simp
      _ < ε * (K / ε + 1) := by gcongr; linarith

end PartitionOfUnity

section Lattice

open TauCeti

variable {n : ℕ}

/-- **The lattice partition of unity converges in Schwartz space:** for every Schwartz function
`f`, the series `∑ⱼ χ(· - j) f` converges to `f` in `𝓢(ℝⁿ, F)`, where `χ = latticeBump n`. -/
theorem hasSum_smulLeftCLM_latticeBump_sub (f : 𝓢(EuclideanSpace ℝ (Fin n), F)) :
    HasSum (fun j : Fin n → ℤ ↦
      SchwartzMap.smulLeftCLM F (fun y ↦ latticeBump n (y - latticePoint j)) f) f := by
  choose B hB using fun i : ℕ ↦ exists_norm_iteratedFDeriv_latticeBump_le (n := n) i
  refine hasSum_smulLeftCLM_of_sum_eq_one contDiff_latticeBump_sub
    (fun s i y ↦ norm_iteratedFDeriv_sum_latticeBump_sub_sub_one_le (hB i) s y) (fun R ↦ ?_) f
  -- The partial sums over the lattice points of norm at most `R + √n` are `1` on the `R`-ball.
  filter_upwards [Filter.eventually_ge_atTop (finite_setOf_norm_latticePoint_le (R + √n)).toFinset]
    with s hs y hy
  exact sum_latticeBump_sub_eq_one (fun j hj ↦ hs ((Set.Finite.mem_toFinset _).2 hj.le))
    (by linarith : ‖y‖ + √n < R + √n)

end Lattice

end SchwartzMap

namespace ContDiffBump

variable [FiniteDimensional ℝ E] (φ : ContDiffBump (0 : E))

/-- The **low-pass symbol** `φ (R⁻¹ ·)` at a scale `R ≠ 0`, as a complex Schwartz function: it is
smooth and supported in the closed ball of radius `|R| φ.rOut`. -/
noncomputable def lowPassSchwartz {R : ℝ} (hR : R ≠ 0) : 𝓢(E, ℂ) :=
  HasCompactSupport.toSchwartzMap (f := fun ξ ↦ (φ (R⁻¹ • ξ) : ℂ))
    ((φ.hasCompactSupport.comp_smul (inv_ne_zero hR)).comp_left Complex.ofReal_zero)
    (Complex.ofRealCLM.contDiff.comp (φ.contDiff.comp (contDiff_const_smul _)))

/-- The values of the low-pass Schwartz symbol `φ (R⁻¹ ·)`. -/
@[simp]
theorem lowPassSchwartz_apply {R : ℝ} (hR : R ≠ 0) (ξ : E) :
    φ.lowPassSchwartz hR ξ = (φ (R⁻¹ • ξ) : ℂ) :=
  (rfl)

/-- The low-pass Schwartz symbol `φ (R⁻¹ ·)`, as a function. -/
theorem coe_lowPassSchwartz {R : ℝ} (hR : R ≠ 0) :
    ⇑(φ.lowPassSchwartz hR) = fun ξ ↦ (φ (R⁻¹ • ξ) : ℂ) :=
  (rfl)

/-- The low-pass Schwartz symbol at scale `R` is the dilation of the one at scale `1`. -/
theorem coe_lowPassSchwartz_eq_comp {R : ℝ} (hR : R ≠ 0) :
    ⇑(φ.lowPassSchwartz hR) = fun ξ ↦ φ.lowPassSchwartz one_ne_zero (R⁻¹ • ξ) := by
  ext ξ
  simp

/-- The low-pass symbol `φ (R⁻¹ ·)` is supported in the closed ball of radius `|R| φ.rOut`. -/
theorem support_lowPassSchwartz_subset {R : ℝ} (hR : R ≠ 0) :
    Function.support (φ.lowPassSchwartz hR) ⊆ closedBall 0 (|R| * φ.rOut) := by
  intro ξ hξ
  have hξ' : R⁻¹ • ξ ∈ Function.support φ := fun h ↦ hξ (by simp [h])
  rw [φ.support_eq, mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_eq_abs,
    inv_mul_lt_iff₀ (abs_pos.2 hR)] at hξ'
  exact mem_closedBall_zero_iff.2 hξ'.le

/-- **The low-pass symbol fixes low-frequency symbols.** Multiplication by `φ (R⁻¹ ·)`, `R > 0`,
fixes every function supported in the closed ball of radius `R φ.rIn`, where `φ (R⁻¹ ·) = 1`. -/
theorem mul_lowPassSchwartz_of_support_subset {R : ℝ} (hR : 0 < R) {g : E → ℂ}
    (hg : Function.support g ⊆ closedBall 0 (R * φ.rIn)) :
    g * ⇑(φ.lowPassSchwartz hR.ne') = g := by
  ext ξ
  by_cases hξ : g ξ = 0
  · simp [hξ]
  rw [Pi.mul_apply, lowPassSchwartz_apply, φ.one_of_mem_closedBall, Complex.ofReal_one, mul_one]
  rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hR.le, inv_mul_le_iff₀ hR]
  exact mem_closedBall_zero_iff.1 (hg hξ)

/-- The low-pass symbol `φ (R⁻¹ ·)`, `R > 0`, equals `1` off a closed set disjoint from the open
ball of radius `R φ.rIn`. -/
theorem tsupport_lowPassSchwartz_sub_one_subset_compl_ball {R : ℝ} (hR : 0 < R) :
    tsupport (⇑(φ.lowPassSchwartz hR.ne') - 1) ⊆ (ball 0 (R * φ.rIn))ᶜ := by
  have h : ⇑(φ.lowPassSchwartz hR.ne') - 1 =
      (fun t : ℝ ↦ -(t : ℂ)) ∘ fun ξ ↦ 1 - φ (R⁻¹ • (ξ - 0)) := by
    ext ξ
    simp
  rw [h]
  exact (tsupport_comp_subset (by simp) _).trans
    (φ.tsupport_one_sub_comp_inv_smul_sub_subset_compl_ball hR 0)

/-- The translated and scaled cutoff `u ↦ φ (s⁻¹ • (u - y))` at center `y` and nonzero scale `s`,
as a complex Schwartz function taking real values in `[0, 1]`. -/
noncomputable def cutoffAt (y : E) {s : ℝ} (hs : s ≠ 0) : 𝓢(E, ℂ) :=
  (φ.lowPassSchwartz hs).compSubConstCLM ℝ y

/-- Pointwise evaluation of `ContDiffBump.cutoffAt` at nonzero scale `s ≠ 0`. -/
@[simp]
theorem cutoffAt_apply (y : E) {s : ℝ} (hs : s ≠ 0) (u : E) :
    φ.cutoffAt y hs u = (φ (s⁻¹ • (u - y)) : ℂ) := by
  simp [cutoffAt, SchwartzMap.compSubConstCLM_apply]

/-- At center `0` and nonzero scale `s ≠ 0`, `ContDiffBump.cutoffAt` coincides with
`ContDiffBump.lowPassSchwartz`. -/
@[simp]
theorem cutoffAt_zero {s : ℝ} (hs : s ≠ 0) :
    φ.cutoffAt 0 hs = φ.lowPassSchwartz hs := by
  ext u
  simp

/-- Translation and dilation covariance of `ContDiffBump.cutoffAt` at nonzero scale `s ≠ 0`. -/
theorem coe_cutoffAt_eq_comp (y : E) {s : ℝ} (hs : s ≠ 0) :
    ⇑(φ.cutoffAt y hs) = fun u ↦ φ.lowPassSchwartz one_ne_zero (s⁻¹ • (u - y)) := by
  ext u
  simp

/-- For nonzero scale `s ≠ 0`, `φ.cutoffAt y hs` equals `1` at its center `y`. -/
theorem cutoffAt_self (y : E) {s : ℝ} (hs : s ≠ 0) : φ.cutoffAt y hs y = 1 := by
  simp [φ.apply_center]

/-- For `0 < s`, `φ.cutoffAt y hs.ne'` equals `1` on `closedBall y (s * φ.rIn)`. -/
theorem cutoffAt_eq_one_of_mem_closedBall {y u : E} {s : ℝ} (hs : 0 < s)
    (hu : u ∈ closedBall y (s * φ.rIn)) : φ.cutoffAt y hs.ne' u = 1 := by
  rw [cutoffAt_apply,
    φ.one_of_mem_closedBall ((TauCeti.inv_smul_sub_mem_closedBall_zero_iff hs).2 hu),
    Complex.ofReal_one]

/-- For `0 < s`, the topological support of `φ.cutoffAt y hs.ne'` is contained in
`closedBall y (s * φ.rOut)`. -/
theorem tsupport_cutoffAt_subset_closedBall (y : E) {s : ℝ} (hs : 0 < s) :
    tsupport (φ.cutoffAt y hs.ne') ⊆ closedBall y (s * φ.rOut) := by
  rw [funext (φ.cutoffAt_apply y hs.ne')]
  exact (tsupport_comp_subset Complex.ofReal_zero _).trans
    (TauCeti.tsupport_comp_inv_smul_sub_subset_closedBall φ.tsupport_eq.le hs y)

/-- For nonzero scale `s ≠ 0`, `φ.cutoffAt y hs` has compact support. -/
theorem hasCompactSupport_cutoffAt (y : E) {s : ℝ} (hs : s ≠ 0) :
    HasCompactSupport (φ.cutoffAt y hs) := by
  rw [funext (φ.cutoffAt_apply y hs)]
  exact (φ.hasCompactSupport.comp_inv_smul_sub hs y).comp_left Complex.ofReal_zero

/-- For `0 < s`, `φ.cutoffAt y hs.ne'` vanishes outside `closedBall y (s * φ.rOut)`. -/
theorem cutoffAt_eq_zero_of_notMem_closedBall {y u : E} {s : ℝ} (hs : 0 < s)
    (hu : u ∉ closedBall y (s * φ.rOut)) : φ.cutoffAt y hs.ne' u = 0 :=
  image_eq_zero_of_notMem_tsupport fun h ↦ hu (φ.tsupport_cutoffAt_subset_closedBall y hs h)

/-- For nonzero scale `s ≠ 0`, `‖φ.cutoffAt y hs u‖ ≤ 1` everywhere. -/
theorem norm_cutoffAt_le_one (y : E) {s : ℝ} (hs : s ≠ 0) (u : E) :
    ‖φ.cutoffAt y hs u‖ ≤ 1 := by
  rw [cutoffAt_apply, Complex.norm_real, Real.norm_of_nonneg φ.nonneg]
  exact φ.le_one

/-- For nonzero scale `s ≠ 0`, `‖1 - φ.cutoffAt y hs u‖ ≤ 1` everywhere. -/
theorem norm_one_sub_cutoffAt_le_one (y : E) {s : ℝ} (hs : s ≠ 0) (u : E) :
    ‖(1 : ℂ) - φ.cutoffAt y hs u‖ ≤ 1 := by
  rw [cutoffAt_apply, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_of_nonneg (sub_nonneg.2 φ.le_one)]
  exact sub_le_self _ φ.nonneg

/-- Uniform `m`-th Fréchet derivative bound for `ContDiffBump.cutoffAt`: there is `M ≥ 0`,
depending only on `φ` and `m`, such that for every centre `y`, every scale `0 < s`, and every
point `u`, `‖iteratedFDeriv ℝ m (φ.cutoffAt y hs.ne') u‖ ≤ M * s ^ (-(m : ℤ))`. -/
theorem exists_norm_iteratedFDeriv_cutoffAt_le (m : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (y : E) {s : ℝ} (hs : 0 < s) (u : E),
      ‖iteratedFDeriv ℝ m (φ.cutoffAt y hs.ne') u‖ ≤ M * s ^ (-(m : ℤ)) := by
  let φ₀ : 𝓢(E, ℂ) := φ.lowPassSchwartz one_ne_zero
  refine ⟨SchwartzMap.seminorm ℝ 0 m φ₀, apply_nonneg _ _, fun y s hs u ↦ ?_⟩
  rw [φ.coe_cutoffAt_eq_comp y hs.ne', zpow_neg, zpow_natCast, ← div_eq_mul_inv,
    le_div_iff₀ (pow_pos hs m)]
  exact (mul_comm _ _).trans_le (TauCeti.pow_mul_norm_iteratedFDeriv_comp_inv_smul_sub_le φ₀ hs
    le_rfl y (fun z ↦ SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ φ₀ m z) u)

section FourierKernel

open FourierTransform

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (φ : ContDiffBump (0 : E))

/-- The kernel `𝓕⁻ (φ (R⁻¹ ·))` of the low-pass symbol at a scale `R > 0` is the
`L¹`-normalised dilate `R^n 𝓕⁻ φ (R ·)` of the kernel at scale `1`, where `n` is the dimension. -/
theorem fourierInv_lowPassSchwartz_apply {R : ℝ} (hR : 0 < R) (y : E) :
    𝓕⁻ (⇑(φ.lowPassSchwartz hR.ne')) y =
      (R ^ Module.finrank ℝ E) • 𝓕⁻ (⇑(φ.lowPassSchwartz one_ne_zero)) (R • y) := by
  rw [coe_lowPassSchwartz_eq_comp, TauCeti.fourierInv_comp_smul, inv_inv, inv_pow, abs_inv,
    inv_inv, abs_of_pos (by positivity)]

private theorem fourierInv_eq_lowPassSchwartz_one :
    𝓕⁻ (fun ξ ↦ (φ ξ : ℂ)) = ⇑(𝓕⁻ (φ.lowPassSchwartz one_ne_zero) : 𝓢(E, ℂ)) := by
  simp [SchwartzMap.fourierInv_coe, coe_lowPassSchwartz]

/-- The inverse Fourier transform `𝓕⁻ φ` of a bump function, the kernel of the low-frequency
truncations, is integrable. -/
theorem integrable_fourierInv : MeasureTheory.Integrable (𝓕⁻ (fun ξ ↦ (φ ξ : ℂ))) := by
  rw [fourierInv_eq_lowPassSchwartz_one]
  exact (𝓕⁻ (φ.lowPassSchwartz one_ne_zero) : 𝓢(E, ℂ)).integrable

/-- **Fourier inversion for a bump function**: the Fourier transform of `𝓕⁻ φ` is `φ`. -/
theorem fourier_fourierInv : 𝓕 (𝓕⁻ (fun ξ ↦ (φ ξ : ℂ))) = fun ξ ↦ (φ ξ : ℂ) := by
  rw [fourierInv_eq_lowPassSchwartz_one, ← SchwartzMap.fourier_coe,
    FourierInvPair.fourier_fourierInv_eq]
  simp [coe_lowPassSchwartz]

/-- The inverse Fourier transform `𝓕⁻ φ` of a bump function has integral `φ 0 = 1`. -/
theorem integral_fourierInv : ∫ x, 𝓕⁻ (fun ξ ↦ (φ ξ : ℂ)) x = 1 := by
  rw [fourierInv_eq_lowPassSchwartz_one, SchwartzMap.integral_fourierInv_eq_apply_zero,
    lowPassSchwartz_apply]
  simp [φ.one_of_mem_closedBall (Metric.mem_closedBall_self φ.rIn_pos.le)]

end FourierKernel

end ContDiffBump

/-- A compact subset `K` of an open set `U` of a finite-dimensional space has a compactly supported
Schwartz cutoff, with topological support in `U`, at most `1` in norm and equal to `1` on a
neighbourhood of `K`. -/
theorem IsCompact.exists_schwartzMap_cutoff_norm_le_one [FiniteDimensional ℝ E] {K U : Set E}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ χ : 𝓢(E, ℂ), HasCompactSupport χ ∧ tsupport χ ⊆ U ∧ (∀ x, ‖χ x‖ ≤ 1) ∧
      ∀ᶠ x in 𝓝ˢ K, χ x = 1 := by
  obtain ⟨ψ, hψ, hψr, hψ1, hψc, hψU⟩ := hK.exists_contDiff_cutoff hU hKU
  have hc : HasCompactSupport fun x ↦ (ψ x : ℂ) := hψc.comp_left Complex.ofReal_zero
  have hd : ContDiff ℝ ∞ fun x ↦ (ψ x : ℂ) := Complex.ofRealCLM.contDiff.comp hψ
  have hχ : ⇑(hc.toSchwartzMap hd) = fun x ↦ (ψ x : ℂ) := funext (hc.toSchwartzMap_toFun hd)
  refine ⟨hc.toSchwartzMap hd, by rwa [hχ], ?_, fun x ↦ ?_, ?_⟩
  · rw [hχ]
    exact (tsupport_comp_subset Complex.ofReal_zero ψ).trans hψU
  · have h01 := hψr (Set.mem_range_self x)
    simpa only [hχ, Complex.norm_real, Real.norm_of_nonneg h01.1] using h01.2
  filter_upwards [subset_interior_iff_mem_nhdsSet.1 hψ1] with x hx
  rw [Set.mem_preimage, Set.mem_singleton_iff] at hx
  rw [hχ]
  simp [hx]

/-- A compact subset `K` of an open set `U` of a finite-dimensional space has a compactly supported
Schwartz cutoff, with topological support in `U` and equal to `1` on a neighbourhood of `K`. -/
theorem IsCompact.exists_schwartzMap_cutoff [FiniteDimensional ℝ E] {K U : Set E}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ χ : 𝓢(E, ℂ), HasCompactSupport χ ∧ tsupport χ ⊆ U ∧ ∀ᶠ x in 𝓝ˢ K, χ x = 1 := by
  obtain ⟨χ, hχc, hχU, -, hχ1⟩ := hK.exists_schwartzMap_cutoff_norm_le_one hU hKU
  exact ⟨χ, hχc, hχU, hχ1⟩

/-- For every ball of a finite-dimensional space there is a compactly supported Schwartz function
that is equal to `1` on the ball and at most `1` in norm everywhere. -/
theorem SchwartzMap.exists_hasCompactSupport_norm_le_one_eq_one_on_ball
    [FiniteDimensional ℝ E] (x : E) (R : ℝ) :
    ∃ η : 𝓢(E, ℂ), HasCompactSupport η ∧ (∀ y, ‖η y‖ ≤ 1) ∧ ∀ y ∈ ball x R, η y = 1 := by
  obtain ⟨η, hηc, -, hη, h1⟩ := (isCompact_closedBall x R).exists_schwartzMap_cutoff_norm_le_one
    isOpen_univ (Set.subset_univ _)
  exact ⟨η, hηc, hη, fun y hy ↦ h1.self_of_nhdsSet y (ball_subset_closedBall hy)⟩

/-- Let `η` be a complex Schwartz function with compact support that is equal to `1` on
`ball x (2 * r)`, and let `g` be a Schwartz function with `tsupport g ⊆ ball x r`. Then `g = 0` or
the space is finite-dimensional. -/
theorem SchwartzMap.eq_zero_or_finiteDimensional_of_tsupport_subset_ball {x : E} {r : ℝ}
    {η : 𝓢(E, ℂ)} {g : 𝓢(E, F)} (hηc : HasCompactSupport η) (hη : ∀ y ∈ ball x (2 * r), η y = 1)
    (hg : tsupport g ⊆ ball x r) : g = 0 ∨ FiniteDimensional ℝ E := by
  -- In infinite dimension `η = 0`, so `ball x r` is empty.
  refine (hηc.eq_zero_or_finiteDimensional ℝ η.continuous).imp_left fun h0 ↦
    SchwartzMap.ext fun u ↦ by_contra fun hu ↦ ?_
  have h := hg (subset_tsupport g hu)
  simpa [h0] using hη u (ball_subset_ball (by linarith [pos_of_mem_ball h]) h)

/-- **Cutoffs for differences of compact sets.** For compact sets `K` and `L` of a
finite-dimensional space there is a Schwartz function `χ` supported in a ball about `0` and equal
to `1` at all differences `x - y` of points `x ∈ K` and `y ∈ L`. -/
theorem IsCompact.exists_schwartzMap_support_subset_ball_and_eq_one [FiniteDimensional ℝ E]
    {K L : Set E} (hK : IsCompact K) (hL : IsCompact L) :
    ∃ (χ : 𝓢(E, ℂ)) (R : ℝ), Function.support χ ⊆ ball 0 R ∧ ∀ x ∈ K, ∀ y ∈ L, χ (x - y) = 1 := by
  obtain ⟨χ, hχc, -, hχ1⟩ := ((hK.prod hL).image continuous_sub).exists_schwartzMap_cutoff
    isOpen_univ (subset_univ _)
  obtain ⟨R, hR⟩ := hχc.isCompact.isBounded.subset_ball 0
  exact ⟨χ, R, (subset_tsupport _).trans hR,
    fun x hx y hy ↦ hχ1.self_of_nhdsSet _ ⟨(x, y), ⟨hx, hy⟩, rfl⟩⟩

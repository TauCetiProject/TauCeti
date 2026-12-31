/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.BumpFunction.LittlewoodPaley
public import TauCeti.Analysis.Fourier.L2Multiplier.Basic
public import TauCeti.MeasureTheory.Integral.CalderonZygmund.Operator
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.Order.Filter.AtTopBot.Interval
import TauCeti.Analysis.Calculus.BumpFunction.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.Homogeneous
import TauCeti.Analysis.Distribution.SchwartzSpace.LittlewoodPaley
import TauCeti.Analysis.Fourier.BandLimited.KernelDecay
import TauCeti.Analysis.Fourier.BandLimited.KernelIntegral
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Fourier.L2Multiplier.IntegrableSymbol
import TauCeti.Analysis.Fourier.LittlewoodPaley
import TauCeti.Analysis.Fourier.LittlewoodPaley.Reconstruction
import TauCeti.Analysis.SpecificLimits.DyadicSum
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.MeasureTheory.Integral.CalderonZygmund.StandardKernel.ScaleSum
import TauCeti.MeasureTheory.Integral.CalderonZygmund.Uniqueness
import TauCeti.MeasureTheory.Integral.DominatedConvergence

/-!
# Mihlin multipliers are Calderón–Zygmund operators

Let `V` be a real inner product space of finite dimension `n ≥ 1`, and let `m : V → ℂ` be of class
`C^N` away from the origin and satisfy Mihlin's condition

`‖D^k m ξ‖ ≤ A / ‖ξ‖ ^ k` for every `k ≤ N` and every `ξ ≠ 0`.

If `n + δ < N` with `0 < δ ≤ 1`, then the `L²` Fourier multiplier `T_m`
(`MeasureTheory.Lp.fourierMultiplierCLM`) is a Calderón–Zygmund operator: it has a standard kernel
`(x, y) ↦ k (x - y)` with exponent `δ` and a constant `C A`, where `C` does not depend on `m` or `A`
(`ContDiffBump.exists_hasStandardKernel_fourierMultiplierCLM`). So every theorem on operators with
a standard kernel (`TauCeti.HasStandardKernel`) applies to `T_m`: the weak type `(1, 1)`, `Lᵖ` and
`L^∞ → BMO` bounds, and the bounds for commutators with functions in BMO and VMO.

The Mihlin–Hörmander theorem of `TauCeti/Analysis/Fourier/MihlinHormander.lean` assumes only
`2N > n`. Under this weaker hypothesis `T_m` is still given by the kernel `k` off the support of its
argument (`ContDiffBump.ae_fourierMultiplierCLM_eq_integral_multiplierKernel`), and `k` satisfies
**Hörmander's integral condition**

`∫_{‖x‖ > 2 ‖h‖} ‖k (x - h) - k x‖ dx ≤ C A` for every `h`

(`ContDiffBump.exists_setLIntegral_eNorm_multiplierKernel_sub_sub_le`), since the derivatives of `m`
control the kernel in `L²`. The pointwise estimates of a standard kernel use more than `n + δ`
derivatives, and can fail with fewer: on the real line `m = 𝓕 1_{[1, 2]}` satisfies Mihlin's
condition of order `1`, and its kernel `1_{[1, 2]}` jumps
(`TauCeti/Examples/Analysis/Fourier/MihlinHormander.lean`).

## The argument

Let `ψⱼ` be the Littlewood–Paley cutoffs of a bump function `φ`, and let
`k x = ∑ⱼ 𝓕⁻ (ψⱼ • m) x` (`ContDiffBump.multiplierKernel`).

* The piece `ψⱼ • m` is supported in a ball of radius comparable to `2 ^ j` and its derivatives obey
  the bounds of that scale. Integrating by parts `N` times, its kernel is at most a multiple of
  `A (2 ^ j) ^ n (1 + 2 ^ j ‖x‖) ^ (-N)`, with a corresponding Hölder bound of exponent `δ`
  (`ContDiffBump.exists_norm_fourierInv_littlewoodPaley_smul_le`,
  `ContDiffBump.exists_norm_fourierInv_littlewoodPaley_smul_sub_le`). These follow from the general
  estimates of `TauCeti/Analysis/Fourier/BandLimited/KernelDecay.lean`.
* Kernels with these bounds at the scales `2 ^ j` sum to a standard kernel
  (`TauCeti.exists_isStandardKernel_tsum_of_dyadic`).
* With `2N > n` derivatives, the kernel of the piece `ψⱼ • m` is bounded in `L²` off the ball of
  radius `r` by a multiple of `A (2 ^ j) ^ (n / 2) (1 + 2 ^ j r) ^ (-N)`, and Hörmander's integral
  for it is at most a multiple of `A min (2 ^ j ‖h‖, (2 ^ j ‖h‖) ^ (n / 2 - N))`
  (`TauCeti/Analysis/Fourier/BandLimited/KernelIntegral.lean`). Both are summable over `j`, so the
  series converges almost everywhere and its sum satisfies Hörmander's condition.
* The multiplier with symbol `ψⱼ • m` is convolution with `𝓕⁻ (ψⱼ • m)`. The partial sums of the
  multipliers converge to `T_m f` in `L²`, and off the support of `f` the kernel integrals converge
  by the `L²` bounds, which identifies the kernel of `T_m`.

Away from the origin the kernel does not depend on `φ`, since a Calderón–Zygmund operator
determines its kernel off the diagonal.

## Main declarations

* `ContDiffBump.multiplierKernel`: the kernel of a Fourier multiplier, as a Littlewood–Paley series,
  with its convergence `ContDiffBump.hasSum_multiplierKernel`.
* `ContDiffBump.exists_isStandardKernel_multiplierKernel`: the kernel is a standard kernel.
* `ContDiffBump.exists_setLIntegral_eNorm_multiplierKernel_sub_sub_le`: Hörmander's condition for
  the kernel, for `2N > n`, with the almost everywhere convergence
  `ContDiffBump.ae_hasSum_multiplierKernel` of the series and the size estimate
  `ContDiffBump.exists_eLpNorm_two_multiplierKernel_restrict_le`.
* `ContDiffBump.ae_fourierMultiplierCLM_eq_integral_multiplierKernel`: the kernel represents `T_m`
  off the support of the argument, for `2N > n`.
* `ContDiffBump.exists_hasStandardKernel_fourierMultiplierCLM`: Mihlin multipliers are
  Calderón–Zygmund operators.
* `ContDiffBump.multiplierKernel_eq_multiplierKernel`: away from the origin the kernel does not
  depend on `φ`.
* `ContDiffBump.multiplierKernel_const_smul`, `ContDiffBump.multiplierKernel_neg`,
  `ContDiffBump.multiplierKernel_add`, `ContDiffBump.multiplierKernel_sub`,
  `ContDiffBump.multiplierKernel_continuousLinearMap_comp`: the kernel is linear in the symbol and
  commutes with continuous linear maps applied to the values of the symbol.
* `ContDiffBump.exists_hasStandardKernel_fourierMultiplierCLM_of_smul_eq`,
  `ContDiffBump.multiplierKernel_smul_of_smul_eq`: if `m` is homogeneous of degree `0`, then `T_m`
  is a Calderón–Zygmund operator and its kernel is homogeneous of degree `-n`.

## References

* E. M. Stein, *Harmonic Analysis: Real-Variable Methods, Orthogonality, and Oscillatory
  Integrals*, Chapter VI, §4.4.
* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Section 6.2.
* L. Hörmander, *Estimates for translation invariant operators in Lᵖ spaces*, Acta Math. **104**
  (1960), 93–140.
-/

public section

noncomputable section

open scoped ENNReal NNReal FourierTransform ContDiff Topology
open MeasureTheory Metric Filter Module Set

namespace TauCeti

variable {V E F : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- The **kernel of the Fourier multiplier** with symbol `m`, assembled from the Littlewood–Paley
cutoffs `ψⱼ` of the bump function `φ`: `k x = ∑ⱼ 𝓕⁻ (ψⱼ • m) x`, the sum over `j ∈ ℤ`. For a symbol
with values in a complete space `E` satisfying Mihlin's condition of order `N > dim V`, the series
converges unconditionally at every `x ≠ 0` (`ContDiffBump.hasSum_multiplierKernel`), and its sum at
`x ≠ 0` does not depend on `φ` (`ContDiffBump.multiplierKernel_eq_multiplierKernel`). For
`N > dim V / 2` it converges at almost every `x` (`ContDiffBump.ae_hasSum_multiplierKernel`). -/
def _root_.ContDiffBump.multiplierKernel (φ : ContDiffBump (0 : V)) (m : V → E) (x : V) : E :=
  ∑' j : ℤ, 𝓕⁻ (fun ξ ↦ φ.littlewoodPaley j ξ • m ξ) x

theorem _root_.ContDiffBump.multiplierKernel_apply (φ : ContDiffBump (0 : V)) (m : V → E) (x : V) :
    φ.multiplierKernel m x = ∑' j : ℤ, 𝓕⁻ (fun ξ ↦ φ.littlewoodPaley j ξ • m ξ) x :=
  (rfl)

/-! ### The kernels of the pieces -/

section Pieces

variable (φ : ContDiffBump (0 : V))

omit [MeasurableSpace V] [BorelSpace V] in
/-- The pieces `ψⱼ • m` of a Mihlin symbol are supported in `closedBall 0 (2 ^ j R)` and their
derivatives obey the bounds of that scale, with `R ≥ 1` depending only on `φ`. -/
private theorem exists_adapted_littlewoodPaley_smul (N : ℕ) :
    ∃ C R : ℝ, 0 ≤ C ∧ 1 ≤ R ∧ ∀ {m : V → E}, ContDiffOn ℝ N m {0}ᶜ → ∀ {A : ℝ≥0},
      (∀ k ≤ N, ∀ ξ ≠ 0, ‖iteratedFDeriv ℝ k m ξ‖ ≤ A / ‖ξ‖ ^ k) → ∀ j : ℤ,
        tsupport (fun ξ ↦ φ.littlewoodPaley j ξ • m ξ) ⊆ closedBall 0 (2 ^ j * R) ∧
        ∀ k ≤ N, ∀ ξ, ‖iteratedFDeriv ℝ k (fun ξ ↦ φ.littlewoodPaley j ξ • m ξ) ξ‖ ≤
          C * A / (2 ^ j * R) ^ k := by
  obtain ⟨C, hC, h⟩ := φ.exists_norm_iteratedFDeriv_littlewoodPaley_smul_le N
  set R := max 1 φ.rOut
  have hR : 1 ≤ R := le_max_left _ _
  refine ⟨C * R ^ N, R, by positivity, hR, fun {m} hm {A} hA j ↦ ⟨fun ξ hξ ↦ ?_, fun k hk ξ ↦ ?_⟩⟩
  · rw [mem_closedBall_zero_iff]
    refine (φ.tsupport_littlewoodPaley_subset j (tsupport_smul_subset_left _ _ hξ)).2.trans ?_
    gcongr
    exact le_max_right _ _
  · refine (h hm A.coe_nonneg hA j k hk ξ).trans ?_
    have hRk : R ^ k ≤ R ^ N := pow_le_pow_right₀ hR hk
    rw [mul_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    calc C * A * ((2 ^ j) ^ k * R ^ k) ≤ C * A * ((2 ^ j) ^ k * R ^ N) := by gcongr
      _ = _ := by ring

/-- Passing from the scale `2 ^ j R` to the scale `2 ^ j` in the decay bounds. -/
private theorem scale_bound_le {n : ℕ} {N : ℕ} {R δ B r : ℝ} (hR : 1 ≤ R) (hB : 0 ≤ B)
    (hr : 0 ≤ r) (j : ℤ) :
    B * (2 ^ j * R) ^ ((n : ℝ) + δ) / (1 + 2 ^ j * R * r) ^ N ≤
      B * R ^ ((n : ℝ) + δ) * ((2 : ℝ) ^ j) ^ ((n : ℝ) + δ) * (1 + 2 ^ j * r) ^ (-(N : ℝ)) := by
  have h2 : (0 : ℝ) < 2 ^ j := by positivity
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_mul_inv,
    Real.mul_rpow h2.le (by positivity)]
  gcongr ?_ / (1 + ?_ * r) ^ N
  · exact le_of_eq (by ring)
  · exact le_mul_of_one_le_right h2.le hR

/-- **The kernels of the Littlewood–Paley pieces decay.** For symbols `m` satisfying Mihlin's
condition of order `N` with constant `A`,

`‖𝓕⁻ (ψⱼ • m) x‖ ≤ C A (2 ^ j) ^ n (1 + 2 ^ j ‖x‖) ^ (-N)`, `n = dim V`,

with `C` independent of `m`, `A`, `j` and `x`. -/
theorem _root_.ContDiffBump.exists_norm_fourierInv_littlewoodPaley_smul_le (N : ℕ) :
    ∃ C : ℝ≥0, ∀ {m : V → E}, ContDiffOn ℝ N m {0}ᶜ → ∀ {A : ℝ≥0},
      (∀ k ≤ N, ∀ ξ ≠ 0, ‖iteratedFDeriv ℝ k m ξ‖ ≤ A / ‖ξ‖ ^ k) → ∀ (j : ℤ) (x : V),
        ‖𝓕⁻ (fun ξ ↦ φ.littlewoodPaley j ξ • m ξ) x‖ ≤
          (C * A : ℝ≥0) * ((2 : ℝ) ^ j) ^ (finrank ℝ V : ℝ) * (1 + 2 ^ j * ‖x‖) ^ (-(N : ℝ)) := by
  obtain ⟨C, R, hC, hR, h⟩ := exists_adapted_littlewoodPaley_smul (E := E) φ N
  set c : ℝ := 4 ^ N * volume.real (closedBall (0 : V) 1) * C * R ^ (finrank ℝ V : ℝ)
  have hc : 0 ≤ c := by positivity
  refine ⟨c.toNNReal, fun {m} hm {A} hA j x ↦ ?_⟩
  obtain ⟨hs, hd⟩ := h hm hA j
  refine (norm_fourierInv_le_of_tsupport_subset_closedBall (by positivity)
    (φ.contDiff_littlewoodPaley_smul (n := N) hm j) hs hd x).trans ?_
  have key := scale_bound_le (n := finrank ℝ V) (N := N) (δ := 0) hR
    (by positivity : 0 ≤ 4 ^ N * volume.real (closedBall (0 : V) 1) * (C * A)) (norm_nonneg x) j
  simp only [add_zero] at key
  rw [Real.rpow_natCast (2 ^ j * R)] at key
  refine key.trans_eq ?_
  rw [NNReal.coe_mul, Real.coe_toNNReal _ hc]
  simp only [c]
  ring

/-- **The kernels of the Littlewood–Paley pieces are Hölder continuous.** For `0 ≤ δ ≤ 1`, symbols
`m` satisfying Mihlin's condition of order `N` with constant `A`, and `2 ‖x - y‖ ≤ ‖y‖`,

`‖𝓕⁻ (ψⱼ • m) x - 𝓕⁻ (ψⱼ • m) y‖ ≤ C A ‖x - y‖ ^ δ (2 ^ j) ^ (n + δ) (1 + 2 ^ j ‖y‖) ^ (-N)`,

with `n = dim V` and `C` independent of `m`, `A`, `j`, `x` and `y`. -/
theorem _root_.ContDiffBump.exists_norm_fourierInv_littlewoodPaley_smul_sub_le (N : ℕ) {δ : ℝ}
    (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) :
    ∃ C : ℝ≥0, ∀ {m : V → E}, ContDiffOn ℝ N m {0}ᶜ → ∀ {A : ℝ≥0},
      (∀ k ≤ N, ∀ ξ ≠ 0, ‖iteratedFDeriv ℝ k m ξ‖ ≤ A / ‖ξ‖ ^ k) → ∀ (j : ℤ) (x y : V),
        2 * ‖x - y‖ ≤ ‖y‖ →
        ‖𝓕⁻ (fun ξ ↦ φ.littlewoodPaley j ξ • m ξ) x - 𝓕⁻ (fun ξ ↦ φ.littlewoodPaley j ξ • m ξ) y‖ ≤
          (C * A : ℝ≥0) * ‖x - y‖ ^ δ * ((2 : ℝ) ^ j) ^ (finrank ℝ V + δ) *
            (1 + 2 ^ j * ‖y‖) ^ (-(N : ℝ)) := by
  obtain ⟨C, R, hC, hR, h⟩ := exists_adapted_littlewoodPaley_smul (E := E) φ N
  set c : ℝ := 16 ^ N * (4 * Real.pi) * volume.real (closedBall (0 : V) 1) * C *
    R ^ (finrank ℝ V + δ)
  have hc : 0 ≤ c := by positivity
  refine ⟨c.toNNReal, fun {m} hm {A} hA j x y hxy ↦ ?_⟩
  obtain ⟨hs, hd⟩ := h hm hA j
  refine (norm_fourierInv_sub_le_of_tsupport_subset_closedBall (by positivity)
    (φ.contDiff_littlewoodPaley_smul (n := N) hm j) hs hd hδ₀ hδ₁ hxy).trans ?_
  refine (scale_bound_le (n := finrank ℝ V) (N := N) (δ := δ) hR (by positivity)
    (norm_nonneg y) j).trans_eq ?_
  rw [NNReal.coe_mul, Real.coe_toNNReal _ hc]
  simp only [c]
  ring

/-- For a symbol with values in a complete space satisfying Mihlin's condition of order
`N > dim V`, the series defining the kernel converges unconditionally away from the origin. -/
theorem _root_.ContDiffBump.hasSum_multiplierKernel [CompleteSpace E] {N : ℕ}
    (hN : finrank ℝ V < N) {m : V → E} (hm : ContDiffOn ℝ N m {0}ᶜ) {A : ℝ≥0}
    (hA : ∀ k ≤ N, ∀ ξ ≠ 0, ‖iteratedFDeriv ℝ k m ξ‖ ≤ A / ‖ξ‖ ^ k) {x : V} (hx : x ≠ 0) :
    HasSum (fun j : ℤ ↦ 𝓕⁻ (fun ξ ↦ φ.littlewoodPaley j ξ • m ξ) x) (φ.multiplierKernel m x) := by
  have : Nontrivial V := ⟨x, 0, hx⟩
  obtain ⟨C, hC⟩ := φ.exists_norm_fourierInv_littlewoodPaley_smul_le (E := E) N
  obtain ⟨_, -, h⟩ := exists_tsum_zpow_rpow_mul_one_add_rpow_neg_le
    (by exact_mod_cast finrank_pos : (0 : ℝ) < finrank ℝ V) (by exact_mod_cast hN : _ < (N : ℝ))
  exact (Summable.of_norm_bounded ((h _ (norm_pos_iff.2 hx)).1.mul_left ((C * A : ℝ≥0) : ℝ))
    fun j ↦ (hC hm hA j x).trans_eq (mul_assoc _ _ _)).hasSum

/-- **The kernel of a Mihlin multiplier is a standard kernel.** Let `V` have dimension `n ≥ 1`, and
let `0 < δ ≤ 1` and `n + δ < N`. There is a constant `C` such that, for every symbol `m` of class
`C^N` away from the origin satisfying Mihlin's condition of order `N` with constant `A`, the kernel
`(x, y) ↦ k (x - y)`, `k = φ.multiplierKernel m`, is a standard Calderón–Zygmund kernel with
constant `C A` and exponent `δ`. -/
theorem _root_.ContDiffBump.exists_isStandardKernel_multiplierKernel [CompleteSpace E]
    [Nontrivial V] {N : ℕ} {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) (hN : finrank ℝ V + δ < N) :
    ∃ C : ℝ≥0, ∀ {m : V → E}, ContDiffOn ℝ N m {0}ᶜ → ∀ {A : ℝ≥0},
      (∀ k ≤ N, ∀ ξ ≠ 0, ‖iteratedFDeriv ℝ k m ξ‖ ≤ A / ‖ξ‖ ^ k) →
        IsStandardKernel (fun x y ↦ φ.multiplierKernel m (x - y)) (finrank ℝ V) (C * A) δ := by
  obtain ⟨C₁, h₁⟩ := φ.exists_norm_fourierInv_littlewoodPaley_smul_le (E := E) N
  obtain ⟨C₂, h₂⟩ := φ.exists_norm_fourierInv_littlewoodPaley_smul_sub_le (E := E) N hδ₀.le hδ₁
  obtain ⟨C, hC⟩ := exists_isStandardKernel_tsum_of_dyadic (X := V) (G := E)
    (by exact_mod_cast finrank_pos : (0 : ℝ) < finrank ℝ V) hδ₀ hN
  refine ⟨C * max C₁ C₂, fun {m} hm {A} hA ↦ ?_⟩
  rw [mul_assoc]
  refine hC (fun j x y _ ↦ ?_) (fun j x y y' hy ↦ ?_) fun j x y y' hy ↦ ?_
  · rw [dist_eq_norm]
    refine (h₁ hm hA j _).trans ?_
    gcongr
    exact le_max_left _ _
  · have e : ‖x - y' - (x - y)‖ = dist y y' := by rw [sub_sub_sub_cancel_left, dist_eq_norm]
    have h := h₂ hm hA j (x - y') (x - y) (by rw [e, ← dist_eq_norm]; exact hy.le)
    rw [e, ← dist_eq_norm x y] at h
    refine (norm_sub_rev _ _).trans_le (h.trans ?_)
    gcongr
    exact le_max_right _ _
  · have e : ‖y' - x - (y - x)‖ = dist y y' := by
      rw [sub_sub_sub_cancel_right, dist_comm, dist_eq_norm]
    have e' : ‖y - x‖ = dist x y := by rw [dist_comm, dist_eq_norm]
    have h := h₂ hm hA j (y' - x) (y - x) (by rw [e, e']; exact hy.le)
    rw [e, e'] at h
    refine (norm_sub_rev _ _).trans_le (h.trans ?_)
    gcongr
    exact le_max_right _ _

/-- The kernel of `c • m` is `c` times the kernel of `m`. -/
@[simp]
theorem _root_.ContDiffBump.multiplierKernel_const_smul (c : ℂ) (m : V → E) (x : V) :
    φ.multiplierKernel (fun ξ ↦ c • m ξ) x = c • φ.multiplierKernel m x := by
  simp only [ContDiffBump.multiplierKernel_apply, ← tsum_const_smul'']
  refine tsum_congr fun j ↦ ?_
  simp_rw [smul_comm _ c]
  exact congrFun (Real.fourierInv_const_smul c fun ξ ↦ φ.littlewoodPaley j ξ • m ξ) x

/-- The kernel of `-m` is minus the kernel of `m`. -/
@[simp]
theorem _root_.ContDiffBump.multiplierKernel_neg (m : V → E) (x : V) :
    φ.multiplierKernel (fun ξ ↦ -m ξ) x = -φ.multiplierKernel m x := by
  simpa using φ.multiplierKernel_const_smul (-1) m x

/-- Away from the origin, the kernel of `m₁ + m₂` is the sum of the kernels, for symbols satisfying
Mihlin's condition of order `N > dim V`. -/
theorem _root_.ContDiffBump.multiplierKernel_add [CompleteSpace E] {N : ℕ} (hN : finrank ℝ V < N)
    {m₁ m₂ : V → E} (hm₁ : ContDiffOn ℝ N m₁ {0}ᶜ) (hm₂ : ContDiffOn ℝ N m₂ {0}ᶜ) {A₁ A₂ : ℝ≥0}
    (hA₁ : ∀ k ≤ N, ∀ ξ ≠ 0, ‖iteratedFDeriv ℝ k m₁ ξ‖ ≤ A₁ / ‖ξ‖ ^ k)
    (hA₂ : ∀ k ≤ N, ∀ ξ ≠ 0, ‖iteratedFDeriv ℝ k m₂ ξ‖ ≤ A₂ / ‖ξ‖ ^ k) {x : V} (hx : x ≠ 0) :
    φ.multiplierKernel (fun ξ ↦ m₁ ξ + m₂ ξ) x =
      φ.multiplierKernel m₁ x + φ.multiplierKernel m₂ x := by
  refine (((φ.hasSum_multiplierKernel hN hm₁ hA₁ hx).add
    (φ.hasSum_multiplierKernel hN hm₂ hA₂ hx)).congr_fun fun j ↦ ?_).tsum_eq
  simp_rw [smul_add]
  exact congrFun ((φ.integrable_littlewoodPaley_smul volume hm₁.continuousOn j).fourierInv_add
    (φ.integrable_littlewoodPaley_smul volume hm₂.continuousOn j)) x

/-- Away from the origin, the kernel of `m₁ - m₂` is the difference of the kernels, for symbols
satisfying Mihlin's condition of order `N > dim V`. -/
theorem _root_.ContDiffBump.multiplierKernel_sub [CompleteSpace E] {N : ℕ} (hN : finrank ℝ V < N)
    {m₁ m₂ : V → E} (hm₁ : ContDiffOn ℝ N m₁ {0}ᶜ) (hm₂ : ContDiffOn ℝ N m₂ {0}ᶜ) {A₁ A₂ : ℝ≥0}
    (hA₁ : ∀ k ≤ N, ∀ ξ ≠ 0, ‖iteratedFDeriv ℝ k m₁ ξ‖ ≤ A₁ / ‖ξ‖ ^ k)
    (hA₂ : ∀ k ≤ N, ∀ ξ ≠ 0, ‖iteratedFDeriv ℝ k m₂ ξ‖ ≤ A₂ / ‖ξ‖ ^ k) {x : V} (hx : x ≠ 0) :
    φ.multiplierKernel (fun ξ ↦ m₁ ξ - m₂ ξ) x =
      φ.multiplierKernel m₁ x - φ.multiplierKernel m₂ x := by
  refine (((φ.hasSum_multiplierKernel hN hm₁ hA₁ hx).sub
    (φ.hasSum_multiplierKernel hN hm₂ hA₂ hx)).congr_fun fun j ↦ ?_).tsum_eq
  simp_rw [smul_sub]
  exact congrFun ((φ.integrable_littlewoodPaley_smul volume hm₁.continuousOn j).fourierInv_sub
    (φ.integrable_littlewoodPaley_smul volume hm₂.continuousOn j)) x

/-- **The kernel commutes with continuous linear maps.** Away from the origin, for a symbol
satisfying Mihlin's condition of order `N > dim V`, the kernel of `L ∘ m` is `L` applied to the
kernel of `m`. -/
theorem _root_.ContDiffBump.multiplierKernel_continuousLinearMap_comp {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace E] [CompleteSpace G] (L : E →L[ℂ] G)
    {N : ℕ} (hN : finrank ℝ V < N) {m : V → E} (hm : ContDiffOn ℝ N m {0}ᶜ) {A : ℝ≥0}
    (hA : ∀ k ≤ N, ∀ ξ ≠ 0, ‖iteratedFDeriv ℝ k m ξ‖ ≤ A / ‖ξ‖ ^ k) {x : V} (hx : x ≠ 0) :
    φ.multiplierKernel (fun ξ ↦ L (m ξ)) x = L (φ.multiplierKernel m x) := by
  refine (((φ.hasSum_multiplierKernel hN hm hA hx).mapL L).congr_fun fun j ↦ ?_).tsum_eq
  simp_rw [← L.map_smul_of_tower]
  exact L.fourierInv_comp (φ.integrable_littlewoodPaley_smul volume hm.continuousOn j) x

end Pieces

/-! ### Integrated bounds and Hörmander's condition

With `2N > n` derivatives the pieces of the kernel are controlled in `L²` and `L¹`, and not
pointwise. The series defining the kernel still converges at almost every point, and its sum
satisfies Hörmander's integral condition. -/

section Integrated

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (φ : ContDiffBump (0 : V))
  {N : ℕ}

/-- The kernels of the Littlewood–Paley pieces of a symbol satisfying Mihlin's condition of order
`N > n / 2` are integrable. -/
private theorem integrable_fourierInv_littlewoodPaley_smul (hN : finrank ℝ V < 2 * N) {m : V → H}
    (hm : ContDiffOn ℝ N m {0}ᶜ) {A : ℝ≥0}
    (hA : ∀ k ≤ N, ∀ ξ ≠ 0, ‖iteratedFDeriv ℝ k m ξ‖ ≤ A / ‖ξ‖ ^ k) (j : ℤ) :
    Integrable (𝓕⁻ (fun ξ ↦ φ.littlewoodPaley j ξ • m ξ)) := by
  obtain ⟨C₀, R, -, hR, h₀⟩ := exists_adapted_littlewoodPaley_smul (E := H) φ N
  obtain ⟨C, hC⟩ :=
    exists_eLpNorm_one_fourierInv_le_of_tsupport_subset_closedBall (V := V) (H := H) hN
  obtain ⟨hs, hd⟩ := h₀ hm hA j
  exact memLp_one_iff_integrable.1 ((memLp_iff_eLpNorm_of_ne_zero one_ne_zero).2
    ((hC (by positivity) (φ.contDiff_littlewoodPaley_smul (n := N) hm j) hs hd).trans_lt
      (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top)))

/-- Off the ball of radius `r`, the kernel of the piece `ψⱼ • m` has `L²` norm at most
`C A (2 ^ j) ^ (n / 2) (1 + 2 ^ j r) ^ (-N)`. -/
private theorem exists_eLpNorm_two_fourierInv_littlewoodPaley_smul_le (N : ℕ) :
    ∃ C : ℝ≥0, ∀ {m : V → H}, ContDiffOn ℝ N m {0}ᶜ → ∀ {A : ℝ≥0},
      (∀ k ≤ N, ∀ ξ ≠ 0, ‖iteratedFDeriv ℝ k m ξ‖ ≤ A / ‖ξ‖ ^ k) → ∀ (j : ℤ) (r : ℝ), 0 ≤ r →
        eLpNorm (𝓕⁻ (fun ξ ↦ φ.littlewoodPaley j ξ • m ξ)) 2 (volume.restrict {x | r < ‖x‖}) ≤
          (C * A : ℝ≥0) * ENNReal.ofReal
            (((2 : ℝ) ^ j) ^ ((finrank ℝ V : ℝ) / 2) * (1 + 2 ^ j * r) ^ (-(N : ℝ))) := by
  obtain ⟨C₀, R, hC₀, hR, h₀⟩ := exists_adapted_littlewoodPaley_smul (E := H) φ N
  obtain ⟨C, hC⟩ :=
    exists_eLpNorm_two_fourierInv_restrict_le_of_tsupport_subset_closedBall (V := V) (H := H) N
  lift C₀ to ℝ≥0 using hC₀
  lift R to ℝ≥0 using zero_le_one.trans hR
  refine ⟨C * (C₀ * R ^ ((finrank ℝ V : ℝ) / 2)), fun {m} hm {A} hA j r hr ↦ ?_⟩
  obtain ⟨hs, hd⟩ := h₀ hm hA j
  refine (hC (by positivity) (φ.contDiff_littlewoodPaley_smul (n := N) hm j) hs hd r hr).trans ?_
  rw [mul_assoc C, ENNReal.coe_mul, mul_assoc (C : ℝ≥0∞), ← ENNReal.ofReal_coe_nnreal (p := _ * A),
    ← ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal ?_)
  have h2 : (0 : ℝ) < 2 ^ j := by positivity
  calc C₀ * A * ((2 ^ j * R) ^ ((finrank ℝ V : ℝ) / 2) * (1 + 2 ^ j * R * r) ^ (-(N : ℝ)))
      ≤ C₀ * A * ((2 ^ j * R) ^ ((finrank ℝ V : ℝ) / 2) * (1 + 2 ^ j * r) ^ (-(N : ℝ))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by simp)) (by positivity))
          (by positivity)
        gcongr
        exact le_mul_of_one_le_right h2.le hR
    _ = _ := by
        rw [Real.mul_rpow h2.le R.coe_nonneg]
        push_cast
        ring

/-- Off the ball of radius `r > 0`, the `L²` norms of the kernels of the pieces `ψⱼ • m` sum to at
most `C A r ^ (-n / 2)`. -/
private theorem exists_tsum_eLpNorm_two_fourierInv_littlewoodPaley_smul_le [Nontrivial V]
    (hN : finrank ℝ V < 2 * N) :
    ∃ C : ℝ≥0, ∀ {m : V → H}, ContDiffOn ℝ N m {0}ᶜ → ∀ {A : ℝ≥0},
      (∀ k ≤ N, ∀ ξ ≠ 0, ‖iteratedFDeriv ℝ k m ξ‖ ≤ A / ‖ξ‖ ^ k) → ∀ r : ℝ, 0 < r →
        ∑' j : ℤ, eLpNorm (𝓕⁻ (fun ξ ↦ φ.littlewoodPaley j ξ • m ξ)) 2
          (volume.restrict {x | r < ‖x‖}) ≤
            (C * A : ℝ≥0) * ENNReal.ofReal (r ^ (-((finrank ℝ V : ℝ) / 2))) := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_two_fourierInv_littlewoodPaley_smul_le (H := H) φ N
  have hn : (0 : ℝ) < finrank ℝ V := by exact_mod_cast finrank_pos
  have hN' : (finrank ℝ V : ℝ) < 2 * N := by exact_mod_cast hN
  obtain ⟨D, hD, h⟩ := exists_tsum_zpow_rpow_mul_one_add_rpow_neg_le
    (half_pos hn) (by linarith : (finrank ℝ V : ℝ) / 2 < N)
  lift D to ℝ≥0 using hD
  refine ⟨C * D, fun {m} hm {A} hA r hr ↦ (tsum_le_tsum fun j ↦ hC hm hA j r hr.le).trans ?_⟩
  rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ by positivity) (h r hr).1,
    mul_right_comm, ENNReal.coe_mul _ D, mul_assoc, ← ENNReal.ofReal_coe_nnreal (p := D),
    ← ENNReal.ofReal_mul D.coe_nonneg]
  gcongr
  exact (h r hr).2

/-- **The kernel series converges almost everywhere.** For a symbol with values in a complete space
satisfying Mihlin's condition of order `N > n / 2`, `n = dim V ≥ 1`, the series defining the kernel
converges unconditionally at almost every point. With more than `n` derivatives it converges at
every `x ≠ 0` (`ContDiffBump.hasSum_multiplierKernel`). -/
theorem _root_.ContDiffBump.ae_hasSum_multiplierKernel [Nontrivial V] [CompleteSpace H]
    (hN : finrank ℝ V < 2 * N) {m : V → H} (hm : ContDiffOn ℝ N m {0}ᶜ) {A : ℝ≥0}
    (hA : ∀ k ≤ N, ∀ ξ ≠ 0, ‖iteratedFDeriv ℝ k m ξ‖ ≤ A / ‖ξ‖ ^ k) :
    ∀ᵐ x, HasSum (fun j : ℤ ↦ 𝓕⁻ (fun ξ ↦ φ.littlewoodPaley j ξ • m ξ) x)
      (φ.multiplierKernel m x) := by
  obtain ⟨C, hC⟩ := exists_tsum_eLpNorm_two_fourierInv_littlewoodPaley_smul_le (H := H) φ hN
  have hae (i : ℕ) : ∀ᵐ x : V, 1 / ((i : ℝ) + 1) < ‖x‖ →
      Summable fun j : ℤ ↦ ‖𝓕⁻ (fun ξ ↦ φ.littlewoodPaley j ξ • m ξ) x‖ :=
    (ae_restrict_iff' (measurableSet_lt measurable_const measurable_norm)).1
      (summable_norm_of_tsum_eLpNorm_ne_top one_le_two (ne_top_of_le_ne_top
        (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top)
        (hC hm hA _ Nat.one_div_pos_of_nat)))
  filter_upwards [ae_all_iff.2 hae, Measure.ae_ne volume 0] with x hx hx0
  obtain ⟨i, hi⟩ := exists_nat_one_div_lt (norm_pos_iff.2 hx0)
  exact (hx i hi).of_norm.hasSum

/-- **The size of the kernel of a Mihlin multiplier.** Let `V` have dimension `n ≥ 1` and let
`2N > n`. There is a constant `C` such that, for every symbol `m` of class `C^N` away from the
origin satisfying Mihlin's condition of order `N` with constant `A`, the kernel
`k = φ.multiplierKernel m` satisfies

`(∫_{‖x‖ > r} ‖k x‖² dx) ^ (1 / 2) ≤ C A r ^ (-n / 2)` for every `r > 0`.

This is the size estimate `‖k x‖ ≤ C A ‖x‖ ^ (-n)` in the mean; the pointwise estimate needs more
than `n` derivatives. -/
theorem _root_.ContDiffBump.exists_eLpNorm_two_multiplierKernel_restrict_le [Nontrivial V]
    [CompleteSpace H] (hN : finrank ℝ V < 2 * N) :
    ∃ C : ℝ≥0, ∀ {m : V → H}, ContDiffOn ℝ N m {0}ᶜ → ∀ {A : ℝ≥0},
      (∀ k ≤ N, ∀ ξ ≠ 0, ‖iteratedFDeriv ℝ k m ξ‖ ≤ A / ‖ξ‖ ^ k) → ∀ r : ℝ, 0 < r →
        eLpNorm (φ.multiplierKernel m) 2 (volume.restrict {x | r < ‖x‖}) ≤
          (C * A : ℝ≥0) * ENNReal.ofReal (r ^ (-((finrank ℝ V : ℝ) / 2))) := by
  obtain ⟨C, hC⟩ := exists_tsum_eLpNorm_two_fourierInv_littlewoodPaley_smul_le (H := H) φ hN
  refine ⟨C, fun {m} hm {A} hA r hr ↦ le_trans ?_ (hC hm hA r hr)⟩
  have hc (j : ℤ) : Continuous (𝓕⁻ (fun ξ ↦ φ.littlewoodPaley j ξ • m ξ)) :=
    (φ.integrable_littlewoodPaley_smul volume hm.continuousOn j).continuous_fourierInv
  have hs := ae_restrict_of_ae (s := {x : V | r < ‖x‖}) (φ.ae_hasSum_multiplierKernel hN hm hA)
  refine (eLpNorm_mono_eNorm_ae
    (g := fun x ↦ ∑' j : ℤ, ‖𝓕⁻ (fun ξ ↦ φ.littlewoodPaley j ξ • m ξ) x‖ₑ)
    (aestronglyMeasurable_of_ae_hasSum (fun j ↦ (hc j).aestronglyMeasurable) hs) ?_).trans
    ((eLpNorm_tsum_le (fun j ↦ (hc j).aestronglyMeasurable.eNorm) one_le_two).trans_eq
      (tsum_congr fun j ↦ eLpNorm_eNorm _ (hc j).aestronglyMeasurable))
  filter_upwards [hs] with x hx
  rw [← hx.tsum_eq]
  exact eNorm_tsum_le_tsum_eNorm

/-- The dyadic sums of `min (2 ^ j u, (2 ^ j u) ^ (n / 2 - N))`, `2N > n`, are bounded uniformly in
`u`. -/
private theorem exists_tsum_ofReal_mul_min_zpow_mul_le {n : ℕ} (hN : n < 2 * N) :
    ∃ D : ℝ≥0, ∀ (c : ℝ≥0) (u : ℝ), 0 ≤ u → ∑' j : ℤ, ENNReal.ofReal
      (c * min (2 ^ j * u) ((2 ^ j * u) ^ ((n : ℝ) / 2 - N))) ≤ (c * D : ℝ≥0) := by
  have hN' : (n : ℝ) < 2 * N := by exact_mod_cast hN
  obtain ⟨δ, hδ, hδN⟩ : ∃ δ : ℝ, 0 < δ ∧ (n : ℝ) / 2 - N = -δ :=
    ⟨N - (n : ℝ) / 2, by linarith, by ring⟩
  have h2 := sub_pos.2 (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith : -δ < 0))
  obtain ⟨D, hD⟩ := CanLift.prf (β := ℝ≥0)
    ((1 - (2 : ℝ)⁻¹)⁻¹ + (1 - (2 : ℝ) ^ (-δ))⁻¹) (by positivity)
  refine ⟨D, fun c u hu ↦ ?_⟩
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun s ↦ ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ by positivity, ← Finset.mul_sum, hδN,
    ← ENNReal.ofReal_coe_nnreal, NNReal.coe_mul]
  gcongr
  exact (sum_min_zpow_mul_rpow_neg_le one_lt_two hδ u s).trans_eq hD.symm

/-- **The kernel of a Mihlin multiplier satisfies Hörmander's condition.** Let `V` have dimension
`n ≥ 1` and let `2N > n`, for instance `N = ⌊n / 2⌋ + 1`. There is a constant `C` such that, for
every symbol `m` of class `C^N` away from the origin satisfying Mihlin's condition of order `N` with
constant `A`, the kernel `k = φ.multiplierKernel m` satisfies

`∫_{‖x‖ > 2 ‖h‖} ‖k (x - h) - k x‖ dx ≤ C A` for every `h`.

The kernel need not be a standard kernel under this hypothesis; it is one of exponent `δ` if
`N > n + δ`, `0 < δ ≤ 1` (`ContDiffBump.exists_isStandardKernel_multiplierKernel`). -/
theorem _root_.ContDiffBump.exists_setLIntegral_eNorm_multiplierKernel_sub_sub_le [Nontrivial V]
    [CompleteSpace H] (hN : finrank ℝ V < 2 * N) :
    ∃ C : ℝ≥0, ∀ {m : V → H}, ContDiffOn ℝ N m {0}ᶜ → ∀ {A : ℝ≥0},
      (∀ k ≤ N, ∀ ξ ≠ 0, ‖iteratedFDeriv ℝ k m ξ‖ ≤ A / ‖ξ‖ ^ k) → ∀ h : V,
        ∫⁻ x in {x | 2 * ‖h‖ < ‖x‖}, ‖φ.multiplierKernel m (x - h) - φ.multiplierKernel m x‖ₑ ≤
          (C * A : ℝ≥0) := by
  obtain ⟨C₀, R, hC₀, hR, h₀⟩ := exists_adapted_littlewoodPaley_smul (E := H) φ N
  obtain ⟨C, hC⟩ := exists_setLIntegral_eNorm_fourierInv_sub_sub_le_of_tsupport_subset_closedBall
    (V := V) (H := H) hN
  lift C₀ to ℝ≥0 using hC₀
  obtain ⟨D, hD⟩ := exists_tsum_ofReal_mul_min_zpow_mul_le hN
  refine ⟨C * (C₀ * D), fun {m} hm {A} hA h ↦ ?_⟩
  set K : ℤ → V → H := fun j ↦ 𝓕⁻ (fun ξ ↦ φ.littlewoodPaley j ξ • m ξ)
  have hc (j : ℤ) : Continuous (K j) :=
    (φ.integrable_littlewoodPaley_smul volume hm.continuousOn j).continuous_fourierInv
  have hs := φ.ae_hasSum_multiplierKernel hN hm hA
  have hs' : ∀ᵐ x, HasSum (fun j ↦ K j (x - h)) (φ.multiplierKernel m (x - h)) :=
    (measurePreserving_sub_right volume h).quasiMeasurePreserving.ae hs
  -- The kernel differences are at most the sum of those of the pieces.
  calc ∫⁻ x in {x | 2 * ‖h‖ < ‖x‖}, ‖φ.multiplierKernel m (x - h) - φ.multiplierKernel m x‖ₑ
      ≤ ∫⁻ x in {x | 2 * ‖h‖ < ‖x‖}, ∑' j, ‖K j (x - h) - K j x‖ₑ := by
        refine lintegral_mono_ae (ae_restrict_of_ae ?_)
        filter_upwards [hs, hs'] with x h₁ h₂
        rw [← (h₂.sub h₁).tsum_eq]
        exact eNorm_tsum_le_tsum_eNorm
    _ = ∑' j, ∫⁻ x in {x | 2 * ‖h‖ < ‖x‖}, ‖K j (x - h) - K j x‖ₑ :=
        lintegral_tsum fun j ↦ by have := hc j; fun_prop
    _ ≤ ∑' j : ℤ, C * ENNReal.ofReal (C₀ * A *
          min (2 ^ j * (2 * R * ‖h‖))
            ((2 ^ j * (2 * R * ‖h‖)) ^ ((finrank ℝ V : ℝ) / 2 - N))) := by
        refine tsum_le_tsum fun j ↦ ?_
        obtain ⟨hsj, hd⟩ := h₀ hm hA j
        refine (hC (by positivity) (φ.contDiff_littlewoodPaley_smul (n := N) hm j) hsj hd
          h).trans_eq ?_
        ring_nf
    _ ≤ (C * (C₀ * D) * A : ℝ≥0) := by
        have := hD (C₀ * A) (2 * R * ‖h‖) (by positivity)
        rw [ENNReal.tsum_mul_left, mul_assoc C, ENNReal.coe_mul, mul_right_comm C₀]
        exact mul_le_mul' le_rfl (by simpa only [NNReal.coe_mul] using this)

end Integrated

/-! ### The kernel representation -/

section Representation

variable [CompleteSpace F] (φ : ContDiffBump (0 : V)) {m : V → ℂ} {N : ℕ} {A : ℝ≥0}

/-- The multiplier with symbol `ψⱼ • m` is convolution with its kernel. -/
private theorem ae_fourierMultiplierCLM_littlewoodPaley_smul (hN : finrank ℝ V < 2 * N)
    (hm : ContDiffOn ℝ N m {0}ᶜ) (hA : ∀ k ≤ N, ∀ ξ ≠ 0, ‖iteratedFDeriv ℝ k m ξ‖ ≤ A / ‖ξ‖ ^ k)
    (f : Lp F 2 (volume : Measure V)) (j : ℤ) :
    ∀ᵐ x, Lp.fourierMultiplierCLM F
        ((φ.memLp_littlewoodPaley_smul volume hm.continuousOn j ∞).toLp _) f x =
      ∫ y, 𝓕⁻ (fun ξ ↦ φ.littlewoodPaley j ξ • m ξ) (x - y) • f y :=
  Lp.ae_fourierMultiplierCLM_eq_integral_fourierInv (MemLp.coeFn_toLp _)
    (φ.integrable_littlewoodPaley_smul volume hm.continuousOn j)
    (integrable_fourierInv_littlewoodPaley_smul φ hN hm hA j) f

/-- The truncations `∑_{-n < j ≤ n} T_{ψⱼ • m} f` converge to `T_m f` in `L²`: they are the
Littlewood–Paley partial sums of `T_m f`. -/
private theorem tendsto_sum_fourierMultiplierCLM_littlewoodPaley_smul (hm : ContDiffOn ℝ N m {0}ᶜ)
    [Nontrivial V] {m' : Lp ℂ ∞ (volume : Measure V)} (hm' : m' =ᵐ[volume] m)
    (f : Lp F 2 (volume : Measure V)) :
    Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.Ioc (-(n : ℤ)) n,
        Lp.fourierMultiplierCLM F
          ((φ.memLp_littlewoodPaley_smul volume hm.continuousOn j ∞).toLp _) f)
      atTop (𝓝 (Lp.fourierMultiplierCLM F m' f)) := by
  have hψ (j : ℤ) : MemLp (fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) ∞ (volume : Measure V) :=
    φ.memLp_ofReal_littlewoodPaley j ∞ ENNReal.top_ne_zero
  refine (φ.tendsto_sum_fourierMultiplierCLM_littlewoodPaley (fun j ↦ (hψ j).coeFn_toLp)
    (Lp.fourierMultiplierCLM F m' f)).congr fun n ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Lp.fourierMultiplierCLM_fourierMultiplierCLM_apply]
  congr 2
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_lpSMul (r := ∞) ((hψ j).toLp _) m', (hψ j).coeFn_toLp,
    (φ.memLp_littlewoodPaley_smul volume hm.continuousOn j ∞).coeFn_toLp, hm']
    with ξ h₁ h₂ h₃ h₄
  rw [h₁, h₃, Pi.smul_apply', h₂, h₄, smul_eq_mul, Complex.real_smul]

omit [CompleteSpace F] in
/-- If `f` vanishes almost everywhere off a set `s` whose points have distance more than `r` from
`x`, then `∫ ‖K (x - y) • f y‖ dy` is at most the `L²` norm of `K` off the ball of radius `r` times
the `L²` norm of `f`, by the Cauchy–Schwarz inequality. -/
private theorem lintegral_eNorm_comp_sub_smul_le {K : V → ℂ} (hK : Continuous K)
    (f : Lp F 2 (volume : Measure V)) {s : Set V} (hf : ∀ᵐ x, x ∉ s → f x = 0) {x : V} {r : ℝ}
    (hr : ∀ y ∈ s, r < ‖x - y‖) :
    ∫⁻ y, ‖K (x - y) • f y‖ₑ ≤
      eLpNorm K 2 (volume.restrict {z | r < ‖z‖}) * eLpNorm f 2 volume := by
  have hS : MeasurableSet {z : V | r < ‖z‖} := measurableSet_lt measurable_const measurable_norm
  have hg : AEStronglyMeasurable ({z : V | r < ‖z‖}.indicator K) volume :=
    hK.aestronglyMeasurable.indicator hS
  have hx := Measure.measurePreserving_sub_left (volume : Measure V) x
  have hgx := hg.comp_measurePreserving hx
  rw [← eLpNorm_indicator_eq_eLpNorm_restrict hS.nullMeasurableSet,
    ← eLpNorm_comp_measurePreserving hg hx]
  refine le_trans ?_ (eLpNorm_smul_le_mul_eLpNorm (r := 1) hgx (Lp.aestronglyMeasurable f))
  rw [eLpNorm_one_eq_lintegral_eNorm (hgx.smul (Lp.aestronglyMeasurable f))]
  refine lintegral_mono_ae ?_
  filter_upwards [hf] with y hy
  by_cases h : y ∈ s
  · rw [Pi.smul_apply', Function.comp_apply, indicator_of_mem (hr y h)]
  · simp [hy h]

omit [CompleteSpace F] in
/-- Off a compact set `s` carrying `f`, the kernel integrals of the pieces sum to the integral
against `φ.multiplierKernel m`: the `L²` norms of the pieces off a ball about the origin are
summable. -/
private theorem hasSum_integral_fourierInv_littlewoodPaley_smul [Nontrivial V]
    (hN : finrank ℝ V < 2 * N) (hm : ContDiffOn ℝ N m {0}ᶜ)
    (hA : ∀ k ≤ N, ∀ ξ ≠ 0, ‖iteratedFDeriv ℝ k m ξ‖ ≤ A / ‖ξ‖ ^ k)
    (f : Lp F 2 (volume : Measure V)) {s : Set V} (hs : IsCompact s) (hf : ∀ᵐ x, x ∉ s → f x = 0)
    {x : V} (hx : x ∉ s) :
    HasSum (fun j : ℤ ↦ ∫ y, 𝓕⁻ (fun ξ ↦ φ.littlewoodPaley j ξ • m ξ) (x - y) • f y)
      (∫ y, φ.multiplierKernel m (x - y) • f y) := by
  obtain ⟨C, hC⟩ := exists_tsum_eLpNorm_two_fourierInv_littlewoodPaley_smul_le (H := ℂ) φ hN
  obtain ⟨d, hd, hds⟩ : ∃ d > 0, ∀ y ∈ s, d / 2 < ‖x - y‖ := by
    obtain ⟨d, hd, h⟩ := Metric.isOpen_iff.1 hs.isClosed.isOpen_compl x hx
    refine ⟨d, hd, fun y hy ↦ (half_lt_self hd).trans_le (not_lt.1 fun hlt ↦ h ?_ hy)⟩
    rwa [mem_ball, dist_comm, dist_eq_norm]
  set K : ℤ → V → ℂ := fun j ↦ 𝓕⁻ (fun ξ ↦ φ.littlewoodPaley j ξ • m ξ)
  have hc (j : ℤ) : Continuous (K j) :=
    (φ.integrable_littlewoodPaley_smul volume hm.continuousOn j).continuous_fourierInv
  have hfin : ∑' j, ∫⁻ y, ‖K j (x - y) • f y‖ₑ ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_
      (tsum_le_tsum fun j ↦ lintegral_eNorm_comp_sub_smul_le (hc j) f hf hds)
    rw [ENNReal.tsum_mul_right]
    exact ENNReal.mul_ne_top (ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top
      ENNReal.ofReal_ne_top) (hC hm hA _ (half_pos hd))) (Lp.eLpNorm_ne_top f)
  have hmeas (j : ℤ) : AEStronglyMeasurable (fun y ↦ K j (x - y) • f y) volume :=
    ((hc j).comp (continuous_const.sub continuous_id)).aestronglyMeasurable.smul
      (Lp.aestronglyMeasurable f)
  have h := hasSum_integral_of_summable_integral_norm
    (fun j ↦ ⟨hmeas j, (ne_top_of_tsum_ne_top hfin j).lt_top⟩)
    ((ENNReal.summable_toReal hfin).congr fun j ↦
      (integral_norm_eq_lintegral_eNorm (hmeas j)).symm)
  convert h using 1
  refine integral_congr_ae ?_
  have hx' := Measure.measurePreserving_sub_left (volume : Measure V) x
  filter_upwards [hx'.quasiMeasurePreserving.ae (φ.ae_hasSum_multiplierKernel hN hm hA)] with y hy
  exact (hy.smul_const (f y)).tsum_eq.symm

/-- **The kernel representation of a Mihlin multiplier.** Let `m` be of class `C^N` away from the
origin, `2N > n = dim V ≥ 1`, and satisfy Mihlin's condition of order `N`. If `f ∈ L²` vanishes
almost everywhere off a compact set `s`, then `T_m f x = ∫ k (x - y) • f y dy` for almost every
`x ∉ s`, where `k = φ.multiplierKernel m`. -/
theorem _root_.ContDiffBump.ae_fourierMultiplierCLM_eq_integral_multiplierKernel [Nontrivial V]
    (hN : finrank ℝ V < 2 * N) (hm : ContDiffOn ℝ N m {0}ᶜ)
    (hA : ∀ k ≤ N, ∀ ξ ≠ 0, ‖iteratedFDeriv ℝ k m ξ‖ ≤ A / ‖ξ‖ ^ k)
    {m' : Lp ℂ ∞ (volume : Measure V)} (hm' : m' =ᵐ[volume] m) (f : Lp F 2 (volume : Measure V))
    {s : Set V} (hs : IsCompact s) (hf : ∀ᵐ x, x ∉ s → f x = 0) :
    ∀ᵐ x, x ∉ s → Lp.fourierMultiplierCLM F m' f x = ∫ y, φ.multiplierKernel m (x - y) • f y := by
  obtain ⟨ns, hns, hlim⟩ := (tendstoInMeasure_of_tendsto_Lp
    (tendsto_sum_fourierMultiplierCLM_littlewoodPaley_smul φ hm hm' f)).exists_seq_tendsto_ae
  filter_upwards [hlim, ae_all_iff.2 (ae_fourierMultiplierCLM_littlewoodPaley_smul φ hN hm hA f),
    ae_all_iff.2 fun n : ℕ ↦ Lp.coeFn_fun_finsetSum (Finset.Ioc (-(n : ℤ)) n) fun j ↦
      Lp.fourierMultiplierCLM F
        ((φ.memLp_littlewoodPaley_smul volume hm.continuousOn j ∞).toLp _) f]
    with x h₁ h₂ h₃ hx
  refine tendsto_nhds_unique h₁ ?_
  simp only [h₃, h₂]
  exact ((hasSum_integral_fourierInv_littlewoodPaley_smul φ hN hm hA f hs hf hx).comp
    (Finset.tendsto_Ioc_neg (R := ℤ))).comp hns.tendsto_atTop

end Representation

/-! ### Mihlin multipliers as Calderón–Zygmund operators -/

variable [CompleteSpace F]

variable (F) in
/-- **Mihlin multipliers are Calderón–Zygmund operators.** Let `V` have dimension `n ≥ 1`, and let
`0 < δ ≤ 1` and `n + δ < N`. There is a constant `C` with the following property. Let `m : V → ℂ` be
of class `C^N` away from the origin and satisfy Mihlin's condition

`‖D^k m ξ‖ ≤ A / ‖ξ‖ ^ k` for every `k ≤ N` and every `ξ ≠ 0`.

Then the Fourier multiplier `T_m` on `L²(V, F)` has the standard kernel `(x, y) ↦ k (x - y)`,
`k = φ.multiplierKernel m`, with constant `C A` and exponent `δ`. The constant `C` does not depend
on `m` or `A`. -/
theorem _root_.ContDiffBump.exists_hasStandardKernel_fourierMultiplierCLM [Nontrivial V]
    (φ : ContDiffBump (0 : V)) {N : ℕ} {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hN : finrank ℝ V + δ < N) :
    ∃ C : ℝ≥0, ∀ {m : V → ℂ}, ContDiffOn ℝ N m {0}ᶜ → ∀ {A : ℝ≥0},
      (∀ k ≤ N, ∀ ξ ≠ 0, ‖iteratedFDeriv ℝ k m ξ‖ ≤ A / ‖ξ‖ ^ k) →
      ∀ m' : Lp ℂ ∞ (volume : Measure V), m' =ᵐ[volume] m →
        HasStandardKernel (Lp.fourierMultiplierCLM F m')
          (fun x y ↦ φ.multiplierKernel m (x - y)) (C * A) δ := by
  obtain ⟨C, hC⟩ := φ.exists_isStandardKernel_multiplierKernel (E := ℂ) hδ₀ hδ₁ hN
  have hN' : finrank ℝ V < N := by exact_mod_cast (lt_add_of_pos_right _ hδ₀).trans hN
  exact ⟨C, fun {m} hm {A} hA m' hm' ↦ ⟨hC hm hA, fun f s hs hf ↦
    φ.ae_fourierMultiplierCLM_eq_integral_multiplierKernel (by omega) hm hA hm' f hs hf⟩⟩

/-- For scalar symbols, two bump functions give the same kernel away from the origin. -/
private theorem multiplierKernel_eq_multiplierKernel_of_complex (φ φ' : ContDiffBump (0 : V))
    {N : ℕ} (hN : finrank ℝ V < N) {m : V → ℂ} (hm : ContDiffOn ℝ N m {0}ᶜ) {A : ℝ≥0}
    (hA : ∀ k ≤ N, ∀ ξ ≠ 0, ‖iteratedFDeriv ℝ k m ξ‖ ≤ A / ‖ξ‖ ^ k) {x : V} (hx : x ≠ 0) :
    φ.multiplierKernel m x = φ'.multiplierKernel m x := by
  have : Nontrivial V := ⟨x, 0, hx⟩
  have hN' : (finrank ℝ V : ℝ) + 1 / 2 < N := by
    have : (finrank ℝ V : ℝ) + 1 ≤ N := by exact_mod_cast hN
    linarith
  obtain ⟨_, h⟩ := φ.exists_hasStandardKernel_fourierMultiplierCLM ℂ one_half_pos
    one_half_lt_one.le hN'
  obtain ⟨_, h'⟩ := φ'.exists_hasStandardKernel_fourierMultiplierCLM ℂ one_half_pos
    one_half_lt_one.le hN'
  have hmem : MemLp m ∞ volume :=
    hm.continuousOn.memLp_top_of_bound_compl_singleton A fun ξ hξ ↦ by
      simpa using hA 0 (Nat.zero_le _) ξ hξ
  simpa using (h hm hA (hmem.toLp m) hmem.coeFn_toLp).unique
    (h' hm hA (hmem.toLp m) hmem.coeFn_toLp) hx

/-- **The kernel does not depend on the Littlewood–Paley partition.** For a symbol with values in a
complete space satisfying Mihlin's condition of order `N > dim V`, two bump functions give the same
kernel away from the origin. -/
theorem _root_.ContDiffBump.multiplierKernel_eq_multiplierKernel [CompleteSpace E]
    (φ φ' : ContDiffBump (0 : V)) {N : ℕ} (hN : finrank ℝ V < N) {m : V → E}
    (hm : ContDiffOn ℝ N m {0}ᶜ) {A : ℝ≥0}
    (hA : ∀ k ≤ N, ∀ ξ ≠ 0, ‖iteratedFDeriv ℝ k m ξ‖ ≤ A / ‖ξ‖ ^ k) {x : V} (hx : x ≠ 0) :
    φ.multiplierKernel m x = φ'.multiplierKernel m x := by
  -- A scalar Calderón–Zygmund operator determines its kernel off the diagonal; apply this to the
  -- symbols `g ∘ m` for the continuous linear functionals `g`, which separate the points of `E`.
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).2 fun g ↦ ?_
  have hgm : ContDiffOn ℝ N (fun ξ ↦ g (m ξ)) {0}ᶜ :=
    (g.restrictScalars ℝ).contDiff.comp_contDiffOn hm
  have hgA : ∀ k ≤ N, ∀ ξ ≠ 0,
      ‖iteratedFDeriv ℝ k (fun ξ ↦ g (m ξ)) ξ‖ ≤ (‖g‖₊ * A : ℝ≥0) / ‖ξ‖ ^ k := fun k hk ξ hξ ↦ by
    refine ((g.restrictScalars ℝ).norm_iteratedFDeriv_comp_left
      (hm.contDiffAt (isOpen_compl_singleton.mem_nhds hξ)) (mod_cast hk)).trans ?_
    rw [ContinuousLinearMap.norm_restrictScalars, NNReal.coe_mul, coe_nnNorm, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (hA k hk ξ hξ) (norm_nonneg g)
  rw [← φ.multiplierKernel_continuousLinearMap_comp g hN hm hA hx,
    ← φ'.multiplierKernel_continuousLinearMap_comp g hN hm hA hx]
  exact multiplierKernel_eq_multiplierKernel_of_complex φ φ' hN hgm hgA hx

variable (F) in
/-- **Homogeneous multipliers of degree zero are Calderón–Zygmund operators.** Let `V` have
dimension `n ≥ 1`, and let `0 < δ ≤ 1` and `n + δ < N`. If `m : V → ℂ` is of class `C^N` away from
the origin and `m (t • ξ) = m ξ` for every `t > 0`, then the Fourier multiplier `T_m` on `L²(V, F)`
has the standard kernel `(x, y) ↦ k (x - y)`, `k = φ.multiplierKernel m`, with exponent `δ`. -/
theorem _root_.ContDiffBump.exists_hasStandardKernel_fourierMultiplierCLM_of_smul_eq [Nontrivial V]
    (φ : ContDiffBump (0 : V)) {N : ℕ} {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hN : finrank ℝ V + δ < N) {m : V → ℂ} (hm : ContDiffOn ℝ N m {0}ᶜ)
    (hhom : ∀ t : ℝ, 0 < t → ∀ ξ, m (t • ξ) = m ξ) {m' : Lp ℂ ∞ (volume : Measure V)}
    (hm' : m' =ᵐ[volume] m) :
    ∃ C : ℝ≥0, HasStandardKernel (Lp.fourierMultiplierCLM F m')
      (fun x y ↦ φ.multiplierKernel m (x - y)) C δ := by
  obtain ⟨A, hA⟩ := exists_norm_iteratedFDeriv_le_div_pow_of_smul_eq hm hhom
  obtain ⟨C, hC⟩ := φ.exists_hasStandardKernel_fourierMultiplierCLM F hδ₀ hδ₁ hN
  exact ⟨C * A, hC hm hA m' hm'⟩

/-- **The kernel of a homogeneous multiplier of degree zero is homogeneous of degree `-n`**: if
`m : V → E`, with `E` complete, is of class `C^N` away from the origin, `N > n = dim V`, and
`m (t • ξ) = m ξ` for every `t > 0`, then `k (t • x) = t ^ (-n) k x` for `t > 0` and `x ≠ 0`. -/
theorem _root_.ContDiffBump.multiplierKernel_smul_of_smul_eq [CompleteSpace E]
    (φ : ContDiffBump (0 : V)) {N : ℕ} (hN : finrank ℝ V < N) {m : V → E}
    (hm : ContDiffOn ℝ N m {0}ᶜ) (hhom : ∀ t : ℝ, 0 < t → ∀ ξ, m (t • ξ) = m ξ) {t : ℝ}
    (ht : 0 < t) {x : V} (hx : x ≠ 0) :
    φ.multiplierKernel m (t • x) = (t ^ finrank ℝ V)⁻¹ • φ.multiplierKernel m x := by
  obtain ⟨A, hA⟩ := exists_norm_iteratedFDeriv_le_div_pow_of_smul_eq hm hhom
  -- The kernel at `t • x` is `t ^ (-n)` times the kernel at `x` built from the bump `φ (t⁻¹ ·)`.
  set φ' := φ.dilate ht
  have hφ' (ξ : V) : φ' ξ = φ (t⁻¹ • ξ) := φ.dilate_apply ht ξ
  rw [φ.multiplierKernel_eq_multiplierKernel φ' hN hm hA hx, φ.multiplierKernel_apply,
    φ'.multiplierKernel_apply, ← tsum_const_smul'']
  refine tsum_congr fun j ↦ ?_
  have h := fourierInv_comp_smul (fun ξ ↦ φ.littlewoodPaley j ξ • m ξ) t⁻¹ x
  simp only [hhom t⁻¹ (inv_pos.2 ht), ContDiffBump.littlewoodPaley_smul_eq_of_eq_smul hφ',
    inv_inv] at h
  rw [h, inv_pow, abs_of_pos (by positivity), inv_inv, inv_smul_smul₀ (by positivity)]

end TauCeti

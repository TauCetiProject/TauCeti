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
import Mathlib.Order.Filter.AtTopBot.Interval
import TauCeti.Analysis.Calculus.BumpFunction.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.Homogeneous
import TauCeti.Analysis.Distribution.SchwartzSpace.LittlewoodPaley
import TauCeti.Analysis.Fourier.BandLimited.KernelDecay
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Fourier.L2Multiplier.IntegrableSymbol
import TauCeti.Analysis.Fourier.LittlewoodPaley.Reconstruction
import TauCeti.Analysis.Fourier.MihlinHormander
import TauCeti.Analysis.SpecificLimits.DyadicSum
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.MeasureTheory.Integral.CalderonZygmund.StandardKernel.ScaleSum
import TauCeti.MeasureTheory.Integral.CalderonZygmund.Uniqueness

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
`2N > n`. The derivatives are then controlled in `L²`, which gives Hörmander's integral condition on
the kernel and the `Lᵖ` bounds. Here the kernel is estimated pointwise, and the argument uses more
than `n + δ` derivatives.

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
* The multiplier with symbol `ψⱼ • m` is convolution with `𝓕⁻ (ψⱼ • m)`. The partial sums of the
  multipliers converge to `T_m f` in `L²`, and off the support of `f` the kernel integrals converge
  by dominated convergence, which identifies the kernel of `T_m`.

Away from the origin the kernel does not depend on `φ`, since a Calderón–Zygmund operator
determines its kernel off the diagonal.

## Main declarations

* `ContDiffBump.multiplierKernel`: the kernel of a Fourier multiplier, as a Littlewood–Paley series,
  with its convergence `ContDiffBump.hasSum_multiplierKernel`.
* `ContDiffBump.exists_isStandardKernel_multiplierKernel`: the kernel is a standard kernel.
* `ContDiffBump.ae_fourierMultiplierCLM_eq_integral_multiplierKernel`: it represents `T_m` off the
  support of the argument.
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
`x ≠ 0` does not depend on `φ` (`ContDiffBump.multiplierKernel_eq_multiplierKernel`). -/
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

/-- The pieces `ψⱼ • m` of a symbol of class `C^N` away from the origin are integrable. -/
private theorem integrable_littlewoodPaley_smul {N : ℕ} {m : V → E} (hm : ContDiffOn ℝ N m {0}ᶜ)
    (j : ℤ) : Integrable (fun ξ ↦ φ.littlewoodPaley j ξ • m ξ) (volume : Measure V) :=
  (φ.contDiff_littlewoodPaley_smul (n := N) hm j).continuous.integrable_of_hasCompactSupport
    (φ.hasCompactSupport_littlewoodPaley j).smul_right

/-- The kernel of `c • m` is `c` times the kernel of `m`. -/
theorem _root_.ContDiffBump.multiplierKernel_const_smul (c : ℂ) (m : V → E) (x : V) :
    φ.multiplierKernel (fun ξ ↦ c • m ξ) x = c • φ.multiplierKernel m x := by
  simp only [ContDiffBump.multiplierKernel_apply, ← tsum_const_smul'']
  refine tsum_congr fun j ↦ ?_
  simp_rw [smul_comm _ c]
  exact congrFun (Real.fourierInv_const_smul c fun ξ ↦ φ.littlewoodPaley j ξ • m ξ) x

/-- The kernel of `-m` is minus the kernel of `m`. -/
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
  exact congrFun ((integrable_littlewoodPaley_smul φ hm₁ j).fourierInv_add
    (integrable_littlewoodPaley_smul φ hm₂ j)) x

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
  exact congrFun ((integrable_littlewoodPaley_smul φ hm₁ j).fourierInv_sub
    (integrable_littlewoodPaley_smul φ hm₂ j)) x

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
  exact L.fourierInv_comp (integrable_littlewoodPaley_smul φ hm j) x

end Pieces

/-! ### The kernel representation -/

section Representation

variable [CompleteSpace F] (φ : ContDiffBump (0 : V)) {m : V → ℂ} {N : ℕ} {A : ℝ≥0}

/-- The piece `ψⱼ • m` is in `Lᵖ` for every `p`: it is continuous with compact support. -/
private theorem memLp_littlewoodPaley_smul (hm : ContDiffOn ℝ N m {0}ᶜ) (j : ℤ) (p : ℝ≥0∞) :
    MemLp (fun ξ ↦ φ.littlewoodPaley j ξ • m ξ) p (volume : Measure V) :=
  (φ.contDiff_littlewoodPaley_smul (n := N) hm j).continuous.memLp_of_hasCompactSupport
    (φ.hasCompactSupport_littlewoodPaley j).smul_right

/-- The multiplier with symbol `ψⱼ • m` is convolution with its kernel. -/
private theorem ae_fourierMultiplierCLM_littlewoodPaley_smul (hN : finrank ℝ V < N)
    (hm : ContDiffOn ℝ N m {0}ᶜ) (hA : ∀ k ≤ N, ∀ ξ ≠ 0, ‖iteratedFDeriv ℝ k m ξ‖ ≤ A / ‖ξ‖ ^ k)
    (f : Lp F 2 (volume : Measure V)) (j : ℤ) :
    ∀ᵐ x, Lp.fourierMultiplierCLM F ((memLp_littlewoodPaley_smul φ hm j ∞).toLp _) f x =
      ∫ y, 𝓕⁻ (fun ξ ↦ φ.littlewoodPaley j ξ • m ξ) (x - y) • f y := by
  have hσ := memLp_one_iff_integrable.1 (memLp_littlewoodPaley_smul φ hm j 1)
  refine Lp.ae_fourierMultiplierCLM_eq_integral_fourierInv (MemLp.coeFn_toLp _) hσ ?_ f
  -- The kernel is integrable, since it decays to the order `N > dim V` at the scale `2 ^ (-j)`.
  obtain ⟨C, hC⟩ := φ.exists_norm_fourierInv_littlewoodPaley_smul_le (E := ℂ) N
  have hdecay := (integrable_comp_smul_iff volume (fun x : V ↦ (1 + ‖x‖) ^ (-(N : ℝ)))
    (zpow_ne_zero j (two_ne_zero (α := ℝ)))).2 (integrable_one_add_norm (by exact_mod_cast hN))
  refine (hdecay.const_mul ((C * A : ℝ≥0) * ((2 : ℝ) ^ j) ^ (finrank ℝ V : ℝ))).mono'
    hσ.continuous_fourierInv.aestronglyMeasurable (.of_forall fun x ↦ ?_)
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  exact hC hm hA j x

/-- The truncations `∑_{-n < j ≤ n} T_{ψⱼ • m} f` converge to `T_m f` in `L²`: they are the
Littlewood–Paley partial sums of `T_m f`. -/
private theorem tendsto_sum_fourierMultiplierCLM_littlewoodPaley_smul (hm : ContDiffOn ℝ N m {0}ᶜ)
    [Nontrivial V] {m' : Lp ℂ ∞ (volume : Measure V)} (hm' : m' =ᵐ[volume] m)
    (f : Lp F 2 (volume : Measure V)) :
    Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.Ioc (-(n : ℤ)) n,
        Lp.fourierMultiplierCLM F ((memLp_littlewoodPaley_smul φ hm j ∞).toLp _) f)
      atTop (𝓝 (Lp.fourierMultiplierCLM F m' f)) := by
  have hψ (j : ℤ) : MemLp (fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) ∞ (volume : Measure V) :=
    (Complex.continuous_ofReal.comp (φ.contDiff_littlewoodPaley (n := 0) j).continuous
      ).memLp_of_hasCompactSupport ((φ.hasCompactSupport_littlewoodPaley j).comp_left
        Complex.ofReal_zero)
  refine (φ.tendsto_sum_fourierMultiplierCLM_littlewoodPaley (fun j ↦ (hψ j).coeFn_toLp)
    (Lp.fourierMultiplierCLM F m' f)).congr fun n ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Lp.fourierMultiplierCLM_fourierMultiplierCLM_apply]
  congr 2
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_lpSMul (r := ∞) ((hψ j).toLp _) m', (hψ j).coeFn_toLp,
    (memLp_littlewoodPaley_smul φ hm j ∞).coeFn_toLp, hm'] with ξ h₁ h₂ h₃ h₄
  rw [h₁, h₃, Pi.smul_apply', h₂, h₄, smul_eq_mul, Complex.real_smul]

omit [CompleteSpace F] in
/-- Off a compact set `s` carrying `f`, the kernel integrals of the pieces sum to the integral
against `φ.multiplierKernel m`: on `s` the pieces are dominated by their bounds at the positive
distance from `x` to `s`. -/
private theorem hasSum_integral_fourierInv_littlewoodPaley_smul [Nontrivial V]
    (hN : finrank ℝ V < N) (hm : ContDiffOn ℝ N m {0}ᶜ)
    (hA : ∀ k ≤ N, ∀ ξ ≠ 0, ‖iteratedFDeriv ℝ k m ξ‖ ≤ A / ‖ξ‖ ^ k)
    (f : Lp F 2 (volume : Measure V)) {s : Set V} (hs : IsCompact s) (hf : ∀ᵐ x, x ∉ s → f x = 0)
    {x : V} (hx : x ∉ s) :
    HasSum (fun j : ℤ ↦ ∫ y, 𝓕⁻ (fun ξ ↦ φ.littlewoodPaley j ξ • m ξ) (x - y) • f y)
      (∫ y, φ.multiplierKernel m (x - y) • f y) := by
  obtain ⟨C, hC⟩ := φ.exists_norm_fourierInv_littlewoodPaley_smul_le (E := ℂ) N
  obtain ⟨_, -, hsum⟩ := exists_tsum_zpow_rpow_mul_one_add_rpow_neg_le
    (by exact_mod_cast finrank_pos : (0 : ℝ) < finrank ℝ V) (by exact_mod_cast hN : _ < (N : ℝ))
  obtain ⟨d, hd, hds⟩ : ∃ d > 0, ∀ y ∈ s, d ≤ ‖x - y‖ := by
    obtain ⟨d, hd, h⟩ := Metric.isOpen_iff.1 hs.isClosed.isOpen_compl x hx
    refine ⟨d, hd, fun y hy ↦ not_lt.1 fun hlt ↦ h ?_ hy⟩
    rwa [mem_ball, dist_comm, dist_eq_norm]
  set B : ℤ → ℝ := fun j ↦
    (C * A : ℝ≥0) * (((2 : ℝ) ^ j) ^ (finrank ℝ V : ℝ) * (1 + 2 ^ j * d) ^ (-(N : ℝ)))
  have hB : Summable B := (hsum d hd).1.mul_left _
  have hfi : Integrable f :=
    (Lp.memLp f).integrable_of_ae_notMem_eq_zero one_le_two hs.measure_lt_top.ne hf
  refine hasSum_integral_of_dominated_convergence (fun j y ↦ B j * ‖f y‖) (fun j ↦ ?_) (fun j ↦ ?_)
    (.of_forall fun y ↦ hB.mul_right _) ?_ ?_
  · have hc := (memLp_one_iff_integrable.1
      (memLp_littlewoodPaley_smul φ hm j 1)).continuous_fourierInv
    exact (hc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.smul
      (Lp.aestronglyMeasurable f)
  · filter_upwards [hf] with y hy
    by_cases h : y ∈ s
    swap
    · simp [hy h]
    rw [norm_smul]
    gcongr
    refine (hC hm hA j (x - y)).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr; exact hds y h) (by simp)
  · simp_rw [tsum_mul_right]
    exact hfi.norm.const_mul _
  · filter_upwards [hf] with y hy
    by_cases h : y ∈ s
    · exact (φ.hasSum_multiplierKernel hN hm hA
        (norm_pos_iff.1 (hd.trans_le (hds y h)))).smul_const (f y)
    · simp [hy h, hasSum_zero]

/-- **The kernel representation of a Mihlin multiplier.** Let `m` be of class `C^N` away from the
origin, `N > dim V ≥ 1`, and satisfy Mihlin's condition of order `N`. If `f ∈ L²` vanishes almost
everywhere off a compact set `s`, then `T_m f x = ∫ k (x - y) • f y dy` for almost every `x ∉ s`,
where `k = φ.multiplierKernel m`. -/
theorem _root_.ContDiffBump.ae_fourierMultiplierCLM_eq_integral_multiplierKernel [Nontrivial V]
    (hN : finrank ℝ V < N) (hm : ContDiffOn ℝ N m {0}ᶜ)
    (hA : ∀ k ≤ N, ∀ ξ ≠ 0, ‖iteratedFDeriv ℝ k m ξ‖ ≤ A / ‖ξ‖ ^ k)
    {m' : Lp ℂ ∞ (volume : Measure V)} (hm' : m' =ᵐ[volume] m) (f : Lp F 2 (volume : Measure V))
    {s : Set V} (hs : IsCompact s) (hf : ∀ᵐ x, x ∉ s → f x = 0) :
    ∀ᵐ x, x ∉ s → Lp.fourierMultiplierCLM F m' f x = ∫ y, φ.multiplierKernel m (x - y) • f y := by
  obtain ⟨ns, hns, hlim⟩ := (tendstoInMeasure_of_tendsto_Lp
    (tendsto_sum_fourierMultiplierCLM_littlewoodPaley_smul φ hm hm' f)).exists_seq_tendsto_ae
  filter_upwards [hlim, ae_all_iff.2 (ae_fourierMultiplierCLM_littlewoodPaley_smul φ hN hm hA f),
    ae_all_iff.2 fun n : ℕ ↦ Lp.coeFn_fun_finsetSum (Finset.Ioc (-(n : ℤ)) n) fun j ↦
      Lp.fourierMultiplierCLM F ((memLp_littlewoodPaley_smul φ hm j ∞).toLp _) f]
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
    φ.ae_fourierMultiplierCLM_eq_integral_multiplierKernel hN' hm hA hm' f hs hf⟩⟩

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
  have hmem := memLp_top_of_norm_iteratedFDeriv_le hm hA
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

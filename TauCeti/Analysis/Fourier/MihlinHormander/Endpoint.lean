/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.MihlinHormander.Kernel
public import TauCeti.MeasureTheory.Integral.CalderonZygmund.EssentiallyBounded
import Mathlib.Analysis.Normed.Operator.NormedSpace

/-!
# Mihlin multipliers on `L^∞`, and their commutators with `BMO` functions

Let `V` be a real inner product space of dimension `n ≥ 1` and let `m : V → ℂ` be of class `C^N`
away from the origin, `N > n`, with `‖D^k m ξ‖ ≤ A / ‖ξ‖ ^ k` for `k ≤ N` and `ξ ≠ 0`. The Fourier
multiplier `T_m` is a Calderón–Zygmund operator whose constants are multiples of `A`
(`ContDiffBump.exists_hasStandardKernel_fourierMultiplierCLM`), so the theory of these operators
applies to it. This file records two consequences, with constants linear in `A`:

* **The `L^∞ → BMO` endpoint** of the Mihlin–Hörmander theorem
  (`ContDiffBump.exists_bmoSeminorm_le_of_isApplyModConst_multiplierKernel`):
  `‖T_m f‖_{BMO} ≤ C A ‖f‖_∞`. For `f ∈ L^∞` the function `T_m f` is defined up to an additive
  constant, by `TauCeti.IsApplyModConst` for the kernel `φ.multiplierKernel m`, and it exists by
  `TauCeti.HasStandardKernel.exists_isApplyModConst`.
* **The Coifman–Rochberg–Weiss theorem**
  (`TauCeti.exists_eLpNorm_smul_sub_fourierMultiplierCLM_le_of_norm_iteratedFDeriv_le`):
  `‖b T_m f - T_m (b f)‖_p ≤ C A ‖b‖_{BMO} ‖f‖_p` for `1 < p < ∞`. For `b` of vanishing mean
  oscillation, the smallness of the commutator on small balls holds for every operator with a
  standard kernel, and is proved in
  `TauCeti/MeasureTheory/Integral/CalderonZygmund/Operator.lean`.

The weak type `(1, 1)` endpoint needs only `2N > n` and is
`TauCeti.exists_mul_volume_lt_enorm_fourierMultiplierCLM_le_of_norm_iteratedFDeriv_le`.

## References

* R. R. Coifman, R. Rochberg, G. Weiss, *Factorization theorems for Hardy spaces in several
  variables*, Ann. of Math. **103** (1976), 611–635.
* E. M. Stein, *Harmonic Analysis: Real-Variable Methods, Orthogonality, and Oscillatory
  Integrals*, Chapter IV, §4.1.
-/

public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory Metric Module

namespace TauCeti

variable {V F : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [Nontrivial V] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F]

/-- The norm of a multiplier on `L²` is at most the Mihlin constant of its symbol. -/
private theorem norm_fourierMultiplierCLM_le_of_norm_iteratedFDeriv_le {N : ℕ} {m : V → ℂ} {A : ℝ≥0}
    (hA : ∀ k ≤ N, ∀ ξ ≠ 0, ‖iteratedFDeriv ℝ k m ξ‖ ≤ A / ‖ξ‖ ^ k)
    {m' : Lp ℂ ∞ (volume : Measure V)} (hm' : m' =ᵐ[volume] m) :
    ‖Lp.fourierMultiplierCLM F m'‖ ≤ A := by
  refine (Lp.norm_fourierMultiplierCLM_le _).trans (Lp.norm_le_of_ae_bound_top A.coe_nonneg ?_)
  filter_upwards [hm', Measure.ae_ne volume 0] with ξ h hξ
  rw [h]
  simpa using hA 0 (Nat.zero_le _) ξ hξ

variable (F) in
/-- **The `L^∞ → BMO` endpoint of the Mihlin–Hörmander theorem.** Let `V` have dimension `n ≥ 1` and
let `N > n`. There is a constant `C` such that, for every `m : V → ℂ` of class `C^N` away from the
origin satisfying Mihlin's condition of order `N` with constant `A`, every `f ∈ L^∞(V, F)` and every
function `g` representing `T_m f` modulo constants,

`‖g‖_{BMO} ≤ C A ‖f‖_∞`.

Such a `g` exists for every `f ∈ L^∞` by `TauCeti.HasStandardKernel.exists_isApplyModConst`, and for
`f ∈ L² ∩ L^∞` the function `T_m f` is one
(`TauCeti.HasStandardKernel.isApplyModConst_apply`). -/
theorem _root_.ContDiffBump.exists_bmoSeminorm_le_of_isApplyModConst_multiplierKernel
    (φ : ContDiffBump (0 : V)) {N : ℕ} (hN : finrank ℝ V < N) :
    ∃ C : ℝ≥0, ∀ {m : V → ℂ}, ContDiffOn ℝ N m {0}ᶜ → ∀ {A : ℝ≥0},
      (∀ k ≤ N, ∀ ξ ≠ 0, ‖iteratedFDeriv ℝ k m ξ‖ ≤ A / ‖ξ‖ ^ k) →
      ∀ m' : Lp ℂ ∞ (volume : Measure V), m' =ᵐ[volume] m →
      ∀ {f g : V → F}, MemLp f ∞ volume →
        IsApplyModConst (Lp.fourierMultiplierCLM F m') (fun x y ↦ φ.multiplierKernel m (x - y))
          f g →
        bmoSeminorm g volume ≤ C * A * eLpNorm f ∞ volume := by
  obtain ⟨C, hC⟩ := φ.exists_hasStandardKernel_fourierMultiplierCLM F one_half_pos
    one_half_lt_one.le (N := N) (by
      have : (finrank ℝ V : ℝ) + 1 ≤ N := by exact_mod_cast hN
      linarith)
  -- The constant of the `L^∞ → BMO` bound for `‖T‖ ≤ 1` and kernel constant `C`.
  set D : ℝ≥0∞ := 2 * ((2 ^ finrank ℝ V : ℝ≥0∞) ^ (2⁻¹ : ℝ) +
    C * volume (ball (0 : V) 1) *
      ENNReal.ofReal (2 ^ (finrank ℝ V : ℝ) / (2 ^ (1 / 2 : ℝ) - 1)))
  have hD : D ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.add_ne_top.2
    ⟨ENNReal.rpow_ne_top_of_nonneg (by positivity) (ENNReal.pow_ne_top ENNReal.ofNat_ne_top),
      HasStandardKernel.coe_mul_volume_ball_mul_ofReal_ne_top V C _⟩)
  refine ⟨D.toNNReal, fun {m} hm {A} hA m' hm' {f g} hf hg ↦ ?_⟩
  have hT : ‖Lp.fourierMultiplierCLM F m'‖ₑ ≤ A := by
    rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (norm_fourierMultiplierCLM_le_of_norm_iteratedFDeriv_le hA hm')
  refine (hg.bmoSeminorm_le (hC hm hA m' hm') hf).trans ?_
  rw [ENNReal.coe_toNNReal hD, ENNReal.coe_mul]
  gcongr ?_ * _
  calc _ ≤ 2 * ((2 ^ finrank ℝ V : ℝ≥0∞) ^ (2⁻¹ : ℝ) * A + C * A * volume (ball (0 : V) 1) *
        ENNReal.ofReal (2 ^ (finrank ℝ V : ℝ) / (2 ^ (1 / 2 : ℝ) - 1))) := by gcongr
    _ = D * A := by simp only [D]; ring

/-- **The Coifman–Rochberg–Weiss theorem for Mihlin multipliers.** Let `V` have dimension `n ≥ 1`,
let `N > n` and `1 < p < ∞`. There is a constant `C` such that, for every `m : V → ℂ` of class `C^N`
away from the origin satisfying Mihlin's condition of order `N` with constant `A`, every
almost everywhere strongly measurable `b : V → ℝ` with `‖b‖_{BMO} ≤ B`, and all `f, g ∈ L²(V, F)`
with `g = b f`, the commutator `[b, T_m] f = b T_m f - T_m g` satisfies

`‖[b, T_m] f‖_p ≤ C A B ‖f‖_p`. -/
theorem exists_eLpNorm_smul_sub_fourierMultiplierCLM_le_of_norm_iteratedFDeriv_le {N : ℕ}
    (hN : finrank ℝ V < N) {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) :
    ∃ C : ℝ≥0, ∀ {m : V → ℂ}, ContDiffOn ℝ N m {0}ᶜ → ∀ {A : ℝ≥0},
      (∀ k ≤ N, ∀ ξ ≠ 0, ‖iteratedFDeriv ℝ k m ξ‖ ≤ A / ‖ξ‖ ^ k) →
      ∀ m' : Lp ℂ ∞ (volume : Measure V), m' =ᵐ[volume] m →
      ∀ {b : V → ℝ} {B : ℝ≥0}, AEStronglyMeasurable b volume → bmoSeminorm b volume ≤ B →
      ∀ f g : Lp F 2 (volume : Measure V), g =ᵐ[volume] (fun y ↦ b y • f y) →
        eLpNorm (fun y ↦ b y • Lp.fourierMultiplierCLM F m' f y - Lp.fourierMultiplierCLM F m' g y)
          p volume ≤ C * A * B * eLpNorm f p volume := by
  let φ : ContDiffBump (0 : V) := default
  obtain ⟨C, hC⟩ := φ.exists_hasStandardKernel_fourierMultiplierCLM F one_half_pos
    one_half_lt_one.le (N := N) (by
      have : (finrank ℝ V : ℝ) + 1 ≤ N := by exact_mod_cast hN
      linarith)
  obtain ⟨D, hD⟩ := exists_eLpNorm_smul_sub_le_of_hasStandardKernel (V := V) (F := F) C (1 / 2) 1
    hp hp_top
  refine ⟨D, fun {m} hm {A} hA m' hm' {b B} hb hB f g hg ↦ ?_⟩
  set T := Lp.fourierMultiplierCLM F m'
  have hTA : ‖T‖ ≤ A := norm_fourierMultiplierCLM_le_of_norm_iteratedFDeriv_le hA hm'
  -- The operator `S = A⁻¹ • T` has norm at most `1` and kernel constant at most `C`.
  set c : ℂ := (((A : ℝ)⁻¹ : ℝ) : ℂ)
  have hc : ‖c‖₊ = A⁻¹ := by ext; simp [c]
  have hS : HasStandardKernel (c • T) (c • fun x y ↦ φ.multiplierKernel m (x - y)) C (1 / 2) := by
    refine ((hC hm hA m' hm').smul c).mono ?_
    rw [hc, mul_left_comm]
    exact mul_le_of_le_one_right' inv_mul_le_one
  have hS1 : ‖c • T‖ ≤ 1 := by
    refine (ContinuousLinearMap.opNorm_smul_le c T).trans ?_
    rw [← coe_nnNorm c, hc, NNReal.coe_inv]
    exact (mul_le_mul_of_nonneg_left hTA (by positivity)).trans inv_mul_le_one
  have hTS : T = (A : ℂ) • c • T := by
    rcases eq_or_ne A 0 with rfl | hA0
    · have hT0 : T = 0 := (ContinuousLinearMap.opNorm_zero_iff T).1
        (le_antisymm (hTA.trans_eq NNReal.coe_zero) T.opNorm_nonneg)
      exact ContinuousLinearMap.ext fun h ↦ by simp [hT0]
    · rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ (NNReal.coe_ne_zero.2 hA0),
        Complex.ofReal_one, one_smul]
  have hae (h : Lp F 2 (volume : Measure V)) : T h =ᵐ[volume] (A : ℂ) • (c • T) h := by
    conv_lhs => rw [hTS]
    exact Lp.coeFn_smul _ _
  have hcomm : (fun y ↦ b y • T f y - T g y) =ᵐ[volume]
      (A : ℂ) • fun y ↦ b y • (c • T) f y - (c • T) g y := by
    filter_upwards [hae f, hae g] with y h₁ h₂
    rw [h₁, h₂]
    simp only [Pi.smul_apply, smul_sub, smul_comm (b y)]
  rw [eLpNorm_congr_ae hcomm, eLpNorm_const_smul]
  calc ‖(A : ℂ)‖ₑ * eLpNorm (fun y ↦ b y • (c • T) f y - (c • T) g y) p volume
      ≤ A * (D * B * eLpNorm f p volume) := by
        gcongr
        · simp [← ofReal_norm]
        · exact hD _ _ hS1 hS hb hB f g hg
    _ = D * A * B * eLpNorm f p volume := by ring

end TauCeti

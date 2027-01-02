/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.MihlinHormander.Kernel
public import TauCeti.MeasureTheory.Integral.CalderonZygmund.EssentiallyBounded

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

The hypothesis `N > n` is used only so that `φ.multiplierKernel m` is a standard kernel, which is
proved by estimating the kernel pointwise. It is not needed for the endpoint bounds themselves: the
classical proofs give them from Hörmander's integral condition on the kernel, which holds under
Mihlin's condition with `2N > n` derivatives
(`ContDiffBump.exists_setLIntegral_eNorm_multiplierKernel_sub_sub_le`). The weak type `(1, 1)`
endpoint is proved under that hypothesis, as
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

variable (F) in
/-- **The `L^∞ → BMO` endpoint of the Mihlin–Hörmander theorem.** Let `V` have dimension `n ≥ 1` and
let `N > n`. There is a constant `C` such that, for every `m : V → ℂ` of class `C^N` away from the
origin satisfying Mihlin's condition of order `N` with constant `A`, every `f ∈ L^∞(V, F)` and every
function `g` representing `T_m f` modulo constants,

`‖g‖_{BMO} ≤ C A ‖f‖_∞`.

Such a `g` exists for every `f ∈ L^∞` by `TauCeti.HasStandardKernel.exists_isApplyModConst`, and for
`f ∈ L² ∩ L^∞` the function `T_m f` is one
(`TauCeti.HasStandardKernel.isApplyModConst_apply`). The hypothesis `N > n`, stronger than the
`2N > n` of the Mihlin–Hörmander theorem, is used only so that `φ.multiplierKernel m` is a standard
kernel. -/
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
  obtain ⟨D, hD⟩ := exists_bmoSeminorm_le_mul_of_isApplyModConst (V := V) (F := F) C (1 / 2)
  exact ⟨D, fun {m} hm {A} hA m' hm' {f g} hf hg ↦
    hD _ _ (Lp.norm_fourierMultiplierCLM_le_of_norm_le (fun ξ hξ ↦ by
      simpa using hA 0 (Nat.zero_le _) ξ hξ) hm') (hC hm hA m' hm') hf hg⟩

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
  obtain ⟨D, hD⟩ := exists_eLpNorm_smul_sub_le_mul_of_hasStandardKernel (V := V) (F := F) C (1 / 2)
    hp hp_top
  exact ⟨D, fun {m} hm {A} hA m' hm' {b B} hb hB f g hg ↦
    hD _ _ (Lp.norm_fourierMultiplierCLM_le_of_norm_le (fun ξ hξ ↦ by
      simpa using hA 0 (Nat.zero_le _) ξ hξ) hm') (hC hm hA m' hm') hb hB f g hg⟩

end TauCeti

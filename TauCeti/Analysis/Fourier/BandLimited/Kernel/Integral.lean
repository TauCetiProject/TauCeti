/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Distribution.SchwartzSpace.BandLimited
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.MeasureTheory.Function.Lp.Complete

/-!
# Integrated bounds for the kernels of band-limited symbols of finite smoothness

Let `V` be a real inner product space of finite dimension `n` and `H` a complex inner product space.
Call a function `σ : V → H` of class `C^N` *adapted to the scale `t > 0` with constant `A`* if it is
supported in `closedBall 0 t` and `‖D^k σ ξ‖ ≤ A / t ^ k` for every `k ≤ N`. The Littlewood–Paley
pieces of a symbol satisfying Mihlin's condition of order `N` are of this kind, with `t` comparable
to `2 ^ j`. This file bounds the kernel `𝓕⁻ σ` of such a symbol in `L¹` and `L²`, with constants
that depend only on `V`, `H` and `N`:

* if `2N > n`, then `‖𝓕⁻ σ‖₁ ≤ C A`;
* if `2N > n`, then `∫_{‖x‖ > 2 ‖h‖} ‖𝓕⁻ σ (x - h) - 𝓕⁻ σ x‖ dx` is at most
  `C A min (2 t ‖h‖, (2 t ‖h‖) ^ (n / 2 - N))` for every `h`;
* the `L²` norm of `𝓕⁻ σ` over `{x | r < ‖x‖}` is at most `C A t ^ (n / 2) (1 + t r) ^ (-N)` for
  every `r ≥ 0`.

Summed over the dyadic scales `t = 2 ^ j`, they give Hörmander's integral condition for the kernel
of a Mihlin multiplier, and its square integrability away from the origin
(`TauCeti/Analysis/Fourier/MihlinHormander/Kernel.lean`). The pointwise bounds of
`TauCeti/Analysis/Fourier/BandLimited/Kernel/Decay.lean` have the same hypotheses, but their dyadic
sums converge only for `N > n`.

For Schwartz symbols the first two bounds are those of
`TauCeti/Analysis/Distribution/SchwartzSpace/BandLimited.lean`, and the third follows from the
weighted `L²` bound of the same file. A symbol of class `C^N` is a limit of mollified symbols, which
are Schwartz functions adapted to the scale `2 t`, and Fatou's lemma passes the bounds to the limit.

## Main declarations

* `TauCeti.exists_eLpNorm_one_fourierInv_le_of_tsupport_subset_closedBall`: the `L¹` bound.
* `TauCeti.exists_setLIntegral_eNorm_fourierInv_sub_sub_le_of_tsupport_subset_closedBall`: the
  bound for translates.
* `TauCeti.exists_eLpNorm_two_fourierInv_restrict_le_of_tsupport_subset_closedBall`: the `L²` bound
  off a ball.

## References

* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Section 6.2 (proof of Theorem 6.2.7).
* L. Hörmander, *Estimates for translation invariant operators in Lᵖ spaces*, Acta Math. **104**
  (1960), 93–140.
-/

public section

open scoped ENNReal NNReal FourierTransform SchwartzMap LineDeriv Topology Convolution
open FourierTransform MeasureTheory Metric Filter ContinuousLinearMap Module

namespace TauCeti

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **Approximation of a band-limited symbol by Schwartz functions.** A symbol `σ` of class `C^N`
adapted to the scale `t` is approximated by its mollifications `τ i`, Schwartz functions adapted to
the scale `2 t` up to a factor `2 ^ N`, whose kernels converge pointwise to that of `σ`. -/
private theorem exists_seq_schwartzMap_tendsto_fourierInv {N : ℕ} {t A : ℝ} (ht : 0 < t)
    {σ : V → H} (hσ : ContDiff ℝ N σ) (hσt : tsupport σ ⊆ closedBall 0 t)
    (hA : ∀ k ≤ N, ∀ ξ, ‖iteratedFDeriv ℝ k σ ξ‖ ≤ A / t ^ k) :
    ∃ τ : ℕ → 𝓢(V, H), (∀ i, Function.support (τ i) ⊆ closedBall 0 (2 * t)) ∧
      (∀ i ξ, ‖τ i ξ‖ ≤ A) ∧
      (∀ i, ∀ k ≤ N, ∀ v : V, ‖v‖ = 1 → ∀ ξ, ‖(∂_{v})^[k] (τ i) ξ‖ ≤ 2 ^ N * A / (2 * t) ^ k) ∧
      ∀ x, Tendsto (fun i ↦ 𝓕⁻ (τ i) x) atTop (𝓝 (𝓕⁻ σ x)) := by
  have hA0 : 0 ≤ A := by simpa using (norm_nonneg _).trans (hA 0 (Nat.zero_le _) 0)
  by_cases hH : CompleteSpace H
  swap
  · -- Without completeness all the integrals are zero, so `τ = 0` will do.
    refine ⟨0, by simp, by simpa using hA0, fun i k _ v _ ξ ↦ ?_, fun x ↦ ?_⟩
    · have h0 : (∂_{v})^[k] (0 : 𝓢(V, H)) = 0 :=
        Function.iterate_fixed (LineDeriv.lineDerivOp_zero v) k
      simp only [Pi.zero_apply, h0, zero_apply, norm_zero]
      positivity
    · simp [Real.fourierInv_eq, integral_of_not_completeSpace hH]
  have hσc : HasCompactSupport σ := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall 0 t) ((subset_tsupport σ).trans hσt)
  have hcont : Continuous σ := hσ.continuous
  set ρ : ℕ → ContDiffBump (0 : V) := ContDiffBump.shrinking ht
  set τ : ℕ → 𝓢(V, H) := fun i ↦
    (((ρ i).hasCompactSupport_normed (μ := volume)).convolution (lsmul ℝ ℝ) hσc).toSchwartzMap
      ((ρ i).contDiff_normed_convolution hcont.locallyIntegrable)
  have hτ (i : ℕ) : ⇑(τ i) = (ρ i).normed volume ⋆[lsmul ℝ ℝ, volume] σ :=
    funext (HasCompactSupport.toSchwartzMap_toFun _ _)
  have hsupp (i : ℕ) : Function.support (τ i) ⊆ closedBall 0 (2 * t) := by
    refine (subset_tsupport _).trans ?_
    rw [hτ]
    refine (ContDiffBump.tsupport_normed_convolution_subset _).trans ?_
    rintro _ ⟨x, hx, y, hy, rfl⟩
    have hx' := (mem_closedBall_zero_iff.1 hx).trans (ContDiffBump.rOut_shrinking_le ht i)
    have hy' := mem_closedBall_zero_iff.1 (hσt hy)
    rw [mem_closedBall_zero_iff]
    linarith [norm_add_le x y]
  have hτA (i : ℕ) (ξ : V) : ‖τ i ξ‖ ≤ A :=
    (ρ i).norm_normed_convolution_le (.of_forall fun η ↦ by simpa using hA 0 (Nat.zero_le _) η) ξ
  refine ⟨τ, hsupp, hτA, fun i k hk v hv ξ ↦ ?_, fun x ↦ ?_⟩
  · rw [← LineDeriv.iteratedLineDerivOp_const_eq_iter_lineDerivOp,
      SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv]
    refine ((iteratedFDeriv ℝ k (τ i : V → H) ξ).le_opNorm _).trans ?_
    simp only [hv, Finset.prod_const_one, mul_one]
    rw [hτ, (ρ i).iteratedFDeriv_normed_convolution hσ (mod_cast hk)]
    refine ((ρ i).norm_normed_convolution_le (.of_forall (hA k hk)) ξ).trans ?_
    rw [mul_pow, mul_div_mul_comm]
    exact le_mul_of_one_le_left (by positivity)
      ((one_le_div (by positivity)).2 (pow_le_pow_right₀ one_le_two hk))
  · simp only [SchwartzMap.fourierInv_coe]
    refine Real.tendsto_fourierInv_of_support_subset_closedBall
      (fun i ↦ (τ i).continuous.aestronglyMeasurable) hsupp hτA
      (fun ξ ↦ ?_) x
    simp only [hτ]
    exact ContDiffBump.convolution_tendsto_right_of_continuous
      (ContDiffBump.tendsto_rOut_shrinking ht) hcont ξ

/-- **The kernel of a band-limited symbol in `L¹`.** Let `V` have dimension `n` and let `2N > n`.
There is a constant `C` such that `‖𝓕⁻ σ‖₁ ≤ C A` whenever `σ` is of class `C^N`, supported in
`closedBall 0 t`, and `‖D^k σ ξ‖ ≤ A / t ^ k` for every `k ≤ N`. -/
theorem exists_eLpNorm_one_fourierInv_le_of_tsupport_subset_closedBall {N : ℕ}
    (hN : finrank ℝ V < 2 * N) :
    ∃ C : ℝ≥0, ∀ {σ : V → H} {t A : ℝ}, 0 < t → ContDiff ℝ N σ → tsupport σ ⊆ closedBall 0 t →
      (∀ k ≤ N, ∀ ξ, ‖iteratedFDeriv ℝ k σ ξ‖ ≤ A / t ^ k) →
        eLpNorm (𝓕⁻ σ) 1 volume ≤ C * ENNReal.ofReal A := by
  obtain ⟨C, hC, h⟩ := SchwartzMap.exists_integral_norm_fourierInv_le_of_support_subset (H := H)
    (stdOrthonormalBasis ℝ V) hN
  refine ⟨(C * 2 ^ N).toNNReal, fun {σ t A} ht hσ hσt hA ↦ ?_⟩
  obtain ⟨τ, hτt, hτA, hτ, hlim⟩ := exists_seq_schwartzMap_tendsto_fourierInv ht hσ hσt hA
  refine eLpNorm_le_of_ae_tendsto_of_frequently_le (.of_forall hlim)
    (Frequently.of_forall fun i ↦ ?_)
  have hb (k : ℕ) (hk : k ≤ N) (j) := hτ i k hk _ ((stdOrthonormalBasis ℝ V).norm_eq_one j)
  have hA0 : 0 ≤ A := by simpa using (norm_nonneg _).trans (hA 0 (Nat.zero_le _) 0)
  have h0 (ξ : V) : ‖τ i ξ‖ ≤ 2 ^ N * A :=
    (hτA i ξ).trans (le_mul_of_one_le_left hA0 (one_le_pow₀ one_le_two))
  have key := h (τ i) (by positivity : 0 < 2 * t) (hτt i) h0 (hb N le_rfl)
  rw [eLpNorm_one_eq_lintegral_eNorm (𝓕⁻ (τ i)).continuous.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm (𝓕⁻ (τ i)).integrable, ENNReal.ofNNReal_toNNReal,
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (key.trans_eq (by ring))

/-- **Hörmander's condition for the kernel of a band-limited symbol.** Let `V` have dimension `n`
and let `2N > n`. There is a constant `C` such that

`∫_{‖x‖ > 2 ‖h‖} ‖𝓕⁻ σ (x - h) - 𝓕⁻ σ x‖ dx ≤ C A min (2 t ‖h‖, (2 t ‖h‖) ^ (n / 2 - N))`

for every `h`, whenever `σ` is of class `C^N`, supported in `closedBall 0 t`, and
`‖D^k σ ξ‖ ≤ A / t ^ k` for every `k ≤ N`. -/
theorem exists_setLIntegral_eNorm_fourierInv_sub_sub_le_of_tsupport_subset_closedBall {N : ℕ}
    (hN : finrank ℝ V < 2 * N) :
    ∃ C : ℝ≥0, ∀ {σ : V → H} {t A : ℝ}, 0 < t → ContDiff ℝ N σ → tsupport σ ⊆ closedBall 0 t →
      (∀ k ≤ N, ∀ ξ, ‖iteratedFDeriv ℝ k σ ξ‖ ≤ A / t ^ k) → ∀ h : V,
        ∫⁻ x in {x | 2 * ‖h‖ < ‖x‖}, ‖𝓕⁻ σ (x - h) - 𝓕⁻ σ x‖ₑ ≤
          C * ENNReal.ofReal (A * min (2 * t * ‖h‖)
            ((2 * t * ‖h‖) ^ ((finrank ℝ V : ℝ) / 2 - N))) := by
  obtain ⟨C, hC, h⟩ :=
    SchwartzMap.exists_setIntegral_norm_fourierInv_sub_sub_le_of_support_subset (H := H)
      (stdOrthonormalBasis ℝ V) hN
  refine ⟨(C * 2 ^ N).toNNReal, fun {σ t A} ht hσ hσt hA u ↦ ?_⟩
  obtain ⟨τ, hτt, _, hτ, hlim⟩ := exists_seq_schwartzMap_tendsto_fourierInv ht hσ hσt hA
  have hcont : Continuous (𝓕⁻ σ) := (hσ.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 t)
      ((subset_tsupport σ).trans hσt))).continuous_fourierInv
  have hm : AEStronglyMeasurable (fun x ↦ 𝓕⁻ σ (x - u) - 𝓕⁻ σ x)
      (volume.restrict {x | 2 * ‖u‖ < ‖x‖}) := by fun_prop
  rw [← eLpNorm_one_eq_lintegral_eNorm hm]
  refine eLpNorm_le_of_ae_tendsto_of_frequently_le
    (.of_forall fun x ↦ (hlim (x - u)).sub (hlim x)) (Frequently.of_forall fun i ↦ ?_)
  have hb (k : ℕ) (hk : k ≤ N) (j) := hτ i k hk _ ((stdOrthonormalBasis ℝ V).norm_eq_one j)
  have key := h (τ i) (by positivity : 0 < 2 * t) (hτt i) hb u
  have hint : Integrable fun x ↦ 𝓕⁻ (τ i) (x - u) - 𝓕⁻ (τ i) x :=
    ((𝓕⁻ (τ i)).integrable.comp_sub_right u).sub (𝓕⁻ (τ i)).integrable
  rw [eLpNorm_one_eq_lintegral_eNorm hint.aestronglyMeasurable.restrict,
    ← ofReal_integral_norm_eq_lintegral_eNorm hint.integrableOn, ENNReal.ofNNReal_toNNReal,
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (key.trans_eq (by ring))

/-- **The kernel of a band-limited symbol in `L²`, off a ball.** Let `V` have dimension `n`. There
is a constant `C` such that

`(∫_{‖x‖ > r} ‖𝓕⁻ σ x‖² dx) ^ (1 / 2) ≤ C A t ^ (n / 2) (1 + t r) ^ (-N)` for every `r ≥ 0`,

whenever `σ` is of class `C^N`, supported in `closedBall 0 t`, and `‖D^k σ ξ‖ ≤ A / t ^ k` for every
`k ≤ N`. -/
theorem exists_eLpNorm_two_fourierInv_restrict_le_of_tsupport_subset_closedBall (N : ℕ) :
    ∃ C : ℝ≥0, ∀ {σ : V → H} {t A : ℝ}, 0 < t → ContDiff ℝ N σ → tsupport σ ⊆ closedBall 0 t →
      (∀ k ≤ N, ∀ ξ, ‖iteratedFDeriv ℝ k σ ξ‖ ≤ A / t ^ k) → ∀ r : ℝ, 0 ≤ r →
        eLpNorm (𝓕⁻ σ) 2 (volume.restrict {x | r < ‖x‖}) ≤
          C * ENNReal.ofReal (A * (t ^ ((finrank ℝ V : ℝ) / 2) * (1 + t * r) ^ (-(N : ℝ)))) := by
  obtain ⟨C, h⟩ := SchwartzMap.exists_eLpNorm_two_pow_smul_fourierInv_le_of_support_subset (H := H)
    (stdOrthonormalBasis ℝ V) N
  refine ⟨C * (2 ^ N * 2 ^ ((finrank ℝ V : ℝ) / 2)), fun {σ t A} ht hσ hσt hA r hr ↦ ?_⟩
  obtain ⟨τ, hτt, hτA, hτ, hlim⟩ := exists_seq_schwartzMap_tendsto_fourierInv ht hσ hσt hA
  have hA0 : 0 ≤ A := by simpa using (norm_nonneg _).trans (hA 0 (Nat.zero_le _) 0)
  refine eLpNorm_le_of_ae_tendsto_of_frequently_le (.of_forall hlim)
    (Frequently.of_forall fun i ↦ ?_)
  have key := h (τ i) (by positivity : 0 < 2 * t) (hτt i)
    (fun ξ ↦ (hτA i ξ).trans (le_mul_of_one_le_left hA0 (one_le_pow₀ one_le_two)))
    fun j ↦ hτ i N le_rfl _ ((stdOrthonormalBasis ℝ V).norm_eq_one j)
  -- Off the ball of radius `r` the weight is at least `(1 + t r) ^ N`.
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (g := fun x ↦ (1 + 2 * t * ‖x‖) ^ N • 𝓕⁻ (τ i) x)
    (c := (1 + t * r) ^ (-(N : ℝ))) (𝓕⁻ (τ i)).continuous.aestronglyMeasurable ?_ 2).trans ?_
  · filter_upwards [ae_restrict_mem (measurableSet_lt measurable_const measurable_norm)] with x hx
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast, norm_smul,
      Real.norm_of_nonneg (by positivity), ← mul_assoc, inv_mul_eq_div]
    refine le_mul_of_one_le_left (norm_nonneg _) ((one_le_div (by positivity)).2 ?_)
    gcongr ?_ ^ N
    have hx' : r < ‖x‖ := hx
    nlinarith [mul_le_mul_of_nonneg_left hx'.le ht.le, mul_nonneg ht.le (norm_nonneg x)]
  · grw [eLpNorm_mono_measure _ Measure.restrict_le_self, key]
    refine le_of_eq ?_
    calc _ = (C : ℝ≥0∞) * ENNReal.ofReal
          ((1 + t * r) ^ (-(N : ℝ)) * (2 ^ N * A * (2 * t) ^ ((finrank ℝ V : ℝ) / 2))) := by
          rw [ENNReal.ofReal_mul (p := (1 + t * r) ^ (-(N : ℝ))) (by positivity)]
          ring
      _ = (C : ℝ≥0∞) * ENNReal.ofReal ((2 ^ N * 2 ^ ((finrank ℝ V : ℝ) / 2) : ℝ≥0) *
          (A * (t ^ ((finrank ℝ V : ℝ) / 2) * (1 + t * r) ^ (-(N : ℝ))))) := by
          congr 2
          rw [Real.mul_rpow zero_le_two ht.le]
          push_cast
          ring
      _ = _ := by
          rw [ENNReal.ofReal_mul NNReal.zero_le_coe, ENNReal.ofReal_coe_nnreal]
          push_cast
          ring

end TauCeti

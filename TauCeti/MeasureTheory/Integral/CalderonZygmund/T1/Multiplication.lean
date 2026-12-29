/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.CalderonZygmund.T1.Basic
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.MeasureTheory.Function.Lp.Duality
import TauCeti.MeasureTheory.Integral.CalderonZygmund.T1.Bump

/-!
# Multiplication operators in the `T(1)` theorem

Multiplication by a function `b` gives the bilinear form `B f g = ∫ x, b x * f x * g x` on Schwartz
functions. Its off-diagonal kernel is `0` (`TauCeti.HasOffDiagKernel.of_forall_eq_integral_mul`),
whatever `b` is, so the kernel says nothing about the form. This file computes the other data of the
`T(1)` theorem. The results on weak boundedness are for an additive Haar measure on a
finite-dimensional real normed space.

* `TauCeti.pairingOne_zero_eq_integral_mul`: `T1 = b`.
* `TauCeti.norm_apply_le_of_eq_integral_mul`: for essentially bounded `b`, the form is bounded on
  `L²` with constant `‖b‖_∞`.
* `TauCeti.exists_ae_norm_le_of_hasWeakBoundedness`: if `b` is locally integrable and the form is
  weakly bounded with constant `C`, then `‖b x‖ ≤ D * C` almost everywhere, where `D` does not
  depend on `b`.
* `TauCeti.exists_hasWeakBoundedness_iff_memLp_top`: for locally integrable `b`, the form is weakly
  bounded if and only if `b` is essentially bounded. The constant is then at most
  `‖b‖_∞ * μ (ball 0 1)` (`TauCeti.hasWeakBoundedness_of_eq_integral_mul`).

So the weak boundedness property cannot be left out of the `T(1)` theorem: for an unbounded `b` of
bounded mean oscillation, `T1` and `T*1` are in `BMO`, and the form is not bounded on `L²`.

## References

* G. David and J.-L. Journé, *A boundedness criterion for generalized Calderón–Zygmund
  operators*, Ann. of Math. 120 (1984), 371–397.
* E. M. Stein, *Harmonic Analysis*, Princeton University Press, 1993, Ch. VII, §3.
-/

public section

open Filter MeasureTheory Metric Module SchwartzMap
open scoped Convolution ENNReal Topology

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V] {μ : Measure V}
  {b : V → ℂ} {B : 𝓢(V, ℂ) →ₗ[ℂ] 𝓢(V, ℂ) →ₗ[ℂ] ℂ}

/-- **`T1 = b` for multiplication by `b`.** If `B f g = ∫ x, b x * f x * g x ∂μ` and `η = 1` on the
support of `g`, then `TauCeti.pairingOne` with the kernel `0` is `∫ x, b x * g x ∂μ`, for every
centre `x₀`. -/
theorem pairingOne_zero_eq_integral_mul (hB : ∀ f g, B f g = ∫ x, b x * f x * g x ∂μ) (x₀ : V)
    {η g : 𝓢(V, ℂ)} (hη : ∀ x ∈ tsupport g, η x = 1) :
    pairingOne B 0 μ x₀ η g = ∫ x, b x * g x ∂μ := by
  simp only [pairingOne_def, hB, Pi.zero_apply, sub_self, zero_mul, integral_zero, add_zero]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ tsupport g
  · simp only [hη x hx, mul_one]
  · simp only [image_eq_zero_of_notMem_tsupport hx, mul_zero]

/-- Multiplication by an essentially bounded function `b` is bounded on `L²` with constant `‖b‖_∞`,
for every measure of temperate growth. -/
theorem norm_apply_le_of_eq_integral_mul [OpensMeasurableSpace V] [μ.HasTemperateGrowth]
    (hB : ∀ f g, B f g = ∫ x, b x * f x * g x ∂μ) (hb : MemLp b ∞ μ) (f g : 𝓢(V, ℂ)) :
    ‖B f g‖ ≤ (eLpNorm b ∞ μ).toReal * (eLpNorm f 2 μ).toReal * (eLpNorm g 2 μ).toReal := by
  have hf := f.memLp 2 two_ne_zero μ
  have hg := g.memLp 2 two_ne_zero μ
  have h : ‖B f g‖ₑ ≤ eLpNorm b ∞ μ * eLpNorm f 2 μ * eLpNorm g 2 μ := by
    rw [hB]
    refine (enorm_integral_mul_le (p := 2) (q := 2)).trans ?_
    gcongr
    exact eLpNorm_smul_le_eLpNorm_top_mul_eLpNorm (f := f) 2 hb.aestronglyMeasurable
  rw [← toReal_eNorm, ← ENNReal.toReal_mul, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.mul_ne_top hb.eLpNorm_ne_top
    hf.eLpNorm_ne_top) hg.eLpNorm_ne_top) h

variable [BorelSpace V] [FiniteDimensional ℝ V] [μ.IsAddHaarMeasure]

/-- Multiplication by an essentially bounded function `b` is weakly bounded, of every order `N`,
with constant `‖b‖_∞ * μ (ball 0 1)`. -/
theorem hasWeakBoundedness_of_eq_integral_mul
    (hB : ∀ f g, B f g = ∫ x, b x * f x * g x ∂μ) (hb : MemLp b ∞ μ) (N : ℕ) :
    HasWeakBoundedness B N ((eLpNorm b ∞ μ).toReal * μ.real (ball (0 : V) 1)) :=
  .of_norm_le_mul_eLpNorm_two μ (norm_apply_le_of_eq_integral_mul hB hb) N

/-- A bound for the integrals of `b` against the dilates at `y` of a bump function bounds the
averages of `b` that these dilates define. -/
private theorem norm_normed_convolution_le {D s : ℝ} (hs : 0 < s) {y : V}
    (h : ‖∫ u, b u * (⟨1, 2, one_pos, one_lt_two⟩ : ContDiffBump (0 : V)).cutoffAt y hs.ne' u ∂μ‖ ≤
      D * s ^ finrank ℝ V) :
    ‖((⟨s, 2 * s, hs, by linarith⟩ : ContDiffBump (0 : V)).normed μ
      ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] b) y‖ ≤ D / μ.real (ball (0 : V) 1) := by
  set φ : ContDiffBump (0 : V) := ⟨1, 2, one_pos, one_lt_two⟩
  set ψ : ContDiffBump (0 : V) := ⟨s, 2 * s, hs, by linarith⟩
  have hψ (v : V) : ψ v = φ (s⁻¹ • v) := by
    simp only [ContDiffBump.apply, φ, ψ, sub_zero, div_one, inv_one, one_smul,
      mul_div_cancel_right₀ _ hs.ne']
  have hI : s ^ finrank ℝ V * μ.real (ball (0 : V) 1) ≤ ∫ v, ψ v ∂μ := by
    rw [← Measure.addHaar_real_closedBall μ (0 : V) hs.le]
    exact ψ.measure_closedBall_le_integral μ
  have hω : 0 < μ.real (ball (0 : V) 1) :=
    ENNReal.toReal_pos (measure_ball_pos μ 0 one_pos).ne' measure_ball_lt_top.ne
  have heq : (ψ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] b) y =
      ((∫ v, ψ v ∂μ)⁻¹ : ℝ) • ∫ u, b u * φ.cutoffAt y hs.ne' u ∂μ := by
    rw [convolution_eq_swap, ← integral_smul]
    refine integral_congr_ae (.of_forall fun u ↦ ?_)
    have hu : ψ.normed μ (y - u) = (∫ v, ψ v ∂μ)⁻¹ * φ (s⁻¹ • (u - y)) := by
      rw [← neg_sub, ψ.normed_neg, ψ.normed_def, hψ, div_eq_inv_mul]
    simp only [ContinuousLinearMap.lsmul_apply, hu, ContDiffBump.cutoffAt_apply, Complex.real_smul,
      Complex.ofReal_mul]
    ring
  have hsn : 0 < s ^ finrank ℝ V := by positivity
  rw [heq, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (integral_nonneg fun v ↦ ψ.nonneg)),
    ← div_eq_inv_mul, ← mul_div_mul_right D _ hsn.ne', mul_comm (μ.real _)]
  exact div_le_div₀ ((norm_nonneg _).trans h) h (by positivity) hI

/-- **A weakly bounded multiplication operator has a bounded symbol.** There is `D`, depending on
the space, the measure and the order `N`, with the following property. Let `b` be locally integrable
and let the form `B f g = ∫ x, b x * f x * g x ∂μ` be weakly bounded of order `N` with constant `C`.
Then `‖b x‖ ≤ D * C` for almost every `x`. -/
theorem exists_ae_norm_le_of_hasWeakBoundedness (μ : Measure V) [μ.IsAddHaarMeasure] (N : ℕ) :
    ∃ D : ℝ, ∀ {b : V → ℂ} {B : 𝓢(V, ℂ) →ₗ[ℂ] 𝓢(V, ℂ) →ₗ[ℂ] ℂ} {C : ℝ},
      LocallyIntegrable b μ → (∀ f g, B f g = ∫ x, b x * f x * g x ∂μ) →
      HasWeakBoundedness B N C → ∀ᵐ x ∂μ, ‖b x‖ ≤ D * C := by
  -- Test the form on `φ`, scaled to a small ball at `y`, and on a bump `χ` that is `1` on the
  -- support of `φ`. This bounds the averages of `b` at `y`, which converge to `b y`.
  let φ : ContDiffBump (0 : V) := ⟨1, 2, one_pos, one_lt_two⟩
  let χ : ContDiffBump (0 : V) := ⟨2, 3, two_pos, by norm_num⟩
  obtain ⟨C₀, hC₀, h₀⟩ := φ.exists_isNormalizedBump_inv_smul_cutoffAt N (l := 4)
    (show (2 : ℝ) < 4 by norm_num)
  obtain ⟨C₁, hC₁, h₁⟩ := χ.exists_isNormalizedBump_inv_smul_cutoffAt N (l := 4)
    (show (3 : ℝ) < 4 by norm_num)
  refine ⟨C₁ * C₀ * 4 ^ finrank ℝ V / μ.real (ball (0 : V) 1), fun {b B C} hb hB hW ↦ ?_⟩
  have hs (k : ℕ) : (0 : ℝ) < 1 / (k + 1) := Nat.one_div_pos_of_nat
  have hlim := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (μ := μ) (K := 2)
    (l := atTop) (φ := fun k : ℕ ↦
      (⟨1 / (k + 1), 2 * (1 / (k + 1)), hs k, by linarith [hs k]⟩ : ContDiffBump (0 : V)))
    (by simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2)
    (.of_forall fun k ↦ le_rfl) hb
  filter_upwards [hlim] with y hy
  refine le_of_tendsto hy.norm (.of_forall fun k ↦ (norm_normed_convolution_le (hs k)
    (D := C₁ * C₀ * (C * 4 ^ finrank ℝ V)) ?_).trans_eq (by ring))
  have hBχ : B (χ.cutoffAt y (hs k).ne') (φ.cutoffAt y (hs k).ne') =
      ∫ u, b u * φ.cutoffAt y (hs k).ne' u ∂μ := by
    rw [hB]
    refine integral_congr_ae (.of_forall fun u ↦ ?_)
    by_cases hu : u ∈ closedBall y (1 / (k + 1) * φ.rOut)
    · simp only [χ.cutoffAt_eq_one_of_mem_closedBall (hs k) hu, mul_one]
    · simp only [φ.cutoffAt_eq_zero_of_notMem_closedBall (hs k) hu, mul_zero]
  rw [← hBχ]
  exact (hW.norm_le_of_inv_smul hC₁ hC₀ (h₁ y (hs k)) (h₀ y (hs k))).trans_eq
    (by rw [mul_pow]; ring)

/-- **Weak boundedness of multiplication operators.** For a locally integrable `b`, the form
`B f g = ∫ x, b x * f x * g x ∂μ` is weakly bounded of order `N` if and only if `b` is essentially
bounded. In particular the condition does not depend on `N`. -/
theorem exists_hasWeakBoundedness_iff_memLp_top
    (hB : ∀ f g, B f g = ∫ x, b x * f x * g x ∂μ) (hb : LocallyIntegrable b μ) (N : ℕ) :
    (∃ C, HasWeakBoundedness B N C) ↔ MemLp b ∞ μ := by
  refine ⟨fun ⟨C, hC⟩ ↦ ?_, fun h ↦ ⟨_, hasWeakBoundedness_of_eq_integral_mul hB h N⟩⟩
  obtain ⟨D, hD⟩ := exists_ae_norm_le_of_hasWeakBoundedness μ N
  exact memLp_top_of_bound hb.aestronglyMeasurable _ (hD hb hB hC)

end TauCeti

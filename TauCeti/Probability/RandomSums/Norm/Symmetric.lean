/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomSums.Norm
public import TauCeti.Probability.RandomSums.Symmetry
public import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Analysis.Normed.Lp.PiLp.Basic
import TauCeti.MeasureTheory.Integral.Bochner.Finset
import TauCeti.Probability.RandomSums.Norm.Endpoints

/-!
# Random norms with a symmetric coefficient law

Let `ν` be a coefficient law invariant under multiplication by every scalar of modulus one
(`TauCeti.SymmetricLaw 𝕜 id ν`), and let `μ` be a probability law of unimodular scalars. If
`ξ` has independent coordinates of law `ν` and `u` is independent of `ξ` with independent
coordinates of law `μ`, then `(u i * ξ i)` again has independent coordinates of law `ν`. Hence a
random sum with coefficients `ξ` may be computed by first freezing `ξ` and taking the `μ`-moment
of the sum with coefficients `u`:

* `MeasureTheory.Measure.lintegral_lawNorm_smul_rpow`: for `0 < s < ∞`,
  `∫ lawNorm μ s (ξ • x) ^ s dξ = lawNorm ν s x ^ s`.

When `μ` is symmetric as well, freezing `ξ` only the moduli of its coordinates matter
(`MeasureTheory.Measure.lawNorm_smul_of_forall_norm_eq_one`), and Jensen's inequality in `ξ` gives
the lower comparison with the first absolute moment of `ν`:

* `MeasureTheory.Measure.eLpNorm_one_mul_lawNorm_le`: `‖ξ‖₁ Hₚ^μ(x) ≤ Hₚ^ν(x)` for `1 ≤ p < ∞`.

Finally `MeasureTheory.Measure.lintegral_ofReal_norm_toLp_smul_rpow` computes the `p`-th moment
of the finite `ℓᵖ` norm of `(ξ i • x i)` for an arbitrary law. These are the identities behind the
comparison of type and cotype constants for different symmetric coefficient laws.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §6.1 and §7.1, pp. 66–68.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace MeasureTheory.Measure

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Fintype ι]
  {μ ν : Measure 𝕜} {s : ℝ≥0∞}

/-- For a symmetric coefficient law, multiplying the vectors by scalars of modulus one does not
change the random norm, at every moment. -/
theorem lawNorm_smul_of_forall_norm_eq_one [SigmaFinite ν]
    (hν : TauCeti.SymmetricLaw 𝕜 id ν) {a : ι → 𝕜} (ha : ∀ i, ‖a i‖ = 1) (x : ι → E) :
    lawNorm ν s (a • x) = lawNorm ν s x := by
  have hm : AEStronglyMeasurable (fun z : ι → 𝕜 ↦ ∑ i, z i • x i) (Measure.pi fun _ : ι ↦ ν) :=
    (by fun_prop : Continuous fun z : ι → 𝕜 ↦ ∑ i, z i • x i).aestronglyMeasurable
  have := eLpNorm_comp_measurePreserving (p := s) hm
    (hν.measurePreserving_mul_pi ha)
  simpa [lawNorm_def, Function.comp_def, Pi.smul_apply', mul_smul, smul_comm (a _)] using this

/-- For a symmetric coefficient law, freezing the coefficients `ξ` the random norm of `ξ • x`
depends only on the moduli of the coordinates of `ξ`. -/
theorem lawNorm_ofReal_norm_smul [SigmaFinite ν]
    (hν : TauCeti.SymmetricLaw 𝕜 id ν) (ξ : ι → 𝕜) (x : ι → E) :
    lawNorm ν s (fun i ↦ (‖ξ i‖ : 𝕜) • x i) = lawNorm ν s (ξ • x) := by
  classical
  let a : ι → 𝕜 := fun i ↦ if ξ i = 0 then 1 else (‖ξ i‖ : 𝕜) / ξ i
  have ha (i : ι) : ‖a i‖ = 1 := by
    by_cases h : ξ i = 0 <;> simp [a, h, norm_ne_zero_iff.mpr]
  have hax : a • (ξ • x) = fun i ↦ (‖ξ i‖ : 𝕜) • x i := by
    funext i
    by_cases h : ξ i = 0
    · simp [a, h]
    · simp [a, h, smul_smul]
  rw [← hax, lawNorm_smul_of_forall_norm_eq_one hν ha]

/-- The `s`-th power of the random norm as a lower Lebesgue integral, for `0 < s < ∞`. -/
private theorem rpow_lawNorm_eq_lintegral (hs₀ : s ≠ 0) (hs : s ≠ ∞) (x : ι → E) :
    lawNorm ν s x ^ s.toReal = ∫⁻ z, ‖∑ i, z i • x i‖ₑ ^ s.toReal ∂Measure.pi fun _ : ι ↦ ν := by
  rw [lawNorm_def, eLpNorm_eq_eLpNorm' hs₀ hs
    (by fun_prop : Continuous fun z : ι → 𝕜 ↦ ∑ i, z i • x i).aestronglyMeasurable,
    lintegral_rpow_eNorm_eq_rpow_eLpNorm' (ENNReal.toReal_pos hs₀ hs)]

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- **Iterated randomization.** For a symmetric coefficient law `ν` and a law `μ` of unimodular
scalars, the `s`-th power of the `ν`-random norm is the `ν`-average of the `s`-th powers of the
`μ`-random norms with frozen coefficients. The identity is informative for `0 < s < ∞`; for
`s = 0` and `s = ∞` both sides are one, since `s.toReal = 0`. -/
theorem lintegral_lawNorm_smul_rpow (hμ : ∀ᵐ a ∂μ, ‖a‖ = 1)
    (hν : TauCeti.SymmetricLaw 𝕜 id ν) (s : ℝ≥0∞) (x : ι → E) :
    ∫⁻ z, lawNorm μ s (z • x) ^ s.toReal ∂Measure.pi (fun _ : ι ↦ ν) =
      lawNorm ν s x ^ s.toReal := by
  rcases eq_or_ne s.toReal 0 with h | h
  · simp [h]
  have hs₀ : s ≠ 0 := fun hs ↦ h (by simp [hs])
  have hs : s ≠ ∞ := fun hs ↦ h (by simp [hs])
  have hF : Measurable fun z : ι → 𝕜 ↦ ‖∑ i, z i • x i‖ₑ ^ s.toReal := by fun_prop
  have hP := hν.measurePreserving_mul_prod_pi (ι := ι) hμ
  simp_rw [rpow_lawNorm_eq_lintegral hs₀ hs, Pi.smul_apply', smul_smul]
  rw [← hP.lintegral_comp hF]
  exact (lintegral_prod_symm' _ (hF.comp hP.measurable)).symm

/-- Each coordinate of the product of copies of `ν` has the `p`-th moment of `ν`. -/
private theorem lintegral_eNorm_eval_rpow {p : ℝ≥0∞} (hp₀ : p ≠ 0) (hp : p ≠ ∞) (i : ι) :
    ∫⁻ z, ‖z i‖ₑ ^ p.toReal ∂Measure.pi (fun _ : ι ↦ ν) = eLpNorm id p ν ^ p.toReal := by
  rw [(measurePreserving_eval (fun _ : ι ↦ ν) i).lintegral_comp (f := fun z : 𝕜 ↦ ‖z‖ₑ ^ p.toReal)
      (by fun_prop), eLpNorm_eq_eLpNorm' hp₀ hp aestronglyMeasurable_id,
    ← lintegral_rpow_eNorm_eq_rpow_eLpNorm' (ENNReal.toReal_pos hp₀ hp)]
  rfl

/-- The `p`-th moment of the finite `ℓᵖ` norm of `(ξ i • x i)`, for independent coordinates `ξ i`
of an arbitrary law `ν`, is the `p`-th moment of `ν` times the `p`-th power of the `ℓᵖ` norm of
`x`. The identity is informative for `0 < p < ∞`; for `p = 0` and `p = ∞` both sides are one,
since `p.toReal = 0`. -/
theorem lintegral_ofReal_norm_toLp_smul_rpow (p : ℝ≥0∞) (x : ι → E) :
    ∫⁻ z, ENNReal.ofReal ‖WithLp.toLp p (z • x)‖ ^ p.toReal ∂Measure.pi (fun _ : ι ↦ ν) =
      eLpNorm id p ν ^ p.toReal * ENNReal.ofReal ‖WithLp.toLp p x‖ ^ p.toReal := by
  rcases eq_or_ne p.toReal 0 with h | h
  · simp [h]
  have hp₀ : p ≠ 0 := fun hp ↦ h (by simp [hp])
  have hp : p ≠ ∞ := fun hp ↦ h (by simp [hp])
  have hp' : 0 < p.toReal := ENNReal.toReal_pos hp₀ hp
  have hsum (y : ι → E) : ENNReal.ofReal ‖WithLp.toLp p y‖ ^ p.toReal =
      ∑ i, ‖y i‖ₑ ^ p.toReal := by
    rw [ENNReal.ofReal_rpow_of_nonneg (PiLp.norm_nonneg' (WithLp.toLp p y)) hp'.le,
      PiLp.norm_rpow_eq_sum hp', ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg (y i)) hp'.le, ofReal_norm]
  simp_rw [hsum, Pi.smul_apply', eNorm_smul, ENNReal.mul_rpow_of_nonneg _ _ hp'.le,
    Finset.mul_sum]
  rw [lintegral_finsetSum _ fun i _ ↦ by fun_prop]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [lintegral_mul_const _ (by fun_prop), lintegral_eNorm_eval_rpow hp₀ hp]

/-- A symmetric coefficient law with infinite first moment gives every nonzero tuple an infinite
random norm at every moment `1 ≤ p < ∞`. -/
private theorem lawNorm_eq_top_of_eLpNorm_one_eq_top (hμ : ∀ᵐ a ∂μ, ‖a‖ = 1)
    (hμs : TauCeti.SymmetricLaw 𝕜 id μ) (hν : TauCeti.SymmetricLaw 𝕜 id ν)
    (h₁ : eLpNorm id 1 ν = ∞) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞) {x : ι → E} {j : ι}
    (hx : x j ≠ 0) : lawNorm ν p x = ∞ := by
  have hp₀ : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp₀ hp'
  have : μ.IsNegInvariant := ⟨by
    simpa [Measure.neg_def, Function.comp_def] using
      (TauCeti.symmetricLaw_iff.1 hμs (-1) (by simp)).map_eq⟩
  have hp_top : eLpNorm id p ν = ∞ := top_unique (h₁ ▸ eLpNorm_le_eLpNorm_of_exponent_le hp)
  rw [← ENNReal.rpow_eq_top_iff_of_pos hpr, ← lintegral_lawNorm_smul_rpow hμ hν p x]
  refine top_unique (le_trans ?_ (lintegral_mono fun z ↦ ENNReal.rpow_le_rpow
    (eNorm_le_lawNorm_of_ae_norm_eq_one hμ hp (z • x) j) hpr.le))
  simp_rw [Pi.smul_apply', eNorm_smul, ENNReal.mul_rpow_of_nonneg _ _ hpr.le]
  rw [lintegral_mul_const _ (by fun_prop), lintegral_eNorm_eval_rpow hp₀ hp', hp_top,
    ENNReal.top_rpow_of_pos hpr,
    ENNReal.top_mul (ENNReal.rpow_pos (eNorm_pos.2 hx) eNorm_ne_top).ne']

/-- Jensen's inequality in the coefficients: replacing the moduli of independent coefficients of
law `ν` by their mean does not increase the `p`-th moment of a frozen sum, for `1 ≤ p < ∞`. -/
private theorem eNorm_sum_mul_integral_smul_rpow_le (hν₁ : MemLp id 1 ν) {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hp' : p ≠ ∞) (u : ι → 𝕜) (x : ι → E) :
    ‖∑ i, (u i * ((∫ z, ‖z‖ ∂ν : ℝ) : 𝕜)) • x i‖ₑ ^ p.toReal ≤
      ∫⁻ z, ‖∑ i, (u i * (‖z i‖ : 𝕜)) • x i‖ₑ ^ p.toReal ∂Measure.pi (fun _ : ι ↦ ν) := by
  have hp₀ : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hw (i : ι) : Integrable (fun z : ι → 𝕜 ↦ ‖z i‖) (Measure.pi fun _ : ι ↦ ν) :=
    (measurePreserving_eval (fun _ : ι ↦ ν) i).integrable_comp_of_integrable
      (memLp_one_iff_integrable.mp hν₁).norm
  have hmarg (i : ι) : ∫ z, ‖z i‖ ∂Measure.pi (fun _ : ι ↦ ν) = ∫ z, ‖z‖ ∂ν := by
    have h := integral_map (μ := Measure.pi fun _ : ι ↦ ν) (φ := fun z : ι → 𝕜 ↦ z i)
      (f := fun z : 𝕜 ↦ ‖z‖) (measurable_pi_apply i).aemeasurable (by fun_prop)
    rwa [(measurePreserving_eval (fun _ : ι ↦ ν) i).map_eq, eq_comm] at h
  have hF : AEStronglyMeasurable (fun z : ι → 𝕜 ↦ ∑ i, (u i * (‖z i‖ : 𝕜)) • x i)
      (Measure.pi fun _ : ι ↦ ν) := (by fun_prop : Continuous _).aestronglyMeasurable
  rw [lintegral_rpow_eNorm_eq_rpow_eLpNorm' (ENNReal.toReal_pos hp₀ hp'),
    ← eLpNorm_eq_eLpNorm' hp₀ hp' hF]
  gcongr
  refine le_trans ?_ ((eLpNorm_one_eq_lintegral_eNorm hF).symm.le.trans
    (eLpNorm_le_eLpNorm_of_exponent_le hp))
  have h := norm_sum_integral_smul_le_integral_norm (𝕜 := 𝕜) hw (fun i ↦ u i • x i)
  simp_rw [hmarg, smul_smul, mul_comm (RCLike.ofReal _)] at h
  rw [← ofReal_norm, ← ofReal_integral_norm_eq_lintegral_eNorm
    (integrable_finsetSum _ fun i _ ↦ ((hw i).ofReal.const_mul (u i)).smul_const (x i))]
  exact ENNReal.ofReal_le_ofReal h

/-- The comparison `eLpNorm_one_mul_lawNorm_le` for a coefficient law with finite first moment:
Jensen's inequality in the frozen coefficients, then iterated randomization. -/
private theorem eLpNorm_one_mul_lawNorm_le_of_memLp (hμ : ∀ᵐ a ∂μ, ‖a‖ = 1)
    (hμs : TauCeti.SymmetricLaw 𝕜 id μ) (hν : TauCeti.SymmetricLaw 𝕜 id ν) (hν₁ : MemLp id 1 ν)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞) (x : ι → E) :
    eLpNorm id 1 ν * lawNorm μ p x ≤ lawNorm ν p x := by
  have hp₀ : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp₀ hp'
  set c : ℝ := ∫ z, ‖z‖ ∂ν
  have hcE : eLpNorm id 1 ν = ‖(c : 𝕜)‖ₑ := by
    rw [eLpNorm_one_eq_lintegral_eNorm aestronglyMeasurable_id,
      ← ofReal_integral_norm_eq_lintegral_eNorm (memLp_one_iff_integrable.mp hν₁),
      ← ofReal_norm, RCLike.norm_ofReal, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    rfl
  have hmeas : Measurable fun w : (ι → 𝕜) × (ι → 𝕜) ↦
      ‖∑ i, (w.1 i * (‖w.2 i‖ : 𝕜)) • x i‖ₑ ^ p.toReal := by fun_prop
  rw [hcE, ← lawNorm_smul, ← ENNReal.rpow_le_rpow_iff hpr,
    ← lintegral_lawNorm_smul_rpow hμ hν p, rpow_lawNorm_eq_lintegral hp₀ hp']
  simp_rw [← lawNorm_ofReal_norm_smul hμs, rpow_lawNorm_eq_lintegral hp₀ hp', Pi.smul_apply,
    smul_smul]
  calc ∫⁻ u, ‖∑ i, (u i * c) • x i‖ₑ ^ p.toReal ∂Measure.pi (fun _ : ι ↦ μ)
      ≤ ∫⁻ u, ∫⁻ z, ‖∑ i, (u i * (‖z i‖ : 𝕜)) • x i‖ₑ ^ p.toReal ∂Measure.pi (fun _ : ι ↦ ν)
          ∂Measure.pi (fun _ : ι ↦ μ) :=
        lintegral_mono fun u ↦ eNorm_sum_mul_integral_smul_rpow_le hν₁ hp hp' u x
    _ = _ := lintegral_lintegral_swap hmeas.aemeasurable

/-- **Comparison with the first absolute moment.** For symmetric laws `μ` of unimodular scalars
and `ν`, `‖ξ‖₁ Hₚ^μ(x) ≤ Hₚ^ν(x)` for `1 ≤ p < ∞`. When `ν` has infinite first moment and
`x ≠ 0`, both sides are infinite. -/
theorem eLpNorm_one_mul_lawNorm_le (hμ : ∀ᵐ a ∂μ, ‖a‖ = 1) (hμs : TauCeti.SymmetricLaw 𝕜 id μ)
    (hν : TauCeti.SymmetricLaw 𝕜 id ν) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞) (x : ι → E) :
    eLpNorm id 1 ν * lawNorm μ p x ≤ lawNorm ν p x := by
  by_cases h₁ : eLpNorm id 1 ν = ∞
  · by_cases hx : x = 0
    · simp [hx]
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
    rw [lawNorm_eq_top_of_eLpNorm_one_eq_top hμ hμs hν h₁ hp hp' hj]
    exact le_top
  exact eLpNorm_one_mul_lawNorm_le_of_memLp hμ hμs hν
    ((memLp_iff_eLpNorm_of_ne_zero one_ne_zero).2 (lt_top_iff_ne_top.2 h₁)) hp hp' x

end MeasureTheory.Measure

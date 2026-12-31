/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Moments.Determinacy
import TauCeti.MeasureTheory.Function.Lp.PolynomialDense
import TauCeti.MeasureTheory.Function.WeightL2Isometry
import TauCeti.MeasureTheory.Measure.ResolventTransform.Inversion
import TauCeti.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.Topology.Instances.ENNReal

/-!
# Density of polynomials and moment determinacy

A theorem of M. Riesz relates the uniqueness in the Hamburger moment problem to polynomial
approximation: a measure `μ` on `ℝ` with finite moments is moment-determinate if and only if the
polynomials are dense in `L²((1 + x²) μ)`. This file defines the density of the polynomials in
`L²(μ)`, verifies it for finite measures on compact intervals (the approximation theorem of
Weierstrass) and proves that density in `L²((1 + x²) μ)` implies determinacy.

The proof compares resolvent transforms. Two measures with the same moments give the same `L²` norm
to every polynomial. If polynomials `qₙ` converge to `(x - z)⁻¹` in `L²((1 + x²) μ)`, where `z` is
not real, then the polynomials `1 - (x - z) qₙ` converge to `0` in `L²(μ)`, hence in `L²(ν)` for
every measure `ν` with the moments of `μ`. So the common integrals of `qₙ` converge to the resolvent
transform at `z` of both measures, and a finite measure on `ℝ` is determined by its resolvent
transform.

## Main definitions

* `MeasureTheory.Measure.PolynomialsDense`: every function in `L²(μ)` is an `L²(μ)` limit of
  polynomials with complex coefficients.

## Main results

* `MeasureTheory.Measure.polynomialsDense_iff_exists_tendsto`: density in terms of sequences of
  polynomials.
* `MeasureTheory.Measure.polynomialsDense_of_ae_mem_Icc`: the polynomials are dense in `L²(μ)` for a
  finite measure `μ` that is concentrated on a compact interval.
* `MeasureTheory.Measure.IsMomentDeterminate.of_polynomialsDense`: a measure with finite moments is
  moment-determinate if the polynomials are dense in `L²((1 + x²) μ)`.

## References

* K. Schmüdgen, *The Moment Problem*, Graduate Texts in Mathematics 277, Springer, Cham, 2017,
  Corollary 6.11, p. 127. The proof here is different: it uses the resolvent transform in place of
  self-adjoint extensions.
-/

public section

open Filter MeasureTheory Polynomial Topology
open scoped ENNReal

namespace MeasureTheory.Measure

/-- The polynomials are dense in `L²(μ)`: every `f ∈ L²(μ)` is within any `ε > 0` of a polynomial
with complex coefficients. The polynomials are not assumed to be in `L²(μ)`. -/
def PolynomialsDense (μ : Measure ℝ) : Prop :=
  ∀ f : ℝ → ℂ, MemLp f 2 μ → ∀ ε : ℝ≥0∞, 0 < ε →
    ∃ p : ℂ[X], eLpNorm (fun x ↦ f x - p.eval (x : ℂ)) 2 μ < ε

/-- Density of the polynomials in `L²(μ)`, unfolded. -/
theorem polynomialsDense_iff {μ : Measure ℝ} : μ.PolynomialsDense ↔
    ∀ f : ℝ → ℂ, MemLp f 2 μ → ∀ ε : ℝ≥0∞, 0 < ε →
      ∃ p : ℂ[X], eLpNorm (fun x ↦ f x - p.eval (x : ℂ)) 2 μ < ε :=
  Iff.rfl

/-- The polynomials are dense in `L²(μ)` if and only if every function in `L²(μ)` is the `L²(μ)`
limit of a sequence of polynomials. -/
theorem polynomialsDense_iff_exists_tendsto {μ : Measure ℝ} : μ.PolynomialsDense ↔
    ∀ f : ℝ → ℂ, MemLp f 2 μ → ∃ p : ℕ → ℂ[X],
      Tendsto (fun n ↦ eLpNorm (fun x ↦ f x - (p n).eval (x : ℂ)) 2 μ) atTop (𝓝 0) := by
  rw [polynomialsDense_iff]
  refine forall₂_congr fun f _ ↦ ⟨fun h ↦ ?_, fun ⟨p, hp⟩ ε hε ↦ ?_⟩
  · choose p hp using fun n : ℕ ↦ h (n + 1 : ℝ≥0∞)⁻¹ (by simp [ENNReal.add_eq_top])
    refine ⟨p, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun _ ↦ zero_le) fun n ↦ (hp n).le⟩
    exact ENNReal.tendsto_inv_natCast_add_nhds_zero 1
  · exact (hp.eventually_lt_const hε).exists.imp' p fun _ ↦ id

/-- The polynomials are dense in `L²(μ)` for every finite measure `μ` on `ℝ` that is concentrated
on a compact interval. -/
theorem polynomialsDense_of_ae_mem_Icc {μ : Measure ℝ} [IsFiniteMeasure μ] {a b : ℝ}
    (hμ : ∀ᵐ x ∂μ, x ∈ Set.Icc a b) : μ.PolynomialsDense := by
  refine polynomialsDense_iff.2 fun f hf ε hε ↦ ?_
  have hr : μ.restrict (Set.Icc a b) = μ := restrict_eq_self_of_ae_mem hμ
  obtain ⟨η, hη, hadd⟩ := exists_Lp_half ℂ μ 2 hε.ne'
  -- Approximate the real and the imaginary part by real polynomials.
  obtain ⟨p, hp⟩ := MemLp.exists_polynomial_eLpNorm_sub_lt (μ := μ) (a := a) (b := b)
    ENNReal.ofNat_ne_top (hr.symm ▸ hf.re) hη.ne'
  obtain ⟨q, hq⟩ := MemLp.exists_polynomial_eLpNorm_sub_lt (μ := μ) (a := a) (b := b)
    ENNReal.ofNat_ne_top (hr.symm ▸ hf.im) hη.ne'
  rw [hr] at hp hq
  refine ⟨p.map (algebraMap ℝ ℂ) + C Complex.I * q.map (algebraMap ℝ ℂ), ?_⟩
  have hpm : AEStronglyMeasurable (fun x ↦ RCLike.re (f x) - p.eval x) μ :=
    hf.re.aestronglyMeasurable.sub (by fun_prop)
  have hqm : AEStronglyMeasurable (fun x ↦ RCLike.im (f x) - q.eval x) μ :=
    hf.im.aestronglyMeasurable.sub (by fun_prop)
  have hev (r : ℝ[X]) (x : ℝ) : (r.map (algebraMap ℝ ℂ)).eval (x : ℂ) = (r.eval x : ℝ) := by
    rw [← Complex.coe_algebraMap, eval_map, eval₂_at_apply]
  have h := hadd (fun x ↦ ((RCLike.re (f x) - p.eval x : ℝ) : ℂ))
    (fun x ↦ Complex.I * ((RCLike.im (f x) - q.eval x : ℝ) : ℂ))
    ((eLpNorm_congr_norm_ae (Complex.continuous_ofReal.comp_aestronglyMeasurable hpm) hpm
      (.of_forall fun x ↦ Complex.norm_real _)).trans_le hp.le)
    ((eLpNorm_congr_norm_ae
      ((Complex.continuous_ofReal.comp_aestronglyMeasurable hqm).const_mul _) hqm
      (.of_forall fun x ↦ by
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real])).trans_le hq.le)
  refine (congrArg (eLpNorm · 2 μ) (funext fun x ↦ ?_)).trans_lt h
  simp only [Pi.add_apply, eval_add, eval_mul, eval_C, hev]
  apply Complex.ext <;> simp
end MeasureTheory.Measure

namespace TauCeti

/-- For a nonreal `z` and any measure `μ`, the `L²(μ)` norm of `1 - (x - z) q` is at most
`(1 + |z|²)^(1/2)` times the `L²((1 + x²) μ)` norm of `(x - z)⁻¹ - q`. -/
private theorem eLpNorm_one_sub_sub_mul_eval_le (μ : Measure ℝ) {z : ℂ} (hz : z.im ≠ 0)
    (q : ℂ[X]) :
    eLpNorm (fun x : ℝ ↦ 1 - ((x : ℂ) - z) * q.eval (x : ℂ)) 2 μ ≤
      ENNReal.ofReal √(1 + ‖z‖ ^ 2) * eLpNorm (fun x : ℝ ↦ resolvent z x - q.eval (x : ℂ)) 2
        (μ.withDensity fun x ↦ ENNReal.ofReal (1 + x ^ 2)) := by
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ resolvent z x - q.eval (x : ℂ)) μ :=
    ((Complex.continuous_resolvent_real hz).sub (by fun_prop)).aestronglyMeasurable
  rw [← eLpNorm_sqrt_smul_eq_eLpNorm_withDensity μ _ (by fun_prop) hmeas]
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (by fun_prop) (.of_forall fun x ↦ ?_) 2
  have hxz : ‖(x : ℂ) - z‖ ≤ √(1 + ‖z‖ ^ 2) * √(1 + x ^ 2) := by
    rw [← Real.sqrt_mul (by positivity)]
    refine Real.le_sqrt_of_sq_le ?_
    grw [norm_sub_le, Complex.norm_real, Real.norm_eq_abs]
    nlinarith [sq_nonneg (|x| * ‖z‖ - 1), sq_abs x]
  rw [Complex.one_sub_sub_mul_eq_mul_resolvent_real_sub (Complex.mem_resolventSet_real hz x),
    norm_mul, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), ← mul_assoc]
  gcongr

end TauCeti

namespace MeasureTheory.Measure

open TauCeti

/-- **M. Riesz's criterion, one direction.** If a measure `μ` on `ℝ` has finite moments and the
polynomials are dense in `L²((1 + x²) μ)`, then `μ` is determined by its moments. -/
theorem IsMomentDeterminate.of_polynomialsDense {μ : Measure ℝ}
    (hμ : ∀ n : ℕ, Integrable (fun x : ℝ ↦ x ^ n) μ)
    (h : (μ.withDensity fun x ↦ ENNReal.ofReal (1 + x ^ 2)).PolynomialsDense) :
    μ.IsMomentDeterminate := by
  refine isMomentDeterminate_iff.2 ⟨hμ, fun ν hν hmom ↦ ?_⟩
  have : IsFiniteMeasure μ := by simpa [integrable_const_iff] using hμ 0
  have : IsFiniteMeasure ν := by simpa [integrable_const_iff] using hν 0
  have hw : Integrable (fun x : ℝ ↦ 1 + x ^ 2) μ := (integrable_const 1).add (hμ 2)
  have := isFiniteMeasure_withDensity_ofReal hw.hasFiniteIntegral
  refine ext_of_resolventTransform fun z hz ↦ ?_
  -- If `q n → (x - z)⁻¹` in the weighted space, then the residuals `P n` tend to `0` in `L²(μ)`.
  obtain ⟨q, hq⟩ := polynomialsDense_iff_exists_tendsto.1 h _ (memLp_resolvent_real _ hz.ne' 2)
  let P (n : ℕ) (x : ℝ) : ℂ := 1 - ((x : ℂ) - z) * (q n).eval (x : ℂ)
  have hP : Tendsto (fun n ↦ eLpNorm (P n) 2 μ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using ENNReal.Tendsto.const_mul hq (.inr ENNReal.ofReal_ne_top))
      (fun _ ↦ zero_le) fun n ↦ eLpNorm_one_sub_sub_mul_eval_le μ hz.ne' (q n)
  -- So they tend to `0` in `L¹(ρ)` for every finite measure `ρ` with the moments of `μ`, and the
  -- integrals of `q n` tend to the resolvent transform of `ρ` at `z`.
  have hlim (ρ : Measure ℝ) [IsFiniteMeasure ρ]
      (hρ : ∀ n : ℕ, Integrable (fun x : ℝ ↦ x ^ n) ρ)
      (hρμ : ∀ n : ℕ, ∫ x, x ^ n ∂ρ = ∫ x, x ^ n ∂μ) :
      Tendsto (fun n ↦ ∫ x : ℝ, (q n).eval (x : ℂ) ∂μ) atTop (𝓝 (resolventTransform ρ z)) := by
    have hPρ (n : ℕ) : eLpNorm (P n) 2 ρ = eLpNorm (P n) 2 μ := by
      have h := eLpNorm_two_eval_eq_of_forall_integral_pow_eq (q := 1 - (X - C z) * q n)
        (fun k _ ↦ hμ k) (fun k _ ↦ hρ k) fun k _ ↦ hρμ k
      simp only [eval_sub, eval_one, eval_mul, eval_X, eval_C] at h
      exact h
    have hI (n : ℕ) : ∫ x : ℝ, (q n).eval (x : ℂ) ∂ρ = ∫ x : ℝ, (q n).eval (x : ℂ) ∂μ :=
      integral_eval_eq_of_forall_integral_pow_eq (fun k _ ↦ hμ k) (fun k _ ↦ hρ k) fun k _ ↦ hρμ k
    have h1 : Tendsto (fun n ↦ eLpNorm (P n) 1 ρ) atTop (𝓝 0) :=
      MeasureTheory.tendsto_eLpNorm_zero_of_exponent_le one_le_two
        (hP.congr fun n ↦ (hPρ n).symm)
    simp only [← hI, resolventTransform_apply]
    refine tendsto_integral_of_L1' _ (.of_forall fun n ↦ integrable_eval_of_forall_integrable_pow
      (g := fun x : ℝ ↦ (x : ℂ)) (fun k ↦ by simpa using (hρ k).ofReal (𝕜 := ℂ)) (q n)) ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h := fun n ↦ ENNReal.ofReal |z.im|⁻¹ * eLpNorm (P n) 1 ρ)
      (by simpa using ENNReal.Tendsto.const_mul h1 (.inr ENNReal.ofReal_ne_top))
      (fun _ ↦ zero_le) fun n ↦ ?_
    rw [eLpNorm_sub_comm]
    exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      ((Complex.continuous_resolvent_real hz.ne').sub (by fun_prop)).aestronglyMeasurable
      (.of_forall fun x ↦ Complex.norm_resolvent_real_sub_le hz.ne' x _) 1
  exact tendsto_nhds_unique (hlim ν hν hmom) (hlim μ hμ fun _ ↦ rfl)

end MeasureTheory.Measure

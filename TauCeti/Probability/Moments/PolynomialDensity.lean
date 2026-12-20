/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Moments.Determinacy
import TauCeti.MeasureTheory.Function.PolynomialMemLp
import TauCeti.MeasureTheory.Function.WeightL2Isometry
import TauCeti.MeasureTheory.Measure.ResolventTransform.Inversion

/-!
# Density of polynomials and moment determinacy

A theorem of M. Riesz relates the uniqueness in the Hamburger moment problem to polynomial
approximation: a measure `μ` on `ℝ` with finite moments is moment-determinate if and only if the
polynomials are dense in `L²((1 + x²) μ)`. This file defines the density of the polynomials in
`L²(μ)` and proves that density in `L²((1 + x²) μ)` implies determinacy.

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
* `TauCeti.integral_eval_eq_of_forall_integral_pow_eq`,
  `TauCeti.eLpNorm_two_eval_eq_of_forall_integral_pow_eq`: measures with the same finite moments
  agree on the integrals and on the `L²` norms of polynomials.
* `MeasureTheory.Measure.IsMomentDeterminate.of_polynomialsDense`: a measure with finite moments is
  moment-determinate if the polynomials are dense in `L²((1 + x²) μ)`.

## References

* K. Schmüdgen, *The Moment Problem*, Graduate Texts in Mathematics 277, Springer, Cham, 2017,
  Corollary 6.11, p. 127. The proof here is different: it uses the resolvent transform in place of
  self-adjoint extensions.
-/

public section

open Filter MeasureTheory Polynomial Topology
open scoped ComplexConjugate ENNReal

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
    exact_mod_cast (tendsto_add_atTop_iff_nat 1).2 ENNReal.tendsto_inv_nat_nhds_zero
  · exact (hp.eventually_lt_const hε).exists.imp' p fun _ ↦ id

end MeasureTheory.Measure

namespace TauCeti

variable {μ ν : Measure ℝ}

section Moments

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Measures on `ℝ` with the same finite moments agree on the integrals of polynomials. -/
theorem integral_eval_eq_of_forall_integral_pow_eq
    (hμ : ∀ n : ℕ, Integrable (fun x : ℝ ↦ x ^ n) μ)
    (hν : ∀ n : ℕ, Integrable (fun x : ℝ ↦ x ^ n) ν)
    (h : ∀ n : ℕ, ∫ x, x ^ n ∂ν = ∫ x, x ^ n ∂μ) (q : 𝕜[X]) :
    ∫ x : ℝ, q.eval (x : 𝕜) ∂ν = ∫ x : ℝ, q.eval (x : 𝕜) ∂μ := by
  rw [integral_eval_eq_sum_support (g := fun x : ℝ ↦ (x : 𝕜))
      fun n _ ↦ by simpa using (hν n).ofReal (𝕜 := 𝕜),
    integral_eval_eq_sum_support (g := fun x : ℝ ↦ (x : 𝕜))
      fun n _ ↦ by simpa using (hμ n).ofReal (𝕜 := 𝕜)]
  simp only [← RCLike.ofReal_pow, integral_ofReal, h]

/-- Measures on `ℝ` with the same finite moments agree on the `L²` norms of polynomials. -/
theorem eLpNorm_two_eval_eq_of_forall_integral_pow_eq
    (hμ : ∀ n : ℕ, Integrable (fun x : ℝ ↦ x ^ n) μ)
    (hν : ∀ n : ℕ, Integrable (fun x : ℝ ↦ x ^ n) ν)
    (h : ∀ n : ℕ, ∫ x, x ^ n ∂ν = ∫ x, x ^ n ∂μ) (q : 𝕜[X]) :
    eLpNorm (fun x : ℝ ↦ q.eval (x : 𝕜)) 2 ν = eLpNorm (fun x : ℝ ↦ q.eval (x : 𝕜)) 2 μ := by
  have hL {ρ : Measure ℝ} (hρ : ∀ n : ℕ, Integrable (fun x : ℝ ↦ x ^ n) ρ) :
      MemLp (fun x : ℝ ↦ q.eval (x : 𝕜)) 2 ρ :=
    memLp_eval_of_forall_integrable_pow (g := fun x : ℝ ↦ (x : 𝕜)) (fun x _ _ ↦ norm_pow x _)
      ENNReal.ofNat_ne_top (fun n ↦ by simpa using (hρ n).ofReal (𝕜 := 𝕜)) q
  -- On the real line, `‖q‖²` is the product of `q` and the polynomial with conjugate coefficients.
  have hsq (x : ℝ) : ((‖q.eval (x : 𝕜)‖ ^ 2 : ℝ) : 𝕜) =
      (q.map (starRingEnd 𝕜) * q).eval (x : 𝕜) := by
    have hconj : (q.map (starRingEnd 𝕜)).eval (x : 𝕜) = conj (q.eval (x : 𝕜)) := by
      rw [eval_map, ← eval₂_hom, RCLike.conj_ofReal]
    rw [eval_mul, hconj, RCLike.conj_mul, RCLike.ofReal_pow]
  have hint : ∫ x : ℝ, ‖q.eval (x : 𝕜)‖ ^ 2 ∂ν = ∫ x : ℝ, ‖q.eval (x : 𝕜)‖ ^ 2 ∂μ := by
    refine RCLike.ofReal_injective (K := 𝕜) ?_
    simp only [← integral_ofReal, hsq]
    exact integral_eval_eq_of_forall_integral_pow_eq hμ hν h _
  rw [(hL hν).eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
    (hL hμ).eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat, hint]

end Moments

/-- The value at `w` of the polynomial `1 - (X - z) q`. -/
private theorem eval_one_sub_X_sub_C_mul (z w : ℂ) (q : ℂ[X]) :
    (1 - (X - C z) * q).eval w = 1 - (w - z) * q.eval w := by
  simp

/-- For a nonreal `z`, the residual `1 - (x - z) w` is `x - z` times the error `(x - z)⁻¹ - w`. -/
private theorem one_sub_sub_mul_eq {z : ℂ} (hz : z.im ≠ 0) (x : ℝ) (w : ℂ) :
    1 - ((x : ℂ) - z) * w = ((x : ℂ) - z) * (resolvent z x - w) := by
  have hx : (x : ℂ) - z ≠ 0 := fun h ↦ hz (by simpa using congrArg Complex.im h)
  rw [Complex.resolvent_real_eq_inv, mul_sub, mul_inv_cancel₀ hx]

/-- For a nonreal `z` and any measure `μ`, the distance from `∫ (x - z)⁻¹ dμ(x)` to `∫ q dμ` is at
most `|Im z|⁻¹` times the `L¹(μ)` norm of `1 - (x - z) q`. -/
private theorem edist_resolventTransform_integral_eval_le (μ : Measure ℝ) {z : ℂ}
    (hz : z.im ≠ 0) (q : ℂ[X]) :
    edist (resolventTransform μ z) (∫ x : ℝ, q.eval (x : ℂ) ∂μ) ≤
      ENNReal.ofReal |z.im|⁻¹ *
        eLpNorm (fun x : ℝ ↦ 1 - ((x : ℂ) - z) * q.eval (x : ℂ)) 1 μ := by
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ resolvent z x - q.eval (x : ℂ)) μ :=
    ((Complex.continuous_resolvent_real hz).sub (by fun_prop)).aestronglyMeasurable
  have hle : eLpNorm (fun x : ℝ ↦ resolvent z x - q.eval (x : ℂ)) 1 μ ≤
      ENNReal.ofReal |z.im|⁻¹ * eLpNorm (fun x : ℝ ↦ 1 - ((x : ℂ) - z) * q.eval (x : ℂ)) 1 μ := by
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul hmeas (.of_forall fun x ↦ ?_) 1
    rw [one_sub_sub_mul_eq hz, norm_mul, le_inv_mul_iff₀ (abs_pos.2 hz)]
    gcongr
    simpa using Complex.abs_im_le_norm ((x : ℂ) - z)
  refine le_trans ?_ hle
  by_cases hd : Integrable (fun x : ℝ ↦ resolvent z x - q.eval (x : ℂ)) μ
  · rw [resolventTransform_apply, eLpNorm_one_eq_lintegral_eNorm hmeas]
    by_cases hres : Integrable (resolvent (R := ℝ) z) μ
    · have hq : Integrable (fun x : ℝ ↦ q.eval (x : ℂ)) μ := 
        (hres.sub hd).congr (.of_forall fun x ↦ by simp)
      rw [eDist_eq_eNorm_sub, ← integral_sub hres hq]
      exact eNorm_integral_le_lintegral_eNorm _
    · -- Neither function is integrable, and both integrals are `0`.
      have hq : ¬ Integrable (fun x : ℝ ↦ q.eval (x : ℂ)) μ := fun hq ↦
        hres ((hd.add hq).congr (.of_forall fun x ↦ by simp))
      rw [integral_undef hres, integral_undef hq, edist_self]
      exact zero_le
  · have htop : eLpNorm (fun x : ℝ ↦ resolvent z x - q.eval (x : ℂ)) 1 μ = ∞ := by
      rwa [← memLp_one_iff_integrable, memLp_iff_eLpNorm_of_ne_zero one_ne_zero, not_lt,
        top_le_iff] at hd
    exact htop ▸ le_top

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
  rw [one_sub_sub_mul_eq hz, norm_mul, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    ← mul_assoc]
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
  -- So they tend to `0` in `L¹(ρ)` for every finite measure `ρ` with the moments of `μ`.
  have hlim (ρ : Measure ℝ) [IsFiniteMeasure ρ]
      (hρ : ∀ n : ℕ, Integrable (fun x : ℝ ↦ x ^ n) ρ)
      (hρμ : ∀ n : ℕ, ∫ x, x ^ n ∂ρ = ∫ x, x ^ n ∂μ) :
      Tendsto (fun n ↦ ∫ x : ℝ, (q n).eval (x : ℂ) ∂μ) atTop (𝓝 (resolventTransform ρ z)) := by
    have hPρ (n : ℕ) : eLpNorm (P n) 2 ρ = eLpNorm (P n) 2 μ := by
      simp only [P, ← eval_one_sub_X_sub_C_mul]
      exact eLpNorm_two_eval_eq_of_forall_integral_pow_eq hμ hρ hρμ _
    have hI (n : ℕ) : ∫ x : ℝ, (q n).eval (x : ℂ) ∂ρ = ∫ x : ℝ, (q n).eval (x : ℂ) ∂μ :=
      integral_eval_eq_of_forall_integral_pow_eq hμ hρ hρμ (q n)
    rw [tendsto_iff_edist_tendsto_0]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h := fun n ↦ ENNReal.ofReal |z.im|⁻¹ * (eLpNorm (P n) 2 μ *
        ρ Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal))) ?_ (fun _ ↦ zero_le)
      fun n ↦ ?_
    · have hU : ρ Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) ≠ ∞ := by
        norm_num
      simpa using ENNReal.Tendsto.const_mul (ENNReal.Tendsto.mul_const hP (.inr hU))
        (.inr ENNReal.ofReal_ne_top)
    · beta_reduce
      rw [edist_comm, ← hI, ← hPρ]
      grw [edist_resolventTransform_integral_eval_le ρ hz.ne' (q n)]
      gcongr
      exact eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos one_le_two one_pos
  exact tendsto_nhds_unique (hlim ν hν hmom) (hlim μ hμ fun _ ↦ rfl)

end MeasureTheory.Measure

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.DiscCharge.NewtonVariance
public import TauCeti.Analysis.PDE.Vortex.Flux.Variance
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Polynomial.AtInfinity
import TauCeti.Analysis.Polynomial.PrescribedPowerSums
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Dilated plane vortices as model slices

Let `x` be a smooth framed degree-`m` plane vortex with zero divisor `D`, and write
`u = 1 - |α|²` for its modulus defect. Its normalized flux density `u / 16π` has mass `m`, and
dilated by `ε > 0` it is the density

`g_ε(W) = u(W / ε) / (8 ε²)`  (`TauCeti.SeibergWitten.vortexSliceDensity`)

for the normalized slice `g_ε dλ / 2π` on a closed disc `B_R`, the form in which slices of the
curvature current are compared with each other
(`TauCeti.SeibergWitten.posSliceMeasure`, `TauCeti.SeibergWitten.negSliceMeasure`). In Taubes's
analysis of Seiberg–Witten solutions near a pseudoholomorphic curve these are the model slices:
`ε` is the ratio of the vortex scale to the size of the zero set in the normal direction, and the
zeros `ε D` lie in a disc of fixed radius `R₀ < R`.

This file proves that, cut off to the disc `B_R`, the dilated vortex is a model slice with the
properties that the stability of the Newton variance
(`TauCeti.SeibergWitten.exists_integral_norm_eval_newtonPolynomial_sq_posSliceMeasure_le`) asks of
a model. The density is nonnegative, so the negative slice measure vanishes
(`TauCeti.SeibergWitten.negSliceMeasure_vortexSliceDensity`), and its total variation is at most
`m` (`TauCeti.SeibergWitten.inv_two_pi_mul_setIntegral_abs_vortexSliceDensity_le`). Integrals
against the slice are integrals against the undilated flux density, restricted to the points `w`
with `ε w ∈ B_R` (`TauCeti.SeibergWitten.integral_posSliceMeasure_vortexSliceDensity`).

**The Newton variance.** The moments of the whole dilated flux density are the power sums of `ε D`,
so its Newton polynomial is `∏_{a ∈ D} (W - ε a)`, of variance `O(ε²)`
(`TauCeti.Vortex.exists_integral_norm_prod_sq_mul_one_sub_normSq_le`). The moments of the slice
differ from these by the tails outside `B_R`. A point `w` with `|ε w| > R` lies at distance at least
`(1 - R₀ / R) |w|` from every zero, so the modulus defect there is at most
`K exp (-(1 - R₀ / R) |w| / 4)` uniformly over the vortices
(`TauCeti.Vortex.exists_one_sub_normSq_le_mul_exp_of_forall_le_norm_sub`), and since `|w| > R / ε`
the tails of the moments of order at most `m` are `O(exp (-c / ε)) = O(ε)`. The Newton coefficients
are Lipschitz in the moments, so the Newton polynomial of the slice is within `O(ε)` of
`∏ (W - ε a)` on the disc, and the Newton variance of the slice is at most `C ε²`, with `C`
depending only on `m`, `R₀` and `R`
(`exists_integral_norm_eval_newtonPolynomial_sq_posSliceMeasure_vortexSliceDensity_le`).
Collisions and every separation scale of the zeros are included.

Consequently the compact moment lemma applies to every slice of mass `m` and small negative mass
that is close in `L¹` to a dilated vortex at a small scale `ε`: it is close to the counting measure
of the roots of the Newton polynomial of its own moments
(`exists_forall_abs_setIntegral_mul_sub_sum_roots_le_of_integral_abs_sub_vortexSliceDensity_le`).

## Main results

* `TauCeti.SeibergWitten.vortexSliceDensity`: the flux density of a plane vortex dilated by `ε`.
* `TauCeti.SeibergWitten.integral_posSliceMeasure_vortexSliceDensity`: integrals against its
  slice on `B_R` as integrals against the undilated flux density.
* `exists_integral_norm_eval_newtonPolynomial_sq_posSliceMeasure_vortexSliceDensity_le`:
  its slice has Newton variance at most `C ε²`.
* `exists_forall_abs_setIntegral_mul_sub_sum_roots_le_of_integral_abs_sub_vortexSliceDensity_le`:
  the compact moment lemma for slices `L¹`-close to dilated vortices.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918.
* C. H. Taubes, *Gr ⇒ SW: from pseudo-holomorphic curves to Seiberg–Witten solutions*,
  J. Differential Geom. 51 (1999), 203–334.
-/

public section

noncomputable section

open MeasureTheory Filter Topology Metric Set Polynomial Real Module
open scoped ContDiff

namespace TauCeti.SeibergWitten

variable {x : ℂ → EuclideanSpace ℝ (Fin 4)} {ε R : ℝ}

/-! ### The dilated flux density -/

/-- The flux density of the plane-vortex field `x` dilated by `ε`, as a slice density:
`g_ε(W) = (1 - |α(W / ε)|²) / (8 ε²)`. The normalized slice `g_ε dλ / 2π` is the image of the
normalized flux density `(1 - |α|²) / 16π dw` under `w ↦ ε w`. -/
def vortexSliceDensity (x : ℂ → EuclideanSpace ℝ (Fin 4)) (ε : ℝ) (W : ℂ) : ℝ :=
  (1 - 4 * (x ((ε : ℂ)⁻¹ * W) 2 ^ 2 + x ((ε : ℂ)⁻¹ * W) 3 ^ 2)) / (8 * ε ^ 2)

theorem vortexSliceDensity_def (x : ℂ → EuclideanSpace ℝ (Fin 4)) (ε : ℝ) (W : ℂ) :
    vortexSliceDensity x ε W =
      (1 - 4 * (x ((ε : ℂ)⁻¹ * W) 2 ^ 2 + x ((ε : ℂ)⁻¹ * W) 3 ^ 2)) / (8 * ε ^ 2) :=
  (rfl)

/-- At the dilated point `ε w`, the density is the modulus defect at `w` divided by `8 ε²`. -/
theorem vortexSliceDensity_mul (hε : ε ≠ 0) (w : ℂ) :
    vortexSliceDensity x ε ((ε : ℂ) * w) = (1 - 4 * (x w 2 ^ 2 + x w 3 ^ 2)) / (8 * ε ^ 2) := by
  rw [vortexSliceDensity_def, inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.2 hε)]

theorem continuous_vortexSliceDensity (hx : Continuous x) (ε : ℝ) :
    Continuous (vortexSliceDensity x ε) := by
  have hxi (i : Fin 4) : Continuous fun W : ℂ ↦ x ((ε : ℂ)⁻¹ * W) i :=
    (PiLp.continuous_apply 2 _ i).comp (hx.comp (continuous_const.mul continuous_id))
  have := hxi 2
  have := hxi 3
  unfold vortexSliceDensity
  fun_prop

/-- The dilated flux density of a vortex with the degree-`m` end framing is nonnegative, since
`|α| ≤ 1`. -/
theorem vortexSliceDensity_nonneg (hx : ContDiff ℝ 2 x) (hsol : ∀ z, Vortex.equation x z = 0)
    {m : ℕ} (hframe : Tendsto (fun z ↦ Vortex.sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹)
      (cocompact ℂ) (𝓝 1)) (ε : ℝ) (W : ℂ) :
    0 ≤ vortexSliceDensity x ε W :=
  div_nonneg (sub_nonneg.2
    (Vortex.normSq_le_one_of_tendsto_sectionValue_mul_inv_pow hx hsol hframe _)) (by positivity)

/-- The dilated flux density of a continuous field is integrable on every closed disc. -/
theorem integrableOn_vortexSliceDensity (hx : Continuous x) (ε R : ℝ) :
    IntegrableOn (vortexSliceDensity x ε) (closedBall 0 R) :=
  (continuous_vortexSliceDensity hx ε).continuousOn.integrableOn_compact (isCompact_closedBall _ _)

/-- The negative slice measure of the dilated flux density of a framed vortex vanishes. -/
theorem negSliceMeasure_vortexSliceDensity (hx : ContDiff ℝ 2 x)
    (hsol : ∀ z, Vortex.equation x z = 0) {m : ℕ}
    (hframe : Tendsto (fun z ↦ Vortex.sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹)
      (cocompact ℂ) (𝓝 1)) (ε R : ℝ) :
    negSliceMeasure (vortexSliceDensity x ε) R = 0 := by
  have h (W : ℂ) : (vortexSliceDensity x ε W)⁻ = 0 :=
    negPart_eq_zero.2 (vortexSliceDensity_nonneg hx hsol hframe ε W)
  simp [negSliceMeasure_def, h]

/-! ### Integrals against the dilated slice -/

/-- **Integrals against the dilated slice.** For `ε > 0`, integrating `h` against the positive
slice measure of the dilated flux density on the closed disc of radius `R` is integrating
`h(ε w)`, cut off to `ε w ∈ B_R`, against the undilated flux density `(1 - |α(w)|²) / 16π dw`. -/
theorem integral_posSliceMeasure_vortexSliceDensity {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (hx : ContDiff ℝ 2 x) (hsol : ∀ z, Vortex.equation x z = 0) {m : ℕ}
    (hframe : Tendsto (fun z ↦ Vortex.sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹)
      (cocompact ℂ) (𝓝 1)) (hε : 0 < ε) (R : ℝ) (h : ℂ → E) :
    ∫ W, h W ∂posSliceMeasure (vortexSliceDensity x ε) R =
      ∫ w, ((1 - 4 * (x w 2 ^ 2 + x w 3 ^ 2)) / (16 * π)) •
        (closedBall 0 R).indicator h ((ε : ℂ) * w) := by
  -- Change variables `W = ε w`; the Jacobian of `w ↦ ε w` on `ℂ` is `ε²`.
  have hcov := Measure.integral_comp_smul_of_nonneg (volume : Measure ℂ)
    ((closedBall 0 R).indicator fun W ↦ ((vortexSliceDensity x ε W)⁺ / (2 * π)) • h W) ε
    (hR := hε.le)
  simp only [Complex.real_smul, Complex.finrank_real_complex] at hcov
  rw [integral_posSliceMeasure (integrableOn_vortexSliceDensity hx.continuous ε R).aemeasurable,
    ← integral_indicator measurableSet_closedBall, ← one_smul ℝ (∫ _, _ ∂_),
    ← mul_inv_cancel₀ (pow_ne_zero 2 hε.ne'), mul_smul, ← hcov, ← integral_smul]
  congr 1 with w
  rw [indicator_smul_apply, posPart_eq_self.2 (vortexSliceDensity_nonneg hx hsol hframe ε _),
    vortexSliceDensity_mul hε.ne', smul_smul]
  congr 1
  field_simp
  ring

/-- **The total variation of the dilated slice.** The normalized slice of the dilated flux density
of a smooth framed degree-`m` vortex on any closed disc has total variation at most `m`. -/
theorem inv_two_pi_mul_setIntegral_abs_vortexSliceDensity_le (hx : ContDiff ℝ ∞ x)
    (hsol : ∀ z, Vortex.equation x z = 0) {m : ℕ}
    (hframe : Tendsto (fun z ↦ Vortex.sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹)
      (cocompact ℂ) (𝓝 1)) {D : Multiset ℂ}
    (hD : IsZeroMultiplicity (Vortex.sectionValue x) (fun z ↦ D.count z)) (hε : 0 < ε)
    (R : ℝ) :
    (2 * π)⁻¹ * ∫ W in closedBall 0 R, |vortexSliceDensity x ε W| ≤ m := by
  have hx2 : ContDiff ℝ 2 x := hx.of_le (by simp)
  have hxi (i : Fin 4) : ContDiff ℝ 2 fun w ↦ x w i := (contDiff_piLp 2).1 hx2 i
  have hlim := Vortex.tendsto_normSq_of_tendsto_sectionValue_mul_inv_pow hframe
  have hu₀ (w : ℂ) : 0 ≤ (1 - 4 * (x w 2 ^ 2 + x w 3 ^ 2)) / (16 * π) := div_nonneg
    (sub_nonneg.2 (Vortex.normSq_le_one_of_tendsto_sectionValue_mul_inv_pow hx2 hsol hframe w))
    (by positivity)
  have hint := (Vortex.integrable_one_sub_normSq volume (hxi 2) (hxi 3) hsol hlim).div_const
    (16 * π)
  have hg := integrableOn_vortexSliceDensity hx.continuous ε R
  rw [← measureReal_posSliceMeasure_add_measureReal_negSliceMeasure hg,
    negSliceMeasure_vortexSliceDensity hx2 hsol hframe, measureReal_zero_apply, add_zero,
    ← mul_one ((posSliceMeasure _ R).real univ), ← smul_eq_mul, ← integral_const,
    integral_posSliceMeasure_vortexSliceDensity hx2 hsol hframe hε]
  calc _ ≤ ∫ w, (1 - 4 * (x w 2 ^ 2 + x w 3 ^ 2)) / (16 * π) := by
        refine integral_mono_of_nonneg (.of_forall fun w ↦ smul_nonneg (hu₀ w)
          (indicator_nonneg (fun _ _ ↦ zero_le_one) _)) hint (.of_forall fun w ↦ ?_)
        dsimp only
        rw [smul_eq_mul]
        exact mul_le_of_le_one_right (hu₀ w) (indicator_le_self' (fun _ _ ↦ zero_le_one) _)
    _ = (m : ℝ) := by
        rw [integral_div, Vortex.integral_one_sub_normSq_eq_mul_card (hxi 0) (hxi 1) (hxi 2)
          (hxi 3) hsol hlim hD, hD.card_eq_of_tendsto_mul_inv_pow hframe]
        field_simp

/-! ### The tails outside the disc -/

/-- **Pointwise bound on the tail of a dilated density.** Let `0 ≤ R₀`, `0 < b` with
`8 b R ≤ R - R₀`, let `0 < ε ≤ 1` with `ε |a| ≤ R₀` for every `a ∈ D`, and let `u ≥ 0` be at most
`K exp (-ρ / 4)` whenever `w` is at distance at least `ρ` from every point of `D`. Then for
`k ≤ m`, cutting off `(ε w)ᵏ` to `|ε w| > R` gives
`u |ε w|ᵏ ≤ K (1 + m! / bᵐ) exp (-b R / 2ε) exp (-b |w| / 2)`. -/
private theorem norm_smul_indicator_compl_le {D : Multiset ℂ} {R₀ b K u : ℝ} (hR₀ : 0 ≤ R₀)
    (hR0 : 0 < R) (hb : 0 < b) (hbR : 8 * b * R ≤ R - R₀) (hε₀ : 0 < ε) (hε₁ : ε ≤ 1)
    (hRD : ∀ a ∈ D, ε * ‖a‖ ≤ R₀) {w : ℂ} (hu₀ : 0 ≤ u)
    (hu : ∀ ρ, (∀ a ∈ D, ρ ≤ ‖w - a‖) → u ≤ K * exp (-(1 / 4 * ρ))) {k m : ℕ} (hk : k ≤ m) :
    ‖u • (closedBall (0 : ℂ) R)ᶜ.indicator (fun W ↦ W ^ k) ((ε : ℂ) * w)‖ ≤
      K * (1 + m.factorial / b ^ m) * exp (-(b * R / (2 * ε))) * exp (-(b / 2 * ‖w‖)) := by
  have hεw : ‖(ε : ℂ) * w‖ = ε * ‖w‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hε₀.le]
  by_cases hw : (ε : ℂ) * w ∈ closedBall (0 : ℂ) R
  · rw [indicator_of_notMem (by simp [hw]), smul_zero, norm_zero]
    have hK : 0 ≤ K := by
      refine nonneg_of_mul_nonneg_left (hu₀.trans (hu 0 fun a _ ↦ norm_nonneg _)) (exp_pos _)
    positivity
  have hRw : R < ε * ‖w‖ := by
    rwa [mem_closedBall, dist_zero_right, not_le, hεw] at hw
  rw [indicator_of_mem hw, norm_smul, Real.norm_of_nonneg hu₀, norm_pow, hεw]
  -- Every zero is at distance at least `8 b |w|` from `w`.
  have h8b : 0 ≤ 1 - 8 * b := sub_nonneg.2 (by nlinarith)
  have hdist : ∀ a ∈ D, 8 * b * ‖w‖ ≤ ‖w - a‖ := fun a ha ↦ by
    have h₁ : ε * ‖a‖ + ε * (8 * b * ‖w‖) ≤ ε * ‖w‖ := by
      nlinarith [hRD a ha, mul_le_mul_of_nonneg_left hRw.le h8b]
    have h₂ : ‖a‖ + 8 * b * ‖w‖ ≤ ‖w‖ := by
      rw [← mul_add] at h₁
      exact le_of_mul_le_mul_left h₁ hε₀
    linarith [norm_sub_norm_le w a]
  have hu' := hu _ hdist
  have hK : 0 ≤ K := nonneg_of_mul_nonneg_left (hu₀.trans hu') (exp_pos _)
  have hpow : (ε * ‖w‖) ^ k ≤ 1 + ‖w‖ ^ m := by
    rcases le_or_gt ‖w‖ 1 with h | h
    · nlinarith [pow_le_one₀ (by positivity) ((mul_le_of_le_one_left (norm_nonneg w) hε₁).trans h)
        (n := k),
        pow_nonneg (norm_nonneg w) m]
    · nlinarith [pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg w) hε₁) k,
        pow_le_pow_right₀ h.le hk]
  have hpoly : (1 + ‖w‖ ^ m) * exp (-b * ‖w‖) ≤ 1 + m.factorial / b ^ m := by
    have h₁ := pow_mul_exp_neg_mul_le hb (norm_nonneg w) m
    have h₂ : exp (-b * ‖w‖) ≤ 1 := exp_le_one_iff.2 (by nlinarith [norm_nonneg w])
    nlinarith
  have hexp : exp (-(b / 2 * ‖w‖)) ≤ exp (-(b * R / (2 * ε))) := by
    refine exp_le_exp.2 (neg_le_neg ?_)
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hsplit : exp (-(1 / 4 * (8 * b * ‖w‖))) =
      exp (-b * ‖w‖) * exp (-(b / 2 * ‖w‖)) * exp (-(b / 2 * ‖w‖)) := by
    rw [← exp_add, ← exp_add]
    ring_nf
  calc u * (ε * ‖w‖) ^ k ≤ K * exp (-(1 / 4 * (8 * b * ‖w‖))) * (1 + ‖w‖ ^ m) :=
        mul_le_mul hu' hpow (by positivity) (by positivity)
    _ = K * ((1 + ‖w‖ ^ m) * exp (-b * ‖w‖)) * exp (-(b / 2 * ‖w‖)) *
          exp (-(b / 2 * ‖w‖)) := by rw [hsplit]; ring
    _ ≤ K * (1 + m.factorial / b ^ m) * exp (-(b * R / (2 * ε))) * exp (-(b / 2 * ‖w‖)) := by
        gcongr

/-- **The tails of the moments of a dilated vortex.** Let `0 ≤ R₀`, `0 < b` with
`8 b R ≤ R - R₀`, and let `u ≥ 0` be at most `K exp (-ρ / 4)` at distance at least `ρ` from every
point of `D`, where `0 < ε ≤ 1` and `ε |a| ≤ R₀` for `a ∈ D`. For `k ≤ m`, the `k`-th moment of the
density `u / 16π` dilated by `ε`, outside the closed disc of radius `R`, is at most `A ε`, where
`A = K (1 + m! / bᵐ) I / (8 π b R)` and `I = ∫ exp (-b |w| / 2) dw` do not depend on `ε` or `D`. -/
private theorem norm_integral_smul_indicator_compl_le {D : Multiset ℂ} {R₀ b K : ℝ} {u : ℂ → ℝ}
    (hR₀ : 0 ≤ R₀) (hR : R₀ < R) (hb : 0 < b) (hbR : 8 * b * R ≤ R - R₀) (hε₀ : 0 < ε)
    (hε₁ : ε ≤ 1) (hRD : ∀ a ∈ D, ε * ‖a‖ ≤ R₀) (hu₀ : ∀ w, 0 ≤ u w)
    (hu : ∀ w ρ, (∀ a ∈ D, ρ ≤ ‖w - a‖) → u w ≤ K * exp (-(1 / 4 * ρ)))
    (hum : Measurable u) {k m : ℕ} (hk : k ≤ m) :
    Integrable (fun w ↦ (u w / (16 * π)) •
        (closedBall (0 : ℂ) R)ᶜ.indicator (fun W ↦ W ^ k) ((ε : ℂ) * w)) ∧
      ‖∫ w, (u w / (16 * π)) • (closedBall (0 : ℂ) R)ᶜ.indicator (fun W ↦ W ^ k) ((ε : ℂ) * w)‖ ≤
        (16 * π)⁻¹ * (K * (1 + m.factorial / b ^ m)) * (∫ w : ℂ, exp (-(b / 2 * ‖w‖))) /
          (b * R / 2) * ε := by
  have hR0 : 0 < R := hR₀.trans_lt hR
  set L := K * (1 + m.factorial / b ^ m) * exp (-(b * R / (2 * ε)))
  have hGint : Integrable fun w : ℂ ↦ (16 * π)⁻¹ * (L * exp (-(b / 2 * ‖w‖))) :=
    ((integrable_exp_neg_mul_norm volume (by positivity)).const_mul L).const_mul _
  have hbound (w : ℂ) : ‖(u w / (16 * π)) •
      (closedBall (0 : ℂ) R)ᶜ.indicator (fun W ↦ W ^ k) ((ε : ℂ) * w)‖ ≤
        (16 * π)⁻¹ * (L * exp (-(b / 2 * ‖w‖))) := by
    rw [div_eq_inv_mul, mul_smul, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (norm_smul_indicator_compl_le hR₀ hR0 hb hbR hε₀ hε₁ hRD
      (hu₀ w) (hu w) hk) (by positivity)
  have hmeas : AEStronglyMeasurable (fun w ↦ (u w / (16 * π)) •
      (closedBall (0 : ℂ) R)ᶜ.indicator (fun W ↦ W ^ k) ((ε : ℂ) * w)) volume :=
    ((hum.div_const _).smul (((continuous_pow k).measurable.indicator
      measurableSet_closedBall.compl).comp (measurable_const_mul _))).aestronglyMeasurable
  refine ⟨hGint.mono' hmeas (.of_forall hbound), (norm_integral_le_of_norm_le hGint
    (.of_forall hbound)).trans ?_⟩
  -- `exp (-c / ε) ≤ ε / c` for `c = b R / 2`.
  have hc : 0 < b * R / 2 := by positivity
  have hexp : exp (-(b * R / (2 * ε))) ≤ ε / (b * R / 2) := by
    have h := exp_neg_le_factorial_div_pow (div_pos hc hε₀) 1
    rw [Nat.factorial_one, Nat.cast_one, pow_one, one_div_div] at h
    rwa [(by ring : b * R / (2 * ε) = b * R / 2 / ε)]
  have hK : 0 ≤ K * (1 + m.factorial / b ^ m) := by
    by_cases hK : 0 ≤ K
    · positivity
    · exfalso
      exact hK (nonneg_of_mul_nonneg_left ((hu₀ 0).trans (hu 0 0 fun a _ ↦ norm_nonneg _))
        (exp_pos _))
  rw [integral_const_mul, integral_const_mul]
  calc (16 * π)⁻¹ * (L * ∫ w : ℂ, exp (-(b / 2 * ‖w‖)))
      ≤ (16 * π)⁻¹ * (K * (1 + m.factorial / b ^ m) * (ε / (b * R / 2)) *
          ∫ w : ℂ, exp (-(b / 2 * ‖w‖))) := by
        gcongr
        exact mul_le_mul_of_nonneg_left hexp hK
    _ = _ := by field_simp

/-! ### The Newton variance of the dilated slice -/

section Vortex

variable (hx : ContDiff ℝ ∞ x) (hsol : ∀ z, Vortex.equation x z = 0) {m : ℕ}
  (hframe : Tendsto (fun z ↦ Vortex.sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹)
    (cocompact ℂ) (𝓝 1))
  {D : Multiset ℂ} (hD : IsZeroMultiplicity (Vortex.sectionValue x) (fun z ↦ D.count z))
include hx hsol hframe hD

omit hD in
/-- The polynomial `∏_{a ∈ D} (W - ε a)` has variance at most `C₁ ε² / 16π` against the dilated
slice on any disc, if `∫ |∏_{a ∈ D} (ε w - ε a)|² (1 - |α(w)|²) dw ≤ C₁ ε²`. -/
private theorem integral_norm_eval_prod_sq_posSliceMeasure_le (hε : 0 < ε) {C₁ : ℝ}
    (hvar : ∫ w, ‖(D.map fun a ↦ (ε : ℂ) * w - ε * a).prod‖ ^ 2 *
      (1 - 4 * (x w 2 ^ 2 + x w 3 ^ 2)) ≤ C₁ * ε ^ 2) :
    ∫ W, ‖(((D.map ((ε : ℂ) * ·)).map fun t ↦ X - C t).prod).eval W‖ ^ 2
      ∂posSliceMeasure (vortexSliceDensity x ε) R ≤ C₁ * ε ^ 2 / (16 * π) := by
  have hx2 : ContDiff ℝ 2 x := hx.of_le (by simp)
  have hxi (i : Fin 4) : ContDiff ℝ 2 fun w ↦ x w i := (contDiff_piLp 2).1 hx2 i
  have hlim := Vortex.tendsto_normSq_of_tendsto_sectionValue_mul_inv_pow hframe
  have hu₀ (w : ℂ) : 0 ≤ (1 - 4 * (x w 2 ^ 2 + x w 3 ^ 2)) / (16 * π) := div_nonneg
    (sub_nonneg.2 (Vortex.normSq_le_one_of_tendsto_sectionValue_mul_inv_pow hx2 hsol hframe w))
    (by positivity)
  set P := ((D.map ((ε : ℂ) * ·)).map fun t ↦ X - C t).prod
  set Q := P.comp (C (ε : ℂ) * X)
  have hP (W : ℂ) : P.eval W = (D.map fun a ↦ W - ε * a).prod := by
    simp only [P, eval_multiset_prod, Multiset.map_map, Function.comp_def, eval_sub, eval_X,
      eval_C]
  have hQ (w : ℂ) : Q.eval w = (D.map fun a ↦ (ε : ℂ) * w - ε * a).prod := by
    simp only [Q, eval_comp, eval_mul, eval_C, eval_X, hP]
  have hPdeg : P.natDegree = Multiset.card D := by
    rw [natDegree_multiset_prod_X_sub_C_eq_card, Multiset.card_map]
  have hdeg : Q.natDegree ≤ Multiset.card D :=
    natDegree_comp_le.trans ((Nat.mul_le_mul hPdeg.le
      ((natDegree_C_mul_le (ε : ℂ) X).trans natDegree_X_le)).trans_eq (mul_one _))
  have hO : (fun w ↦ ‖Q.eval w‖ ^ 2) =O[cocompact ℂ] fun w ↦ ‖w‖ ^ (Multiset.card D * 2) :=
    ((Metric.cobounded_eq_cocompact (α := ℂ) ▸
      isBigO_cobounded_eval_norm_pow_of_natDegree_le hdeg).norm_left.pow 2).congr_right
        fun w ↦ by rw [pow_mul]
  have hint := (Vortex.integrable_one_sub_normSq_smul_of_isBigO volume (hxi 2) (hxi 3) hsol hlim
    (Q.continuous.norm.pow 2) hO).div_const (16 * π)
  rw [integral_posSliceMeasure_vortexSliceDensity hx2 hsol hframe hε]
  calc _ ≤ ∫ w, (1 - 4 * (x w 2 ^ 2 + x w 3 ^ 2)) • ‖Q.eval w‖ ^ 2 / (16 * π) := by
        refine integral_mono_of_nonneg (.of_forall fun w ↦ smul_nonneg (hu₀ w)
          (indicator_nonneg (fun _ _ ↦ by positivity) _)) hint (.of_forall fun w ↦ ?_)
        dsimp only
        rw [smul_eq_mul, smul_eq_mul, mul_div_right_comm, hQ]
        refine mul_le_mul_of_nonneg_left ((indicator_le_self' (fun _ _ ↦ by positivity) _).trans_eq
          ?_) (hu₀ w)
        simp only [hP]
    _ ≤ C₁ * ε ^ 2 / (16 * π) := by
        rw [integral_div]
        refine div_le_div_of_nonneg_right ((le_of_eq ?_).trans hvar) (by positivity)
        congr 1 with w
        rw [smul_eq_mul, hQ, mul_comm]

/-- **The moments of the dilated slice.** Let `0 ≤ R₀ < R`, `0 < b` with `8 b R ≤ R - R₀`, and
`1 - |α|² ≤ K exp (-ρ / 4)` at distance at least `ρ` from the zeros. If `0 < ε ≤ 1` and
`ε |a| ≤ R₀` for every zero `a`, then for `k ≤ m` the `k`-th moment of the dilated slice on the
disc of radius `R` differs from the power sum `∑_{a ∈ D} (ε a)ᵏ` by at most `A ε`, with the
constant `A` of the tail estimate. -/
private theorem norm_moment_sub_sum_map_pow_le {R₀ b K : ℝ} (hR₀ : 0 ≤ R₀) (hR : R₀ < R)
    (hb : 0 < b) (hbR : 8 * b * R ≤ R - R₀)
    (hK : ∀ w ρ, (∀ a ∈ D, ρ ≤ ‖w - a‖) →
      1 - 4 * (x w 2 ^ 2 + x w 3 ^ 2) ≤ K * exp (-(1 / 4 * ρ)))
    (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) (hRD : ∀ a ∈ D, ε * ‖a‖ ≤ R₀) {k : ℕ} (hk : k ≤ m) :
    ‖(∫ W, W ^ k ∂posSliceMeasure (vortexSliceDensity x ε) R -
        ∫ W, W ^ k ∂negSliceMeasure (vortexSliceDensity x ε) R) -
      ((D.map ((ε : ℂ) * ·)).map (· ^ k)).sum‖ ≤
      (16 * π)⁻¹ * (K * (1 + m.factorial / b ^ m)) * (∫ w : ℂ, exp (-(b / 2 * ‖w‖))) /
        (b * R / 2) * ε := by
  have hx2 : ContDiff ℝ 2 x := hx.of_le (by simp)
  have hxi (i : Fin 4) : ContDiff ℝ 2 fun w ↦ x w i := (contDiff_piLp 2).1 hx2 i
  have hlim := Vortex.tendsto_normSq_of_tendsto_sectionValue_mul_inv_pow hframe
  have hu₀ (w : ℂ) : 0 ≤ 1 - 4 * (x w 2 ^ 2 + x w 3 ^ 2) :=
    sub_nonneg.2 (Vortex.normSq_le_one_of_tendsto_sectionValue_mul_inv_pow hx2 hsol hframe w)
  have hum : Continuous fun w ↦ 1 - 4 * (x w 2 ^ 2 + x w 3 ^ 2) := by
    have := (hxi 2).continuous
    have := (hxi 3).continuous
    fun_prop
  obtain ⟨htint, htail⟩ := norm_integral_smul_indicator_compl_le hR₀ hR hb hbR hε₀ hε₁ hRD hu₀
    hK hum.measurable hk
  -- The whole dilated flux density has the power sums of `ε D` as its moments.
  have hO : (fun w : ℂ ↦ ((ε : ℂ) * w) ^ k) =O[cocompact ℂ] fun w ↦ ‖w‖ ^ k :=
    Asymptotics.IsBigO.of_bound (ε ^ k) (.of_forall fun w ↦ by
      rw [norm_pow, norm_mul, Complex.norm_real, Real.norm_of_nonneg hε₀.le, mul_pow, norm_pow,
        norm_norm])
  have hfull : Integrable fun w ↦
      (16 * π)⁻¹ • ((1 - 4 * (x w 2 ^ 2 + x w 3 ^ 2)) • ((ε : ℂ) * w) ^ k) :=
    (Vortex.integrable_one_sub_normSq_smul_of_isBigO volume (hxi 2) (hxi 3) hsol hlim
      (by fun_prop) hO).smul (16 * π)⁻¹
  have hpk := Vortex.integral_one_sub_normSq_smul_eval_eq (hxi 0) (hxi 1) (hxi 2) (hxi 3) hsol
    hlim hD ((C (ε : ℂ) * X) ^ k)
  simp only [eval_pow, eval_mul, eval_C, eval_X] at hpk
  have hsplit (w : ℂ) : ((1 - 4 * (x w 2 ^ 2 + x w 3 ^ 2)) / (16 * π)) •
      (closedBall 0 R).indicator (fun W ↦ W ^ k) ((ε : ℂ) * w) =
      (16 * π)⁻¹ • ((1 - 4 * (x w 2 ^ 2 + x w 3 ^ 2)) • ((ε : ℂ) * w) ^ k) -
        ((1 - 4 * (x w 2 ^ 2 + x w 3 ^ 2)) / (16 * π)) •
          (closedBall (0 : ℂ) R)ᶜ.indicator (fun W ↦ W ^ k) ((ε : ℂ) * w) := by
    rw [smul_smul, inv_mul_eq_div, ← smul_sub,
      eq_sub_of_add_eq (indicator_self_add_compl_apply _ _ _)]
  have hS : ((16 * π)⁻¹ : ℝ) • (16 * (π : ℂ) * (D.map fun a ↦ ((ε : ℂ) * a) ^ k).sum) =
      (D.map fun a ↦ ((ε : ℂ) * a) ^ k).sum := by
    rw [Complex.real_smul, ← mul_assoc]
    push_cast
    rw [inv_mul_cancel₀ (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)),
      one_mul]
  simp only [Multiset.map_map, Function.comp_def]
  rwa [negSliceMeasure_vortexSliceDensity hx2 hsol hframe, integral_zero_measure, sub_zero,
    integral_posSliceMeasure_vortexSliceDensity hx2 hsol hframe hε₀,
    integral_congr_ae (.of_forall hsplit), integral_sub hfull htint, integral_smul, hpk, hS,
    sub_sub_cancel_left, norm_neg]

end Vortex

/-- The power sums of the dilated divisor `ε D` of degree `m`, with `ε |a| ≤ R₀ ≤ R` for every
`a ∈ D`, are at most `m Rᵏ` in norm. -/
private theorem norm_sum_map_pow_le {D : Multiset ℂ} {m : ℕ} (hm : Multiset.card D = m)
    {R₀ : ℝ} (hε₀ : 0 ≤ ε) (hRD : ∀ a ∈ D, ε * ‖a‖ ≤ R₀) (hR : R₀ ≤ R) (k : ℕ) :
    ‖((D.map ((ε : ℂ) * ·)).map (· ^ k)).sum‖ ≤ m * R ^ k := by
  refine (norm_multiset_sum_le _).trans ((Multiset.sum_le_card_nsmul _ (R ^ k) fun y hy ↦ ?_).trans
    (by simp [hm, nsmul_eq_mul]))
  simp only [Multiset.map_map, Function.comp_apply, Multiset.mem_map] at hy
  obtain ⟨a, ha, rfl⟩ := hy
  rw [norm_pow, norm_mul, Complex.norm_real, Real.norm_of_nonneg hε₀]
  exact pow_le_pow_left₀ (by positivity) ((hRD a ha).trans hR) k

/-- The Newton variance of the dilated slice of one vortex, once its moments are within `A ε` of
the power sums of `ε D` and `∫ |∏_{a ∈ D} (ε w - ε a)|² (1 - |α(w)|²) dw ≤ C₁ ε²`. Here
`E = (m + 1) ((2m + 3) R)ᵐ`, `B = (m + 1) ((m + 1) R)ᵐ` and `ι = min 1 R ^ m`. -/
private theorem integral_norm_eval_newtonPolynomial_sq_le_of_norm_sub_le
    {x : ℂ → EuclideanSpace ℝ (Fin 4)}
    {m : ℕ} {D : Multiset ℂ} (hx : ContDiff ℝ ∞ x) (hsol : ∀ z, Vortex.equation x z = 0)
    (hframe : Tendsto (fun z ↦ Vortex.sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹)
      (cocompact ℂ) (𝓝 1))
    (hD : IsZeroMultiplicity (Vortex.sectionValue x) (fun z ↦ D.count z)) {R₀ A C₁ : ℝ}
    (hR₀ : 0 ≤ R₀) (hR : R₀ < R) (hA : 0 ≤ A) (hC₁ : 0 ≤ C₁) (hε₀ : 0 < ε)
    (hRD : ∀ a ∈ D, ε * ‖a‖ ≤ R₀)
    (hvar : ∫ w, ‖(D.map fun a ↦ (ε : ℂ) * w - ε * a).prod‖ ^ 2 *
      (1 - 4 * (x w 2 ^ 2 + x w 3 ^ 2)) ≤ C₁ * ε ^ 2)
    (hM : ∀ k ≤ m, ‖(∫ W, W ^ k ∂posSliceMeasure (vortexSliceDensity x ε) R -
        ∫ W, W ^ k ∂negSliceMeasure (vortexSliceDensity x ε) R) -
      ((D.map ((ε : ℂ) * ·)).map (· ^ k)).sum‖ ≤ A * ε) :
    ∫ W, ‖(newtonPolynomial (fun k ↦ ∫ W, W ^ k ∂posSliceMeasure (vortexSliceDensity x ε) R -
        ∫ W, W ^ k ∂negSliceMeasure (vortexSliceDensity x ε) R) m).eval W‖ ^ 2
          ∂posSliceMeasure (vortexSliceDensity x ε) R ≤
      (2 * (C₁ / (16 * π)) + 2 * m * (((m : ℝ) + 1) * ((2 * m + 3) * R) ^ m *
        (A / min 1 R ^ m)) ^ 2 + m * (((m : ℝ) + 1) * ((m + 1) * R) ^ m) ^ 2 *
          (A / min 1 R ^ m) ^ 2) * ε ^ 2 := by
  have hR0 : 0 < R := hR₀.trans_lt hR
  set ι := min 1 R ^ m
  have hι : 0 < ι := pow_pos (lt_min one_pos hR0) m
  set E := ((m : ℝ) + 1) * ((2 * m + 3) * R) ^ m
  set B := ((m : ℝ) + 1) * ((m + 1) * R) ^ m
  have hx2 : ContDiff ℝ 2 x := hx.of_le (by simp)
  have hm : Multiset.card D = m := hD.card_eq_of_tendsto_mul_inv_pow hframe
  have hg := integrableOn_vortexSliceDensity hx.continuous ε R
  have hV := inv_two_pi_mul_setIntegral_abs_vortexSliceDensity_le hx hsol hframe hD hε₀ R
  have hμ : (posSliceMeasure (vortexSliceDensity x ε) R).real univ ≤ m := by
    have h := measureReal_posSliceMeasure_add_measureReal_negSliceMeasure hg
    rw [negSliceMeasure_vortexSliceDensity hx2 hsol hframe, measureReal_zero_apply,
      add_zero] at h
    exact h ▸ hV
  set δ := A * ε / ι
  rcases le_or_gt δ 1 with hδ | hδ
  · -- The moments of the slice are `δ`-close to the power sums of `ε D`, whose Newton polynomial
    -- is `∏_{a ∈ D} (W - ε a)`.
    have := isFiniteMeasure_posSliceMeasure hg
    have h := integral_norm_eval_newtonPolynomial_sq_le
      (μ := posSliceMeasure (vortexSliceDensity x ε) R) (Nat.cast_nonneg m) (by positivity) hδ
      posSliceMeasure_compl_closedBall (fun k _ _ ↦ norm_sum_map_pow_le hm hε₀.le hRD hR.le k)
      fun k _ hk ↦ (hM k hk).trans (le_mul_of_one_le_right (by positivity) ((one_le_div hι).2
        ((pow_le_pow_of_le_one (by positivity) (min_le_left _ _) hk).trans
          (pow_le_pow_left₀ (by positivity) (min_le_right _ _) k)))) |>.trans_eq
            (by simp only [δ]; ring)
    rw [← hm, ← Multiset.card_map ((ε : ℂ) * ·) D, newtonPolynomial_sum_map_pow,
      Multiset.card_map, hm] at h
    have hPvar := integral_norm_eval_prod_sq_posSliceMeasure_le hx hsol hframe (R := R) hε₀ hvar
    have hE : ((m : ℝ) + 1) * δ * ((2 * m + 3) * R) ^ m = E * (A / ι) * ε := by
      simp only [E, δ]; ring
    rw [hE] at h
    calc _ ≤ 2 * (C₁ * ε ^ 2 / (16 * π)) + 2 * m * (E * (A / ι) * ε) ^ 2 := by
          refine h.trans ?_
          gcongr
      _ = (2 * (C₁ / (16 * π)) + 2 * m * (E * (A / ι)) ^ 2) * ε ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)
  · -- Otherwise `1 < (A / ι) ε`, and the Newton variance is bounded by `m B²`.
    have h1 : 1 ≤ (A / ι) ^ 2 * ε ^ 2 := by
      have : δ = A / ι * ε := by simp only [δ]; ring
      nlinarith
    calc _ ≤ (posSliceMeasure (vortexSliceDensity x ε) R).real univ * B ^ 2 :=
          integral_norm_eval_newtonPolynomial_sq_posSliceMeasure_le_mul m hR0.le hg hV
      _ ≤ m * B ^ 2 * ((A / ι) ^ 2 * ε ^ 2) := by
          rw [mul_assoc (m : ℝ)]
          exact mul_le_mul hμ (le_mul_of_one_le_right (by positivity) h1) (by positivity)
            (by positivity)
      _ ≤ _ := by
          nlinarith [(by positivity :
            0 ≤ (2 * (C₁ / (16 * π)) + 2 * m * (E * (A / ι)) ^ 2) * ε ^ 2)]

/-- **The Newton variance of a dilated plane vortex as a slice.** For every degree `m` and radii
`0 ≤ R₀ < R` there is a constant `C ≥ 0` with the following property. Let `x` be a smooth plane
vortex with the degree-`m` end framing and zero divisor `D`, and let `0 < ε ≤ 1` with
`ε |a| ≤ R₀` for every zero `a`. Then the normalized slice of the dilated flux density on the
closed disc of radius `R` has Newton variance `∫ |P|² dμ⁺ ≤ C ε²`, where `P` is the Newton
polynomial of degree `m` of the moments of the slice. The constant depends only on `m`, `R₀` and
`R`, not on the vortex or on the configuration of its zeros. -/
theorem exists_integral_norm_eval_newtonPolynomial_sq_posSliceMeasure_vortexSliceDensity_le
    (m : ℕ) {R₀ : ℝ} (hR₀ : 0 ≤ R₀) (hR : R₀ < R) :
    ∃ C, 0 ≤ C ∧ ∀ (x : ℂ → EuclideanSpace ℝ (Fin 4)) (D : Multiset ℂ), ContDiff ℝ ∞ x →
      (∀ z, Vortex.equation x z = 0) →
      Tendsto (fun z ↦ Vortex.sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (Vortex.sectionValue x) (fun z ↦ D.count z) →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 → (∀ a ∈ D, ε * ‖a‖ ≤ R₀) →
        ∫ W, ‖(newtonPolynomial (fun k ↦ ∫ W, W ^ k ∂posSliceMeasure (vortexSliceDensity x ε) R -
          ∫ W, W ^ k ∂negSliceMeasure (vortexSliceDensity x ε) R) m).eval W‖ ^ 2
            ∂posSliceMeasure (vortexSliceDensity x ε) R ≤ C * ε ^ 2 := by
  have hR0 : 0 < R := hR₀.trans_lt hR
  -- Away from the disc of radius `R`, the zeros are at distance at least `8 b |w|` from `w`.
  set b : ℝ := (R - R₀) / (8 * R)
  have hb : 0 < b := div_pos (sub_pos.2 hR) (by positivity)
  have hbR : 8 * b * R ≤ R - R₀ := le_of_eq (by simp only [b]; field_simp)
  obtain ⟨C₁, hC₁, hvar⟩ := Vortex.exists_integral_norm_prod_sq_mul_one_sub_normSq_le m R₀
  obtain ⟨K, hK₀, hK⟩ := Vortex.exists_one_sub_normSq_le_mul_exp_of_forall_le_norm_sub m
    (c := 1 / 4) (by norm_num) (by norm_num)
  set A := (16 * π)⁻¹ * (K * (1 + m.factorial / b ^ m)) * (∫ w : ℂ, exp (-(b / 2 * ‖w‖))) /
    (b * R / 2)
  exact ⟨_, by positivity, fun x D hx hsol hframe hD ε hε₀ hε₁ hRD ↦
    integral_norm_eval_newtonPolynomial_sq_le_of_norm_sub_le hx hsol hframe hD hR₀ hR
      (by positivity) hC₁ hε₀ hRD (hvar x D hx hsol hframe hD ε hε₀.le hε₁ hRD)
      fun k hk ↦ norm_moment_sub_sum_map_pow_le hx hsol hframe hD hR₀ hR hb hbR
        (hK x D hx hsol hframe hD) hε₀ hε₁ hRD hk⟩

/-- **The compact moment lemma for slices close to dilated plane vortices.** Given `m`, radii
`0 ≤ R₀ < R` and an accuracy `η > 0`, there are thresholds `ε₀ > 0` and `δ > 0` with the
following property. Let `x` be a smooth plane vortex with the degree-`m` end framing and zero
divisor `D`, let `0 < ε ≤ ε₀` with `ε |a| ≤ R₀` for every zero `a`, and let `f` be a density
integrable on the closed disc of radius `R` whose normalized slice has total mass `m` and negative
mass at most `δ`, within `δ` in `L¹` (normalized by `2π`) of the dilated flux density `g_ε` of
`x`. Then for every `1`-Lipschitz `φ : ℂ → ℝ` bounded by `1`, the integral of `φ` against the
normalized slice of `f` is within `η` of the sum of `φ` over the roots of the Newton polynomial of
its moments. The thresholds depend only on `m`, `R₀`, `R` and `η`. -/
theorem exists_forall_abs_setIntegral_mul_sub_sum_roots_le_of_integral_abs_sub_vortexSliceDensity_le
    (m : ℕ) {R₀ : ℝ} (hR₀ : 0 ≤ R₀) (hR : R₀ < R) {η : ℝ} (hη : 0 < η) :
    ∃ ε₀ > 0, ∃ δ > 0, ∀ (x : ℂ → EuclideanSpace ℝ (Fin 4)) (D : Multiset ℂ), ContDiff ℝ ∞ x →
      (∀ z, Vortex.equation x z = 0) →
      Tendsto (fun z ↦ Vortex.sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (Vortex.sectionValue x) (fun z ↦ D.count z) →
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → (∀ a ∈ D, ε * ‖a‖ ≤ R₀) →
      ∀ f : ℂ → ℝ, IntegrableOn f (closedBall 0 R) →
      (posSliceMeasure f R).real univ - (negSliceMeasure f R).real univ = m →
      (negSliceMeasure f R).real univ ≤ δ →
      (2 * π)⁻¹ * ∫ w in closedBall 0 R, |f w - vortexSliceDensity x ε w| ≤ δ →
      ∀ φ : ℂ → ℝ, LipschitzWith 1 φ → (∀ w, |φ w| ≤ 1) →
        |(2 * π)⁻¹ * (∫ w in closedBall 0 R, f w * φ w) -
          ((newtonPolynomial (fun k ↦ ∫ w, w ^ k ∂posSliceMeasure f R -
            ∫ w, w ^ k ∂negSliceMeasure f R) m).roots.map φ).sum| ≤ η := by
  obtain ⟨δ, hδ, h⟩ := exists_forall_abs_setIntegral_mul_sub_sum_roots_le_of_integral_abs_sub_le m
    (hR₀.trans hR.le) m hη
  obtain ⟨C, hC₀, hC⟩ :=
    exists_integral_norm_eval_newtonPolynomial_sq_posSliceMeasure_vortexSliceDensity_le m hR₀ hR
  refine ⟨min 1 (δ / (C + 1)), by positivity, δ, hδ,
    fun x D hx hsol hframe hD ε hε₀ hε hRD f hf hmass hneg hfg φ hφ hφb ↦ ?_⟩
  have hε₁ : ε ≤ 1 := hε.trans (min_le_left _ _)
  -- The Newton variance of the model is at most `C ε² ≤ C ε ≤ δ`.
  have hvar : C * ε ^ 2 ≤ δ := by
    have h₁ : ε * (C + 1) ≤ δ := (le_div_iff₀ (by positivity)).1 (hε.trans (min_le_right _ _))
    nlinarith [mul_le_mul_of_nonneg_left (pow_le_of_le_one hε₀.le hε₁ two_ne_zero) hC₀]
  exact h f (vortexSliceDensity x ε) hf (integrableOn_vortexSliceDensity hx.continuous ε R) hmass
    hneg (inv_two_pi_mul_setIntegral_abs_vortexSliceDensity_le hx hsol hframe hD hε₀ R)
    ((hC x D hx hsol hframe hD ε hε₀ hε₁ hRD).trans hvar) hfg φ hφ hφb

end TauCeti.SeibergWitten

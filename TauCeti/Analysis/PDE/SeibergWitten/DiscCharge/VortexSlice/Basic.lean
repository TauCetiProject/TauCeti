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
import TauCeti.Analysis.Polynomial.Monic.RootBound
import TauCeti.Analysis.Polynomial.PrescribedPowerSums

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
the tails of the moments of order at most `m` are `O(exp (-c / ε)) = O(ε)`
(`TauCeti.Vortex.integrable_and_integral_norm_smul_indicator_compl_pow_le`). The Newton coefficients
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

theorem continuous_vortexSliceDensity (hp : Continuous fun w ↦ x w 2)
    (hq : Continuous fun w ↦ x w 3) (ε : ℝ) : Continuous (vortexSliceDensity x ε) := by
  have hε : Continuous fun W : ℂ ↦ (ε : ℂ)⁻¹ * W := continuous_const.mul continuous_id
  exact (continuous_const.sub (continuous_const.mul (((hp.comp hε).pow 2).add
    ((hq.comp hε).pow 2)))).div_const _

/-- The modulus defect `1 - |α|²` of a vortex with `|α| → 1` at infinity is nonnegative. -/
private theorem one_sub_normSq_nonneg (hp : ContDiff ℝ 2 fun w ↦ x w 2)
    (hq : ContDiff ℝ 2 fun w ↦ x w 3) (hsol : ∀ z, Vortex.equation x z = 0)
    (hlim : Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1)) (w : ℂ) :
    0 ≤ 1 - 4 * (x w 2 ^ 2 + x w 3 ^ 2) :=
  sub_nonneg.2 (Vortex.normSq_le_one_of_tendsto hp hq hsol hlim w)

/-- The dilated flux density of a vortex with `|α| → 1` at infinity is nonnegative, since
`|α| ≤ 1`. -/
theorem vortexSliceDensity_nonneg (hp : ContDiff ℝ 2 fun w ↦ x w 2)
    (hq : ContDiff ℝ 2 fun w ↦ x w 3) (hsol : ∀ z, Vortex.equation x z = 0)
    (hlim : Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1)) (ε : ℝ) (W : ℂ) :
    0 ≤ vortexSliceDensity x ε W :=
  div_nonneg (one_sub_normSq_nonneg hp hq hsol hlim _) (by positivity)

/-- The dilated flux density of a field with continuous section components is integrable on
every closed disc. -/
theorem integrableOn_vortexSliceDensity (hp : Continuous fun w ↦ x w 2)
    (hq : Continuous fun w ↦ x w 3) (ε R : ℝ) :
    IntegrableOn (vortexSliceDensity x ε) (closedBall 0 R) :=
  (continuous_vortexSliceDensity hp hq ε).continuousOn.integrableOn_compact
    (isCompact_closedBall _ _)

/-- The negative slice measure of the dilated flux density of a vortex with `|α| → 1` at infinity
vanishes. -/
theorem negSliceMeasure_vortexSliceDensity (hp : ContDiff ℝ 2 fun w ↦ x w 2)
    (hq : ContDiff ℝ 2 fun w ↦ x w 3) (hsol : ∀ z, Vortex.equation x z = 0)
    (hlim : Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1)) (ε R : ℝ) :
    negSliceMeasure (vortexSliceDensity x ε) R = 0 := by
  have h (W : ℂ) : (vortexSliceDensity x ε W)⁻ = 0 :=
    negPart_eq_zero.2 (vortexSliceDensity_nonneg hp hq hsol hlim ε W)
  simp [negSliceMeasure_def, h]

/-! ### Integrals against the dilated slice -/

/-- **Integrals against the dilated slice.** For `ε > 0`, integrating `h` against the positive
slice measure of the dilated flux density on the closed disc of radius `R` is integrating
`h(ε w)`, cut off to `ε w ∈ B_R`, against the undilated flux density `(1 - |α(w)|²) / 16π dw`.
Only continuity of the section and `|α| ≤ 1` are used. -/
theorem integral_posSliceMeasure_vortexSliceDensity {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (hp : Continuous fun w ↦ x w 2) (hq : Continuous fun w ↦ x w 3)
    (hu₀ : ∀ w, 0 ≤ 1 - 4 * (x w 2 ^ 2 + x w 3 ^ 2)) (hε : 0 < ε) (R : ℝ) (h : ℂ → E) :
    ∫ W, h W ∂posSliceMeasure (vortexSliceDensity x ε) R =
      ∫ w, ((1 - 4 * (x w 2 ^ 2 + x w 3 ^ 2)) / (16 * π)) •
        (closedBall 0 R).indicator h ((ε : ℂ) * w) := by
  -- Change variables `W = ε w`; the Jacobian of `w ↦ ε w` on `ℂ` is `ε²`.
  have hcov := Measure.integral_comp_smul_of_nonneg (volume : Measure ℂ)
    ((closedBall 0 R).indicator fun W ↦ ((vortexSliceDensity x ε W)⁺ / (2 * π)) • h W) ε
    (hR := hε.le)
  simp only [Complex.real_smul, Complex.finrank_real_complex] at hcov
  calc ∫ W, h W ∂posSliceMeasure (vortexSliceDensity x ε) R
      = ∫ W, (closedBall 0 R).indicator
          (fun W ↦ ((vortexSliceDensity x ε W)⁺ / (2 * π)) • h W) W := by
        rw [integral_posSliceMeasure
          (integrableOn_vortexSliceDensity hp hq ε R).aemeasurable,
          integral_indicator measurableSet_closedBall]
    _ = ε ^ 2 • ∫ w, (closedBall 0 R).indicator
          (fun W ↦ ((vortexSliceDensity x ε W)⁺ / (2 * π)) • h W) ((ε : ℂ) * w) := by
        rw [hcov, smul_inv_smul₀ (pow_ne_zero 2 hε.ne')]
    _ = _ := by
        rw [← integral_smul]
        congr 1 with w
        rw [indicator_smul_apply, vortexSliceDensity_mul hε.ne',
          posPart_eq_self.2 (div_nonneg (hu₀ w) (by positivity)), smul_smul]
        congr 1
        field_simp
        ring

/-- **The total variation of the dilated slice.** The normalized slice of the dilated flux density
of a smooth framed degree-`m` vortex on any closed disc has total variation at most `m`. -/
theorem inv_two_pi_mul_setIntegral_abs_vortexSliceDensity_le (hx : ContDiff ℝ 2 x)
    (hsol : ∀ z, Vortex.equation x z = 0) {m : ℕ}
    (hframe : Tendsto (fun z ↦ Vortex.sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹)
      (cocompact ℂ) (𝓝 1)) {D : Multiset ℂ}
    (hD : IsZeroMultiplicity (Vortex.sectionValue x) (fun z ↦ D.count z)) (hε : 0 < ε)
    (R : ℝ) :
    (2 * π)⁻¹ * ∫ W in closedBall 0 R, |vortexSliceDensity x ε W| ≤ m := by
  have hxi (i : Fin 4) : ContDiff ℝ 2 fun w ↦ x w i := (contDiff_piLp 2).1 hx i
  have hlim := Vortex.tendsto_normSq_of_tendsto_sectionValue_mul_inv_pow hframe
  have hu := one_sub_normSq_nonneg (hxi 2) (hxi 3) hsol hlim
  have hu₀ (w : ℂ) : 0 ≤ (1 - 4 * (x w 2 ^ 2 + x w 3 ^ 2)) / (16 * π) :=
    div_nonneg (hu w) (by positivity)
  have hint := (Vortex.integrable_one_sub_normSq volume (hxi 2) (hxi 3) hsol hlim).div_const
    (16 * π)
  have hg := integrableOn_vortexSliceDensity (hxi 2).continuous (hxi 3).continuous ε R
  rw [← measureReal_posSliceMeasure_add_measureReal_negSliceMeasure hg,
    negSliceMeasure_vortexSliceDensity (hxi 2) (hxi 3) hsol hlim, measureReal_zero_apply, add_zero,
    ← mul_one ((posSliceMeasure _ R).real univ), ← smul_eq_mul, ← integral_const,
    integral_posSliceMeasure_vortexSliceDensity (hxi 2).continuous (hxi 3).continuous hu hε]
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

/-! ### The Newton variance of the dilated slice -/

section Vortex

variable (hx : ContDiff ℝ 2 x) (hsol : ∀ z, Vortex.equation x z = 0) {m : ℕ}
  (hframe : Tendsto (fun z ↦ Vortex.sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹)
    (cocompact ℂ) (𝓝 1))
  {D : Multiset ℂ} (hD : IsZeroMultiplicity (Vortex.sectionValue x) (fun z ↦ D.count z))
include hx hsol hframe hD

omit hD in
/-- The polynomial `∏_{a ∈ D} (W - ε a)` has variance at most `C₁ ε² / 16π` against the dilated
slice on any disc, if `∫ |∏_{a ∈ D} (ε w - ε a)|² (1 - |α(w)|²) dw ≤ C₁ ε²`. -/
private theorem integral_norm_eval_prod_sq_posSliceMeasure_le (hε : 0 < ε) {C₁ : ℝ}
    (hint : Integrable fun w ↦ ‖(D.map fun a ↦ (ε : ℂ) * w - ε * a).prod‖ ^ 2 *
      (1 - 4 * (x w 2 ^ 2 + x w 3 ^ 2)))
    (hvar : ∫ w, ‖(D.map fun a ↦ (ε : ℂ) * w - ε * a).prod‖ ^ 2 *
      (1 - 4 * (x w 2 ^ 2 + x w 3 ^ 2)) ≤ C₁ * ε ^ 2) :
    ∫ W, ‖(((D.map ((ε : ℂ) * ·)).map fun t ↦ X - C t).prod).eval W‖ ^ 2
      ∂posSliceMeasure (vortexSliceDensity x ε) R ≤ C₁ * ε ^ 2 / (16 * π) := by
  have hxi (i : Fin 4) : ContDiff ℝ 2 fun w ↦ x w i := (contDiff_piLp 2).1 hx i
  have hu := one_sub_normSq_nonneg (hxi 2) (hxi 3) hsol
    (Vortex.tendsto_normSq_of_tendsto_sectionValue_mul_inv_pow hframe)
  rw [integral_posSliceMeasure_vortexSliceDensity (hxi 2).continuous (hxi 3).continuous hu hε]
  exact Vortex.integral_smul_indicator_norm_eval_sq_le hu hint (hvar.trans_eq (by field_simp))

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
  have hxi (i : Fin 4) : ContDiff ℝ 2 fun w ↦ x w i := (contDiff_piLp 2).1 hx i
  have hlim := Vortex.tendsto_normSq_of_tendsto_sectionValue_mul_inv_pow hframe
  have hu := one_sub_normSq_nonneg (hxi 2) (hxi 3) hsol hlim
  have hum : Continuous fun w ↦ 1 - 4 * (x w 2 ^ 2 + x w 3 ^ 2) := by
    have := (hxi 2).continuous
    have := (hxi 3).continuous
    fun_prop
  obtain ⟨htint, htail⟩ := Vortex.integrable_and_integral_norm_smul_indicator_compl_pow_le hR₀ hR
    hb hbR hε₀ hε₁ hRD hu hK hum.measurable hk
  -- The whole dilated flux density has the power sums of `ε D` as its moments.
  have hfull : Integrable fun w ↦
      (16 * π)⁻¹ • ((1 - 4 * (x w 2 ^ 2 + x w 3 ^ 2)) • ((ε : ℂ) * w) ^ k) :=
    (Vortex.integrable_one_sub_normSq_smul_mul_pow (hxi 2) (hxi 3) hsol hlim ε k).smul (16 * π)⁻¹
  have hpk := Vortex.integral_one_sub_normSq_smul_eval_eq (hxi 0) (hxi 1) (hxi 2) (hxi 3) hsol
    hlim hD ((C (ε : ℂ) * X) ^ k)
  simp only [eval_pow, eval_mul, eval_C, eval_X] at hpk
  -- The slice is the whole dilated flux density minus its tail outside the disc.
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
  have hmom : ∫ W, W ^ k ∂posSliceMeasure (vortexSliceDensity x ε) R -
      ∫ W, W ^ k ∂negSliceMeasure (vortexSliceDensity x ε) R =
      (D.map fun a ↦ ((ε : ℂ) * a) ^ k).sum - ∫ w, ((1 - 4 * (x w 2 ^ 2 + x w 3 ^ 2)) / (16 * π)) •
        (closedBall (0 : ℂ) R)ᶜ.indicator (fun W ↦ W ^ k) ((ε : ℂ) * w) := by
    rw [negSliceMeasure_vortexSliceDensity (hxi 2) (hxi 3) hsol hlim, integral_zero_measure,
      sub_zero, integral_posSliceMeasure_vortexSliceDensity (hxi 2).continuous (hxi 3).continuous
        hu hε₀,
      integral_congr_ae (.of_forall hsplit), integral_sub hfull htint, integral_smul, hpk, hS]
  rw [hmom, Multiset.map_map, Function.comp_def, sub_sub_cancel_left, norm_neg]
  exact (norm_integral_le_integral_norm _).trans htail

end Vortex

/-- The Newton variance of the dilated slice of one vortex, once the dilated zeros `ε D` lie in
the closed disc of radius `R`, the moments of the slice are within `A ε` of the power sums of
`ε D`, and `∫ |∏_{a ∈ D} (ε w - ε a)|² (1 - |α(w)|²) dw ≤ C₁ ε²`. Here
`E = (m + 1) ((2m + 3) R)ᵐ`, `B = (m + 1) ((m + 1) R)ᵐ` and `ι = min 1 R ^ m`. -/
private theorem integral_norm_eval_newtonPolynomial_sq_le_of_norm_sub_le
    {x : ℂ → EuclideanSpace ℝ (Fin 4)}
    {m : ℕ} {D : Multiset ℂ} (hx : ContDiff ℝ 2 x) (hsol : ∀ z, Vortex.equation x z = 0)
    (hframe : Tendsto (fun z ↦ Vortex.sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹)
      (cocompact ℂ) (𝓝 1))
    (hD : IsZeroMultiplicity (Vortex.sectionValue x) (fun z ↦ D.count z)) {A C₁ : ℝ}
    (hR0 : 0 < R) (hA : 0 ≤ A) (hC₁ : 0 ≤ C₁) (hε₀ : 0 < ε)
    (hRD : ∀ a ∈ D.map ((ε : ℂ) * ·), ‖a‖ ≤ R)
    (hint : Integrable fun w ↦ ‖(D.map fun a ↦ (ε : ℂ) * w - ε * a).prod‖ ^ 2 *
      (1 - 4 * (x w 2 ^ 2 + x w 3 ^ 2)))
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
  set ι := min 1 R ^ m
  have hι : 0 < ι := pow_pos (lt_min one_pos hR0) m
  set E := ((m : ℝ) + 1) * ((2 * m + 3) * R) ^ m
  set B := ((m : ℝ) + 1) * ((m + 1) * R) ^ m
  have hm : Multiset.card D = m := hD.card_eq_of_tendsto_mul_inv_pow hframe
  have hxi (i : Fin 4) : ContDiff ℝ 2 fun w ↦ x w i := (contDiff_piLp 2).1 hx i
  have hlim := Vortex.tendsto_normSq_of_tendsto_sectionValue_mul_inv_pow hframe
  have hg := integrableOn_vortexSliceDensity (hxi 2).continuous (hxi 3).continuous ε R
  have hV := inv_two_pi_mul_setIntegral_abs_vortexSliceDensity_le hx hsol hframe hD hε₀ R
  have hμ := (measureReal_posSliceMeasure_add_measureReal_negSliceMeasure hg).trans_le hV
  rw [negSliceMeasure_vortexSliceDensity (hxi 2) (hxi 3) hsol hlim, measureReal_zero_apply,
    add_zero] at hμ
  set δ := A * ε / ι
  rcases le_or_gt δ 1 with hδ | hδ
  · -- The moments of the slice are `δ`-close to the power sums of `ε D`, whose Newton polynomial
    -- is `∏_{a ∈ D} (W - ε a)`.
    have := isFiniteMeasure_posSliceMeasure hg
    have h := integral_norm_eval_newtonPolynomial_sq_le
      (μ := posSliceMeasure (vortexSliceDensity x ε) R) (Nat.cast_nonneg m) (by positivity) hδ
      posSliceMeasure_compl_closedBall
      (fun k _ _ ↦ (Multiset.norm_sum_map_pow_le hRD k).trans_eq (by rw [Multiset.card_map, hm]))
      fun k _ hk ↦ (hM k hk).trans (le_mul_of_one_le_right (by positivity) ((one_le_div hι).2
        ((pow_le_pow_of_le_one (by positivity) (min_le_left _ _) hk).trans
          (pow_le_pow_left₀ (by positivity) (min_le_right _ _) k)))) |>.trans_eq
            (by simp only [δ]; ring)
    rw [← hm, ← Multiset.card_map ((ε : ℂ) * ·) D, newtonPolynomial_sum_map_pow,
      Multiset.card_map, hm] at h
    have hPvar :=
      integral_norm_eval_prod_sq_posSliceMeasure_le hx hsol hframe (R := R) hε₀ hint hvar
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
    integral_norm_eval_newtonPolynomial_sq_le_of_norm_sub_le (hx.of_le (by simp)) hsol hframe hD
      hR0 (by positivity) hC₁ hε₀ (fun _ hy ↦ by
        obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hy
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hε₀.le]
        exact (hRD a ha).trans hR.le)
      (Vortex.integrable_norm_prod_sq_mul_one_sub_normSq hx hsol hframe hD hε₀.le hε₁ hRD)
      (hvar x D hx hsol hframe hD ε hε₀.le hε₁ hRD)
      fun k hk ↦ norm_moment_sub_sum_map_pow_le (hx.of_le (by simp)) hsol hframe hD hR₀ hR hb hbR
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
  have hxi (i : Fin 4) : ContDiff ℝ ∞ fun w ↦ x w i := (contDiff_piLp 2).1 hx i
  exact h f (vortexSliceDensity x ε) hf
    (integrableOn_vortexSliceDensity (hxi 2).continuous (hxi 3).continuous ε R) hmass
    hneg (inv_two_pi_mul_setIntegral_abs_vortexSliceDensity_le (hx.of_le (by simp)) hsol hframe hD
      hε₀ R)
    ((hC x D hx hsol hframe hD ε hε₀ hε₁ hRD).trans hvar) hfg φ hφ hφb

end TauCeti.SeibergWitten

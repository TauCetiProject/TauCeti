/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.DiscCharge.NewtonVariance
public import TauCeti.Analysis.PDE.Vortex.CutoffCurrent
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Algebra.Order.BigOperators.GroupWithZero.Multiset
import TauCeti.Analysis.PDE.Vortex.ModulusBound
import TauCeti.RingTheory.Polynomial.PrescribedPowerSums

/-!
# Dilated plane vortices as model slices of the cutoff current

Let `x` be a smooth framed degree-`m` plane vortex with zero divisor `D`, and `Θ` its cutoff current
(`TauCeti.Analysis.PDE.Vortex.CutoffCurrent`). In Taubes's analysis of Seiberg–Witten solutions near
a pseudoholomorphic curve, the slices of the cutoff current along the dilated normal discs of the
curve are compared with plane vortices dilated by the ratio `ε` of the vortex scale to the normal
size of the zero set. This file shows that the dilated cutoff-current slice of a vortex is an exact
model slice: its slice density (`TauCeti.SeibergWitten.vortexCutoffSliceDensity`, the slice density
`TauCeti.SeibergWitten.sliceDensity` of `Θ` along `W ↦ ε⁻¹ W`), equal to `Θ_{W / ε}(1, i) / ε²`
(`TauCeti.SeibergWitten.vortexCutoffSliceDensity_smul`), has no negative part, and on a disc `B_R`
containing the dilated zeros with room to spare its moments are exactly the power sums of `ε D`.
Its Newton polynomial is therefore `∏_{a ∈ D} (W - ε a)` and its Newton variance is `O(ε²)`,
uniformly over all vortices of degree `m` and all cutoffs with a given threshold.

The flux model of `TauCeti.Analysis.PDE.SeibergWitten.DiscCharge.VortexSlice.Basic` serves slices
of the curvature current `i F_a`; the slices of `Θ` differ from those by the exact form
`d(χ(|α|²) τ)`, whose `L¹` norm does not shrink as `ε → 0`, so they need this model.

* **Nonnegativity.** The density is nonnegative because `Θ(1, i)` is
  (`TauCeti.SeibergWitten.vortexCutoffSliceDensity_nonneg`), so the negative slice measure vanishes
  (`TauCeti.SeibergWitten.negSliceMeasure_vortexCutoffSliceDensity`).
* **Support.** A point where `Θ ≠ 0` has `|α|² ≤ c`, hence lies within a distance `ρ`, depending
  only on `m` and the threshold `c`, of a zero
  (`TauCeti.Vortex.one_sub_lt_normSq_of_forall_le_norm_sub`).
  So once `ε |a| ≤ R₀` for the zeros and `R₀ + ε ρ ≤ R`, the dilated slice lies in `B_R`.
* **Moments.** Its moments are then the power sums of `ε D`, by the moments of the cutoff current
  of a vortex (`TauCeti.Vortex.integral_cutoffCurrent_connectionForm_smul_eval_eq`) and a change of
  variables (`TauCeti.SeibergWitten.exists_moment_vortexCutoffSliceDensity_eq`).
* **Newton variance.** On the support one factor of `∏_{a ∈ D} (W - ε a)` is at most `ε ρ` and the
  others are bounded, which bounds the Newton variance by `C ε²`
  (`exists_integral_norm_eval_newtonPolynomial_sq_posSliceMeasure_vortexCutoffSliceDensity_le`).
  Collisions and every separation scale of the zeros are included.

Consequently the compact moment lemma applies to every slice of mass `m` and small negative mass
that is close in `L¹` to a dilated cutoff-current slice of a vortex at a small scale `ε`
(`exists_forall_abs_setIntegral_mul_sub_sum_roots_le_of_vortexCutoffSliceDensity`).

## Main definitions

* `TauCeti.SeibergWitten.vortexCutoffSliceDensity χ x ε`: the cutoff-current slice density of the
  plane vortex `x` dilated by `ε`.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918.
* C. H. Taubes, *Gr ⇒ SW: from pseudo-holomorphic curves to Seiberg–Witten solutions*,
  J. Differential Geom. 51 (1999), 203–334.
-/

public section

noncomputable section

open MeasureTheory Filter Topology Metric Set Polynomial Real Complex
open scoped ContDiff

namespace TauCeti.SeibergWitten

open Vortex

variable {χ : ℝ → ℝ} {x : ℂ → EuclideanSpace ℝ (Fin 4)} {ε R : ℝ}

/-! ### The dilated cutoff-current slice -/

/-- The **cutoff-current slice density of the plane vortex `x` dilated by `ε`**: the slice density
`TauCeti.SeibergWitten.sliceDensity` of the cutoff current of `x` along the disc `W ↦ ε⁻¹ W`. At
`W = ε w` it is `Θ_w(1, i) / ε²` (`TauCeti.SeibergWitten.vortexCutoffSliceDensity_smul`). -/
def vortexCutoffSliceDensity (χ : ℝ → ℝ) (x : ℂ → EuclideanSpace ℝ (Fin 4)) (ε : ℝ) : ℂ → ℝ :=
  sliceDensity χ (connectionForm x) (sectionValue x) fun W ↦ ε⁻¹ • W

theorem vortexCutoffSliceDensity_def (χ : ℝ → ℝ) (x : ℂ → EuclideanSpace ℝ (Fin 4)) (ε : ℝ) :
    vortexCutoffSliceDensity χ x ε =
      sliceDensity χ (connectionForm x) (sectionValue x) fun W ↦ ε⁻¹ • W :=
  (rfl)

/-- At the dilated point `ε w`, the density is the cutoff current on `(1, i)` at `w` divided by
`ε²`. -/
theorem vortexCutoffSliceDensity_smul (hε : ε ≠ 0) (w : ℂ) :
    vortexCutoffSliceDensity χ x ε (ε • w) =
      cutoffCurrent χ (connectionForm x) (sectionValue x) w ![1, I] / ε ^ 2 := by
  have hfd : fderiv ℝ (fun W : ℂ ↦ ε⁻¹ • W) (ε • w) = ε⁻¹ • ContinuousLinearMap.id ℝ ℂ :=
    ((hasFDerivAt_id (ε • w)).const_smul ε⁻¹).fderiv
  rw [vortexCutoffSliceDensity_def, sliceDensity_def, hfd, inv_smul_smul₀ hε,
    ContinuousAlternatingMap.compContinuousLinearMap_apply]
  have h : ⇑(ε⁻¹ • ContinuousLinearMap.id ℝ ℂ) ∘ ![1, I] = fun i ↦ ε⁻¹ • ![1, I] i := rfl
  rw [h, ContinuousAlternatingMap.map_smul_univ]
  simp [Finset.prod_const, div_eq_inv_mul]

/-- The dilated cutoff-current slice density is continuous. -/
theorem continuous_vortexCutoffSliceDensity (hx : ContDiff ℝ 2 x) (hχ : ContDiff ℝ 1 χ)
    (hχ₀ : χ =ᶠ[𝓝 0] 0) (ε : ℝ) : Continuous (vortexCutoffSliceDensity χ x ε) := by
  have hc (i : Fin 4) : ContDiff ℝ 2 fun w ↦ x w i := (contDiff_piLp 2).1 hx i
  exact continuous_sliceDensity (contDiff_sectionValue (hc 2) (hc 3))
    (contDiff_connectionForm (hx.of_le one_le_two)) hχ hχ₀ (contDiff_id.const_smul ε⁻¹)

/-- The dilated cutoff-current slice density of a vortex with `|α| → 1` at infinity is
nonnegative, for a nondecreasing differentiable cutoff vanishing near `0` and equal to `1` on
`(c, ∞)`. -/
theorem vortexCutoffSliceDensity_nonneg (hx : ContDiff ℝ 2 x) (hsol : ∀ z, equation x z = 0)
    (hlim : Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1))
    (hχ : Differentiable ℝ χ) (hχ₀ : χ =ᶠ[𝓝 0] 0) (hχm : Monotone χ) {c : ℝ}
    (hχ₁ : EqOn χ 1 (Ioi c)) (hε : ε ≠ 0) (W : ℂ) : 0 ≤ vortexCutoffSliceDensity χ x ε W := by
  obtain ⟨w, rfl⟩ : ∃ w, W = ε • w := ⟨ε⁻¹ • W, (smul_inv_smul₀ hε W).symm⟩
  rw [vortexCutoffSliceDensity_smul hε]
  exact div_nonneg (cutoffCurrent_connectionForm_apply_one_I_nonneg hx hsol hlim hχ hχ₀ hχm hχ₁ w)
    (sq_nonneg _)

/-- The negative slice measure of the dilated cutoff-current slice of a vortex vanishes. -/
theorem negSliceMeasure_vortexCutoffSliceDensity (hx : ContDiff ℝ 2 x)
    (hsol : ∀ z, equation x z = 0)
    (hlim : Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1))
    (hχ : Differentiable ℝ χ) (hχ₀ : χ =ᶠ[𝓝 0] 0) (hχm : Monotone χ) {c : ℝ}
    (hχ₁ : EqOn χ 1 (Ioi c)) (hε : ε ≠ 0) (R : ℝ) :
    negSliceMeasure (vortexCutoffSliceDensity χ x ε) R = 0 := by
  have h (W : ℂ) : (vortexCutoffSliceDensity χ x ε W)⁻ = 0 :=
    negPart_eq_zero.2 (vortexCutoffSliceDensity_nonneg hx hsol hlim hχ hχ₀ hχm hχ₁ hε W)
  simp [negSliceMeasure_def, h]

/-- Integrals against the dilated density on a disc containing its support are integrals against
the undilated cutoff current: `∫_{B_R} g_ε(W) h(W) dW = ∫ Θ_w(1, i) h(ε w) dw`. -/
private theorem setIntegral_vortexCutoffSliceDensity_smul_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (hε : 0 < ε)
    (hsupp : ∀ w, cutoffCurrent χ (connectionForm x) (sectionValue x) w ![1, I] ≠ 0 →
      ε • w ∈ closedBall (0 : ℂ) R) (h : ℂ → E) :
    ∫ W in closedBall 0 R, vortexCutoffSliceDensity χ x ε W • h W =
      ∫ w, cutoffCurrent χ (connectionForm x) (sectionValue x) w ![1, I] • h (ε • w) := by
  have hdens (w : ℂ) : vortexCutoffSliceDensity χ x ε (ε • w) * ε ^ 2 =
      cutoffCurrent χ (connectionForm x) (sectionValue x) w ![1, I] := by
    rw [vortexCutoffSliceDensity_smul hε.ne', div_mul_cancel₀ _ (pow_ne_zero 2 hε.ne')]
  -- The density vanishes off the disc.
  have hzero (W : ℂ) (hW : W ∉ closedBall (0 : ℂ) R) :
      vortexCutoffSliceDensity χ x ε W • h W = 0 := by
    obtain ⟨w, rfl⟩ : ∃ w, W = ε • w := ⟨ε⁻¹ • W, (smul_inv_smul₀ hε.ne' W).symm⟩
    have hΘ : cutoffCurrent χ (connectionForm x) (sectionValue x) w ![1, I] = 0 :=
      not_not.1 fun hne ↦ hW (hsupp w hne)
    rw [vortexCutoffSliceDensity_smul hε.ne', hΘ, zero_div, zero_smul]
  -- Change variables `W = ε w`; the Jacobian of `w ↦ ε w` on `ℂ` is `ε²`.
  have hcov := Measure.integral_comp_smul_of_nonneg (volume : Measure ℂ)
    (fun W ↦ vortexCutoffSliceDensity χ x ε W • h W) ε (hR := hε.le)
  simp only [Complex.finrank_real_complex] at hcov
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero,
    ← smul_inv_smul₀ (pow_ne_zero 2 hε.ne') (∫ W, vortexCutoffSliceDensity χ x ε W • h W), ← hcov,
    ← integral_smul]
  exact integral_congr_ae (.of_forall fun w ↦ by
    simp only [smul_smul, ← hdens w, mul_comm])

/-- Integrals against the positive slice measure of the dilated density, when its support lies in
`B_R`: `∫ h dμ⁺ = (2π)⁻¹ ∫ Θ_w(1, i) h(ε w) dw`. -/
private theorem integral_posSliceMeasure_vortexCutoffSliceDensity {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (hx : ContDiff ℝ 2 x) (hsol : ∀ z, equation x z = 0)
    (hlim : Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1))
    (hχ : ContDiff ℝ 1 χ) (hχ₀ : χ =ᶠ[𝓝 0] 0) (hχm : Monotone χ) {c : ℝ}
    (hχ₁ : EqOn χ 1 (Ioi c)) (hε : 0 < ε)
    (hsupp : ∀ w, cutoffCurrent χ (connectionForm x) (sectionValue x) w ![1, I] ≠ 0 →
      ε • w ∈ closedBall (0 : ℂ) R) (h : ℂ → E) :
    ∫ W, h W ∂posSliceMeasure (vortexCutoffSliceDensity χ x ε) R =
      (2 * π)⁻¹ •
        ∫ w, cutoffCurrent χ (connectionForm x) (sectionValue x) w ![1, I] • h (ε • w) := by
  have hpos (W : ℂ) : ((vortexCutoffSliceDensity χ x ε W)⁺ / (2 * π)) • h W =
      (2 * π)⁻¹ • (vortexCutoffSliceDensity χ x ε W • h W) := by
    rw [posPart_eq_self.2 (vortexCutoffSliceDensity_nonneg hx hsol hlim
      (hχ.differentiable one_ne_zero) hχ₀ hχm hχ₁ hε.ne' W), smul_smul, div_eq_inv_mul]
  rw [integral_posSliceMeasure (continuous_vortexCutoffSliceDensity hx hχ hχ₀ ε).aemeasurable,
    integral_congr_ae (.of_forall hpos), integral_smul,
    setIntegral_vortexCutoffSliceDensity_smul_eq hε hsupp]

/-- A point where the cutoff current is nonzero has `|α|² ≤ c < 1`, so it lies within distance
`√(m (16 m + 1) / (1 - c))` of a zero; the bound depends only on `m` and `c`. -/
private theorem exists_mem_norm_sub_lt_of_cutoffCurrent_ne_zero (hx : ContDiff ℝ ∞ x)
    (hsol : ∀ z, equation x z = 0) {m : ℕ}
    (hframe : Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1))
    {D : Multiset ℂ} (hD : IsZeroMultiplicity (sectionValue x) (D.count ·))
    (hχ₀ : χ =ᶠ[𝓝 0] 0) {c : ℝ} (hc : c < 1) (hχ₁ : EqOn χ 1 (Ioi c)) {w : ℂ}
    (hw : cutoffCurrent χ (connectionForm x) (sectionValue x) w ![1, I] ≠ 0) :
    ∃ a ∈ D, ‖w - a‖ < √(m * (16 * m + 1) / (1 - c)) := by
  have hs : 4 * (x w 2 ^ 2 + x w 3 ^ 2) ≤ c := le_of_not_gt fun h ↦ hw <| by
    simp [cutoffCurrent_connectionForm_eq_zero_of_lt (hx.of_le (by simp)) hχ₀ hχ₁ h]
  by_contra! h
  have := one_sub_lt_normSq_of_forall_le_norm_sub hx hsol hframe hD (C := 16 * m + 1)
    (by linarith) (sub_pos.2 hc) h
  linarith

/-- For `ε (R₀ + ρ)`-small dilations, the dilated cutoff-current slice of a vortex whose dilated
zeros lie in `B_{R₀}` lies in `B_R`. -/
private theorem smul_mem_closedBall_of_cutoffCurrent_ne_zero (hx : ContDiff ℝ ∞ x)
    (hsol : ∀ z, equation x z = 0) {m : ℕ}
    (hframe : Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1))
    {D : Multiset ℂ} (hD : IsZeroMultiplicity (sectionValue x) (D.count ·))
    (hχ₀ : χ =ᶠ[𝓝 0] 0) {c : ℝ} (hc : c < 1) (hχ₁ : EqOn χ 1 (Ioi c)) {R₀ : ℝ} (hε : 0 ≤ ε)
    (hRD : ∀ a ∈ D, ε * ‖a‖ ≤ R₀) (hR : R₀ + ε * √(m * (16 * m + 1) / (1 - c)) ≤ R) {w : ℂ}
    (hw : cutoffCurrent χ (connectionForm x) (sectionValue x) w ![1, I] ≠ 0) :
    ε • w ∈ closedBall (0 : ℂ) R := by
  obtain ⟨a, ha, hwa⟩ :=
    exists_mem_norm_sub_lt_of_cutoffCurrent_ne_zero hx hsol hframe hD hχ₀ hc hχ₁ hw
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hε]
  have h := norm_le_norm_add_norm_sub' w a
  nlinarith [hRD a ha, mul_le_mul_of_nonneg_left hwa.le hε]

/-- The moments of the dilated cutoff-current slice of a vortex whose dilated support lies in
`B_R` are the power sums of `ε D`. -/
private theorem moment_vortexCutoffSliceDensity_eq (hx : ContDiff ℝ ∞ x)
    (hsol : ∀ z, equation x z = 0) {m : ℕ}
    (hframe : Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1))
    {D : Multiset ℂ} (hD : IsZeroMultiplicity (sectionValue x) (D.count ·))
    (hχ : ContDiff ℝ 1 χ) (hχ₀ : χ =ᶠ[𝓝 0] 0) {c : ℝ} (hc : c < 1) (hχ₁ : EqOn χ 1 (Ioi c))
    (hε : 0 < ε)
    (hsupp : ∀ w, cutoffCurrent χ (connectionForm x) (sectionValue x) w ![1, I] ≠ 0 →
      ε • w ∈ closedBall (0 : ℂ) R) (k : ℕ) :
    ∫ W, W ^ k ∂posSliceMeasure (vortexCutoffSliceDensity χ x ε) R -
        ∫ W, W ^ k ∂negSliceMeasure (vortexCutoffSliceDensity χ x ε) R =
      ((D.map ((ε : ℂ) * ·)).map (· ^ k)).sum := by
  have hx₂ : ContDiff ℝ 2 x := hx.of_le (by simp)
  have hlim := tendsto_normSq_of_tendsto_sectionValue_mul_inv_pow hframe
  have hP := integral_cutoffCurrent_connectionForm_smul_eval_eq hx₂ hsol hlim hD hχ hχ₀ hc hχ₁
    ((C (ε : ℂ) * X) ^ k)
  simp only [eval_pow, eval_mul, eval_C, eval_X] at hP
  rw [integral_posSliceMeasure_sub_integral_negSliceMeasure
    ((continuous_vortexCutoffSliceDensity hx₂ hχ hχ₀ ε).continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)) (continuous_pow k).continuousOn,
    setIntegral_vortexCutoffSliceDensity_smul_eq hε hsupp]
  simp only [Complex.real_smul] at hP ⊢
  rw [hP, Multiset.map_map, Function.comp_def, ← mul_assoc]
  push_cast
  rw [inv_mul_cancel₀ (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)),
    one_mul]

/-- **The moments of a dilated cutoff-current slice.** For every degree `m`, radii `R₀ < R` and
threshold `c < 1` there is `ε₀ > 0` with the following property. Let `x` be a smooth plane vortex
with the degree-`m` end framing and zero divisor `D`, let `χ` be a `C¹` cutoff vanishing near `0`
and equal to `1` on `(c, ∞)`, and let `0 < ε ≤ ε₀` with `ε |a| ≤ R₀` for every zero `a`. Then the
moments of the dilated cutoff-current slice on the closed disc of radius `R` are the power sums of
the dilated zeros: `∫ Wᵏ dμ⁺ - ∫ Wᵏ dμ⁻ = ∑_{a ∈ D} (ε a)ᵏ` for every `k`. In particular its
total mass is `m`. The threshold `ε₀` depends only on `m`, `R₀`, `R` and `c`. -/
theorem exists_moment_vortexCutoffSliceDensity_eq (m : ℕ) {R₀ c : ℝ} (hR : R₀ < R) (hc : c < 1) :
    ∃ ε₀ > 0, ∀ (χ : ℝ → ℝ), ContDiff ℝ 1 χ → χ =ᶠ[𝓝 0] 0 → EqOn χ 1 (Ioi c) →
      ∀ (x : ℂ → EuclideanSpace ℝ (Fin 4)) (D : Multiset ℂ), ContDiff ℝ ∞ x →
      (∀ z, equation x z = 0) →
      Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue x) (D.count ·) →
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → (∀ a ∈ D, ε * ‖a‖ ≤ R₀) → ∀ k : ℕ,
        ∫ W, W ^ k ∂posSliceMeasure (vortexCutoffSliceDensity χ x ε) R -
          ∫ W, W ^ k ∂negSliceMeasure (vortexCutoffSliceDensity χ x ε) R =
            ((D.map ((ε : ℂ) * ·)).map (· ^ k)).sum := by
  set ρ := √(m * (16 * m + 1) / (1 - c))
  refine ⟨(R - R₀) / (ρ + 1), div_pos (sub_pos.2 hR) (by positivity),
    fun χ hχ hχ₀ hχ₁ x D hx hsol hframe hD ε hε hεR hRD k ↦ ?_⟩
  have hsmall : R₀ + ε * ρ ≤ R := by
    have := (le_div_iff₀ (by positivity)).1 hεR
    nlinarith
  exact moment_vortexCutoffSliceDensity_eq hx hsol hframe hD hχ hχ₀ hc hχ₁ hε
    (fun w hw ↦ smul_mem_closedBall_of_cutoffCurrent_ne_zero hx hsol hframe hD hχ₀ hc hχ₁ hε.le
      hRD hsmall hw) k

/-- On the support of the dilated slice the polynomial of the dilated zeros is `O(ε)`: if `w` lies
within `ρ` of a zero `a₀`, `0 ≤ ε ≤ 1` and `ε |a| ≤ R₀` for every zero, then
`|∏_{a ∈ D} (ε w - ε a)| ≤ ε ρ (ρ + 2 R₀ + 1) ^ |D|`. -/
private theorem norm_eval_prod_le {D : Multiset ℂ} {a₀ w : ℂ} {ρ R₀ : ℝ} (ha₀ : a₀ ∈ D)
    (hwa : ‖w - a₀‖ < ρ) (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) (hRD : ∀ a ∈ D, ε * ‖a‖ ≤ R₀) :
    ‖(((D.map ((ε : ℂ) * ·)).map fun t ↦ X - C t).prod).eval (ε • w)‖ ≤
      ε * ρ * (ρ + 2 * R₀ + 1) ^ Multiset.card D := by
  have hρ : 0 ≤ ρ := (norm_nonneg _).trans hwa.le
  have hR₀ : 0 ≤ R₀ := (mul_nonneg hε₀ (norm_nonneg _)).trans (hRD a₀ ha₀)
  have hK : 1 ≤ ρ + 2 * R₀ + 1 := by linarith
  have hnorm (a : ℂ) : ‖(ε : ℂ) * w - ε * a‖ = ε * ‖w - a‖ := by
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hε₀]
  simp only [eval_multiset_prod, Multiset.map_map, Function.comp_def, eval_sub, eval_X, eval_C,
    Complex.real_smul]
  rw [← Multiset.cons_erase ha₀, Multiset.map_cons, Multiset.prod_cons, norm_mul, hnorm,
    Multiset.norm_prod, Multiset.map_map]
  -- Every other factor is at most `ρ + 2 R₀ + 1`.
  have hrest : ((D.erase a₀).map (norm ∘ fun a ↦ (ε : ℂ) * w - ε * a)).prod ≤
      (ρ + 2 * R₀ + 1) ^ Multiset.card (D.erase a₀) := by
    refine (Multiset.prod_map_le_pow_mul_prod_map (q := fun _ ↦ 1) (c := ρ + 2 * R₀ + 1)
      (fun _ _ ↦ norm_nonneg _)
      fun a ha ↦ ?_).trans_eq (by simp)
    have ha := hRD a (Multiset.mem_of_mem_erase ha)
    have h := norm_sub_le_norm_sub_add_norm_sub w a₀ a
    have h' : ‖a₀ - a‖ ≤ ‖a₀‖ + ‖a‖ := norm_sub_le a₀ a
    simp only [hnorm, mul_one]
    nlinarith [hRD a₀ ha₀, mul_le_mul_of_nonneg_left h hε₀, mul_le_mul_of_nonneg_left h' hε₀,
      mul_le_mul_of_nonneg_left hwa.le hε₀, mul_le_of_le_one_left hρ hε₁]
  calc ε * ‖w - a₀‖ * ((D.erase a₀).map (norm ∘ fun a ↦ (ε : ℂ) * w - ε * a)).prod
      ≤ ε * ρ * (ρ + 2 * R₀ + 1) ^ Multiset.card (D.erase a₀) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hwa.le hε₀) hrest
          (Multiset.prod_nonneg fun _ h ↦ by
            obtain ⟨_, _, rfl⟩ := Multiset.mem_map.1 h
            exact norm_nonneg _) (by positivity)
    _ ≤ ε * ρ * (ρ + 2 * R₀ + 1) ^ Multiset.card (a₀ ::ₘ D.erase a₀) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hK (by simp)) (by positivity)

/-- **The Newton variance of a dilated cutoff-current slice.** For every degree `m`, radii
`R₀ < R` and threshold `c < 1` there are `ε₀ > 0` and `C ≥ 0` with the following property. Let `x`
be a smooth plane vortex with the degree-`m` end framing and zero divisor `D`, let `χ` be a
nondecreasing `C¹` cutoff vanishing near `0` and equal to `1` on `(c, ∞)`, and let `0 < ε ≤ ε₀`
with `ε |a| ≤ R₀` for every zero `a`. Then the dilated cutoff-current slice on the closed disc of
radius `R` has Newton variance `∫ |P|² dμ⁺ ≤ C ε²`, where `P` is the Newton polynomial of degree
`m` of its moments. The constants depend only on `m`, `R₀`, `R` and `c`, not on the vortex, on the
configuration of its zeros or on the cutoff. -/
theorem exists_integral_norm_eval_newtonPolynomial_sq_posSliceMeasure_vortexCutoffSliceDensity_le
    (m : ℕ) {R₀ c : ℝ} (hR : R₀ < R) (hc : c < 1) :
    ∃ ε₀ > 0, ∃ C, 0 ≤ C ∧ ∀ (χ : ℝ → ℝ), ContDiff ℝ 1 χ → χ =ᶠ[𝓝 0] 0 → Monotone χ →
      EqOn χ 1 (Ioi c) → ∀ (x : ℂ → EuclideanSpace ℝ (Fin 4)) (D : Multiset ℂ), ContDiff ℝ ∞ x →
      (∀ z, equation x z = 0) →
      Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue x) (D.count ·) →
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → (∀ a ∈ D, ε * ‖a‖ ≤ R₀) →
        ∫ W, ‖(newtonPolynomial (fun k ↦
          ∫ W, W ^ k ∂posSliceMeasure (vortexCutoffSliceDensity χ x ε) R -
            ∫ W, W ^ k ∂negSliceMeasure (vortexCutoffSliceDensity χ x ε) R) m).eval W‖ ^ 2
              ∂posSliceMeasure (vortexCutoffSliceDensity χ x ε) R ≤ C * ε ^ 2 := by
  set ρ := √(m * (16 * m + 1) / (1 - c))
  set K := ρ + 2 * R₀ + 1
  refine ⟨min 1 ((R - R₀) / (ρ + 1)), lt_min one_pos (div_pos (sub_pos.2 hR) (by positivity)),
    m * (ρ * K ^ m) ^ 2, by positivity,
    fun χ hχ hχ₀ hχm hχ₁ x D hx hsol hframe hD ε hε hεε₀ hRD ↦ ?_⟩
  have hε₁ : ε ≤ 1 := hεε₀.trans (min_le_left _ _)
  have hsmall : R₀ + ε * ρ ≤ R := by
    have := (le_div_iff₀ (by positivity)).1 (hεε₀.trans (min_le_right _ _))
    nlinarith
  have hx₂ : ContDiff ℝ 2 x := hx.of_le (by simp)
  have hlim := tendsto_normSq_of_tendsto_sectionValue_mul_inv_pow hframe
  have hm : Multiset.card D = m := hD.card_eq_of_tendsto_mul_inv_pow hframe
  set Θ : ℂ → ℝ := fun w ↦ cutoffCurrent χ (connectionForm x) (sectionValue x) w ![1, I]
  have hΘ₀ (w : ℂ) : 0 ≤ Θ w :=
    cutoffCurrent_connectionForm_apply_one_I_nonneg hx₂ hsol hlim (hχ.differentiable one_ne_zero)
      hχ₀ hχm hχ₁ w
  have hsupp (w : ℂ) (hw : Θ w ≠ 0) : ε • w ∈ closedBall (0 : ℂ) R :=
    smul_mem_closedBall_of_cutoffCurrent_ne_zero hx hsol hframe hD hχ₀ hc hχ₁ hε.le hRD hsmall hw
  -- The moments are the power sums of `ε D`, so the Newton polynomial is `∏_{a ∈ D} (W - ε a)`.
  have hmom := moment_vortexCutoffSliceDensity_eq hx hsol hframe hD hχ hχ₀ hc hχ₁ hε hsupp
  set P := ((D.map ((ε : ℂ) * ·)).map fun t ↦ X - C t).prod
  have hnewton : newtonPolynomial (fun k ↦
      ∫ W, W ^ k ∂posSliceMeasure (vortexCutoffSliceDensity χ x ε) R -
        ∫ W, W ^ k ∂negSliceMeasure (vortexCutoffSliceDensity χ x ε) R) m = P := by
    rw [funext hmom, ← hm, ← Multiset.card_map ((ε : ℂ) * ·) D, newtonPolynomial_sum_map_pow]
  rw [hnewton]
  -- On the support of the slice, `|P (ε w)| ≤ ε ρ K ^ m`.
  have hbound (w : ℂ) : Θ w * ‖P.eval (ε • w)‖ ^ 2 ≤ Θ w * (ε * ρ * K ^ m) ^ 2 := by
    by_cases hw : Θ w = 0
    · simp [hw]
    obtain ⟨a, ha, hwa⟩ :=
      exists_mem_norm_sub_lt_of_cutoffCurrent_ne_zero hx hsol hframe hD hχ₀ hc hχ₁ hw
    have h := norm_eval_prod_le ha hwa hε.le hε₁ hRD
    rw [hm] at h
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h 2) (hΘ₀ w)
  rw [integral_posSliceMeasure_vortexCutoffSliceDensity hx₂ hsol hlim hχ hχ₀ hχm hχ₁ hε hsupp]
  calc (2 * π)⁻¹ • ∫ w, Θ w • ‖P.eval (ε • w)‖ ^ 2
      ≤ (2 * π)⁻¹ • ∫ w, Θ w * (ε * ρ * K ^ m) ^ 2 :=
        smul_le_smul_of_nonneg_left (integral_mono_of_nonneg
          (.of_forall fun w ↦ smul_nonneg (hΘ₀ w) (by positivity))
          ((integrable_cutoffCurrent_connectionForm_apply_one_I hx₂ hlim hχ hχ₀ hc
            hχ₁).mul_const _)
          (.of_forall hbound)) (by positivity)
    _ = m * (ρ * K ^ m) ^ 2 * ε ^ 2 := by
        rw [integral_mul_const, integral_cutoffCurrent_connectionForm_apply_one_I hx₂ hsol hlim hD
          hχ hχ₀ hc hχ₁, hm, smul_eq_mul]
        field_simp

/-- **The compact moment lemma for slices close to dilated cutoff-current slices.** Given `m`,
radii `0 ≤ R₀ < R`, a threshold `c < 1` and an accuracy `η > 0`, there are thresholds `ε₀ > 0` and
`δ > 0` with the following property. Let `x` be a smooth plane vortex with the degree-`m` end
framing and zero divisor `D`, let `χ` be a nondecreasing `C¹` cutoff vanishing near `0` and equal
to `1` on `(c, ∞)`, let `0 < ε ≤ ε₀` with `ε |a| ≤ R₀` for every zero `a`, and let `f` be a density
integrable on the closed disc of radius `R` whose normalized slice has total mass `m` and negative
mass at most `δ`, within `δ` in `L¹` (normalized by `2π`) of the dilated cutoff-current slice
density of `x`. Then for every `1`-Lipschitz `φ : ℂ → ℝ` bounded by `1`, the integral of `φ`
against the normalized slice of `f` is within `η` of the sum of `φ` over the roots of the Newton
polynomial of its moments. The thresholds depend only on `m`, `R₀`, `R`, `c` and `η`. -/
theorem exists_forall_abs_setIntegral_mul_sub_sum_roots_le_of_vortexCutoffSliceDensity
    (m : ℕ) {R₀ c : ℝ} (hR₀ : 0 ≤ R₀) (hR : R₀ < R) (hc : c < 1) {η : ℝ} (hη : 0 < η) :
    ∃ ε₀ > 0, ∃ δ > 0, ∀ (χ : ℝ → ℝ), ContDiff ℝ 1 χ → χ =ᶠ[𝓝 0] 0 → Monotone χ →
      EqOn χ 1 (Ioi c) → ∀ (x : ℂ → EuclideanSpace ℝ (Fin 4)) (D : Multiset ℂ), ContDiff ℝ ∞ x →
      (∀ z, equation x z = 0) →
      Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue x) (D.count ·) →
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → (∀ a ∈ D, ε * ‖a‖ ≤ R₀) →
      ∀ f : ℂ → ℝ, IntegrableOn f (closedBall 0 R) →
      (posSliceMeasure f R).real univ - (negSliceMeasure f R).real univ = m →
      (negSliceMeasure f R).real univ ≤ δ →
      (2 * π)⁻¹ * ∫ w in closedBall 0 R, |f w - vortexCutoffSliceDensity χ x ε w| ≤ δ →
      ∀ φ : ℂ → ℝ, LipschitzWith 1 φ → (∀ w, |φ w| ≤ 1) →
        |(2 * π)⁻¹ * (∫ w in closedBall 0 R, f w * φ w) -
          ((newtonPolynomial (fun k ↦ ∫ w, w ^ k ∂posSliceMeasure f R -
            ∫ w, w ^ k ∂negSliceMeasure f R) m).roots.map φ).sum| ≤ η := by
  obtain ⟨δ, hδ, h⟩ := exists_forall_abs_setIntegral_mul_sub_sum_roots_le_of_integral_abs_sub_le m
    (hR₀.trans hR.le) m hη
  obtain ⟨ε₁, hε₁, C, hC₀, hC⟩ :=
    exists_integral_norm_eval_newtonPolynomial_sq_posSliceMeasure_vortexCutoffSliceDensity_le m hR
      hc
  obtain ⟨ε₂, hε₂, hmom⟩ := exists_moment_vortexCutoffSliceDensity_eq (R := R) m hR hc
  refine ⟨min (min ε₁ ε₂) (min 1 (δ / (C + 1))), by positivity, δ, hδ,
    fun χ hχ hχ₀ hχm hχ₁ x D hx hsol hframe hD ε hε₀ hε hRD f hf hmass hneg hfg φ hφ hφb ↦ ?_⟩
  have hε₁' : ε ≤ ε₁ := hε.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hε₂' : ε ≤ ε₂ := hε.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hε1 : ε ≤ 1 := hε.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hx₂ : ContDiff ℝ 2 x := hx.of_le (by simp)
  have hχd : Differentiable ℝ χ := hχ.differentiable one_ne_zero
  have hlim := tendsto_normSq_of_tendsto_sectionValue_mul_inv_pow hframe
  have hg : IntegrableOn (vortexCutoffSliceDensity χ x ε) (closedBall 0 R) :=
    (continuous_vortexCutoffSliceDensity hx₂ hχ hχ₀ ε).continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)
  -- The Newton variance of the model is at most `C ε² ≤ C ε ≤ δ`.
  have hvar : C * ε ^ 2 ≤ δ := by
    have h₁ : ε * (C + 1) ≤ δ :=
      (le_div_iff₀ (by positivity)).1 (hε.trans ((min_le_right _ _).trans (min_le_right _ _)))
    nlinarith [mul_le_mul_of_nonneg_left (pow_le_of_le_one hε₀.le hε1 two_ne_zero) hC₀]
  -- The model has no negative part and total mass `m`.
  have hneg₀ := negSliceMeasure_vortexCutoffSliceDensity hx₂ hsol hlim hχd hχ₀ hχm hχ₁ hε₀.ne' R
  have hV : (2 * π)⁻¹ * ∫ w in closedBall 0 R, |vortexCutoffSliceDensity χ x ε w| ≤ m := by
    have h0 := hmom χ hχ hχ₀ hχ₁ x D hx hsol hframe hD ε hε₀ hε₂' hRD 0
    have hm : Multiset.card D = m := hD.card_eq_of_tendsto_mul_inv_pow hframe
    simp only [pow_zero, integral_const, hneg₀, measureReal_zero_apply, zero_smul, sub_zero,
      Multiset.map_map, Function.comp_def, Multiset.map_const', Multiset.sum_replicate,
      hm, nsmul_eq_mul, mul_one, Complex.real_smul] at h0
    rw [← measureReal_posSliceMeasure_add_measureReal_negSliceMeasure hg, hneg₀,
      measureReal_zero_apply, add_zero]
    have h0' : (posSliceMeasure (vortexCutoffSliceDensity χ x ε) R).real univ = m := by
      exact_mod_cast h0
    exact h0'.le
  exact h f (vortexCutoffSliceDensity χ x ε) hf hg hmass hneg hV
    ((hC χ hχ hχ₀ hχm hχ₁ x D hx hsol hframe hD ε hε₀ hε₁' hRD).trans hvar) hfg φ hφ hφb

end TauCeti.SeibergWitten

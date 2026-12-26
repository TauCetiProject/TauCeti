/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Carleson.Area.Integral
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.MeasureTheory.Integral.Lebesgue.Norm
import TauCeti.MeasureTheory.Integral.Prod.Basic

/-!
# The area functional of a tent space

Let `X` be a pseudometric space with a measure `μ`. The **area functional** `A_α(F)` of aperture `α`
of a function `F` on `X × ℝ` is the square root of the integral of `‖F p‖ₑ² / μ (B(p.1, α * p.2))`
over the cone `Γ_α(x)` (`TauCeti.Carleson.coneAt`), with respect to `μ.upperHalfSpaceMeasure`, which
is `dμ dt / t` on `X × (0, ∞)`. For `0 < p < ∞` the tent space `T^p₂` consists of the
measurable functions `F` for which `A(F)` lies in `L^p`; the space `T^∞₂` is defined by a Carleson
condition on `‖F ·‖ₑ²`.

## Main definition

* `MeasureTheory.Measure.areaFunctional`: the area functional of aperture `α`.

## Main results

* `MeasureTheory.Measure.areaFunctional_mono_ae`, `MeasureTheory.Measure.areaFunctional_congr_ae`:
  the area functional is monotone in `‖F ·‖ₑ`, and it depends on `‖F ·‖ₑ` only up to null sets.
* `MeasureTheory.Measure.areaFunctional_add_le`, `MeasureTheory.Measure.areaFunctional_const_smul`:
  `A_α(F + G) ≤ A_α(F) + A_α(G)` if `‖G ·‖ₑ` is a.e. measurable, `μ` is s-finite and the distance is
  measurable, and `A_α(c • F) = ‖c‖ₑ * A_α(F)` for scalars `c` with `‖c‖ₑ ≠ ∞`.
* `MeasureTheory.Measure.measurable_areaFunctional`: the area functional of every `F` is measurable,
  if `μ` is s-finite and the distance is measurable.
* `MeasureTheory.Measure.lintegral_areaFunctional_sq`: the identity `T²₂ = L²(dμ dt / t)`,
  `∫⁻ x, A_α(F) x ^ 2 ∂μ = ∫⁻ p, ‖F p‖ₑ ^ 2 ∂μ.upperHalfSpaceMeasure`, for `0 < α`, `μ` finite on
  balls, and `X` second countable with measurable open sets.
* `MeasureTheory.Measure.setLIntegral_enorm_sq_le_mul_setLIntegral_areaFunctional_sq`: under the
  same conditions, if `S` is measurable and every ball `B(y, α * t)` with `(y, t) ∈ S` and `0 < t`
  has measure at most `c` times that of its part in `T`, then the integral of `‖F ·‖ₑ²` over `S` is
  at most `c` times the integral of `A_α(F)²` over `T`. For `S = X × ℝ` and `T = X` this is one half
  of the identity `T²₂ = L²(dμ dt / t)` (`lintegral_areaFunctional_sq`); the bound for smaller sets
  is used in the duality inequality for tent spaces
  (`TauCeti.IsDoubling.lintegral_enorm_mul_enorm_le_carlesonNorm_mul_lintegral_areaFunctional`).

## References

* R. R. Coifman, Y. Meyer, E. M. Stein, *Some new function spaces and their applications to
  harmonic analysis*, J. Funct. Anal. **62** (1985), 304–335.
-/

public section

open MeasureTheory Metric Set TauCeti.Carleson
open scoped ENNReal

namespace MeasureTheory.Measure

variable {X E : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [ENorm E] {μ : Measure X}

/-- The **area functional** `A_α(F)(x)` of aperture `α`: the square root of the integral of
`‖F p‖ₑ² / μ (B(p.1, α * p.2))` over the cone `Γ_α(x)`, with respect to
`μ.upperHalfSpaceMeasure`. -/
noncomputable def areaFunctional (μ : Measure X) (α : ℝ) (F : X × ℝ → E) (x : X) : ℝ≥0∞ :=
  (∫⁻ p in coneAt α x, ‖F p‖ₑ ^ 2 / μ (ball p.1 (α * p.2)) ∂μ.upperHalfSpaceMeasure) ^
    (1 / 2 : ℝ)

/-- The area functional is the square root of the integral of `‖F p‖ₑ² / μ (B(p.1, α * p.2))`
over the cone `Γ_α(x)`. -/
theorem areaFunctional_def (μ : Measure X) (α : ℝ) (F : X × ℝ → E) (x : X) :
    μ.areaFunctional α F x =
      (∫⁻ p in coneAt α x, ‖F p‖ₑ ^ 2 / μ (ball p.1 (α * p.2)) ∂μ.upperHalfSpaceMeasure) ^
        (1 / 2 : ℝ) :=
  (rfl)

/-- The square of the area functional is the integral of `‖F p‖ₑ² / μ (B(p.1, α * p.2))` over the
cone `Γ_α(x)`, with respect to `μ.upperHalfSpaceMeasure`. -/
theorem areaFunctional_sq (μ : Measure X) (α : ℝ) (F : X × ℝ → E) (x : X) :
    μ.areaFunctional α F x ^ 2 =
      ∫⁻ p in coneAt α x, ‖F p‖ₑ ^ 2 / μ (ball p.1 (α * p.2)) ∂μ.upperHalfSpaceMeasure := by
  rw [areaFunctional_def, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- The area functional of the zero function is zero. -/
@[simp]
theorem areaFunctional_zero {E' : Type*} [TopologicalSpace E'] [ESeminormedAddMonoid E']
    (μ : Measure X) (α : ℝ) : μ.areaFunctional α (0 : X × ℝ → E') = 0 := by
  ext x
  simp [areaFunctional_def]

/-- **Monotonicity of the area functional.** If `‖F ·‖ₑ ≤ ‖G ·‖ₑ` holds
`μ.upperHalfSpaceMeasure`-almost everywhere, then `A_α(F) ≤ A_α(G)` holds everywhere. The values of
`F` and `G` may lie in different spaces. -/
theorem areaFunctional_mono_ae {E' : Type*} [ENorm E'] {F : X × ℝ → E} {G : X × ℝ → E'}
    (h : ∀ᵐ p ∂μ.upperHalfSpaceMeasure, ‖F p‖ₑ ≤ ‖G p‖ₑ) (α : ℝ) :
    μ.areaFunctional α F ≤ μ.areaFunctional α G := fun _ =>
  ENNReal.rpow_le_rpow (lintegral_mono_ae <| (ae_restrict_of_ae h).mono fun _ hp =>
    ENNReal.div_le_div_right (pow_le_pow_left₀ zero_le hp 2) _) (by norm_num)

/-- If `‖F ·‖ₑ = ‖G ·‖ₑ` holds `μ.upperHalfSpaceMeasure`-almost everywhere, then `F` and `G` have
the same area functional. -/
theorem areaFunctional_congr_ae {E' : Type*} [ENorm E'] {F : X × ℝ → E} {G : X × ℝ → E'}
    (h : ∀ᵐ p ∂μ.upperHalfSpaceMeasure, ‖F p‖ₑ = ‖G p‖ₑ) (α : ℝ) :
    μ.areaFunctional α F = μ.areaFunctional α G :=
  (areaFunctional_mono_ae (h.mono fun _ hp => hp.le) α).antisymm
    (areaFunctional_mono_ae (h.mono fun _ hp => hp.ge) α)

/-- **Subadditivity of the area functional.** Let `μ` be s-finite and let the distance be a
measurable function on `X × X`, as it is when `X` is second countable and its open sets are
measurable. If `‖G ·‖ₑ` is `μ.upperHalfSpaceMeasure`-a.e. measurable, then
`A_α(F + G)(x) ≤ A_α(F)(x) + A_α(G)(x)` for every `F`, measurable or not, and every `x`. -/
theorem areaFunctional_add_le {E' : Type*} [TopologicalSpace E'] [ESeminormedAddMonoid E']
    [SFinite μ] (hd : Measurable fun q : X × X => dist q.1 q.2) (F : X × ℝ → E') {G : X × ℝ → E'}
    (hG : AEMeasurable (fun p => ‖G p‖ₑ) μ.upperHalfSpaceMeasure) (α : ℝ) (x : X) :
    μ.areaFunctional α (F + G) x ≤ μ.areaFunctional α F x + μ.areaFunctional α G x := by
  let w : X × ℝ → ℝ≥0∞ := fun p => (μ (ball p.1 (α * p.2)))⁻¹ ^ (2⁻¹ : ℝ)
  have hw : Measurable w := (measurable_measure_ball_mul hd α).inv.pow_const _
  have hsq (b : ℝ≥0∞) : (b ^ (2⁻¹ : ℝ)) ^ 2 = b := by
    rw [← ENNReal.rpow_two, ENNReal.rpow_inv_rpow two_ne_zero]
  -- `A_α(H)(x)²` is the integral of `(‖H‖ₑ * w)²` over the cone, so Minkowski's inequality applies.
  have h (H : X × ℝ → E') : ∫⁻ p in coneAt α x, (‖H p‖ₑ * w p) ^ 2 ∂μ.upperHalfSpaceMeasure =
      μ.areaFunctional α H x ^ 2 := by
    simp only [areaFunctional_sq, w, mul_pow, hsq, div_eq_mul_inv]
  refine (ENNReal.rpow_le_rpow_iff two_pos).1 ?_
  rw [ENNReal.rpow_two, ENNReal.rpow_two, ← h]
  exact (lintegral_mono fun p => pow_le_pow_left
    ((mul_le_mul' (eNorm_add_le (F p) (G p)) le_rfl).trans_eq (add_mul _ _ _)) 2).trans
      (TauCeti.lintegral_add_sq_le_of_le (hG.mul hw.aemeasurable).restrict (h F).le (h G).le)

/-- **Homogeneity of the area functional.** `A_α(c • F)(x) = ‖c‖ₑ * A_α(F)(x)` for every scalar `c`
with `‖c‖ₑ ≠ ∞` and every `F`, measurable or not. -/
theorem areaFunctional_const_smul {R : Type*} [ENorm R] [SMul R E] [ENormSMulClass R E]
    (μ : Measure X) (α : ℝ) {c : R} (hc : ‖c‖ₑ ≠ ∞) (F : X × ℝ → E) (x : X) :
    μ.areaFunctional α (c • F) x = ‖c‖ₑ * μ.areaFunctional α F x := by
  simp only [areaFunctional_def, Pi.smul_apply, eNorm_smul, mul_pow, mul_div_assoc]
  rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top hc),
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.sq_rpow_one_half]

/-- **Measurability of the area functional.** Let `μ` be s-finite and let the distance be a
measurable function on `X × X`, as it is when `X` is second countable and its open sets are
measurable. Then the area functional of every `F : X × ℝ → E`, measurable or not, is measurable. -/
@[fun_prop]
theorem measurable_areaFunctional [SFinite μ] (hd : Measurable fun q : X × X => dist q.1 q.2)
    (α : ℝ) (F : X × ℝ → E) : Measurable (μ.areaFunctional α F) := by
  -- `g` is measurable and has the same integral over every set as the integrand.
  obtain ⟨g, hg, -, hint⟩ := exists_measurable_le_forall_setLIntegral_eq μ.upperHalfSpaceMeasure
    fun p => ‖F p‖ₑ ^ 2 / μ (ball p.1 (α * p.2))
  have hS := measurableSet_setOf_snd_mem_coneAt hd α
  have h := (TauCeti.measurable_setLIntegral_of_measurableSet (R := fun x p => p ∈ coneAt α x) hS
    (hg.aemeasurable (μ := μ.upperHalfSpaceMeasure))).pow_const (1 / 2 : ℝ)
  simp only [ofPred_mem_eq, ← hint] at h
  exact h

/-- **Localized bound for the area functional.** Let `X` be second countable with measurable open
sets, let `μ` be finite on balls, and let `0 < α`. Let `S ⊆ X × ℝ` be measurable and let `T ⊆ X` be
such that `μ (B(y, α * t)) ≤ c * μ (B(y, α * t) ∩ T)` for every `(y, t) ∈ S` with `0 < t`. Then, for
every `F : X × ℝ → E`, measurable or not, the integral of `‖F ·‖ₑ²` over `S` with respect to
`μ.upperHalfSpaceMeasure` is at most `c` times the integral of `A_α(F)²` over `T`. -/
theorem setLIntegral_enorm_sq_le_mul_setLIntegral_areaFunctional_sq [OpensMeasurableSpace X]
    [SecondCountableTopology X] (hfin : ∀ (x : X) (r : ℝ), μ (ball x r) ≠ ∞) {α : ℝ} (hα : 0 < α)
    (F : X × ℝ → E) {S : Set (X × ℝ)} (hS : MeasurableSet S) {T : Set X} {c : ℝ≥0∞}
    (hST : ∀ p ∈ S, 0 < p.2 → μ (ball p.1 (α * p.2)) ≤ c * μ (ball p.1 (α * p.2) ∩ T)) :
    ∫⁻ p in S, ‖F p‖ₑ ^ 2 ∂μ.upperHalfSpaceMeasure ≤
      c * ∫⁻ x in T, μ.areaFunctional α F x ^ 2 ∂μ := by
  have : IsLocallyFiniteMeasure μ :=
      Measure.isLocallyFiniteMeasure_of_forall_measure_ball_ne_top one_pos (fun x => hfin x 1)
  -- `g` is measurable, vanishes outside `S`, and has the integrals of `1_S ‖F‖² / μ(B)`.
  obtain ⟨g, hg, hgF, hint⟩ := exists_measurable_le_forall_setLIntegral_eq μ.upperHalfSpaceMeasure
    fun p => S.indicator (fun q => ‖F q‖ₑ ^ 2) p / μ (ball p.1 (α * p.2))
  have hball (p : X × ℝ) : g p * μ (ball p.1 (α * p.2) ∩ univ) ≤
      g p * (c • μ) (ball p.1 (α * p.2) ∩ T) := by
    rw [inter_univ, smul_apply, smul_eq_mul]
    by_cases hpS : p ∈ S
    · rcases lt_or_ge 0 p.2 with ht | ht
      · gcongr
        exact hST p hpS ht
      · simp [ball_eq_empty.2 (mul_nonpos_of_nonneg_of_nonpos hα.le ht)]
    · have hp : g p = 0 := by simpa [indicator_of_notMem hpS] using hgF p
      simp [hp]
  calc ∫⁻ p in S, ‖F p‖ₑ ^ 2 ∂μ.upperHalfSpaceMeasure
      = ∫⁻ x, ∫⁻ p in coneAt α x, g p ∂μ.upperHalfSpaceMeasure ∂μ := by
        rw [← lintegral_indicator hS, ← lintegral_setLIntegral_coneAt_div_measure_ball hfin hα
          (S.indicator fun q => ‖F q‖ₑ ^ 2)]
        exact lintegral_congr fun x => hint _
    _ = ∫⁻ p, g p * μ (ball p.1 (α * p.2) ∩ univ) ∂μ.upperHalfSpaceMeasure := by
        rw [← setLIntegral_setLIntegral_coneAt (μ := μ) (ν := μ.upperHalfSpaceMeasure)
          measurable_dist hg.aemeasurable α univ, Measure.restrict_univ]
    _ ≤ ∫⁻ p, g p * (c • μ) (ball p.1 (α * p.2) ∩ T) ∂μ.upperHalfSpaceMeasure :=
        lintegral_mono hball
    _ = c * ∫⁻ x in T, ∫⁻ p in coneAt α x, g p ∂μ.upperHalfSpaceMeasure ∂μ := by
        rw [← setLIntegral_setLIntegral_coneAt (μ := c • μ) (ν := μ.upperHalfSpaceMeasure)
          measurable_dist hg.aemeasurable α T, Measure.restrict_smul, lintegral_smul_measure,
          smul_eq_mul]
    _ ≤ c * ∫⁻ x in T, μ.areaFunctional α F x ^ 2 ∂μ := by
        gcongr with x
        rw [areaFunctional_sq]
        exact lintegral_mono fun p => (hgF p).trans <|
          ENNReal.div_le_div_right (indicator_le_self _ _ _) _

/-- **The identity `T²₂ = L²(dμ dt / t)` for the area functional.** Let `X` be second countable
with measurable open sets, let `μ` be finite on balls, and let `0 < α`. Then, for every
`F : X × ℝ → E`, the integral of `A_α(F)²` equals the integral of `‖F ·‖ₑ²` with respect to
`μ.upperHalfSpaceMeasure`. -/
theorem lintegral_areaFunctional_sq [OpensMeasurableSpace X] [SecondCountableTopology X]
    (hfin : ∀ (x : X) (r : ℝ), μ (ball x r) ≠ ∞) {α : ℝ} (hα : 0 < α) (F : X × ℝ → E) :
    ∫⁻ x, μ.areaFunctional α F x ^ 2 ∂μ = ∫⁻ p, ‖F p‖ₑ ^ 2 ∂μ.upperHalfSpaceMeasure := by
  simp_rw [areaFunctional_sq]
  exact lintegral_setLIntegral_coneAt_div_measure_ball hfin hα _

end MeasureTheory.Measure

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.WithDensity
public import TauCeti.MeasureTheory.Measure.Carleson.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.MaximalFunction.Doubling.Basic
import TauCeti.MeasureTheory.Measure.InterBall

/-!
# Tent spaces and Coifman–Meyer–Stein duality

Let `(X, d, μ)` be a space of homogeneous type, that is, a pseudometric space equipped with a
locally finite, open-positive doubling measure `μ` with doubling constant `D`
(`TauCeti.IsDoubling μ D`). On the upper half-space `X × (0, ∞)` we equip `X × ℝ` with the
product measure `d(tentMeasure μ)(y, t) = dμ(y) dt / t` (`TauCeti.Carleson.tentMeasure`).

For `F : X × ℝ → E`:

* The **Lusin area functional** is
  `A(F)(x) = (∫⁻ p ∈ Γ(x), ‖F p‖ₑ² / μ(B(p.1, p.2)) ∂(tentMeasure μ))^(1/2)`
  (`TauCeti.Carleson.lusinAreaFunctional`). On `ℝⁿ` with Lebesgue measure, `μ(B(y, t)) = ωₙ tⁿ`, so
  this
  is the classical area integral up to the dimensional constant `ωₙ^{-1/2}`, and on any space of
  homogeneous type it satisfies the exact `T²₂` isometry `∫⁻ A(F)² ∂μ = ∫⁻ ‖F‖ₑ² ∂(tentMeasure μ)`.
* The **Carleson functional** is
  `C(F)(x) = sup_{B ∋ x} (μ(B)⁻¹ ∫⁻ p ∈ S(B), ‖F p‖ₑ² ∂(tentMeasure μ))^(1/2)`
  (`TauCeti.Carleson.carlesonFunctional`).
* The tent spaces `T¹₂` (`TauCeti.Carleson.MemTentOne`) and `T^∞₂`
  (`TauCeti.Carleson.MemTentInfty`) consist of
  functions with `A(F) ∈ L¹(μ)` and with `‖F‖ₑ² dμ dt / t` a Carleson measure, respectively.
* A **`T¹₂`-atom** (`TauCeti.Carleson.IsTentAtom`) is supported in a Carleson box `S(B(c, r))` with
  `∫⁻ ‖F‖ₑ² ∂(tentMeasure μ) ≤ μ(B(c, r))⁻¹`.

## Main results

* `TauCeti.Carleson.lowerSemicontinuous_measure_ball` and
  `TauCeti.Carleson.measurable_measure_ball`:
  `(y, t) ↦ μ(B(y, t))` is lower semicontinuous, hence Borel measurable.
* `TauCeti.Carleson.lintegral_lusinAreaFunctional_sq`: the exact `T²₂` isometry
  `∫⁻ x, A(F)(x)² ∂μ = ∫⁻ p, ‖F p‖ₑ² ∂(tentMeasure μ)`.
* `TauCeti.Carleson.iSup_carlesonFunctional_eq_carlesonNorm_rpow`:
  `sup_x C(F)(x) = ‖tentL2Measure μ F‖_C^(1/2)`.
* `TauCeti.Carleson.IsTentAtom.lintegral_lusinAreaFunctional_le` and
  `TauCeti.Carleson.IsTentAtom.memTentOne`: every `T¹₂`-atom satisfies
  `∫⁻ x, A(α)(x) ∂μ ≤ D^(1/2)` and therefore belongs to `T¹₂`.
* `TauCeti.Carleson.memTentInfty_indicator_strip`: constant functions supported on the strip
  `X × (1, 2)` belong to `T^∞₂`.

The Coifman–Meyer–Stein `T¹₂`–`T^∞₂` duality inequality is proved in
`TauCeti.MeasureTheory.Function.TentSpace.Duality`.

## References

* R. R. Coifman, Y. Meyer and E. M. Stein, *Some new function spaces and their applications to
  harmonic analysis*, J. Funct. Anal. **62** (1985), 304–335.
* E. M. Stein, *Harmonic Analysis: Real-Variable Methods, Orthogonality, and Oscillatory
  Integrals*, Princeton University Press, 1993, Chapter II, §2.5.
-/

public section

namespace TauCeti.Carleson


open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology

section MeasureBall

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- The map `(y, t) ↦ μ(B(y, t))` is lower semicontinuous for every measure `μ`. -/
theorem lowerSemicontinuous_measure_ball (μ : Measure X) :
    LowerSemicontinuous (fun p : X × ℝ => μ (ball p.1 p.2)) := by
  intro p s hs
  beta_reduce at hs ⊢
  rw [← eball_ofReal, Measure.measure_eball_eq_iSup_lt] at hs
  obtain ⟨r', hr'⟩ := lt_iSup_iff.1 hs
  obtain ⟨hr'_lt, hsr'⟩ := lt_iSup_iff.1 hr'
  have hr'_real : r'.toReal < p.2 := ENNReal.toReal_lt_of_lt_ofReal hr'_lt
  rw [← ENNReal.ofReal_toReal hr'_lt.ne_top, eball_ofReal] at hsr'
  set ε : ℝ := p.2 - r'.toReal
  have hε : 0 < ε := sub_pos.2 hr'_real
  filter_upwards [prod_mem_nhds (ball_mem_nhds p.1 (half_pos hε))
    (ball_mem_nhds p.2 (half_pos hε))] with q hq
  refine hsr'.trans_le (measure_mono fun z hz => ?_)
  rw [mem_ball] at hz ⊢
  have hq1 : dist q.1 p.1 < ε / 2 := hq.1
  have hq2 : |q.2 - p.2| < ε / 2 := by simpa [Real.dist_eq] using hq.2
  have hq2' : p.2 - ε / 2 < q.2 := by linarith [(abs_lt.1 hq2).1]
  linarith [dist_triangle z p.1 q.1, dist_comm q.1 p.1]

/-- The map `(y, t) ↦ μ(B(y, t))` is Borel measurable for every measure `μ`. -/
theorem measurable_measure_ball [OpensMeasurableSpace X] (μ : Measure X) :
    Measurable (fun p : X × ℝ => μ (ball p.1 p.2)) :=
  (lowerSemicontinuous_measure_ball μ).measurable

end MeasureBall

section Definitions

variable {X E : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [ENorm E]

/-- The upper half-space measure `dμ(y) dt / t` on `X × (0, ∞)`, realized on `X × ℝ`. -/
noncomputable def tentMeasure (μ : Measure X) : Measure (X × ℝ) :=
  μ.prod ((volume.restrict (Ioi (0 : ℝ))).withDensity (fun t => (ENNReal.ofReal t)⁻¹))

omit [PseudoMetricSpace X] in
/-- Unfolding lemma for `TauCeti.Carleson.tentMeasure`. -/
theorem tentMeasure_def (μ : Measure X) :
    tentMeasure μ =
      μ.prod ((volume.restrict (Ioi (0 : ℝ))).withDensity (fun t => (ENNReal.ofReal t)⁻¹)) :=
  (rfl)

omit [PseudoMetricSpace X] in
/-- `TauCeti.Carleson.tentMeasure` gives zero mass to `{p | p.2 ≤ 0}`. -/
theorem tentMeasure_snd_nonpos {μ : Measure X} :
    tentMeasure μ {p : X × ℝ | p.2 ≤ 0} = 0 := by
  have hEq : {p : X × ℝ | p.2 ≤ 0} = (univ : Set X) ×ˢ Iic (0 : ℝ) := by
    ext p; simp
  rw [hEq, tentMeasure_def, Measure.prod_prod, withDensity_apply _ measurableSet_Iic]
  have hinter : Iic (0 : ℝ) ∩ Ioi 0 = ∅ := by
    ext t; simp only [mem_inter_iff, mem_Iic, mem_Ioi, mem_empty_iff_false, iff_false, not_and]
    intro h1 h2; linarith
  rw [Measure.restrict_restrict measurableSet_Iic, hinter, Measure.restrict_empty,
    lintegral_zero_measure, mul_zero]

/-- The square-function measure `‖F p‖ₑ² d(tentMeasure μ)(p)` on `X × ℝ`. -/
noncomputable def tentL2Measure (μ : Measure X) (F : X × ℝ → E) : Measure (X × ℝ) :=
  (tentMeasure μ).withDensity (fun p => ‖F p‖ₑ ^ 2)

omit [PseudoMetricSpace X] in
/-- Unfolding lemma for `TauCeti.Carleson.tentL2Measure`. -/
theorem tentL2Measure_def (μ : Measure X) (F : X × ℝ → E) :
    tentL2Measure μ F = (tentMeasure μ).withDensity (fun p => ‖F p‖ₑ ^ 2) := (rfl)

omit [PseudoMetricSpace X] in
/-- The square-function measure of the zero function is zero. -/
@[simp]
theorem tentL2Measure_zero {E' : Type*} [SeminormedAddCommGroup E'] (μ : Measure X) :
    tentL2Measure μ (0 : X × ℝ → E') = 0 := by
  simp [tentL2Measure_def]

/-- The **Lusin area functional** of `F : X × ℝ → E` at `x ∈ X`:
`A(F)(x) = (∫⁻ p ∈ Γ(x), ‖F p‖ₑ² / μ(B(p.1, p.2)) ∂(tentMeasure μ))^(1/2)`. -/
noncomputable def lusinAreaFunctional (μ : Measure X) (F : X × ℝ → E) (x : X) : ℝ≥0∞ :=
  (∫⁻ p in nontangentialCone x, ‖F p‖ₑ ^ 2 / μ (ball p.1 p.2) ∂tentMeasure μ) ^ (1 / 2 : ℝ)

/-- Unfolding lemma for `TauCeti.Carleson.lusinAreaFunctional`. -/
theorem lusinAreaFunctional_def (μ : Measure X) (F : X × ℝ → E) (x : X) :
    lusinAreaFunctional μ F x =
      (∫⁻ p in nontangentialCone x, ‖F p‖ₑ ^ 2 / μ (ball p.1 p.2) ∂tentMeasure μ) ^ (1 / 2 : ℝ) :=
  (rfl)

/-- The square of the Lusin area functional as a cone integral. -/
theorem lusinAreaFunctional_sq (μ : Measure X) (F : X × ℝ → E) (x : X) :
    lusinAreaFunctional μ F x ^ 2 =
      ∫⁻ p in nontangentialCone x, ‖F p‖ₑ ^ 2 / μ (ball p.1 p.2) ∂tentMeasure μ := by
  rw [lusinAreaFunctional_def, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- The Lusin area functional of the zero function is zero. -/
@[simp]
theorem lusinAreaFunctional_zero {E' : Type*} [SeminormedAddCommGroup E'] (μ : Measure X) (x : X) :
    lusinAreaFunctional μ (0 : X × ℝ → E') x = 0 := by
  simp [lusinAreaFunctional_def]

/-- The **Carleson functional** of `F : X × ℝ → E` at `x ∈ X`:
`C(F)(x) = sup_{B ∋ x} (tentL2Measure μ F (S(B)) / μ(B))^(1/2)`. -/
noncomputable def carlesonFunctional (μ : Measure X) (F : X × ℝ → E) (x : X) : ℝ≥0∞ :=
  ⨆ (c : X) (r : ℝ) (_ : x ∈ ball c r),
    (tentL2Measure μ F (carlesonBox c r) / μ (ball c r)) ^ (1 / 2 : ℝ)

/-- Unfolding lemma for `TauCeti.Carleson.carlesonFunctional`. -/
theorem carlesonFunctional_def (μ : Measure X) (F : X × ℝ → E) (x : X) :
    carlesonFunctional μ F x =
      ⨆ (c : X) (r : ℝ) (_ : x ∈ ball c r),
        (tentL2Measure μ F (carlesonBox c r) / μ (ball c r)) ^ (1 / 2 : ℝ) := (rfl)

/-- The Carleson functional of the zero function is zero. -/
@[simp]
theorem carlesonFunctional_zero {E' : Type*} [SeminormedAddCommGroup E'] (μ : Measure X) (x : X) :
    carlesonFunctional μ (0 : X × ℝ → E') x = 0 := by
  simp [carlesonFunctional_def]

/-- The Carleson functional is lower semicontinuous for every `F`. -/
theorem lowerSemicontinuous_carlesonFunctional (μ : Measure X) (F : X × ℝ → E) :
    LowerSemicontinuous (carlesonFunctional μ F) := by
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  intro s
  have hEq : carlesonFunctional μ F ⁻¹' Ioi s =
      ⋃ (c : X) (r : ℝ)
        (_ : s < (tentL2Measure μ F (carlesonBox c r) / μ (ball c r)) ^ (1 / 2 : ℝ)),
        ball c r := by
    ext x
    simp only [mem_preimage, mem_Ioi, carlesonFunctional_def, lt_iSup_iff, mem_iUnion,
      exists_prop]
    exact ⟨fun ⟨c, r, hx, hs⟩ => ⟨c, r, hs, hx⟩, fun ⟨c, r, hs, hx⟩ => ⟨c, r, hx, hs⟩⟩
  rw [hEq]
  exact isOpen_iUnion fun c => isOpen_iUnion fun r => isOpen_iUnion fun _ => isOpen_ball

/-- The Carleson functional is Borel measurable for every `F`. -/
theorem measurable_carlesonFunctional [OpensMeasurableSpace X] (μ : Measure X) (F : X × ℝ → E) :
    Measurable (carlesonFunctional μ F) :=
  (lowerSemicontinuous_carlesonFunctional μ F).measurable

/-- The supremum of the Carleson functional equals the square root of the Carleson norm of
`‖F‖ₑ² dμ dt / t`. -/
theorem iSup_carlesonFunctional_eq_carlesonNorm_rpow (μ : Measure X) (F : X × ℝ → E) :
    (⨆ x : X, carlesonFunctional μ F x) =
      carlesonNorm (tentL2Measure μ F) μ ^ (1 / 2 : ℝ) := by
  refine le_antisymm ?_ ?_
  · refine iSup_le fun x => ?_
    rw [carlesonFunctional_def]
    refine iSup_le fun c => iSup_le fun r => iSup_le fun _ => ?_
    exact ENNReal.rpow_le_rpow (div_measure_ball_le_carlesonNorm _ _ c r) (by norm_num)
  · have hsq : carlesonNorm (tentL2Measure μ F) μ ≤
        (⨆ x : X, carlesonFunctional μ F x) ^ (2 : ℝ) := by
      rw [carlesonNorm_le_iff]
      intro c r
      rcases le_or_gt r 0 with hr | hr
      · simp [carlesonBox_eq_empty_of_nonpos hr]
      · have hle : (tentL2Measure μ F (carlesonBox c r) / μ (ball c r)) ^ (1 / 2 : ℝ) ≤
            ⨆ x : X, carlesonFunctional μ F x := by
          refine le_iSup_of_le c ?_
          rw [carlesonFunctional_def]
          exact le_iSup₂_of_le c r (le_iSup_of_le (mem_ball_self hr) le_rfl)
        have hpow := ENNReal.rpow_le_rpow hle (by norm_num : (0 : ℝ) ≤ 2)
        rw [← ENNReal.rpow_mul] at hpow
        norm_num at hpow
        simpa [ENNReal.rpow_two] using hpow
    have hhalf := ENNReal.rpow_le_rpow hsq (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [← ENNReal.rpow_mul] at hhalf
    norm_num at hhalf
    exact hhalf

/-- Membership in the tent space `T¹₂`: `‖F ·‖ₑ` is a.e. measurable and `A(F) ∈ L¹(μ)`. -/
def MemTentOne (μ : Measure X) (F : X × ℝ → E) : Prop :=
  AEMeasurable (fun p => ‖F p‖ₑ) (tentMeasure μ) ∧ ∫⁻ x, lusinAreaFunctional μ F x ∂μ < ∞

/-- Unfolding lemma for `TauCeti.Carleson.MemTentOne`. -/
theorem memTentOne_iff {μ : Measure X} {F : X × ℝ → E} :
    MemTentOne μ F ↔
      AEMeasurable (fun p => ‖F p‖ₑ) (tentMeasure μ) ∧ ∫⁻ x, lusinAreaFunctional μ F x ∂μ < ∞ :=
  Iff.rfl

/-- Membership in the tent space `T^∞₂`: `‖F ·‖ₑ` is a.e. measurable and `‖F‖ₑ² dμ dt / t`
is a Carleson measure. -/
def MemTentInfty (μ : Measure X) (F : X × ℝ → E) : Prop :=
  AEMeasurable (fun p => ‖F p‖ₑ) (tentMeasure μ) ∧ IsCarlesonMeasure (tentL2Measure μ F) μ

/-- Unfolding lemma for `TauCeti.Carleson.MemTentInfty`. -/
theorem memTentInfty_iff {μ : Measure X} {F : X × ℝ → E} :
    MemTentInfty μ F ↔
      AEMeasurable (fun p => ‖F p‖ₑ) (tentMeasure μ) ∧ IsCarlesonMeasure (tentL2Measure μ F) μ :=
  Iff.rfl

/-- A **`T¹₂`-atom** supported in a Carleson box `S(B(c, r))`: `F` vanishes outside
`S(B(c, r))` and satisfies `∫⁻ ‖F‖ₑ² ∂(tentMeasure μ) ≤ μ(B(c, r))⁻¹`. -/
def IsTentAtom [Zero E] (μ : Measure X) (F : X × ℝ → E) : Prop :=
  AEMeasurable (fun p => ‖F p‖ₑ) (tentMeasure μ) ∧
    ∃ (c : X) (r : ℝ), 0 < r ∧ (∀ p, p ∉ carlesonBox c r → F p = 0) ∧
      ∫⁻ p, ‖F p‖ₑ ^ 2 ∂tentMeasure μ ≤ (μ (ball c r))⁻¹

/-- Unfolding lemma for `TauCeti.Carleson.IsTentAtom`. -/
theorem isTentAtom_iff [Zero E] {μ : Measure X} {F : X × ℝ → E} :
    IsTentAtom μ F ↔
      AEMeasurable (fun p => ‖F p‖ₑ) (tentMeasure μ) ∧
        ∃ (c : X) (r : ℝ), 0 < r ∧ (∀ p, p ∉ carlesonBox c r → F p = 0) ∧
          ∫⁻ p, ‖F p‖ₑ ^ 2 ∂tentMeasure μ ≤ (μ (ball c r))⁻¹ :=
  Iff.rfl

end Definitions

section IsometryAndAtoms

variable {X E : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [ENorm E] {μ : Measure X} {D : ℝ≥0}

omit [PseudoMetricSpace X] [OpensMeasurableSpace X] in
instance [SFinite μ] : SFinite (tentMeasure μ) := by
  rw [tentMeasure_def]
  infer_instance

private noncomputable def lusinAreaKernel (μ : Measure X) (g : X × ℝ → ℝ≥0∞) :
    X × (X × ℝ) → ℝ≥0∞ :=
  ({q : X × (X × ℝ) | dist q.2.1 q.1 < q.2.2}).indicator
    (fun q => g q.2 ^ 2 / μ (ball q.2.1 q.2.2))

private theorem measurable_lusinAreaKernel [SecondCountableTopology X] (μ : Measure X)
    {g : X × ℝ → ℝ≥0∞} (hg : Measurable g) :
    Measurable (lusinAreaKernel μ g) :=
  ((hg.comp measurable_snd).pow_const 2 |>.div
    ((measurable_measure_ball μ).comp measurable_snd)).indicator
    (isOpen_lt ((continuous_fst.comp continuous_snd).dist continuous_fst)
      (continuous_snd.comp continuous_snd)).measurableSet

private theorem lusinAreaFunctional_sq_eq_lintegral_lusinAreaKernel
    {F : X × ℝ → E} {g : X × ℝ → ℝ≥0∞}
    (hFg : (fun p => ‖F p‖ₑ) =ᵐ[tentMeasure μ] g) (x : X) :
    lusinAreaFunctional μ F x ^ 2 = ∫⁻ p, lusinAreaKernel μ g (x, p) ∂tentMeasure μ := by
  rw [lusinAreaFunctional_sq, ← lintegral_indicator (measurableSet_nontangentialCone x)]
  refine lintegral_congr_ae ?_
  filter_upwards [hFg] with p hp
  by_cases hxp : dist p.1 x < p.2 <;> simp [lusinAreaKernel, hxp, hp]

omit [OpensMeasurableSpace X] in
private theorem lusinAreaKernel_section_eq_indicator (μ : Measure X) (g : X × ℝ → ℝ≥0∞)
    (p : X × ℝ) :
    (fun x : X => lusinAreaKernel μ g (x, p)) =
      (ball p.1 p.2).indicator (fun _ => g p ^ 2 / μ (ball p.1 p.2)) := by
  ext x
  have hiff : dist p.1 x < p.2 ↔ x ∈ ball p.1 p.2 := by rw [mem_ball, dist_comm]
  by_cases hx : x ∈ ball p.1 p.2 <;> simp [lusinAreaKernel, hx, hiff.mpr, mt hiff.mp]

/-- **Measurability of the Lusin area functional** when `‖F ·‖ₑ` is a.e. measurable. -/
theorem measurable_lusinAreaFunctional [SFinite μ] [SecondCountableTopology X]
    {F : X × ℝ → E} (hF : AEMeasurable (fun p => ‖F p‖ₑ) (tentMeasure μ)) :
    Measurable (lusinAreaFunctional μ F) := by
  obtain ⟨g, hg_meas, hFg⟩ := hF
  have hEq : lusinAreaFunctional μ F =
      fun x => (∫⁻ p, lusinAreaKernel μ g (x, p) ∂tentMeasure μ) ^ (1 / 2 : ℝ) := by
    ext x
    rw [← lusinAreaFunctional_sq_eq_lintegral_lusinAreaKernel hFg x, lusinAreaFunctional_sq,
      lusinAreaFunctional_def]
  rw [hEq]
  exact (measurable_lusinAreaKernel μ hg_meas).lintegral_prod_right'.pow_const (1 / 2 : ℝ)

/-- **Exact `T²₂` isometry.** On a space of homogeneous type,
`∫⁻ x, A(F)(x)² ∂μ = ∫⁻ p, ‖F p‖ₑ² ∂(tentMeasure μ)`. -/
theorem lintegral_lusinAreaFunctional_sq [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (hD : IsDoubling μ D) {F : X × ℝ → E}
    (hF : AEMeasurable (fun p => ‖F p‖ₑ) (tentMeasure μ)) :
    ∫⁻ x, lusinAreaFunctional μ F x ^ 2 ∂μ = ∫⁻ p, ‖F p‖ₑ ^ 2 ∂tentMeasure μ := by
  -- Apply Tonelli's theorem to swap the `x`-integral with the `(y, t)`-integral over `Γ(x)`.
  have : SecondCountableTopology X := secondCountableTopology_of_isDoubling hD
  have : SFinite μ := inferInstance
  obtain ⟨g, hg_meas, hFg⟩ := hF
  calc ∫⁻ x, lusinAreaFunctional μ F x ^ 2 ∂μ
      = ∫⁻ x, ∫⁻ p, lusinAreaKernel μ g (x, p) ∂tentMeasure μ ∂μ :=
        lintegral_congr (lusinAreaFunctional_sq_eq_lintegral_lusinAreaKernel hFg)
    _ = ∫⁻ p, ∫⁻ x, lusinAreaKernel μ g (x, p) ∂μ ∂tentMeasure μ :=
        lintegral_lintegral_swap (measurable_lusinAreaKernel μ hg_meas).aemeasurable
    _ = ∫⁻ p, g p ^ 2 ∂tentMeasure μ := by
        refine lintegral_congr_ae ?_
        have hpos : ∀ᵐ p ∂tentMeasure μ, 0 < p.2 := by
          rw [ae_iff]
          simpa [not_lt] using tentMeasure_snd_nonpos (μ := μ)
        filter_upwards [hpos] with p hp
        rw [lusinAreaKernel_section_eq_indicator, lintegral_indicator measurableSet_ball,
          setLIntegral_const,
          ENNReal.div_mul_cancel (measure_ball_pos μ p.1 hp).ne' (hD.measure_ball_ne_top p.1 p.2)]
    _ = ∫⁻ p, ‖F p‖ₑ ^ 2 ∂tentMeasure μ := by
        refine lintegral_congr_ae ?_
        filter_upwards [hFg] with p hp
        rw [hp]

/-- Localized `L²` bound for `F` on a measurable set `S ⊆ X × ℝ` where every point `p ∈ S`
with `0 < p.2` satisfies the density condition `μ(B(p.1, p.2)) ≤ 2 * μ(B(p.1, p.2) ∩ E')`. -/
theorem setLIntegral_sq_le_two_mul_setLIntegral_lusinAreaFunctional_sq
    [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure] (hD : IsDoubling μ D)
    {F : X × ℝ → E} (hF : AEMeasurable (fun p => ‖F p‖ₑ) (tentMeasure μ))
    {S : Set (X × ℝ)} (hS : MeasurableSet S) {E' : Set X}
    (hdens : ∀ p ∈ S, 0 < p.2 → μ (ball p.1 p.2) ≤ 2 * μ (ball p.1 p.2 ∩ E')) :
    ∫⁻ p in S, ‖F p‖ₑ ^ 2 ∂tentMeasure μ ≤
      2 * ∫⁻ x in E', lusinAreaFunctional μ F x ^ 2 ∂μ := by
  -- Use the density hypothesis `μ(B) ≤ 2 μ(B ∩ E')` pointwise and swap the integrals by Tonelli.
  have : SecondCountableTopology X := secondCountableTopology_of_isDoubling hD
  have : SFinite μ := inferInstance
  obtain ⟨g, hg_meas, hFg⟩ := hF
  have hK_meas := measurable_lusinAreaKernel μ hg_meas
  have hpos : ∀ᵐ p ∂(tentMeasure μ).restrict S, 0 < p.2 := by
    rw [ae_restrict_iff' hS]
    have h0 : ∀ᵐ p ∂tentMeasure μ, 0 < p.2 := by
      rw [ae_iff]; simpa [not_lt] using tentMeasure_snd_nonpos (μ := μ)
    filter_upwards [h0] with p hp _ using hp
  have hstep1 : ∫⁻ p in S, ‖F p‖ₑ ^ 2 ∂tentMeasure μ ≤
      2 * ∫⁻ p in S, (∫⁻ x in E', lusinAreaKernel μ g (x, p) ∂μ) ∂tentMeasure μ := by
    rw [← lintegral_const_mul 2 (hK_meas.lintegral_prod_left')]
    refine lintegral_mono_ae ?_
    filter_upwards [hpos, ae_restrict_of_ae hFg, ae_restrict_mem hS] with p hp hgp hpS
    rw [lusinAreaKernel_section_eq_indicator, lintegral_indicator measurableSet_ball,
      Measure.restrict_restrict measurableSet_ball, setLIntegral_const, hgp]
    calc g p ^ 2 = g p ^ 2 / μ (ball p.1 p.2) * μ (ball p.1 p.2) :=
          (ENNReal.div_mul_cancel (measure_ball_pos μ p.1 hp).ne'
            (hD.measure_ball_ne_top p.1 p.2)).symm
      _ ≤ g p ^ 2 / μ (ball p.1 p.2) * (2 * μ (ball p.1 p.2 ∩ E')) := by
          gcongr; exact hdens p hpS hp
      _ = 2 * (g p ^ 2 / μ (ball p.1 p.2) * μ (ball p.1 p.2 ∩ E')) := by ring
  refine hstep1.trans ?_
  rw [lintegral_lintegral_swap (f := fun p x => lusinAreaKernel μ g (x, p))
    (hK_meas.comp measurable_swap).aemeasurable]
  gcongr with x
  rw [lusinAreaFunctional_sq_eq_lintegral_lusinAreaKernel hFg x]
  exact setLIntegral_le_lintegral S _

private theorem lusinAreaFunctional_eq_zero_of_not_mem_ball {E' : Type*}
    [SeminormedAddCommGroup E'] {α : X × ℝ → E'} {c : X} {r : ℝ}
    (hα_meas : AEMeasurable (fun p => ‖α p‖ₑ) (tentMeasure μ))
    (hsupp : ∀ p, p ∉ carlesonBox c r → α p = 0) {x : X} (hx : x ∉ ball c (2 * r)) :
    lusinAreaFunctional μ α x = 0 := by
  rw [lusinAreaFunctional_def]
  have hzero : ∫⁻ p in nontangentialCone x, ‖α p‖ₑ ^ 2 / μ (ball p.1 p.2) ∂tentMeasure μ = 0 := by
    refine (lintegral_eq_zero_iff'
      ((hα_meas.pow_const 2).div (measurable_measure_ball μ).aemeasurable).restrict).2 ?_
    refine ae_restrict_of_forall_mem (measurableSet_nontangentialCone x) fun p hp => ?_
    have hnot : p ∉ carlesonBox c r := fun hbox => by
      rw [mem_carlesonBox] at hbox; apply hx; rw [mem_ball]
      have hpx : dist p.1 x < p.2 := mem_nontangentialCone.1 hp
      linarith [dist_triangle x p.1 c, dist_comm p.1 x]
    simp [hsupp p hnot]
  rw [hzero]; norm_num

/-- **Uniform `L¹` bound for `T¹₂`-atoms.** Every `T¹₂`-atom `α` satisfies
`∫⁻ x, A(α)(x) ∂μ ≤ D^(1/2)`. -/
theorem IsTentAtom.lintegral_lusinAreaFunctional_le {E' : Type*} [SeminormedAddCommGroup E']
    [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure] (hD : IsDoubling μ D)
    {α : X × ℝ → E'} (hα : IsTentAtom μ α) :
    ∫⁻ x, lusinAreaFunctional μ α x ∂μ ≤ (D : ℝ≥0∞) ^ (1 / 2 : ℝ) := by
  have : SecondCountableTopology X := secondCountableTopology_of_isDoubling hD
  have : SFinite μ := inferInstance
  obtain ⟨hα_meas, c, r, hr, hsupp, hl2⟩ := hα
  have hcs : ∫⁻ x in ball c (2 * r), lusinAreaFunctional μ α x ∂μ ≤
      (∫⁻ x in ball c (2 * r), lusinAreaFunctional μ α x ^ 2 ∂μ) ^ (1 / 2 : ℝ) *
        (μ (ball c (2 * r))) ^ (1 / 2 : ℝ) := by
    simpa [ENNReal.rpow_two] using ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.restrict (ball c (2 * r)))
      Real.HolderConjugate.two_two (measurable_lusinAreaFunctional hα_meas).aemeasurable
      aemeasurable_const (g := fun _ => (1 : ℝ≥0∞))
  have hEq : ∫⁻ x, lusinAreaFunctional μ α x ∂μ =
      ∫⁻ x in ball c (2 * r), lusinAreaFunctional μ α x ∂μ := by
    rw [← lintegral_indicator measurableSet_ball]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ ball c (2 * r)
    · simp [hx]
    · simp [hx, lusinAreaFunctional_eq_zero_of_not_mem_ball hα_meas hsupp hx]
  rw [hEq]
  calc ∫⁻ x in ball c (2 * r), lusinAreaFunctional μ α x ∂μ
      ≤ (∫⁻ x in ball c (2 * r), lusinAreaFunctional μ α x ^ 2 ∂μ) ^ (1 / 2 : ℝ) *
          (μ (ball c (2 * r))) ^ (1 / 2 : ℝ) := hcs
    _ ≤ (∫⁻ x, lusinAreaFunctional μ α x ^ 2 ∂μ) ^ (1 / 2 : ℝ) *
          ((D : ℝ≥0∞) * μ (ball c r)) ^ (1 / 2 : ℝ) := by
        gcongr
        · exact Measure.restrict_le_self
        · exact hD.measure_ball_two_mul_le c r
    _ = (∫⁻ p, ‖α p‖ₑ ^ 2 ∂tentMeasure μ) ^ (1 / 2 : ℝ) *
          ((D : ℝ≥0∞) ^ (1 / 2 : ℝ) * μ (ball c r) ^ (1 / 2 : ℝ)) := by
        rw [lintegral_lusinAreaFunctional_sq hD hα_meas,
          ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
    _ ≤ ((μ (ball c r))⁻¹) ^ (1 / 2 : ℝ) *
          ((D : ℝ≥0∞) ^ (1 / 2 : ℝ) * μ (ball c r) ^ (1 / 2 : ℝ)) := by gcongr
    _ = (D : ℝ≥0∞) ^ (1 / 2 : ℝ) *
          ((μ (ball c r))⁻¹ ^ (1 / 2 : ℝ) * μ (ball c r) ^ (1 / 2 : ℝ)) := by ring
    _ = (D : ℝ≥0∞) ^ (1 / 2 : ℝ) := by
        rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
          ENNReal.inv_mul_cancel (measure_ball_pos μ c hr).ne' (hD.measure_ball_ne_top c r),
          ENNReal.one_rpow, mul_one]

/-- Every `T¹₂`-atom belongs to the tent space `T¹₂`. -/
theorem IsTentAtom.memTentOne {E' : Type*} [SeminormedAddCommGroup E']
    [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure] (hD : IsDoubling μ D)
    {α : X × ℝ → E'} (hα : IsTentAtom μ α) :
    MemTentOne μ α :=
  ⟨hα.1, (hα.lintegral_lusinAreaFunctional_le hD).trans_lt
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.coe_ne_top)⟩

/-- A constant function supported on the horizontal strip `X × (1, 2)` belongs to `T^∞₂`. -/
theorem memTentInfty_indicator_strip {E' : Type*} [SeminormedAddCommGroup E']
    (μ : Measure X) (c : E') :
    MemTentInfty μ (((univ : Set X) ×ˢ Ioo (1 : ℝ) 2).indicator (fun _ => c)) := by
  set S : Set (X × ℝ) := (univ : Set X) ×ˢ Ioo (1 : ℝ) 2
  -- Verify a.e. measurability and bound the Carleson norm on every Carleson box `S(B(x, r))`.
  have hS : MeasurableSet S := MeasurableSet.univ.prod measurableSet_Ioo
  have hmeas : Measurable (fun p => ‖S.indicator (fun _ => c) p‖ₑ) := by
    have hEq : (fun p => ‖S.indicator (fun _ => c) p‖ₑ) = S.indicator (fun _ => ‖c‖ₑ) := by
      ext p; by_cases hp : p ∈ S <;> simp [hp]
    rw [hEq]
    exact measurable_const.indicator hS
  refine ⟨hmeas.aemeasurable, ?_⟩
  rw [isCarlesonMeasure_iff]
  refine (carlesonNorm_le_iff.2 fun x r => ?_).trans_lt
    (ENNReal.pow_lt_top (n := 2) (eNorm_lt_top (x := c)))
  rw [tentL2Measure_def, withDensity_apply _ (measurableSet_carlesonBox x r)]
  have hle : ∫⁻ p in carlesonBox x r, ‖S.indicator (fun _ => c) p‖ₑ ^ 2 ∂tentMeasure μ ≤
      ‖c‖ₑ ^ 2 * μ (ball x r) := by
    have hpt : ∀ p, ‖S.indicator (fun _ => c) p‖ₑ ^ 2 ≤ S.indicator (fun _ => ‖c‖ₑ ^ 2) p := by
      intro p; by_cases hp : p ∈ S <;> simp [hp]
    calc ∫⁻ p in carlesonBox x r, ‖S.indicator (fun _ => c) p‖ₑ ^ 2 ∂tentMeasure μ
        ≤ ∫⁻ p in carlesonBox x r, S.indicator (fun _ => ‖c‖ₑ ^ 2) p ∂tentMeasure μ :=
          lintegral_mono hpt
      _ = ‖c‖ₑ ^ 2 * tentMeasure μ (carlesonBox x r ∩ S) := by
          rw [lintegral_indicator hS, Measure.restrict_restrict hS, setLIntegral_const,
            inter_comm]
      _ ≤ ‖c‖ₑ ^ 2 * tentMeasure μ (ball x r ×ˢ Ioo (1 : ℝ) 2) := by
          gcongr; exact fun p hp => ⟨(mem_carlesonBox.1 hp.1).1, hp.2.2⟩
      _ ≤ ‖c‖ₑ ^ 2 * μ (ball x r) := by
          gcongr
          rw [tentMeasure_def, Measure.prod_prod, withDensity_apply _ measurableSet_Ioo]
          calc μ (ball x r) * ∫⁻ t in Ioo (1 : ℝ) 2, (ENNReal.ofReal t)⁻¹
                ∂volume.restrict (Ioi (0 : ℝ))
              ≤ μ (ball x r) * ∫⁻ _ in Ioo (1 : ℝ) 2, (1 : ℝ≥0∞)
                ∂volume.restrict (Ioi (0 : ℝ)) := by
                refine mul_le_mul_right (setLIntegral_mono' measurableSet_Ioo fun t ht => ?_) _
                exact ENNReal.inv_le_one.2 (ENNReal.one_le_ofReal.2 ht.1.le)
            _ = μ (ball x r) * volume (Ioo (1 : ℝ) 2 ∩ Ioi (0 : ℝ)) := by
                rw [setLIntegral_const, one_mul, Measure.restrict_apply measurableSet_Ioo]
            _ ≤ μ (ball x r) * 1 := by
                gcongr
                calc volume (Ioo (1 : ℝ) 2 ∩ Ioi (0 : ℝ))
                    ≤ volume (Ioo (1 : ℝ) 2) := measure_mono inter_subset_left
                  _ = 1 := by norm_num [Real.volume_Ioo]
            _ = μ (ball x r) := mul_one _
  calc (∫⁻ p in carlesonBox x r, ‖S.indicator (fun _ => c) p‖ₑ ^ 2 ∂tentMeasure μ) / μ (ball x r)
      ≤ ‖c‖ₑ ^ 2 * μ (ball x r) / μ (ball x r) := ENNReal.div_le_div_right hle _
    _ = ‖c‖ₑ ^ 2 * (μ (ball x r) / μ (ball x r)) := by rw [mul_div_assoc]
    _ ≤ ‖c‖ₑ ^ 2 * 1 := by gcongr; exact ENNReal.div_self_le_one
    _ = ‖c‖ₑ ^ 2 := mul_one _

end IsometryAndAtoms

end TauCeti.Carleson

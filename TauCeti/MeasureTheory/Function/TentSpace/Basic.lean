/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.WithDensity
public import TauCeti.MeasureTheory.Measure.Carleson.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.MaximalFunction.Doubling.Basic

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
* `TauCeti.Carleson.IsTentAtom.lintegral_lusinAreaFunctional_le`: every `T¹₂`-atom satisfies
  `∫⁻ x, A(α)(x) ∂μ ≤ D^(1/2)`.
* `TauCeti.Carleson.lintegral_enorm_mul_le_lintegral_lusinAreaFunctional_mul_carlesonNorm`:
  **Coifman–Meyer–Stein `T¹₂`–`T^∞₂` duality** (1985),
  `∫⁻ p, ‖F p‖ₑ * ‖G p‖ₑ ∂(tentMeasure μ) ≤ 16 D³ (∫⁻ x, A(F)(x) ∂μ) ‖tentL2Measure μ G‖_C^(1/2)`.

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
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  intro s
  rw [isOpen_iff_mem_nhds]
  intro p hp
  simp only [mem_preimage, mem_Ioi] at hp
  have ht : 0 < p.2 := by
    by_contra h
    push Not at h
    simp [ball_eq_empty.2 h] at hp
  have hmono : Monotone fun k : ℕ => ball p.1 (p.2 - 1 / ((k : ℝ) + 1)) := by
    intro m n hmn
    refine ball_subset_ball ?_
    have : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := by gcongr
    linarith
  have hunion : (⋃ k : ℕ, ball p.1 (p.2 - 1 / ((k : ℝ) + 1))) = ball p.1 p.2 := by
    refine Subset.antisymm (iUnion_subset fun k => ball_subset_ball (by
      have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      linarith)) fun z hz => ?_
    rw [mem_ball] at hz
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 hz)
    refine mem_iUnion.2 ⟨k, ?_⟩
    rw [mem_ball]
    linarith
  rw [← hunion, hmono.measure_iUnion, lt_iSup_iff] at hp
  obtain ⟨k, hk⟩ := hp
  set ε : ℝ := 1 / ((k : ℝ) + 1)
  have hε : 0 < ε := by positivity
  have hnhds : ball p.1 (ε / 2) ×ˢ ball p.2 (ε / 2) ∈ 𝓝 p :=
    prod_mem_nhds (ball_mem_nhds p.1 (half_pos hε)) (ball_mem_nhds p.2 (half_pos hε))
  refine Filter.mem_of_superset hnhds fun q hq => ?_
  simp only [mem_preimage, mem_Ioi]
  refine hk.trans_le (measure_mono fun z hz => ?_)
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
private theorem sFinite_tentMeasure [SFinite μ] : SFinite (tentMeasure μ) := by
  rw [tentMeasure_def]
  infer_instance

/-- **Measurability of the Lusin area functional** when `‖F ·‖ₑ` is a.e. measurable. -/
theorem measurable_lusinAreaFunctional [SFinite μ] [SecondCountableTopology X]
    {F : X × ℝ → E} (hF : AEMeasurable (fun p => ‖F p‖ₑ) (tentMeasure μ)) :
    Measurable (lusinAreaFunctional μ F) := by
  have : SFinite (tentMeasure μ) := sFinite_tentMeasure
  have hopen : IsOpen {q : X × (X × ℝ) | dist q.2.1 q.1 < q.2.2} :=
    isOpen_lt ((continuous_fst.comp continuous_snd).dist continuous_fst)
      (continuous_snd.comp continuous_snd)
  obtain ⟨g, hg_meas, hFg⟩ := hF
  have hEq : lusinAreaFunctional μ F =
      fun x => (∫⁻ p, ({q : X × (X × ℝ) | dist q.2.1 q.1 < q.2.2}).indicator
        (fun q => g q.2 ^ 2 / μ (ball q.2.1 q.2.2)) (x, p) ∂tentMeasure μ) ^ (1 / 2 : ℝ) := by
    ext x
    rw [lusinAreaFunctional_def]
    congr 1
    rw [← lintegral_indicator (measurableSet_nontangentialCone x)]
    refine lintegral_congr_ae ?_
    filter_upwards [hFg] with p hp
    by_cases hxp : dist p.1 x < p.2
    · simp [hxp, hp]
    · simp [hxp]
  rw [hEq]
  refine (Measurable.lintegral_prod_right' ?_).pow_const (1 / 2 : ℝ)
  exact ((hg_meas.comp measurable_snd).pow_const 2 |>.div
    ((measurable_measure_ball μ).comp measurable_snd)).indicator hopen.measurableSet

/-- **Exact `T²₂` isometry.** On a space of homogeneous type,
`∫⁻ x, A(F)(x)² ∂μ = ∫⁻ p, ‖F p‖ₑ² ∂(tentMeasure μ)`. -/
theorem lintegral_lusinAreaFunctional_sq [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (hD : IsDoubling μ D) {F : X × ℝ → E}
    (hF : AEMeasurable (fun p => ‖F p‖ₑ) (tentMeasure μ)) :
    ∫⁻ x, lusinAreaFunctional μ F x ^ 2 ∂μ = ∫⁻ p, ‖F p‖ₑ ^ 2 ∂tentMeasure μ := by
  have : SecondCountableTopology X := secondCountableTopology_of_isDoubling hD
  have : SFinite μ := inferInstance
  have : SFinite (tentMeasure μ) := sFinite_tentMeasure
  have hopen : IsOpen {q : X × (X × ℝ) | dist q.2.1 q.1 < q.2.2} :=
    isOpen_lt ((continuous_fst.comp continuous_snd).dist continuous_fst)
      (continuous_snd.comp continuous_snd)
  obtain ⟨g, hg_meas, hFg⟩ := hF
  have hswap : ∫⁻ x, ∫⁻ p, ({q : X × (X × ℝ) | dist q.2.1 q.1 < q.2.2}).indicator
        (fun q => g q.2 ^ 2 / μ (ball q.2.1 q.2.2)) (x, p) ∂tentMeasure μ ∂μ =
      ∫⁻ p, ∫⁻ x, ({q : X × (X × ℝ) | dist q.2.1 q.1 < q.2.2}).indicator
        (fun q => g q.2 ^ 2 / μ (ball q.2.1 q.2.2)) (x, p) ∂μ ∂tentMeasure μ := by
    refine lintegral_lintegral_swap ?_
    exact (((hg_meas.comp measurable_snd).pow_const 2 |>.div
      ((measurable_measure_ball μ).comp measurable_snd)).indicator hopen.measurableSet).aemeasurable
  calc ∫⁻ x, lusinAreaFunctional μ F x ^ 2 ∂μ
      = ∫⁻ x, ∫⁻ p, ({q : X × (X × ℝ) | dist q.2.1 q.1 < q.2.2}).indicator
          (fun q => g q.2 ^ 2 / μ (ball q.2.1 q.2.2)) (x, p) ∂tentMeasure μ ∂μ := by
        refine lintegral_congr fun x => ?_
        rw [lusinAreaFunctional_sq, ← lintegral_indicator (measurableSet_nontangentialCone x)]
        refine lintegral_congr_ae ?_
        filter_upwards [hFg] with p hp
        by_cases hxp : dist p.1 x < p.2 <;> simp [hxp, hp]
    _ = ∫⁻ p, ∫⁻ x, ({q : X × (X × ℝ) | dist q.2.1 q.1 < q.2.2}).indicator
          (fun q => g q.2 ^ 2 / μ (ball q.2.1 q.2.2)) (x, p) ∂μ ∂tentMeasure μ := hswap
    _ = ∫⁻ p, g p ^ 2 ∂tentMeasure μ := by
        refine lintegral_congr_ae ?_
        have hpos : ∀ᵐ p ∂tentMeasure μ, 0 < p.2 := by
          rw [ae_iff]
          simpa [not_lt] using tentMeasure_snd_nonpos (μ := μ)
        filter_upwards [hpos] with p hp
        have hInd : (fun x : X => ({q : X × (X × ℝ) | dist q.2.1 q.1 < q.2.2}).indicator
            (fun q => g q.2 ^ 2 / μ (ball q.2.1 q.2.2)) (x, p)) =
            (ball p.1 p.2).indicator (fun _ => g p ^ 2 / μ (ball p.1 p.2)) := by
          ext x
          by_cases hx : x ∈ ball p.1 p.2
          · have hxp : dist p.1 x < p.2 := by rwa [mem_ball, dist_comm] at hx
            simp [hx, hxp]
          · have hxp : ¬ dist p.1 x < p.2 := by rwa [mem_ball, dist_comm] at hx
            simp [hx, hxp]
        rw [hInd, lintegral_indicator measurableSet_ball, setLIntegral_const,
          ENNReal.div_mul_cancel (measure_ball_pos μ p.1 hp).ne' (hD.measure_ball_ne_top p.1 p.2)]
    _ = ∫⁻ p, ‖F p‖ₑ ^ 2 ∂tentMeasure μ := by
        refine lintegral_congr_ae ?_
        filter_upwards [hFg] with p hp
        rw [hp]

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

end IsometryAndAtoms

end TauCeti.Carleson

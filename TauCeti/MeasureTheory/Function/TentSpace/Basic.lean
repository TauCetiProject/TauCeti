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
theorem tentMeasure_snd_nonpos {μ : Measure X} [SFinite μ] :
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

/-- **Uniform `L¹` bound for `T¹₂`-atoms.** Every `T¹₂`-atom `α` satisfies
`∫⁻ x, A(α)(x) ∂μ ≤ D^(1/2)`. -/
theorem IsTentAtom.lintegral_lusinAreaFunctional_le {E' : Type*} [SeminormedAddCommGroup E']
    [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure] (hD : IsDoubling μ D)
    {α : X × ℝ → E'} (hα : IsTentAtom μ α) :
    ∫⁻ x, lusinAreaFunctional μ α x ∂μ ≤ (D : ℝ≥0∞) ^ (1 / 2 : ℝ) := by
  have : SecondCountableTopology X := secondCountableTopology_of_isDoubling hD
  have : SFinite μ := inferInstance
  obtain ⟨hα_meas, c, r, hr, hsupp, hl2⟩ := hα
  have hvanish : ∀ x, x ∉ ball c (2 * r) → lusinAreaFunctional μ α x = 0 := by
    intro x hx
    rw [lusinAreaFunctional_def]
    have hzero : ∫⁻ p in nontangentialCone x, ‖α p‖ₑ ^ 2 / μ (ball p.1 p.2) ∂tentMeasure μ = 0 := by
      refine (lintegral_eq_zero_iff' ?_).2 ?_
      · exact ((hα_meas.pow_const 2).div (measurable_measure_ball μ).aemeasurable).restrict
      · refine ae_restrict_of_forall_mem (measurableSet_nontangentialCone x) fun p hp => ?_
        have hnot : p ∉ carlesonBox c r := by
          intro hbox
          rw [mem_carlesonBox] at hbox
          apply hx
          rw [mem_ball]
          have hpx : dist p.1 x < p.2 := mem_nontangentialCone.1 hp
          linarith [dist_triangle x p.1 c, dist_comm p.1 x]
        simp [hsupp p hnot]
    rw [hzero]
    norm_num
  have hcs : ∫⁻ x in ball c (2 * r), lusinAreaFunctional μ α x ∂μ ≤
      (∫⁻ x in ball c (2 * r), lusinAreaFunctional μ α x ^ 2 ∂μ) ^ (1 / 2 : ℝ) *
        (μ (ball c (2 * r))) ^ (1 / 2 : ℝ) := by
    have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.restrict (ball c (2 * r)))
      Real.HolderConjugate.two_two
      (measurable_lusinAreaFunctional hα_meas).aemeasurable aemeasurable_const
      (g := fun _ => (1 : ℝ≥0∞))
    simpa [ENNReal.rpow_two] using h1
  have hEq : ∫⁻ x, lusinAreaFunctional μ α x ∂μ =
      ∫⁻ x in ball c (2 * r), lusinAreaFunctional μ α x ∂μ := by
    rw [← lintegral_indicator measurableSet_ball]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ ball c (2 * r)
    · simp [hx]
    · simp [hx, hvanish x hx]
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
          ((D : ℝ≥0∞) ^ (1 / 2 : ℝ) * μ (ball c r) ^ (1 / 2 : ℝ)) := by
        gcongr
    _ = (D : ℝ≥0∞) ^ (1 / 2 : ℝ) *
          ((μ (ball c r))⁻¹ ^ (1 / 2 : ℝ) * μ (ball c r) ^ (1 / 2 : ℝ)) := by ring
    _ = (D : ℝ≥0∞) ^ (1 / 2 : ℝ) := by
        rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
          ENNReal.inv_mul_cancel (measure_ball_pos μ c hr).ne' (hD.measure_ball_ne_top c r),
          ENNReal.one_rpow, mul_one]

end IsometryAndAtoms

section Duality

variable {X E₁ E₂ : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [ENorm E₁] [ENorm E₂] {μ : Measure X} {D : ℝ≥0}

private theorem two_zpow_eq_ofReal (k : ℤ) :
    (2 : ℝ≥0∞) ^ k = ENNReal.ofReal ((2 : ℝ) ^ k) := by
  cases k with
  | ofNat n =>
    simp [ENNReal.ofReal_pow]
  | negSucc n =>
    simp [zpow_negSucc, ENNReal.ofReal_inv_of_pos (by positivity : (0 : ℝ) < 2 ^ (n + 1)),
      ENNReal.ofReal_pow]

private theorem tsum_zpow_two_mul_indicator_le (a : ℝ≥0∞) :
    ∑' k : ℤ, (2 : ℝ≥0∞) ^ k * (if (2 : ℝ≥0∞) ^ k < a then 1 else 0) ≤ 2 * a := by
  rcases eq_or_ne a 0 with rfl | ha0
  · simp
  rcases eq_or_ne a ∞ with rfl | hatop
  · simp
  have ha_real : 0 < a.toReal := ENNReal.toReal_pos ha0 hatop
  obtain ⟨m, hm1, hm2⟩ : ∃ m : ℤ, (2 : ℝ) ^ m < a.toReal ∧ a.toReal ≤ (2 : ℝ) ^ (m + 1) := by
    refine ⟨Int.ceil (Real.logb 2 a.toReal) - 1, ?_, ?_⟩
    · have hlt : ((Int.ceil (Real.logb 2 a.toReal) - 1 : ℤ) : ℝ) < Real.logb 2 a.toReal := by
        push_cast
        linarith [Int.ceil_lt_add_one (Real.logb 2 a.toReal)]
      calc (2 : ℝ) ^ (Int.ceil (Real.logb 2 a.toReal) - 1 : ℤ)
          = (2 : ℝ) ^ ((Int.ceil (Real.logb 2 a.toReal) - 1 : ℤ) : ℝ) :=
            (Real.rpow_intCast 2 _).symm
        _ < (2 : ℝ) ^ (Real.logb 2 a.toReal) := Real.rpow_lt_rpow_of_exponent_lt one_lt_two hlt
        _ = a.toReal := Real.rpow_logb zero_lt_two (by norm_num) ha_real
    · have hle : Real.logb 2 a.toReal ≤
          ((Int.ceil (Real.logb 2 a.toReal) - 1 + 1 : ℤ) : ℝ) := by
        push_cast
        linarith [Int.le_ceil (Real.logb 2 a.toReal)]
      calc a.toReal = (2 : ℝ) ^ (Real.logb 2 a.toReal) :=
            (Real.rpow_logb zero_lt_two (by norm_num) ha_real).symm
        _ ≤ (2 : ℝ) ^ ((Int.ceil (Real.logb 2 a.toReal) - 1 + 1 : ℤ) : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le one_le_two hle
        _ = (2 : ℝ) ^ (Int.ceil (Real.logb 2 a.toReal) - 1 + 1 : ℤ) :=
            Real.rpow_intCast 2 _
  have hle_sum : ∑' k : ℤ, (2 : ℝ≥0∞) ^ k * (if (2 : ℝ≥0∞) ^ k < a then 1 else 0) ≤
      ∑' n : ℕ, (2 : ℝ≥0∞) ^ (m - (n : ℤ)) := by
    have hvan : ∀ k : ℤ, m < k → ¬ ((2 : ℝ≥0∞) ^ k < a) := by
      intro k hk hlt
      have h2 : (2 : ℝ) ^ (m + 1) ≤ (2 : ℝ) ^ k := zpow_le_zpow_right₀ one_le_two hk
      have h3 : a ≤ (2 : ℝ≥0∞) ^ k := by
        rw [two_zpow_eq_ofReal, ← ENNReal.ofReal_toReal hatop]
        exact ENNReal.ofReal_le_ofReal (hm2.trans h2)
      exact not_lt_of_ge h3 hlt
    have hsplit : ∑' k : ℤ, (2 : ℝ≥0∞) ^ k * (if (2 : ℝ≥0∞) ^ k < a then 1 else 0) ≤
        ∑' k : ℤ, if k ≤ m then (2 : ℝ≥0∞) ^ k else 0 := by
      refine tsum_le_tsum fun k => ?_
      by_cases hk : k ≤ m
      · split_ifs <;> simp
      · have hnot := hvan k (not_le.1 hk)
        simp [hk, hnot]
    refine hsplit.trans_eq ?_
    have heq : (fun n : ℕ => (2 : ℝ≥0∞) ^ (m - (n : ℤ))) =
        (fun k : ℤ => if k ≤ m then (2 : ℝ≥0∞) ^ k else 0) ∘ (fun n : ℕ => m - (n : ℤ)) := by
      ext n; simp
    rw [heq]
    symm
    refine Function.Injective.tsum_eq (g := fun n : ℕ => m - (n : ℤ))
      (f := fun k : ℤ => if k ≤ m then (2 : ℝ≥0∞) ^ k else 0)
      (fun a b (hab : m - (a : ℤ) = m - (b : ℤ)) => by omega) fun k hk => ?_
    by_cases hkm : k ≤ m
    · exact ⟨(m - k).toNat, by dsimp; omega⟩
    · exfalso
      simp [hkm] at hk
  refine hle_sum.trans ?_
  have hgeom : ∑' n : ℕ, (2 : ℝ≥0∞) ^ (m - (n : ℤ)) = (2 : ℝ≥0∞) ^ (m + 1) := by
    have hfac : ∀ n : ℕ, (2 : ℝ≥0∞) ^ (m - (n : ℤ)) =
        (2 : ℝ≥0∞) ^ m * ((2 : ℝ≥0∞)⁻¹) ^ n := by
      intro n
      rw [two_zpow_eq_ofReal, two_zpow_eq_ofReal, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0),
        div_eq_mul_inv, zpow_natCast, ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num),
        ENNReal.ofReal_ofNat, ENNReal.inv_pow]
    simp_rw [hfac, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    have hinv : (1 - (2 : ℝ≥0∞)⁻¹)⁻¹ = 2 := by
      have hsub : (1 : ℝ≥0∞) - (2 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ :=
        ENNReal.sub_eq_of_eq_add (ENNReal.inv_ne_top.2 (by norm_num))
          ENNReal.inv_two_add_inv_two.symm
      rw [hsub, inv_inv]
    rw [hinv, two_zpow_eq_ofReal, two_zpow_eq_ofReal, zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_ofNat]
  rw [hgeom, two_zpow_eq_ofReal, zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_ofNat, mul_comm]
  have hm1' : ENNReal.ofReal ((2 : ℝ) ^ m) ≤ a := by
    rw [← ENNReal.ofReal_toReal hatop]
    exact ENNReal.ofReal_le_ofReal hm1.le
  gcongr

omit [PseudoMetricSpace X] [OpensMeasurableSpace X] in
private theorem tsum_zpow_two_mul_measure_lt_le {f : X → ℝ≥0∞} (hf : Measurable f) :
    ∑' k : ℤ, (2 : ℝ≥0∞) ^ k * μ {x | (2 : ℝ≥0∞) ^ k < f x} ≤ 2 * ∫⁻ x, f x ∂μ := by
  have h1 : ∀ k : ℤ, (2 : ℝ≥0∞) ^ k * μ {x | (2 : ℝ≥0∞) ^ k < f x} =
      ∫⁻ x, (2 : ℝ≥0∞) ^ k * (if (2 : ℝ≥0∞) ^ k < f x then 1 else 0) ∂μ := by
    intro k
    have hm : MeasurableSet {x | (2 : ℝ≥0∞) ^ k < f x} :=
      measurableSet_lt measurable_const hf
    rw [← setLIntegral_const, ← lintegral_indicator hm]
    refine lintegral_congr fun x => ?_
    by_cases hx : (2 : ℝ≥0∞) ^ k < f x <;> simp [hx]
  simp_rw [h1]
  rw [← lintegral_tsum fun k => ?_]
  · calc ∫⁻ x, ∑' k : ℤ, (2 : ℝ≥0∞) ^ k * (if (2 : ℝ≥0∞) ^ k < f x then 1 else 0) ∂μ
        ≤ ∫⁻ x, 2 * f x ∂μ := lintegral_mono fun x => tsum_zpow_two_mul_indicator_le (f x)
      _ = 2 * ∫⁻ x, f x ∂μ := lintegral_const_mul 2 hf
  · refine (measurable_const.mul ?_).aemeasurable
    have hm : MeasurableSet {x | (2 : ℝ≥0∞) ^ k < f x} :=
      measurableSet_lt measurable_const hf
    have hEq : (fun x : X => if (2 : ℝ≥0∞) ^ k < f x then (1 : ℝ≥0∞) else 0) =
        ({x : X | (2 : ℝ≥0∞) ^ k < f x}).indicator (fun _ => (1 : ℝ≥0∞)) := by
      ext x; by_cases hx : (2 : ℝ≥0∞) ^ k < f x <;> simp [hx]
    rw [hEq]
    exact measurable_const.indicator hm

/-- Density property outside the enlarged tent: if `p ∉ tent {M_u(1_O) > 1/2}` and `0 < p.2`,
then `μ(B(p.1, p.2)) ≤ 2 * μ(B(p.1, p.2)  O)`. -/
private theorem measure_ball_le_two_mul_diff_of_not_mem_tent
    [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure] (hD : IsDoubling μ D)
    {O : Set X} (hO : MeasurableSet O) {p : X × ℝ} (hp : 0 < p.2)
    (hnot : p ∉ tent {x : X | (1 / 2 : ℝ≥0∞) <
      uncenteredMaximalFunction μ (O.indicator (fun _ => (1 : ℝ≥0∞))) x}) :
    μ (ball p.1 p.2) ≤ 2 * μ (ball p.1 p.2 \ O) := by
  have hsub : ¬ ball p.1 p.2 ⊆ {x : X | (1 / 2 : ℝ≥0∞) <
      uncenteredMaximalFunction μ (O.indicator (fun _ => (1 : ℝ≥0∞))) x} :=
    fun hs => hnot (mem_tent.2 ⟨hp, hs⟩)
  rw [not_subset] at hsub
  obtain ⟨x, hxball, hxnot⟩ := hsub
  have hle : uncenteredMaximalFunction μ (O.indicator (fun _ => (1 : ℝ≥0∞))) x ≤ 1 / 2 :=
    not_lt.1 hxnot
  have havg : μ (ball p.1 p.2 ∩ O) / μ (ball p.1 p.2) ≤ 1 / 2 := by
    have h1 := setLAverage_le_uncenteredMaximalFunction μ (O.indicator (fun _ => (1 : ℝ≥0∞))) hxball
    have h2 : ⨍⁻ y in ball p.1 p.2, ‖O.indicator (fun _ => (1 : ℝ≥0∞)) y‖ₑ ∂μ =
        μ (ball p.1 p.2 ∩ O) / μ (ball p.1 p.2) := by
      rw [setLAverage_eq]
      congr 1
      have hEq : (fun y => ‖O.indicator (fun _ => (1 : ℝ≥0∞)) y‖ₑ) =
          O.indicator (fun _ => (1 : ℝ≥0∞)) := by
        ext y; by_cases hy : y ∈ O <;> simp [hy]
      rw [hEq, lintegral_indicator hO, Measure.restrict_restrict hO, setLIntegral_const,
        one_mul, inter_comm]
    rw [← h2]
    exact h1.trans hle
  have hfin : μ (ball p.1 p.2) ≠ ∞ := hD.measure_ball_ne_top p.1 p.2
  have hpos : μ (ball p.1 p.2) ≠ 0 := (measure_ball_pos μ p.1 hp).ne'
  have hinter : 2 * μ (ball p.1 p.2 ∩ O) ≤ μ (ball p.1 p.2) := by
    have h3 := (ENNReal.div_le_iff hpos hfin).1 havg
    have h2half : (2 : ℝ≥0∞) * (1 / 2) = 1 := by
      rw [one_div, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
    calc 2 * μ (ball p.1 p.2 ∩ O) ≤ 2 * ((1 / 2 : ℝ≥0∞) * μ (ball p.1 p.2)) := by gcongr
      _ = μ (ball p.1 p.2) := by rw [← mul_assoc, h2half, one_mul]
  have hadd : μ (ball p.1 p.2) = μ (ball p.1 p.2 ∩ O) + μ (ball p.1 p.2 \ O) := by
    rw [← measure_union disjoint_sdiff_inter.symm (measurableSet_ball.diff hO), inter_union_sdiff]
  have hcancel : μ (ball p.1 p.2) + μ (ball p.1 p.2) ≤
      μ (ball p.1 p.2) + 2 * μ (ball p.1 p.2 \ O) := by
    calc μ (ball p.1 p.2) + μ (ball p.1 p.2) = 2 * μ (ball p.1 p.2) := (two_mul _).symm
      _ = 2 * μ (ball p.1 p.2 ∩ O) + 2 * μ (ball p.1 p.2 \ O) := by rw [hadd, mul_add]
      _ ≤ μ (ball p.1 p.2) + 2 * μ (ball p.1 p.2 \ O) := by gcongr
  exact (ENNReal.add_le_add_iff_left hfin).1 hcancel

/-- `L²` bound for `F` on a measurable set `S ⊆ X × ℝ` where every point `p ∈ S` with
`0 < p.2` satisfies `μ(B(p.1, p.2)) ≤ 2 * μ(B(p.1, p.2) ∩ E)`. -/
private theorem setLIntegral_sq_le_two_mul_setLIntegral_lusinAreaFunctional_sq
    [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure] (hD : IsDoubling μ D)
    {F : X × ℝ → E₁} (hF : AEMeasurable (fun p => ‖F p‖ₑ) (tentMeasure μ))
    {S : Set (X × ℝ)} (hS : MeasurableSet S) {E : Set X} (_hE : MeasurableSet E)
    (hdens : ∀ p ∈ S, 0 < p.2 → μ (ball p.1 p.2) ≤ 2 * μ (ball p.1 p.2 ∩ E)) :
    ∫⁻ p in S, ‖F p‖ₑ ^ 2 ∂tentMeasure μ ≤
      2 * ∫⁻ x in E, lusinAreaFunctional μ F x ^ 2 ∂μ := by
  have : SecondCountableTopology X := secondCountableTopology_of_isDoubling hD
  have : SFinite μ := inferInstance
  have : SFinite (tentMeasure μ) := sFinite_tentMeasure
  obtain ⟨g, hg_meas, hFg⟩ := hF
  have hopen : IsOpen {q : X × (X × ℝ) | dist q.2.1 q.1 < q.2.2} :=
    isOpen_lt ((continuous_fst.comp continuous_snd).dist continuous_fst)
      (continuous_snd.comp continuous_snd)
  let K : X × (X × ℝ) → ℝ≥0∞ :=
    ({q : X × (X × ℝ) | dist q.2.1 q.1 < q.2.2}).indicator
      (fun q => g q.2 ^ 2 / μ (ball q.2.1 q.2.2))
  have hK_meas : Measurable K :=
    ((hg_meas.comp measurable_snd).pow_const 2 |>.div
      ((measurable_measure_ball μ).comp measurable_snd)).indicator hopen.measurableSet
  have hpos : ∀ᵐ p ∂(tentMeasure μ).restrict S, 0 < p.2 := by
    rw [ae_restrict_iff' hS]
    have h0 : ∀ᵐ p ∂tentMeasure μ, 0 < p.2 := by
      rw [ae_iff]
      simpa [not_lt] using tentMeasure_snd_nonpos (μ := μ)
    filter_upwards [h0] with p hp _ using hp
  have hFgS : ∀ᵐ p ∂(tentMeasure μ).restrict S, ‖F p‖ₑ = g p := ae_restrict_of_ae hFg
  have hstep1 : ∫⁻ p in S, ‖F p‖ₑ ^ 2 ∂tentMeasure μ ≤
      2 * ∫⁻ p in S, (∫⁻ x in E, K (x, p) ∂μ) ∂tentMeasure μ := by
    rw [← lintegral_const_mul 2 (hK_meas.lintegral_prod_left')]
    refine lintegral_mono_ae ?_
    have hmem : ∀ᵐ p ∂(tentMeasure μ).restrict S, p ∈ S := ae_restrict_mem hS
    filter_upwards [hpos, hFgS, hmem] with p hp hgp hpS
    have hInd : (fun x : X => K (x, p)) =
        (ball p.1 p.2).indicator (fun _ => g p ^ 2 / μ (ball p.1 p.2)) := by
      ext x
      by_cases hx : x ∈ ball p.1 p.2
      · have hxp : dist p.1 x < p.2 := by rwa [mem_ball, dist_comm] at hx
        simp [K, hx, hxp]
      · have hxp : ¬ dist p.1 x < p.2 := by rwa [mem_ball, dist_comm] at hx
        simp [K, hx, hxp]
    rw [hInd, lintegral_indicator measurableSet_ball, Measure.restrict_restrict measurableSet_ball,
      setLIntegral_const, hgp]
    have hball_pos : μ (ball p.1 p.2) ≠ 0 := (measure_ball_pos μ p.1 hp).ne'
    have hball_fin : μ (ball p.1 p.2) ≠ ∞ := hD.measure_ball_ne_top p.1 p.2
    calc g p ^ 2 = g p ^ 2 / μ (ball p.1 p.2) * μ (ball p.1 p.2) :=
          (ENNReal.div_mul_cancel hball_pos hball_fin).symm
      _ ≤ g p ^ 2 / μ (ball p.1 p.2) * (2 * μ (ball p.1 p.2 ∩ E)) := by
          gcongr; exact hdens p hpS hp
      _ = 2 * (g p ^ 2 / μ (ball p.1 p.2) * μ (ball p.1 p.2 ∩ E)) := by ring
  refine hstep1.trans ?_
  rw [lintegral_lintegral_swap (f := fun p x => K (x, p))
    (hK_meas.comp measurable_swap).aemeasurable]
  gcongr with x
  rw [lusinAreaFunctional_sq, ← lintegral_indicator (measurableSet_nontangentialCone x)]
  refine (setLIntegral_le_lintegral S _).trans_eq ?_
  refine lintegral_congr_ae ?_
  filter_upwards [hFg] with p hp
  by_cases hxp : dist p.1 x < p.2 <;> simp [K, hxp, hp]


/-- Stopping-time layer bound in the `T¹₂`–`T^∞₂` duality proof: on each layer
`R k = tent (Ω k) \ tent (Ω (k + 1))`, Cauchy–Schwarz combines the local `L²` bound for `F`
with the Carleson tent bound for `G`. -/
private theorem tentSpace_duality_layer_bound {X E₁ E₂ : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [ENorm E₁] [ENorm E₂]
    {μ : Measure X} {D : ℝ≥0} [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
    [SecondCountableTopology X] [SFinite μ]
    (hD : IsDoubling μ D) {F : X × ℝ → E₁} {G : X × ℝ → E₂}
    (hF : AEMeasurable (fun p => ‖F p‖ₑ) (tentMeasure μ))
    (hG : AEMeasurable (fun p => ‖G p‖ₑ) (tentMeasure μ))
    (k : ℤ) :
    let O : ℤ → Set X := fun j => {x : X | (2 : ℝ≥0∞) ^ j < lusinAreaFunctional μ F x}
    let Ω : ℤ → Set X := fun j =>
      {x : X | (1 / 2 : ℝ≥0∞) <
        uncenteredMaximalFunction μ ((O j).indicator (fun _ => (1 : ℝ≥0∞))) x}
    let T : ℤ → Set (X × ℝ) := fun j => tent (Ω j)
    let R : ℤ → Set (X × ℝ) := fun j => T j \ T (j + 1)
    ∫⁻ p in R k, ‖F p‖ₑ * ‖G p‖ₑ ∂tentMeasure μ ≤
      4 * (D : ℝ≥0∞) * carlesonNorm (tentL2Measure μ G) μ ^ (1 / 2 : ℝ) *
        ((2 : ℝ≥0∞) ^ k * μ (Ω k)) := by
  intro O Ω T R
  have hO_meas : ∀ j : ℤ, MeasurableSet (O j) := fun j =>
    measurableSet_lt measurable_const (measurable_lusinAreaFunctional hF)
  have hΩ_meas : ∀ j : ℤ, MeasurableSet (Ω j) := fun j =>
    measurableSet_lt measurable_const (measurable_uncenteredMaximalFunction μ _)
  have hT_meas : ∀ j : ℤ, MeasurableSet (tent (Ω j)) := fun j => measurableSet_tent (Ω j)
  have hR_meas : ∀ j : ℤ, MeasurableSet (R j) := fun j => (hT_meas j).diff (hT_meas (j + 1))
  have hF_Rk : ∫⁻ p in R k, ‖F p‖ₑ ^ 2 ∂tentMeasure μ ≤
      8 * ((2 : ℝ≥0∞) ^ k) ^ 2 * μ (Ω k) := by
    have h1 := setLIntegral_sq_le_two_mul_setLIntegral_lusinAreaFunctional_sq hD hF
      (hR_meas k) ((hΩ_meas k).diff (hO_meas (k + 1))) (fun p hp hpos => by
        have hball_sub : ball p.1 p.2 ⊆ Ω k := (mem_tent.1 hp.1).2
        have hEq : ball p.1 p.2 ∩ (Ω k \ O (k + 1)) = ball p.1 p.2 \ O (k + 1) := by
          ext x; simp only [mem_inter_iff, Set.mem_sdiff]; exact ⟨fun ⟨a, _, c⟩ => ⟨a, c⟩,
            fun ⟨a, c⟩ => ⟨a, hball_sub a, c⟩⟩
        rw [hEq]
        exact measure_ball_le_two_mul_diff_of_not_mem_tent hD (hO_meas (k + 1)) hpos hp.2)
    refine h1.trans ?_
    have h2 : ∫⁻ x in Ω k \ O (k + 1), lusinAreaFunctional μ F x ^ 2 ∂μ ≤
        ((2 : ℝ≥0∞) ^ (k + 1)) ^ 2 * μ (Ω k) := by
      calc ∫⁻ x in Ω k \ O (k + 1), lusinAreaFunctional μ F x ^ 2 ∂μ
          ≤ ∫⁻ _ in Ω k \ O (k + 1), ((2 : ℝ≥0∞) ^ (k + 1)) ^ 2 ∂μ := by
            refine setLIntegral_mono' ((hΩ_meas k).diff (hO_meas (k + 1))) fun x hx => ?_
            have hxle : lusinAreaFunctional μ F x ≤ (2 : ℝ≥0∞) ^ (k + 1) := not_lt.1 hx.2
            gcongr
        _ = ((2 : ℝ≥0∞) ^ (k + 1)) ^ 2 * μ (Ω k \ O (k + 1)) := by rw [setLIntegral_const]
        _ ≤ ((2 : ℝ≥0∞) ^ (k + 1)) ^ 2 * μ (Ω k) := by gcongr; exact sdiff_subset
    have h2k1 : (2 : ℝ≥0∞) ^ (k + 1) = (2 : ℝ≥0∞) ^ k * 2 := by
      rw [two_zpow_eq_ofReal, two_zpow_eq_ofReal, zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0),
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_ofNat]
    calc 2 * ∫⁻ x in Ω k \ O (k + 1), lusinAreaFunctional μ F x ^ 2 ∂μ
        ≤ 2 * (((2 : ℝ≥0∞) ^ (k + 1)) ^ 2 * μ (Ω k)) := by gcongr
      _ = 8 * ((2 : ℝ≥0∞) ^ k) ^ 2 * μ (Ω k) := by rw [h2k1, mul_pow]; ring
  have hG_Rk : ∫⁻ p in R k, ‖G p‖ₑ ^ 2 ∂tentMeasure μ ≤
      (D : ℝ≥0∞) ^ 2 * carlesonNorm (tentL2Measure μ G) μ * μ (Ω k) := by
    have hEq : ∫⁻ p in R k, ‖G p‖ₑ ^ 2 ∂tentMeasure μ = tentL2Measure μ G (R k) := by
      rw [tentL2Measure_def, withDensity_apply _ (hR_meas k)]
    rw [hEq]
    exact (measure_mono sdiff_subset).trans (measure_tent_le_carlesonNorm_mul hD _ (Ω k))
  have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq ((tentMeasure μ).restrict (R k))
    Real.HolderConjugate.two_two hF.restrict hG.restrict
  simp only [ENNReal.rpow_two] at hcs
  have h8 : (8 : ℝ≥0∞) ^ (1 / 2 : ℝ) ≤ 4 := by
    have h := ENNReal.rpow_le_rpow (by norm_num : (8 : ℝ≥0∞) ≤ 4 ^ (2 : ℝ))
      (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [← ENNReal.rpow_mul] at h
    norm_num at h
    exact h
  calc ∫⁻ p in R k, ‖F p‖ₑ * ‖G p‖ₑ ∂tentMeasure μ
      ≤ (∫⁻ p in R k, ‖F p‖ₑ ^ 2 ∂tentMeasure μ) ^ (1 / 2 : ℝ) *
          (∫⁻ p in R k, ‖G p‖ₑ ^ 2 ∂tentMeasure μ) ^ (1 / 2 : ℝ) := hcs
    _ ≤ (8 * ((2 : ℝ≥0∞) ^ k) ^ 2 * μ (Ω k)) ^ (1 / 2 : ℝ) *
          ((D : ℝ≥0∞) ^ 2 * carlesonNorm (tentL2Measure μ G) μ * μ (Ω k)) ^ (1 / 2 : ℝ) := by
        gcongr
    _ = ((8 : ℝ≥0∞) ^ (1 / 2 : ℝ) * (((2 : ℝ≥0∞) ^ k) ^ 2) ^ (1 / 2 : ℝ) *
          μ (Ω k) ^ (1 / 2 : ℝ)) *
          ((((D : ℝ≥0∞) ^ 2) ^ (1 / 2 : ℝ) *
            carlesonNorm (tentL2Measure μ G) μ ^ (1 / 2 : ℝ)) * μ (Ω k) ^ (1 / 2 : ℝ)) := by
        simp only [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    _ = (8 : ℝ≥0∞) ^ (1 / 2 : ℝ) * (D : ℝ≥0∞) * carlesonNorm (tentL2Measure μ G) μ ^ (1 / 2 : ℝ) *
          ((2 : ℝ≥0∞) ^ k * (μ (Ω k) ^ (1 / 2 : ℝ) * μ (Ω k) ^ (1 / 2 : ℝ))) := by
        have h2k : (((2 : ℝ≥0∞) ^ k) ^ 2) ^ (1 / 2 : ℝ) = (2 : ℝ≥0∞) ^ k := by
          rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
        have hDsq : ((D : ℝ≥0∞) ^ 2) ^ (1 / 2 : ℝ) = (D : ℝ≥0∞) := by
          rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
        rw [h2k, hDsq]; ring
    _ = (8 : ℝ≥0∞) ^ (1 / 2 : ℝ) * (D : ℝ≥0∞) * carlesonNorm (tentL2Measure μ G) μ ^ (1 / 2 : ℝ) *
          ((2 : ℝ≥0∞) ^ k * μ (Ω k)) := by
        rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← sq, ← ENNReal.rpow_natCast,
          ← ENNReal.rpow_mul]
        norm_num
    _ ≤ 4 * (D : ℝ≥0∞) * carlesonNorm (tentL2Measure μ G) μ ^ (1 / 2 : ℝ) *
          ((2 : ℝ≥0∞) ^ k * μ (Ω k)) := by gcongr
-- Show the residual sets `⋂ k, T k` and `(⋃ k, T k)ᶜ` contribute zero.

/-- The intersection `⋂ k, tent (Ω k)` of all stopping-time tents contributes zero to the
`T¹₂`–`T^∞₂` pairing whenever `∫ A(F) < ∞` and `‖μ_G‖_C < ∞`. -/
private theorem tentSpace_duality_iInter_zero {X E₁ E₂ : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [ENorm E₁] [ENorm E₂]
    {μ : Measure X} {D : ℝ≥0} [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
    [SecondCountableTopology X] [SFinite μ]
    (hD : IsDoubling μ D) {F : X × ℝ → E₁} {G : X × ℝ → E₂}
    (hF : AEMeasurable (fun p => ‖F p‖ₑ) (tentMeasure μ))
    (hG : AEMeasurable (fun p => ‖G p‖ₑ) (tentMeasure μ))
    (hGtop : carlesonNorm (tentL2Measure μ G) μ ≠ ∞)
    (hFtop : ∫⁻ x, lusinAreaFunctional μ F x ∂μ ≠ ∞)
    (hΩ_bound : ∀ k : ℤ, μ {x : X | (1 / 2 : ℝ≥0∞) <
      uncenteredMaximalFunction μ (({y : X | (2 : ℝ≥0∞) ^ k < lusinAreaFunctional μ F y}).indicator
        (fun _ => (1 : ℝ≥0∞))) x} ≤
      2 * (D : ℝ≥0∞) ^ 2 * μ {y : X | (2 : ℝ≥0∞) ^ k < lusinAreaFunctional μ F y}) :
    let O : ℤ → Set X := fun j => {x : X | (2 : ℝ≥0∞) ^ j < lusinAreaFunctional μ F x}
    let Ω : ℤ → Set X := fun j =>
      {x : X | (1 / 2 : ℝ≥0∞) <
        uncenteredMaximalFunction μ ((O j).indicator (fun _ => (1 : ℝ≥0∞))) x}
    let T : ℤ → Set (X × ℝ) := fun j => tent (Ω j)
    ∫⁻ p in (⋂ k : ℤ, T k), ‖F p‖ₑ * ‖G p‖ₑ ∂tentMeasure μ = 0 := by
  intro O Ω T
  have hO_meas : ∀ j : ℤ, MeasurableSet (O j) := fun j =>
    measurableSet_lt measurable_const (measurable_lusinAreaFunctional hF)
  have hT_meas : ∀ j : ℤ, MeasurableSet (T j) := fun j => measurableSet_tent (Ω j)
  have hG_inter : tentL2Measure μ G (⋂ k : ℤ, T k) = 0 := by
    refine le_antisymm ?_ zero_le
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    rw [zero_add]
    -- Since `∫ A(F) < ∞`, `μ(O k) ≤ 2^{-k} ∫ A(F) → 0` as `k → +∞`.
    have hC_fin : 2 * (D : ℝ≥0∞) ^ 4 * carlesonNorm (tentL2Measure μ G) μ *
        ∫⁻ x, lusinAreaFunctional μ F x ∂μ ≠ ∞ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num)
        (ENNReal.pow_ne_top ENNReal.coe_ne_top)) hGtop) hFtop
    set M : ℝ≥0∞ := 2 * (D : ℝ≥0∞) ^ 4 * carlesonNorm (tentL2Measure μ G) μ *
        ∫⁻ x, lusinAreaFunctional μ F x ∂μ
    obtain ⟨k : ℕ, hk⟩ : ∃ k : ℕ, M ≤ (2 : ℝ≥0∞) ^ k * (ε : ℝ≥0∞) := by
      obtain ⟨k, hk⟩ := exists_nat_gt (M.toReal / (ε : ℝ))
      refine ⟨k, ?_⟩
      have hε' : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.2 hε
      have h1 : M.toReal ≤ (k : ℝ) * (ε : ℝ) := ((div_lt_iff₀ hε').1 hk).le
      have h2 : (k : ℝ) ≤ (2 : ℝ) ^ k := by
        exact_mod_cast Nat.le_of_lt Nat.lt_two_pow_self
      have h3 : M.toReal ≤ (2 : ℝ) ^ k * (ε : ℝ) := h1.trans (by gcongr)
      rw [← ENNReal.ofReal_toReal hC_fin]
      calc ENNReal.ofReal M.toReal ≤ ENNReal.ofReal ((2 : ℝ) ^ k * (ε : ℝ)) :=
            ENNReal.ofReal_le_ofReal h3
        _ = (2 : ℝ≥0∞) ^ k * (ε : ℝ≥0∞) := by
            rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num),
              ENNReal.ofReal_ofNat, ENNReal.ofReal_coe_nnreal]
    have hmarkov : (2 : ℝ≥0∞) ^ (k : ℤ) * μ (O k) ≤ ∫⁻ x, lusinAreaFunctional μ F x ∂μ := by
      calc (2 : ℝ≥0∞) ^ (k : ℤ) * μ (O k)
          = ∫⁻ _ in O k, (2 : ℝ≥0∞) ^ (k : ℤ) ∂μ := by rw [setLIntegral_const]
        _ ≤ ∫⁻ x in O k, lusinAreaFunctional μ F x ∂μ :=
            setLIntegral_mono' (hO_meas k) fun x hx => hx.le
        _ ≤ ∫⁻ x, lusinAreaFunctional μ F x ∂μ := setLIntegral_le_lintegral _ _
    have hle_k : (2 : ℝ≥0∞) ^ k * tentL2Measure μ G (⋂ j : ℤ, T j) ≤ M := by
      calc (2 : ℝ≥0∞) ^ k * tentL2Measure μ G (⋂ j : ℤ, T j)
          ≤ (2 : ℝ≥0∞) ^ k * tentL2Measure μ G (T k) := by
            gcongr; exact iInter_subset T (k : ℤ)
        _ ≤ (2 : ℝ≥0∞) ^ k * ((D : ℝ≥0∞) ^ 2 * carlesonNorm (tentL2Measure μ G) μ * μ (Ω k)) := by
            gcongr; exact measure_tent_le_carlesonNorm_mul hD _ (Ω k)
        _ ≤ (2 : ℝ≥0∞) ^ k * ((D : ℝ≥0∞) ^ 2 * carlesonNorm (tentL2Measure μ G) μ *
              (2 * (D : ℝ≥0∞) ^ 2 * μ (O k))) := by
            gcongr; exact hΩ_bound k
        _ = 2 * (D : ℝ≥0∞) ^ 4 * carlesonNorm (tentL2Measure μ G) μ *
              ((2 : ℝ≥0∞) ^ (k : ℤ) * μ (O k)) := by
            rw [zpow_natCast]; ring
        _ ≤ M := by dsimp only [M]; gcongr
    have h2k_ne : (2 : ℝ≥0∞) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
    have h2k_top : (2 : ℝ≥0∞) ^ k ≠ ∞ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
    exact (ENNReal.mul_le_mul_iff_right h2k_ne h2k_top).1 (hle_k.trans hk)
  rw [tentL2Measure_def, withDensity_apply _ (MeasurableSet.iInter hT_meas)] at hG_inter
  have hGae : ∀ᵐ p ∂(tentMeasure μ).restrict (⋂ k : ℤ, T k), ‖G p‖ₑ = 0 := by
    filter_upwards [(lintegral_eq_zero_iff' (hG.pow_const 2).restrict).1 hG_inter] with p hp
    exact by simpa using hp
  refine (lintegral_eq_zero_iff' (hF.mul hG).restrict).2 ?_
  filter_upwards [hGae] with p hp; simp [hp]

/-- The complement `(⋃ k, tent (Ω k))ᶜ` of all stopping-time tents contributes zero to the
`T¹₂`–`T^∞₂` pairing because `F = 0` a.e. there. -/
private theorem tentSpace_duality_compl_iUnion_zero {X E₁ E₂ : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [ENorm E₁] [ENorm E₂]
    {μ : Measure X} {D : ℝ≥0} [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
    [SecondCountableTopology X] [SFinite μ]
    (hD : IsDoubling μ D) {F : X × ℝ → E₁} {G : X × ℝ → E₂}
    (hF : AEMeasurable (fun p => ‖F p‖ₑ) (tentMeasure μ))
    (hG : AEMeasurable (fun p => ‖G p‖ₑ) (tentMeasure μ)) :
    let O : ℤ → Set X := fun j => {x : X | (2 : ℝ≥0∞) ^ j < lusinAreaFunctional μ F x}
    let Ω : ℤ → Set X := fun j =>
      {x : X | (1 / 2 : ℝ≥0∞) <
        uncenteredMaximalFunction μ ((O j).indicator (fun _ => (1 : ℝ≥0∞))) x}
    let T : ℤ → Set (X × ℝ) := fun j => tent (Ω j)
    ∫⁻ p in (⋃ k : ℤ, T k)ᶜ, ‖F p‖ₑ * ‖G p‖ₑ ∂tentMeasure μ = 0 := by
  intro O Ω T
  have hO_meas : ∀ j : ℤ, MeasurableSet (O j) := fun j =>
    measurableSet_lt measurable_const (measurable_lusinAreaFunctional hF)
  have hT_meas : ∀ j : ℤ, MeasurableSet (T j) := fun j => measurableSet_tent (Ω j)
  have hO_anti : Antitone O := fun k₁ k₂ hk x hx => by
    have h2 : (2 : ℝ≥0∞) ^ k₁ ≤ (2 : ℝ≥0∞) ^ k₂ := by
      rw [two_zpow_eq_ofReal, two_zpow_eq_ofReal]
      exact ENNReal.ofReal_le_ofReal (zpow_le_zpow_right₀ one_le_two hk)
    exact h2.trans_lt hx
  let Z : Set X := {x : X | lusinAreaFunctional μ F x = 0}
  have hZ_meas : MeasurableSet Z := measurableSet_eq_fun (measurable_lusinAreaFunctional hF)
    measurable_const
  have hF_compl : ∫⁻ p in (⋃ k : ℤ, T k)ᶜ, ‖F p‖ₑ ^ 2 ∂tentMeasure μ = 0 := by
    have h1 := setLIntegral_sq_le_two_mul_setLIntegral_lusinAreaFunctional_sq hD hF
      (MeasurableSet.iUnion hT_meas).compl hZ_meas (fun p hp hpos => by
        have hnot : ∀ k : ℤ, p ∉ T k := fun k hk => hp (mem_iUnion.2 ⟨k, hk⟩)
        have hdec : Antitone fun n : ℕ => ball p.1 p.2 \ O (-(n : ℤ)) := fun m n hmn =>
          sdiff_subset_sdiff_right (hO_anti (by omega))
        have hinter_Z : (⋂ n : ℕ, ball p.1 p.2 \ O (-(n : ℤ))) = ball p.1 p.2 ∩ Z := by
          ext x
          simp only [mem_iInter, Set.mem_sdiff, mem_inter_iff, O, Z, mem_ofPred_eq]
          constructor
          · intro hx
            refine ⟨(hx 0).1, le_antisymm ?_ zero_le⟩
            refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
            rw [zero_add]
            obtain ⟨n, hn⟩ := exists_nat_gt ((ε : ℝ)⁻¹)
            have hε' : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.2 hε
            have hpow : ((2 : ℝ) ^ n)⁻¹ ≤ (ε : ℝ) := by
              have h2n : (n : ℝ) ≤ (2 : ℝ) ^ n := by
                exact_mod_cast Nat.le_of_lt Nat.lt_two_pow_self
              have hinv : ((2 : ℝ) ^ n)⁻¹ ≤ (n : ℝ)⁻¹ :=
                inv_anti₀ (by linarith [inv_pos.2 hε']) h2n
              have hinv' : (n : ℝ)⁻¹ ≤ (ε : ℝ) := by
                rw [inv_le_comm₀ (by linarith [inv_pos.2 hε']) hε']
                exact hn.le
              exact hinv.trans hinv'
            have hxn : lusinAreaFunctional μ F x ≤ (2 : ℝ≥0∞) ^ (-(n : ℤ)) := not_lt.1 (hx n).2
            refine hxn.trans ?_
            rw [two_zpow_eq_ofReal, zpow_neg, zpow_natCast, ← ENNReal.ofReal_coe_nnreal]
            exact ENNReal.ofReal_le_ofReal hpow
          · rintro ⟨hx1, hx2⟩ n
            exact ⟨hx1, by simp [hx2]⟩
        have htend : Tendsto (fun n : ℕ => μ (ball p.1 p.2 \ O (-(n : ℤ)))) atTop
            (𝓝 (μ (ball p.1 p.2 ∩ Z))) := by
          rw [← hinter_Z]
          exact tendsto_measure_iInter_atTop
            (fun n => (measurableSet_ball.diff (hO_meas _)).nullMeasurableSet) hdec
            ⟨0, ne_top_of_le_ne_top (hD.measure_ball_ne_top p.1 p.2) (measure_mono sdiff_subset)⟩
        have htend2 := ENNReal.Tendsto.const_mul htend (Or.inr (by norm_num : (2 : ℝ≥0∞) ≠ ∞))
        exact ge_of_tendsto' htend2 fun n =>
          measure_ball_le_two_mul_diff_of_not_mem_tent hD (hO_meas _) hpos (hnot _))
    refine le_antisymm (h1.trans ?_) zero_le
    have hZ0 : ∫⁻ x in Z, lusinAreaFunctional μ F x ^ 2 ∂μ = 0 := by
      refine (lintegral_eq_zero_iff'
        ((measurable_lusinAreaFunctional hF).pow_const 2).aemeasurable).2 ?_
      refine ae_restrict_of_forall_mem hZ_meas fun x hx => ?_
      simp only [Z, mem_ofPred_eq] at hx
      simp [hx]
    simp [hZ0]
  have hFae : ∀ᵐ p ∂(tentMeasure μ).restrict (⋃ k : ℤ, T k)ᶜ, ‖F p‖ₑ = 0 := by
    filter_upwards [(lintegral_eq_zero_iff' (hF.pow_const 2).restrict).1 hF_compl] with p hp
    exact by simpa using hp
  refine (lintegral_eq_zero_iff' (hF.mul hG).restrict).2 ?_
  filter_upwards [hFae] with p hp; simp [hp]
-- Assemble the full integral from the layers `R k` and the two null residuals.

/-- Any antitone `ℤ`-indexed family of sets `T` partitions `univ` into the layers
`T k \ T (k + 1)`, the intersection `⋂ k, T k`, and the complement `(⋃ k, T k)ᶜ`. -/
private theorem univ_eq_iUnion_sdiff_union_iInter_union_compl {α : Type*} {T : ℤ → Set α}
    (hT_anti : Antitone T) :
    (univ : Set α) = (⋃ k : ℤ, T k \ T (k + 1)) ∪ (⋂ k : ℤ, T k) ∪ (⋃ k : ℤ, T k)ᶜ := by
  let R : ℤ → Set α := fun k => T k \ T (k + 1)
  -- `change` unfolds the local set definitions to expose the set identity.
  change (univ : Set α) = (⋃ k : ℤ, R k) ∪ (⋂ k : ℤ, T k) ∪ (⋃ k : ℤ, T k)ᶜ
  ext p
  simp only [mem_univ, mem_union, mem_iUnion, mem_iInter, mem_compl_iff, true_iff]
  by_cases hu : ∃ k : ℤ, p ∈ T k
  · by_cases hi : ∀ k : ℤ, p ∈ T k
    · exact Or.inl (Or.inr hi)
    · push Not at hi
      obtain ⟨k₁, hk₁⟩ := hu
      obtain ⟨k₂, hk₂⟩ := hi
      -- Find the largest `k` with `p ∈ T k` between `k₁` and `k₂`.
      have hklt : k₁ < k₂ := by
        by_contra h
        push Not at h
        exact hk₂ (hT_anti h hk₁)
      let P : ℕ → Prop := fun m => p ∉ T (k₁ + (m : ℤ))
      have hex : ∃ m : ℕ, P m := ⟨(k₂ - k₁).toNat, by
        have hEq : k₁ + ((k₂ - k₁).toNat : ℤ) = k₂ := by omega
        dsimp only [P]
        rw [hEq]
        exact hk₂⟩
      classical
      let m₀ := Nat.find hex
      have hm₀ : P m₀ := Nat.find_spec hex
      have hm₀_pos : 0 < m₀ := by
        rcases Nat.eq_zero_or_pos m₀ with h0 | hpos
        · exfalso; simp only [P, h0, Nat.cast_zero, add_zero] at hm₀; exact hm₀ hk₁
        · exact hpos
      have hprev : p ∈ T (k₁ + ((m₀ - 1 : ℕ) : ℤ)) := by
        by_contra hnot
        exact Nat.find_min hex (Nat.sub_lt hm₀_pos one_pos) hnot
      refine Or.inl (Or.inl ⟨k₁ + ((m₀ - 1 : ℕ) : ℤ), hprev, ?_⟩)
      have heq : k₁ + ((m₀ - 1 : ℕ) : ℤ) + 1 = k₁ + (m₀ : ℤ) := by omega
      rw [heq]; exact hm₀
  · exact Or.inr hu

/-- **Coifman–Meyer–Stein `T¹₂`–`T^∞₂` duality inequality** (1985). On a space of homogeneous
type `(X, d, μ)` with doubling constant `D`, for any `F, G` with `‖F ·‖ₑ` and `‖G ·‖ₑ`
a.e. measurable with respect to `tentMeasure μ`,

`∫⁻ p, ‖F p‖ₑ * ‖G p‖ₑ ∂(tentMeasure μ) ≤ 16 D³ (∫⁻ x, A(F)(x) ∂μ) ‖tentL2Measure μ G‖_C^(1/2)`. -/
theorem lintegral_enorm_mul_le_lintegral_lusinAreaFunctional_mul_carlesonNorm
    [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure] (hD : IsDoubling μ D)
    {F : X × ℝ → E₁} {G : X × ℝ → E₂}
    (hF : AEMeasurable (fun p => ‖F p‖ₑ) (tentMeasure μ))
    (hG : AEMeasurable (fun p => ‖G p‖ₑ) (tentMeasure μ)) :
    ∫⁻ p, ‖F p‖ₑ * ‖G p‖ₑ ∂tentMeasure μ ≤
      16 * (D : ℝ≥0∞) ^ 3 * (∫⁻ x, lusinAreaFunctional μ F x ∂μ) *
        carlesonNorm (tentL2Measure μ G) μ ^ (1 / 2 : ℝ) := by
  have : SecondCountableTopology X := secondCountableTopology_of_isDoubling hD
  have : SFinite μ := inferInstance
  have : SFinite (tentMeasure μ) := sFinite_tentMeasure
  -- Degenerate `0` and `∞` cases.
  rcases eq_or_ne (carlesonNorm (tentL2Measure μ G) μ) 0 with hG0 | hG0
  · have htent0 : tentL2Measure μ G (tent (univ : Set X)) = 0 := by
      have h := measure_tent_le_carlesonNorm_mul hD (tentL2Measure μ G) univ
      simp only [hG0, mul_zero, zero_mul, nonpos_iff_eq_zero] at h
      exact h
    rw [tent_univ, tentL2Measure_def,
      withDensity_apply _ (MeasurableSet.univ.prod measurableSet_Ioi)]
      at htent0
    have hGae : (fun p => ‖G p‖ₑ) =ᵐ[tentMeasure μ] 0 := by
      have hpos : ∀ᵐ p ∂tentMeasure μ, p ∈ (univ : Set X) ×ˢ Ioi (0 : ℝ) := by
        rw [ae_iff]
        have hEq : {p : X × ℝ | p ∉ (univ : Set X) ×ˢ Ioi (0 : ℝ)} = {p | p.2 ≤ 0} := by
          ext p; simp [not_lt]
        rw [hEq]
        exact tentMeasure_snd_nonpos
      have hsq : ∀ᵐ p ∂(tentMeasure μ).restrict ((univ : Set X) ×ˢ Ioi 0), ‖G p‖ₑ ^ 2 = 0 :=
        (lintegral_eq_zero_iff' (hG.pow_const 2).restrict).1 htent0
      rw [ae_restrict_iff' (MeasurableSet.univ.prod measurableSet_Ioi)] at hsq
      filter_upwards [hpos, hsq] with p hp hsqp
      exact by simpa using hsqp hp
    have hzero : ∫⁻ p, ‖F p‖ₑ * ‖G p‖ₑ ∂tentMeasure μ = 0 := by
      refine (lintegral_eq_zero_iff' (hF.mul hG)).2 ?_
      filter_upwards [hGae] with p hp; simp [hp]
    simp [hzero]
  rcases eq_or_ne (∫⁻ x, lusinAreaFunctional μ F x ∂μ) 0 with hF0 | hF0
  · have hA0 : ∀ᵐ x ∂μ, lusinAreaFunctional μ F x = 0 :=
      (lintegral_eq_zero_iff (measurable_lusinAreaFunctional hF)).1 hF0
    have hsq0 : ∫⁻ p, ‖F p‖ₑ ^ 2 ∂tentMeasure μ = 0 := by
      rw [← lintegral_lusinAreaFunctional_sq hD hF]
      refine (lintegral_eq_zero_iff ((measurable_lusinAreaFunctional hF).pow_const 2)).2 ?_
      filter_upwards [hA0] with x hx; simp [hx]
    have hFae : (fun p => ‖F p‖ₑ) =ᵐ[tentMeasure μ] 0 := by
      filter_upwards [(lintegral_eq_zero_iff' (hF.pow_const 2)).1 hsq0] with p hp
      exact by simpa using hp
    have hzero : ∫⁻ p, ‖F p‖ₑ * ‖G p‖ₑ ∂tentMeasure μ = 0 := by
      refine (lintegral_eq_zero_iff' (hF.mul hG)).2 ?_
      filter_upwards [hFae] with p hp; simp [hp]
    simp [hzero]
  have hD0 : (D : ℝ≥0∞) ≠ 0 := by
    intro hDzero
    have hD' : D = 0 := by exact_mod_cast hDzero
    rcases isEmpty_or_nonempty X with hE | ⟨⟨x₀⟩⟩
    · exact hF0 (by simp)
    · have hle := hD.measure_ball_two_mul_le x₀ 1
      rw [hD'] at hle
      simp only [ENNReal.coe_zero, zero_mul, nonpos_iff_eq_zero] at hle
      exact (measure_ball_pos μ x₀ (by norm_num : (0 : ℝ) < 2 * 1)).ne' hle
  rcases eq_or_ne (carlesonNorm (tentL2Measure μ G) μ) ∞ with hGtop | hGtop
  · have hrhs : 16 * (D : ℝ≥0∞) ^ 3 * (∫⁻ x, lusinAreaFunctional μ F x ∂μ) *
        carlesonNorm (tentL2Measure μ G) μ ^ (1 / 2 : ℝ) = ∞ := by
      rw [hGtop, ENNReal.top_rpow_of_pos (by norm_num)]
      exact ENNReal.mul_top (mul_ne_zero
        (mul_ne_zero (by norm_num) (pow_ne_zero 3 hD0)) hF0)
    rw [hrhs]; exact le_top
  rcases eq_or_ne (∫⁻ x, lusinAreaFunctional μ F x ∂μ) ∞ with hFtop | hFtop
  · have hGrpow : carlesonNorm (tentL2Measure μ G) μ ^ (1 / 2 : ℝ) ≠ 0 :=
      (ENNReal.rpow_pos (pos_iff_ne_zero.2 hG0) hGtop).ne'
    have hrhs : 16 * (D : ℝ≥0∞) ^ 3 * (∫⁻ x, lusinAreaFunctional μ F x ∂μ) *
        carlesonNorm (tentL2Measure μ G) μ ^ (1 / 2 : ℝ) = ∞ := by
      rw [hFtop, ENNReal.mul_top (mul_ne_zero (by norm_num) (pow_ne_zero 3 hD0)),
        ENNReal.top_mul hGrpow]
    rw [hrhs]; exact le_top
  -- Stopping-time decomposition: `O k = {A(F) > 2^k}`, `Ω k = {M_u(1_{O k}) > 1/2}`.
  let O : ℤ → Set X := fun k => {x : X | (2 : ℝ≥0∞) ^ k < lusinAreaFunctional μ F x}
  let Ω : ℤ → Set X := fun k =>
    {x : X | (1 / 2 : ℝ≥0∞) <
      uncenteredMaximalFunction μ ((O k).indicator (fun _ => (1 : ℝ≥0∞))) x}
  let T : ℤ → Set (X × ℝ) := fun k => tent (Ω k)
  let R : ℤ → Set (X × ℝ) := fun k => T k \ T (k + 1)
  have hO_meas : ∀ k : ℤ, MeasurableSet (O k) := fun k =>
    measurableSet_lt measurable_const (measurable_lusinAreaFunctional hF)
  have hO_anti : Antitone O := fun k₁ k₂ hk x hx => by
    have h2 : (2 : ℝ≥0∞) ^ k₁ ≤ (2 : ℝ≥0∞) ^ k₂ := by
      rw [two_zpow_eq_ofReal, two_zpow_eq_ofReal]
      exact ENNReal.ofReal_le_ofReal (zpow_le_zpow_right₀ one_le_two hk)
    exact h2.trans_lt hx
  have hΩ_anti : Antitone Ω := fun k₁ k₂ hk x hx => by
    have hx' : (1 / 2 : ℝ≥0∞) <
        uncenteredMaximalFunction μ ((O k₂).indicator (fun _ => (1 : ℝ≥0∞))) x := hx
    refine lt_of_lt_of_le hx' ?_
    rw [uncenteredMaximalFunction_def]
    refine iSup_le fun y => iSup_le fun r => iSup_le fun hy => ?_
    refine le_trans ?_ (setLAverage_le_uncenteredMaximalFunction μ
      ((O k₁).indicator (fun _ => (1 : ℝ≥0∞))) hy)
    rw [setLAverage_eq, setLAverage_eq]
    gcongr with z
    by_cases hz : z ∈ O k₂
    · simp [hz, hO_anti hk hz]
    · simp [hz]
  have hT_anti : Antitone T := fun k₁ k₂ hk => tent_mono (hΩ_anti hk)
  have hΩ_bound : ∀ k : ℤ, μ (Ω k) ≤ 2 * (D : ℝ≥0∞) ^ 2 * μ (O k) := by
    intro k
    have hw := mul_meas_lt_uncenteredMaximalFunction_le hD
      ((O k).indicator (fun _ => (1 : ℝ≥0∞))) (1 / 2 : ℝ≥0∞)
    have hlint : ∫⁻ x, ‖(O k).indicator (fun _ => (1 : ℝ≥0∞)) x‖ₑ ∂μ = μ (O k) := by
      have hEq : (fun x => ‖(O k).indicator (fun _ => (1 : ℝ≥0∞)) x‖ₑ) =
          (O k).indicator (fun _ => (1 : ℝ≥0∞)) := by
        ext x; by_cases hx : x ∈ O k <;> simp [hx]
      rw [hEq, lintegral_indicator (hO_meas k), setLIntegral_const, one_mul]
    rw [hlint] at hw
    have h2half : (2 : ℝ≥0∞) * (1 / 2) = 1 := by
      rw [one_div, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
    calc μ (Ω k) = 2 * ((1 / 2 : ℝ≥0∞) * μ (Ω k)) := by rw [← mul_assoc, h2half, one_mul]
      _ ≤ 2 * ((D : ℝ≥0∞) ^ 2 * μ (O k)) := by gcongr
      _ = 2 * (D : ℝ≥0∞) ^ 2 * μ (O k) := by ring
  -- Bound on each layer `R k = T k \ T (k + 1)` via Cauchy–Schwarz.
  have hlayer : ∀ k : ℤ, ∫⁻ p in R k, ‖F p‖ₑ * ‖G p‖ₑ ∂tentMeasure μ ≤
      4 * (D : ℝ≥0∞) * carlesonNorm (tentL2Measure μ G) μ ^ (1 / 2 : ℝ) *
        ((2 : ℝ≥0∞) ^ k * μ (Ω k)) :=
    fun k => tentSpace_duality_layer_bound hD hF hG k
  have hinter_zero : ∫⁻ p in (⋂ k : ℤ, T k), ‖F p‖ₑ * ‖G p‖ₑ ∂tentMeasure μ = 0 :=
    tentSpace_duality_iInter_zero hD hF hG hGtop hFtop hΩ_bound
  have hcompl_zero : ∫⁻ p in (⋃ k : ℤ, T k)ᶜ, ‖F p‖ₑ * ‖G p‖ₑ ∂tentMeasure μ = 0 :=
    tentSpace_duality_compl_iUnion_zero hD hF hG
  have hcover : (univ : Set (X × ℝ)) = (⋃ k : ℤ, R k) ∪ (⋂ k : ℤ, T k) ∪ (⋃ k : ℤ, T k)ᶜ :=
    univ_eq_iUnion_sdiff_union_iInter_union_compl hT_anti
  have hsum : ∫⁻ p, ‖F p‖ₑ * ‖G p‖ₑ ∂tentMeasure μ ≤
      ∑' k : ℤ, ∫⁻ p in R k, ‖F p‖ₑ * ‖G p‖ₑ ∂tentMeasure μ := by
    calc ∫⁻ p, ‖F p‖ₑ * ‖G p‖ₑ ∂tentMeasure μ
        = ∫⁻ p in (⋃ k : ℤ, R k) ∪ (⋂ k : ℤ, T k) ∪ (⋃ k : ℤ, T k)ᶜ,
            ‖F p‖ₑ * ‖G p‖ₑ ∂tentMeasure μ := by rw [← hcover, setLIntegral_univ]
      _ ≤ ∫⁻ p in (⋃ k : ℤ, R k) ∪ (⋂ k : ℤ, T k), ‖F p‖ₑ * ‖G p‖ₑ ∂tentMeasure μ +
            ∫⁻ p in (⋃ k : ℤ, T k)ᶜ, ‖F p‖ₑ * ‖G p‖ₑ ∂tentMeasure μ :=
          lintegral_union_le _ _ _
      _ ≤ (∫⁻ p in (⋃ k : ℤ, R k), ‖F p‖ₑ * ‖G p‖ₑ ∂tentMeasure μ +
            ∫⁻ p in (⋂ k : ℤ, T k), ‖F p‖ₑ * ‖G p‖ₑ ∂tentMeasure μ) + 0 := by
          rw [hcompl_zero]
          gcongr
          exact lintegral_union_le _ _ _
      _ = ∫⁻ p in (⋃ k : ℤ, R k), ‖F p‖ₑ * ‖G p‖ₑ ∂tentMeasure μ := by
          rw [hinter_zero, add_zero, add_zero]
      _ ≤ ∑' k : ℤ, ∫⁻ p in R k, ‖F p‖ₑ * ‖G p‖ₑ ∂tentMeasure μ :=
          lintegral_iUnion_le _ _
  calc ∫⁻ p, ‖F p‖ₑ * ‖G p‖ₑ ∂tentMeasure μ
      ≤ ∑' k : ℤ, ∫⁻ p in R k, ‖F p‖ₑ * ‖G p‖ₑ ∂tentMeasure μ := hsum
    _ ≤ ∑' k : ℤ, 4 * (D : ℝ≥0∞) * carlesonNorm (tentL2Measure μ G) μ ^ (1 / 2 : ℝ) *
          ((2 : ℝ≥0∞) ^ k * μ (Ω k)) := tsum_le_tsum hlayer
    _ = 4 * (D : ℝ≥0∞) * carlesonNorm (tentL2Measure μ G) μ ^ (1 / 2 : ℝ) *
          ∑' k : ℤ, (2 : ℝ≥0∞) ^ k * μ (Ω k) := ENNReal.tsum_mul_left
    _ ≤ 4 * (D : ℝ≥0∞) * carlesonNorm (tentL2Measure μ G) μ ^ (1 / 2 : ℝ) *
          ∑' k : ℤ, (2 : ℝ≥0∞) ^ k * (2 * (D : ℝ≥0∞) ^ 2 * μ (O k)) := by
        gcongr with k; exact hΩ_bound k
    _ = 8 * (D : ℝ≥0∞) ^ 3 * carlesonNorm (tentL2Measure μ G) μ ^ (1 / 2 : ℝ) *
          ∑' k : ℤ, (2 : ℝ≥0∞) ^ k * μ (O k) := by
        have hfac : ∀ k : ℤ, (2 : ℝ≥0∞) ^ k * (2 * (D : ℝ≥0∞) ^ 2 * μ (O k)) =
            (2 * (D : ℝ≥0∞) ^ 2) * ((2 : ℝ≥0∞) ^ k * μ (O k)) := fun k => by ring
        simp_rw [hfac, ENNReal.tsum_mul_left]
        ring
    _ ≤ 8 * (D : ℝ≥0∞) ^ 3 * carlesonNorm (tentL2Measure μ G) μ ^ (1 / 2 : ℝ) *
          (2 * ∫⁻ x, lusinAreaFunctional μ F x ∂μ) := by
        gcongr
        exact tsum_zpow_two_mul_measure_lt_le (measurable_lusinAreaFunctional hF)
    _ = 16 * (D : ℝ≥0∞) ^ 3 * (∫⁻ x, lusinAreaFunctional μ F x ∂μ) *
          carlesonNorm (tentL2Measure μ G) μ ^ (1 / 2 : ℝ) := by ring

end Duality

end TauCeti.Carleson

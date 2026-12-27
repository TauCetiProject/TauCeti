/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.MaximalFunction.Uncentered.Enlargement
public import TauCeti.MeasureTheory.Measure.Carleson.Area.Functional
public import TauCeti.MeasureTheory.Measure.Carleson.Tent
import TauCeti.MeasureTheory.Integral.MaximalFunction.Doubling.Basic

/-!
# What the stopping-time layers leave out

For a function `f : X → ℝ≥0∞` on a pseudometric space with a measure `μ` and the levels `2ᵏ`,
`k ∈ ℤ`, let `T_k` be the tent over the maximal enlargement of `{f > 2ᵏ}`. The proof of the duality
of Coifman, Meyer and Stein cuts the upper half-space into the layers `T_k \ T_{k+1}`. The layers
leave out the points that lie in no `T_k` and the points that lie in every `T_k`. The two results
here say that these points do not matter.

## Main results

* `MeasureTheory.Measure.setLIntegral_enorm_sq_compl_iUnion_tent_eq_zero`: if `f` is the area
  functional of `F` of aperture `1`, `μ` is finite on balls and `X` is second countable with
  measurable open sets, then the integral of `‖F‖ₑ²` over the complement of the union of the `T_k`
  is zero.
* `TauCeti.IsDoubling.measure_iInter_tent_maximalEnlargement_eq_zero`: if `μ` is a locally
  finite doubling measure, the open sets of `X` are measurable and `f` is a.e. measurable, then the
  intersection of the `T_k` is a null set for a measure `ν` on `X × ℝ`, provided that the product of
  the Carleson norm of `ν` and `∫ f dμ` is finite.

## References

* R. R. Coifman, Y. Meyer, E. M. Stein, *Some new function spaces and their applications to
  harmonic analysis*, J. Funct. Anal. **62** (1985), 304–335.
-/

public section

open MeasureTheory Metric Set TauCeti
open scoped ENNReal NNReal

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {μ : Measure X}

/-- **The part outside all tents.** Let `X` be second countable with measurable open sets and let
`μ` be finite on balls. Then, for every `F : X × ℝ → E`, measurable or not, the integral of
`‖F ·‖ₑ²` for `μ.upperHalfSpaceMeasure` over the points that lie in none of the tents over the
maximal enlargements of the sets `{A(F) > 2ᵏ}`, `k ∈ ℤ`, is zero. -/
theorem MeasureTheory.Measure.setLIntegral_enorm_sq_compl_iUnion_tent_eq_zero
    [SecondCountableTopology X] {E : Type*} [ENorm E]
    (hfin : ∀ (x : X) (r : ℝ), μ (ball x r) ≠ ∞) (F : X × ℝ → E) :
    ∫⁻ p in (⋃ k : ℤ, tent (maximalEnlargement μ {x | 2 ^ k < μ.areaFunctional 1 F x}))ᶜ,
      ‖F p‖ₑ ^ 2 ∂μ.upperHalfSpaceMeasure = 0 := by
  have : IsLocallyFiniteMeasure μ :=
    isLocallyFiniteMeasure_of_forall_measure_ball_ne_top one_pos fun x => hfin x 1
  have hA : Measurable (μ.areaFunctional 1 F) := measurable_areaFunctional measurable_dist 1 F
  have hzero : ∫⁻ x in {x | μ.areaFunctional 1 F x = 0}, μ.areaFunctional 1 F x ^ 2 ∂μ = 0 :=
    setLIntegral_eq_zero (measurableSet_eq_fun hA measurable_const) fun x hx => by
      rw [mem_ofPred_eq] at hx
      simp [hx]
  refine le_antisymm ((setLIntegral_enorm_sq_le_mul_setLIntegral_areaFunctional_sq hfin one_pos F
    (T := {x | μ.areaFunctional 1 F x = 0}) (c := 2)
    (MeasurableSet.iUnion fun k => measurableSet_tent _).compl fun p hp ht => ?_).trans_eq
      (by rw [hzero, mul_zero])) zero_le
  -- At least half of the ball lies in `{A(F) ≤ 2ᵏ}` for every `k`, hence in `{A(F) = 0}`.
  rw [one_mul]
  have hcut (k : ℤ) :
      μ (ball p.1 p.2) ≤ 2 * μ (ball p.1 p.2 \ {x | 2 ^ k < μ.areaFunctional 1 F x}) :=
    measure_ball_le_two_mul_measure_sdiff_of_not_subset_maximalEnlargement (hfin _ _) fun h =>
      hp (mem_iUnion.2 ⟨k, mem_tent.2 ⟨ht, h⟩⟩)
  have hmono : Monotone fun k : ℤ => ball p.1 p.2 \ {x | 2 ^ k < μ.areaFunctional 1 F x} :=
    fun i j hij => sdiff_subset_sdiff_right fun x hx => by
      rw [mem_ofPred_eq] at hx ⊢
      exact (ENNReal.zpow_le_of_le one_le_two hij).trans_lt hx
  have hsub : ⋂ k : ℤ, ball p.1 p.2 \ {x | 2 ^ k < μ.areaFunctional 1 F x} ⊆
      ball p.1 p.2 ∩ {x | μ.areaFunctional 1 F x = 0} := by
    intro x hx
    have h0 : μ.areaFunctional 1 F x = 0 := by
      refine ENNReal.eq_zero_of_le_mul_pow (r := 2⁻¹) (ε := 1)
        (ENNReal.inv_lt_one.2 ENNReal.one_lt_two) fun n => ?_
      have hn := (mem_iInter.1 hx (-(n : ℤ))).2
      rw [mem_ofPred_eq, not_lt, ENNReal.zpow_neg, zpow_natCast, ENNReal.inv_pow] at hn
      rwa [ENNReal.coe_one, one_mul]
    exact ⟨(mem_iInter.1 hx 0).1, h0⟩
  calc μ (ball p.1 p.2)
      ≤ ⨅ k : ℤ, 2 * μ (ball p.1 p.2 \ {x | 2 ^ k < μ.areaFunctional 1 F x}) := le_iInf hcut
    _ = 2 * ⨅ k : ℤ, μ (ball p.1 p.2 \ {x | 2 ^ k < μ.areaFunctional 1 F x}) :=
        (ENNReal.mul_iInf_of_ne two_ne_zero ENNReal.ofNat_ne_top).symm
    _ = 2 * μ (⋂ k : ℤ, ball p.1 p.2 \ {x | 2 ^ k < μ.areaFunctional 1 F x}) :=
        congrArg (2 * ·) (hmono.measure_iInter (fun k => (measurableSet_ball.diff
          (measurableSet_lt measurable_const hA)).nullMeasurableSet)
          ⟨0, measure_ne_top_of_subset sdiff_subset (hfin _ _)⟩).symm
    _ ≤ 2 * μ (ball p.1 p.2 ∩ {x | μ.areaFunctional 1 F x = 0}) :=
        mul_le_mul' le_rfl (measure_mono hsub)

/-- **The part inside all tents.** Let `μ` be a locally finite doubling measure on a space with
measurable open sets, and let `f : X → ℝ≥0∞` be a.e. measurable. If the product of the Carleson norm
of `ν` with respect to `μ` and the integral of `f` is finite, then the intersection of the tents
over the maximal enlargements of the sets `{f > 2ᵏ}`, `k ∈ ℤ`, is a null set for `ν`. -/
theorem TauCeti.IsDoubling.measure_iInter_tent_maximalEnlargement_eq_zero
    [IsLocallyFiniteMeasure μ] {D : ℝ≥0} (hD : IsDoubling μ D)
    {ν : Measure (X × ℝ)} {f : X → ℝ≥0∞} (hf : AEMeasurable f μ)
    (hν : ν.carlesonNorm μ * ∫⁻ x, f x ∂μ ≠ ∞) :
    ν (⋂ k : ℤ, tent (maximalEnlargement μ {x | 2 ^ k < f x})) = 0 := by
  rcases eq_or_ne μ 0 with rfl | hμ
  · -- For `μ = 0` the maximal function vanishes, so the enlargements are empty.
    have hzero : IsDoubling (0 : Measure X) 0 := isDoubling_iff.2 fun _ _ => by simp
    have hE (s : Set X) : maximalEnlargement (0 : Measure X) s = ∅ :=
      eq_empty_of_forall_notMem fun x hx => by
        simp [uncenteredMaximalFunction_eq_zero_of_isDoubling_zero hzero] at hx
    exact measure_mono_null (iInter_subset _ 0) (by simp [hE])
  have : μ.IsOpenPosMeasure := hD.isOpenPosMeasure hμ
  have hC : (D : ℝ≥0∞) ^ 2 * (2 * D ^ 2) * (ν.carlesonNorm μ * ∫⁻ x, f x ∂μ) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top)
      (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top))) hν
  lift (D : ℝ≥0∞) ^ 2 * (2 * D ^ 2) * (ν.carlesonNorm μ * ∫⁻ x, f x ∂μ) to ℝ≥0 using hC with C hCeq
  refine ENNReal.eq_zero_of_le_mul_pow (r := 2⁻¹) (ε := C) (ENNReal.inv_lt_one.2 ENNReal.one_lt_two)
    fun n => ?_
  rw [hCeq]
  have hO : μ {x | 2 ^ (n : ℤ) < f x} ≤ (∫⁻ x, f x ∂μ) * 2⁻¹ ^ n := by
    calc μ {x | 2 ^ (n : ℤ) < f x} ≤ μ {x | 2 ^ n ≤ f x} := measure_mono fun x hx => by
          rw [mem_ofPred_eq, zpow_natCast] at hx
          exact hx.le
      _ ≤ (∫⁻ x, f x ∂μ) / 2 ^ n := meas_ge_le_lintegral_div hf (pow_ne_zero n two_ne_zero)
          (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)
      _ = (∫⁻ x, f x ∂μ) * 2⁻¹ ^ n := by rw [div_eq_mul_inv, ENNReal.inv_pow]
  calc ν (⋂ k : ℤ, tent (maximalEnlargement μ {x | 2 ^ k < f x}))
      ≤ ν (tent (maximalEnlargement μ {x | 2 ^ (n : ℤ) < f x})) :=
        measure_mono (iInter_subset _ (n : ℤ))
    _ ≤ D ^ 2 * ν.carlesonNorm μ * μ (maximalEnlargement μ {x | 2 ^ (n : ℤ) < f x}) :=
        hD.measure_tent_le_carlesonNorm_mul _ _
    _ ≤ D ^ 2 * ν.carlesonNorm μ * (2 * D ^ 2 * ((∫⁻ x, f x ∂μ) * 2⁻¹ ^ n)) :=
        mul_le_mul' le_rfl ((hD.measure_maximalEnlargement_le _).trans (mul_le_mul' le_rfl hO))
    _ = D ^ 2 * (2 * D ^ 2) * (ν.carlesonNorm μ * ∫⁻ x, f x ∂μ) * 2⁻¹ ^ n := by ring

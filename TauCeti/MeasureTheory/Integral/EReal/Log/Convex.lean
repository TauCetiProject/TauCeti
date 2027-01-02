/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import TauCeti.MeasureTheory.Integral.EReal.Basic
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import TauCeti.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Data.EReal.Operations
import TauCeti.MeasureTheory.Integral.EReal.Linear
import TauCeti.MeasureTheory.Integral.EReal.Order

/-!
# Upper bounds for integrals of logarithms on a convex set of functions

Let `P` be a finite measure and let `𝓔` be a convex set of almost everywhere measurable functions
with values in `[0, ∞]`. Suppose that `∫ log Y dP ≤ v` for every `Y ∈ 𝓔`, where the integral is the
extended one, `MeasureTheory.erealIntegral`. This file extends the bound from `𝓔` to the
combinations `a X + b Y` with arbitrary weights, where the total weight adds `P(α) log (a + b)`, and
to the almost everywhere limits of the sequences in `𝓔`. The bound for the limits needs an element
of `𝓔` such that the integral of its logarithm is not `-∞`. The set `𝓔` need not be closed in any
sense.

## Main results

* `Convex.erealIntegral_log_add_mul_le`: the bound for combinations of two elements.
* `Convex.ae_ne_top_of_erealIntegral_log_le`: if the bound `v` is not `∞`, the elements of `𝓔` are
  finite almost everywhere.
* `Convex.erealIntegral_log_le_of_tendsto`: the bound for almost everywhere limits.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

variable {α : Type*} {mα : MeasurableSpace α} {P : Measure α} {𝓔 : Set (α → ℝ≥0∞)}

/-- If the integrals of the logarithms of the elements of a convex set `𝓔` are at most `v`, those of
the combinations `a X + b Y` of two elements are at most `v + P(α) log (a + b)`. If `a = b = 0`, the
last term is `0`, by the convention `Real.log 0 = 0`. -/
theorem Convex.erealIntegral_log_add_mul_le [IsFiniteMeasure P] (h𝓔 : Convex ℝ≥0∞ 𝓔)
    (h_meas : ∀ Y ∈ 𝓔, AEMeasurable Y P) {v : EReal}
    (hv : ∀ Y ∈ 𝓔, erealIntegral P (fun x ↦ ENNReal.log (Y x)) ≤ v) {X Y : α → ℝ≥0∞} (hX : X ∈ 𝓔)
    (hY : Y ∈ 𝓔) (a b : ℝ≥0) :
    erealIntegral P (fun x ↦ ENNReal.log (a * X x + b * Y x)) ≤
      v + ((P.real univ * Real.log (a + b) : ℝ) : EReal) := by
  rcases eq_or_ne (a + b) 0 with hab | hab
  · obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by simpa using hab
    refine (erealIntegral_mono fun x ↦ ENNReal.log_monotone (b := X x) (by simp)).trans ?_
    simpa using hv X hX
  have hab' : ((a + b : ℝ≥0) : ℝ≥0∞) ≠ 0 := by exact_mod_cast hab
  set W : α → ℝ≥0∞ := ((a / (a + b) : ℝ≥0) : ℝ≥0∞) • X + ((b / (a + b) : ℝ≥0) : ℝ≥0∞) • Y
  have hW : W ∈ 𝓔 := h𝓔 hX hY zero_le zero_le (by
    rw [← ENNReal.coe_add, ← add_div, div_self hab, ENNReal.coe_one])
  have hlog : ENNReal.log ((a + b : ℝ≥0) : ℝ≥0∞) = (Real.log (a + b) : EReal) := by
    rw [ENNReal.log_pos_real hab' ENNReal.coe_ne_top, ENNReal.coe_toReal, NNReal.coe_add]
  have h_eq (x : α) : ENNReal.log (a * X x + b * Y x) =
      ENNReal.log (W x) + (Real.log (a + b) : EReal) := by
    rw [← hlog, ← ENNReal.log_mul_add]
    simp only [W, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_right_comm _ _
      ((a + b : ℝ≥0) : ℝ≥0∞), ← ENNReal.coe_mul, div_mul_cancel₀ _ hab]
  simp_rw [h_eq]
  rw [erealIntegral_add_coe_const (f := fun x ↦ ENNReal.log (W x))
    (ENNReal.measurable_log.comp_aemeasurable (h_meas W hW))]
  gcongr
  exact hv W hW

/-- Let `𝓔` be a convex set of functions such that the integrals of the logarithms of its elements
have an upper bound `v ≠ ∞`. If one of these integrals is not `-∞`, every element of `𝓔` is finite
almost everywhere. -/
theorem Convex.ae_ne_top_of_erealIntegral_log_le [IsFiniteMeasure P] (h𝓔 : Convex ℝ≥0∞ 𝓔)
    (h_meas : ∀ Y ∈ 𝓔, AEMeasurable Y P) {v : EReal}
    (hv : ∀ Y ∈ 𝓔, erealIntegral P (fun x ↦ ENNReal.log (Y x)) ≤ v) (hv_top : v ≠ ⊤)
    {X Y : α → ℝ≥0∞} (hX : X ∈ 𝓔) (hX_bot : erealIntegral P (fun x ↦ ENNReal.log (X x)) ≠ ⊥)
    (hY : Y ∈ 𝓔) : ∀ᵐ x ∂P, Y x ≠ ∞ := by
  -- the integral of `log (X + Y)` is finite
  have h_le := h𝓔.erealIntegral_log_add_mul_le h_meas hv hX hY 1 1
  simp only [ENNReal.coe_one, one_mul] at h_le
  have h_top : erealIntegral P (fun x ↦ ENNReal.log (X x + Y x)) ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.add_ne_top hv_top (EReal.coe_ne_top _)) h_le
  have h_bot : erealIntegral P (fun x ↦ ENNReal.log (X x + Y x)) ≠ ⊥ :=
    ne_bot_of_le_ne_bot hX_bot (erealIntegral_mono fun x ↦ ENNReal.log_monotone le_self_add)
  have h_int := mt (fun h ↦ erealIntegral_eq_top_iff.2 ⟨h, erealIntegral_eq_bot_iff.not.1 h_bot⟩)
    h_top
  have h_meas' := ENNReal.measurable_log.comp_aemeasurable ((h_meas X hX).add (h_meas Y hY))
  filter_upwards [ae_lt_top' h_meas'.ereal_toENNReal h_int] with x hx h
  simp [h] at hx

/-- Fatou's lemma for the functions `log (Y + W i)`. -/
private theorem erealIntegral_log_add_le_of_tendsto {ι : Type*} {u : Filter ι} [u.NeBot]
    [u.IsCountablyGenerated] {W : ι → α → ℝ≥0∞} {Y Z : α → ℝ≥0∞} {v : EReal}
    (hY : AEMeasurable Y P) (hY_bot : erealIntegral P (fun x ↦ ENNReal.log (Y x)) ≠ ⊥)
    (hW : ∀ i, AEMeasurable (W i) P) (hlim : ∀ᵐ x ∂P, Tendsto (W · x) u (𝓝 (Z x)))
    (hv : ∀ i, erealIntegral P (fun x ↦ ENNReal.log (Y x + W i x)) ≤ v) :
    erealIntegral P (fun x ↦ ENNReal.log (Y x + Z x)) ≤ v := by
  have hcont (x : α) : Continuous fun y : ℝ≥0∞ ↦ ENNReal.log (Y x + y) :=
    ENNReal.continuous_log.comp (by fun_prop)
  calc erealIntegral P (fun x ↦ ENNReal.log (Y x + Z x))
    _ = erealIntegral P (fun x ↦ liminf (fun i ↦ ENNReal.log (Y x + W i x)) u) :=
      erealIntegral_congr_ae
        (hlim.mono fun x hx ↦ (((hcont x).tendsto _).comp hx).liminf_eq.symm)
    _ ≤ liminf (fun i ↦ erealIntegral P fun x ↦ ENNReal.log (Y x + W i x)) u :=
      erealIntegral_liminf_le (g := fun x ↦ ENNReal.log (Y x))
        (fun i ↦ ENNReal.measurable_log.comp_aemeasurable (hY.add (hW i)))
        (.of_forall fun i ↦ .of_forall fun x ↦ ENNReal.log_monotone le_self_add)
        (erealIntegral_eq_bot_iff.not.1 hY_bot)
    _ ≤ v := liminf_le_of_frequently_le' (.of_forall hv)

/-- If the integral of `log (Y + b Z)` is at most `v + P(α) log (1 + b)` for every `b`, then the
integral of `log Z` is at most `v`. -/
private theorem erealIntegral_log_le_of_forall_log_add_mul_le [IsFiniteMeasure P]
    {Y Z : α → ℝ≥0∞} (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P) {v : EReal}
    (h : ∀ b : ℝ≥0, erealIntegral P (fun x ↦ ENNReal.log (Y x + b * Z x)) ≤
      v + ((P.real univ * Real.log (1 + b) : ℝ) : EReal)) :
    erealIntegral P (fun x ↦ ENNReal.log (Z x)) ≤ v := by
  refine EReal.le_of_forall_pos_le_add fun δ hδ ↦ ?_
  have hP : 0 ≤ P.real univ := measureReal_nonneg
  -- `Z ≤ b⁻¹ (Y + b Z)` for a large `b`
  obtain ⟨b, hb, hbδ⟩ : ∃ b : ℝ, 0 < b ∧ P.real univ * b⁻¹ ≤ δ := by
    refine ⟨(P.real univ + 1) / δ, by positivity, ?_⟩
    rw [inv_div, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  lift b to ℝ≥0 using hb.le
  have hb0 : (b : ℝ≥0∞) ≠ 0 := by exact_mod_cast hb.ne'
  have hlog : Real.log (1 + b) + -Real.log b ≤ (b : ℝ)⁻¹ := by
    simpa [← sub_eq_add_neg] using Real.log_sub_log_le_sub_div hb (by positivity : 0 < 1 + (b : ℝ))
  have hle (x : α) : ENNReal.log (Z x) ≤
      ENNReal.log (Y x + b * Z x) + ((-Real.log b : ℝ) : EReal) := by
    have hb1 : ENNReal.log ((b : ℝ≥0∞)⁻¹) = ((-Real.log b : ℝ) : EReal) := by
      rw [ENNReal.log_inv, ENNReal.log_pos_real hb0 ENNReal.coe_ne_top, ENNReal.coe_toReal,
        EReal.coe_neg]
    rw [← hb1, ← ENNReal.log_mul_add]
    refine ENNReal.log_monotone ?_
    rw [← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (.inl hb0) (.inl ENNReal.coe_ne_top), mul_comm]
    exact le_add_self
  refine (erealIntegral_mono hle).trans ?_
  rw [erealIntegral_add_coe_const (f := fun x ↦ ENNReal.log (Y x + b * Z x))
    (ENNReal.measurable_log.comp_aemeasurable (hY.add (hZ.const_mul _)))]
  refine (add_le_add_left (h b) _).trans ?_
  rw [add_assoc, ← EReal.coe_add]
  refine add_le_add_right (EReal.coe_le_coe_iff.2 ?_) v
  nlinarith [mul_le_mul_of_nonneg_left hlog hP]

/-- Let `𝓔` be a convex set of functions, and suppose that for some `Y ∈ 𝓔` the integral of `log Y`
is not `-∞`. An upper bound for the integrals of the logarithms of the elements of `𝓔` is also one
for the almost everywhere limits `Z` of sequences in `𝓔`, or of families along a countably generated
filter. -/
theorem Convex.erealIntegral_log_le_of_tendsto [IsFiniteMeasure P] (h𝓔 : Convex ℝ≥0∞ 𝓔)
    (h_meas : ∀ Y ∈ 𝓔, AEMeasurable Y P) {v : EReal}
    (hv : ∀ Y ∈ 𝓔, erealIntegral P (fun x ↦ ENNReal.log (Y x)) ≤ v) {Y : α → ℝ≥0∞} (hY : Y ∈ 𝓔)
    (hY_bot : erealIntegral P (fun x ↦ ENNReal.log (Y x)) ≠ ⊥) {ι : Type*} {u : Filter ι} [u.NeBot]
    [u.IsCountablyGenerated] {X : ι → α → ℝ≥0∞} {Z : α → ℝ≥0∞} (hX : ∀ i, X i ∈ 𝓔)
    (hlim : ∀ᵐ x ∂P, Tendsto (X · x) u (𝓝 (Z x))) :
    erealIntegral P (fun x ↦ ENNReal.log (Z x)) ≤ v := by
  refine erealIntegral_log_le_of_forall_log_add_mul_le (h_meas Y hY)
    (aemeasurable_of_tendsto_metrizable_ae u (fun i ↦ h_meas _ (hX i)) hlim) fun b ↦ ?_
  refine erealIntegral_log_add_le_of_tendsto (W := fun i x ↦ b * X i x) (h_meas Y hY) hY_bot
    (fun i ↦ (h_meas _ (hX i)).const_mul _)
    (hlim.mono fun x hx ↦ ENNReal.Tendsto.const_mul hx (.inr ENNReal.coe_ne_top))
    fun i ↦ ?_
  simpa using h𝓔.erealIntegral_log_add_mul_le h_meas hv hY (hX i) 1 b

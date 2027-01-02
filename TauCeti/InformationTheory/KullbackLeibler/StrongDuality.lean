/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Basic
public import TauCeti.InformationTheory.KullbackLeibler.Integral
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import TauCeti.Analysis.Convex.ENNReal
import TauCeti.Analysis.SpecialFunctions.Log.ENNRealLog.Concave
import TauCeti.MeasureTheory.Function.Komlos
import TauCeti.MeasureTheory.Integral.EReal.Concave
import TauCeti.MeasureTheory.Integral.EReal.Log.Basic
import TauCeti.MeasureTheory.Integral.EReal.Log.Convex
import TauCeti.MeasureTheory.Measure.WithDensity.Lintegral

/-!
# Strong duality between expected logarithms and Kullback–Leibler integrals

Let `P` be a finite measure on `𝓧` and let `𝓔` be a convex set of almost everywhere measurable
functions `𝓧 → [0, ∞]` which contains the constant `1`. This file proves

`sup {∫ log Y dP : Y ∈ 𝓔} = min {klIntegral P μ : ∫ Y dμ ≤ P(𝓧) for every Y ∈ 𝓔}`,

where `klIntegral P μ` is the integral of `log (dP/dμ)` for `P`, or `⊤`. The minimum is attained,
also if it is infinite. No topology and no closure property of `𝓔` is needed, and the supremum need
not be attained in `𝓔`. In hypothesis testing with e-values, the elements of `𝓔` are bets against a
null hypothesis, and the measures `μ` on the right side are those against which no bet in `𝓔` is
favorable.

In `TauCeti.InformationTheory.KullbackLeibler.Integral` the same equality is proved without the
convexity of `𝓔`, but under the assumption that some `X ∈ 𝓔` satisfies `∫ Y / X dP ≤ P(𝓧)` for every
`Y ∈ 𝓔`. There too, the elements of `𝓔` are almost everywhere measurable and `1 ∈ 𝓔`. Here such an
`X` is not assumed to exist.

## Main results

* `Convex.isLeast_klIntegral_iSup_erealIntegral_log`: the supremum is the least value of
  `klIntegral P`.
* `Convex.iSup_erealIntegral_log_eq_iInf_klIntegral`: the same as an equality of a supremum and an
  infimum.

## Implementation notes

The inequality `≤` is Jensen's inequality, and it gives the case where the supremum is infinite.
Suppose that the supremum `v` is finite. By the Komlós lemma for decreasing convex sets, some `X n`
in `𝓔`, with expected logarithm at least `v - (n + 1)⁻²`, converge almost everywhere to a function
`Z`. Comparing `X n` with its combinations with `Y ∈ 𝓔` gives a bound on the integral of
`Y / (X n + (n + 1)⁻¹ Y)`, and `∫ Y / Z dP ≤ P(𝓧)` by Fatou's lemma. So the measure with density
`Z⁻¹` with respect to `P` satisfies the constraints. Its Kullback–Leibler integral is `∫ log Z dP`,
which is at most `v` by `Convex.erealIntegral_log_le_of_tendsto`.

## References

* M. Larsson, A. Ramdas, J. Ruf, *The numeraire e-variable and reverse information projection*,
  Ann. Statist. 53 (2025), 1015–1043.
* F. Delbaen, W. Schachermayer, *A general version of the fundamental theorem of asset pricing*,
  Math. Ann. 300 (1994), 463–520, for the Komlós lemma.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

variable {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧} {P : Measure 𝓧} {𝓔 : Set (𝓧 → ℝ≥0∞)}

namespace TauCeti

/-- First-order condition for an almost optimal `X`: if its expected logarithm is at most `s ^ 2`
below an upper bound `v` for the elements of `𝓔`, the ratios `Y / (X + s Y)` have integral at most
`P(𝓧) + s`. The bound is multiplied by `s`, so that `s = 0` is allowed. -/
private theorem mul_lintegral_div_add_mul_le (h𝓔 : Convex ℝ≥0∞ 𝓔)
    (h_meas : ∀ Y ∈ 𝓔, AEMeasurable Y P) {v : ℝ}
    (hv : ∀ Y ∈ 𝓔, erealIntegral P (fun x ↦ ENNReal.log (Y x)) ≤ v) {X Y : 𝓧 → ℝ≥0∞} (hX : X ∈ 𝓔)
    (hY : Y ∈ 𝓔) {s : ℝ≥0}
    (hXv : ((v - s ^ 2 : ℝ) : EReal) ≤ erealIntegral P fun x ↦ ENNReal.log (X x)) :
    s * ∫⁻ x, Y x / (X x + s * Y x) ∂P ≤ s * (P univ + s) := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp
  rcases eq_or_ne (P univ) ∞ with hP_top | hP_top
  · simp [hP_top, ENNReal.mul_top, hs]
  have : IsFiniteMeasure P := ⟨hP_top.lt_top⟩
  have h1 := erealIntegral_log_add_lintegral_div_le (h_meas X hX) fun x ↦ s * Y x
  have h2 := h𝓔.erealIntegral_log_add_mul_le h_meas hv hX hY 1 s
  simp only [ENNReal.coe_one, one_mul, NNReal.coe_one] at h2
  have h3 := (add_le_add_left hXv _).trans (h1.trans h2)
  have hlog : Real.log (1 + s) ≤ s :=
    Real.log_one_add_le_self (neg_one_lt_zero.trans_le s.coe_nonneg)
  have hI : ∫⁻ x, s * Y x / (X x + s * Y x) ∂P = s * ∫⁻ x, Y x / (X x + s * Y x) ∂P := by
    rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    simp only [mul_div_assoc]
  rw [hI] at h3
  set J := ∫⁻ x, Y x / (X x + s * Y x) ∂P
  have hfin : (s : ℝ≥0∞) * J ≠ ∞ := fun h ↦ by
    rw [h, EReal.coe_ennreal_top, EReal.coe_add_top, ← EReal.coe_add] at h3
    exact absurd h3 (EReal.coe_lt_top _).not_ge
  rw [← EReal.coe_ennreal_toReal hfin, ← EReal.coe_add, ← EReal.coe_add,
    EReal.coe_le_coe_iff] at h3
  rw [← ENNReal.toReal_le_toReal hfin (by finiteness), ENNReal.toReal_mul (b := _ + _),
    ENNReal.toReal_add (by finiteness) (by finiteness), ← measureReal_def, ENNReal.coe_toReal]
  nlinarith [mul_le_mul_of_nonneg_left hlog (measureReal_nonneg (μ := P) (s := univ))]

/-- Let `X n` be elements of `𝓔` with expected logarithm at least `v - (n + 1)⁻²`, where `v` is an
upper bound for the elements of `𝓔`. If they converge almost everywhere to `Z`, then `Z` satisfies
the first-order condition `∫ Y / Z dP ≤ P(𝓧)` for every `Y ∈ 𝓔`. -/
private theorem lintegral_div_le_of_tendsto (h𝓔 : Convex ℝ≥0∞ 𝓔)
    (h_meas : ∀ Y ∈ 𝓔, AEMeasurable Y P) {v : ℝ}
    (hv : ∀ Y ∈ 𝓔, erealIntegral P (fun x ↦ ENNReal.log (Y x)) ≤ v) {X : ℕ → 𝓧 → ℝ≥0∞}
    {Y Z : 𝓧 → ℝ≥0∞} (hX : ∀ n, X n ∈ 𝓔) (hY : Y ∈ 𝓔)
    (hXv : ∀ n : ℕ, ((v - ((n + 1 : ℝ≥0)⁻¹ : ℝ≥0) ^ 2 : ℝ) : EReal) ≤
      erealIntegral P fun x ↦ ENNReal.log (X n x))
    (hlim : ∀ᵐ x ∂P, Tendsto (X · x) atTop (𝓝 (Z x))) :
    ∫⁻ x, Y x / Z x ∂P ≤ P univ := by
  rcases eq_or_ne (P univ) ∞ with hP_top | hP_top
  · simp [hP_top]
  have : IsFiniteMeasure P := ⟨hP_top.lt_top⟩
  let s (n : ℕ) : ℝ≥0 := (n + 1 : ℝ≥0)⁻¹
  have hs : Tendsto (fun n ↦ (s n : ℝ≥0∞)) atTop (𝓝 0) := by
    refine ENNReal.tendsto_coe.2 ?_
    simpa [s, Function.comp_def] using
      (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ≥0)).comp (tendsto_add_atTop_nat 1)
  have hY_top : ∀ᵐ x ∂P, Y x ≠ ∞ := h𝓔.ae_ne_top_of_erealIntegral_log_le h_meas hv
    (EReal.coe_ne_top v) (hX 0) (ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (hXv 0)) hY
  calc ∫⁻ x, Y x / Z x ∂P
    _ = ∫⁻ x, liminf (fun n ↦ Y x / (X n x + s n * Y x)) atTop ∂P := by
      refine lintegral_congr_ae ?_
      filter_upwards [hlim, hY_top] with x hx hYx
      have h0 : Tendsto (fun n ↦ (s n : ℝ≥0∞) * Y x) atTop (𝓝 0) := by
        simpa using ENNReal.Tendsto.mul_const hs (.inr hYx)
      exact (ENNReal.Tendsto.const_div (by simpa using hx.add h0) (.inr hYx)).liminf_eq.symm
    _ ≤ liminf (fun n ↦ ∫⁻ x, Y x / (X n x + s n * Y x) ∂P) atTop :=
      lintegral_liminf_le' fun n ↦
        (h_meas Y hY).div ((h_meas _ (hX n)).add ((h_meas Y hY).const_mul _))
    _ ≤ liminf (fun n ↦ P univ + s n) atTop := liminf_le_liminf <| .of_forall fun n ↦
      (ENNReal.mul_le_mul_iff_right (by simp [s]) ENNReal.coe_ne_top).1
        (mul_lintegral_div_add_mul_le h𝓔 h_meas hv (hX n) hY (hXv n))
    _ = P univ := by simpa using (tendsto_const_nhds.add hs).liminf_eq

/-- The elements of a convex set `𝓔` whose expected logarithm is at least `c` form a convex set. -/
private theorem convex_setOf_le_erealIntegral_log (h𝓔 : Convex ℝ≥0∞ 𝓔)
    (h_meas : ∀ Y ∈ 𝓔, AEMeasurable Y P) (c : EReal) :
    Convex ℝ≥0∞ {X ∈ 𝓔 | c ≤ erealIntegral P fun x ↦ ENNReal.log (X x)} :=
  ENNReal.convex_iff.2 (((ENNReal.concaveOn_log.erealIntegral_comp ENNReal.measurable_log P).subset
    h_meas (ENNReal.convex_iff.1 h𝓔)).convex_ge c)

end TauCeti

/-- **Strong duality** between expected logarithms and Kullback–Leibler integrals. Let `P` be a
finite measure and let `𝓔` be a convex set of functions with values in `[0, ∞]`, almost everywhere
measurable for `P`, which contains `1`. The supremum of the expected logarithms under `P` over `𝓔`
is the least value of `klIntegral P` on the measures `μ` such that `∫ Y dμ ≤ P(𝓧)` for every
`Y ∈ 𝓔`. The set `𝓔` need not be closed in any sense. -/
theorem Convex.isLeast_klIntegral_iSup_erealIntegral_log [IsFiniteMeasure P]
    (h𝓔 : Convex ℝ≥0∞ 𝓔) (h_meas : ∀ Y ∈ 𝓔, AEMeasurable Y P) (h_one : 1 ∈ 𝓔) :
    IsLeast (P.klIntegral '' {μ | ∀ Y ∈ 𝓔, ∫⁻ x, Y x ∂μ ≤ P univ})
      (⨆ Y ∈ 𝓔, erealIntegral P fun x ↦ ENNReal.log (Y x)) := by
  set V := ⨆ Y ∈ 𝓔, erealIntegral P fun x ↦ ENNReal.log (Y x)
  have h_weak : ∀ μ ∈ {μ : Measure 𝓧 | ∀ Y ∈ 𝓔, ∫⁻ x, Y x ∂μ ≤ P univ}, V ≤ P.klIntegral μ := by
    intro μ hμ
    have : IsFiniteMeasure μ :=
      ⟨(by simpa using hμ 1 h_one : μ univ ≤ P univ).trans_lt (measure_lt_top P univ)⟩
    exact iSup₂_le fun Y hY ↦ Measure.erealIntegral_log_le_klIntegral (h_meas Y hY) (hμ Y hY)
  refine ⟨?_, forall_mem_image.2 h_weak⟩
  suffices ∃ μ ∈ {μ : Measure 𝓧 | ∀ Y ∈ 𝓔, ∫⁻ x, Y x ∂μ ≤ P univ}, P.klIntegral μ ≤ V from
    let ⟨μ, hμ, hle⟩ := this; ⟨μ, hμ, hle.antisymm (h_weak μ hμ)⟩
  by_cases h_top : V = ⊤
  · exact ⟨0, by simp, h_top ▸ le_top⟩
  have hV (Y : 𝓧 → ℝ≥0∞) (hY : Y ∈ 𝓔) : erealIntegral P (fun x ↦ ENNReal.log (Y x)) ≤ V :=
    le_iSup₂ (f := fun Y (_ : Y ∈ 𝓔) ↦ erealIntegral P fun x ↦ ENNReal.log (Y x)) Y hY
  have h_bot : V ≠ ⊥ := ne_bot_of_le_ne_bot (by simp) (hV 1 h_one)
  obtain ⟨v, hv⟩ : ∃ v : ℝ, (v : EReal) = V := ⟨V.toReal, EReal.coe_toReal h_top h_bot⟩
  rw [← hv] at hV ⊢
  -- almost optimal elements of `𝓔` which converge almost everywhere to a function `Z`
  let s (n : ℕ) : ℝ≥0 := (n + 1 : ℝ≥0)⁻¹
  obtain ⟨X, Z, hX, hZ, hlim⟩ := Antitone.exists_forall_mem_ae_tendsto_of_convex (P := P)
    (K := fun n ↦
      {X ∈ 𝓔 | ((v - s n ^ 2 : ℝ) : EReal) ≤ erealIntegral P fun x ↦ ENNReal.log (X x)})
    (fun m n hmn X hX ↦ ⟨hX.1, hX.2.trans' (EReal.coe_le_coe_iff.2 (by
      have : s n ≤ s m := inv_anti₀ (by positivity) (by gcongr)
      gcongr))⟩)
    (fun n ↦ TauCeti.convex_setOf_le_erealIntegral_log h𝓔 h_meas _)
    (fun n ↦ by
      have hlt : ((v - s n ^ 2 : ℝ) : EReal) < V :=
        hv ▸ EReal.coe_lt_coe_iff.2 (sub_lt_self v (by positivity))
      obtain ⟨X, hX, hXv⟩ : ∃ X ∈ 𝓔, ((v - s n ^ 2 : ℝ) : EReal) <
          erealIntegral P fun x ↦ ENNReal.log (X x) := by
        simpa only [V, lt_iSup_iff, exists_prop] using hlt
      exact ⟨X, hX, hXv.le⟩)
    fun Y hY ↦ h_meas Y hY.1
  have hZ_le (Y : 𝓧 → ℝ≥0∞) (hY : Y ∈ 𝓔) : ∫⁻ x, Y x / Z x ∂P ≤ P univ :=
    TauCeti.lintegral_div_le_of_tendsto h𝓔 h_meas hV (fun n ↦ (hX n).1) hY (fun n ↦ (hX n).2) hlim
  refine ⟨P.withDensity fun x ↦ (Z x)⁻¹, fun Y hY ↦
    (lintegral_withDensity_inv_le_lintegral_div hZ.aemeasurable Y).trans (hZ_le Y hY), ?_⟩
  rw [Measure.klIntegral_withDensity_inv hZ.aemeasurable
    (ne_top_of_le_ne_top (measure_ne_top P univ) (by simpa using hZ_le 1 h_one))]
  exact h𝓔.erealIntegral_log_le_of_tendsto h_meas hV h_one (by simp) (fun n ↦ (hX n).1)
    hlim

/-- **Strong duality** between expected logarithms and Kullback–Leibler integrals, as an equality of
a supremum over a convex set `𝓔` which contains `1` and an infimum over the measures `μ` such that
`∫ Y dμ ≤ P(𝓧)` for every `Y ∈ 𝓔`. The infimum is attained: see
`Convex.isLeast_klIntegral_iSup_erealIntegral_log`. -/
theorem Convex.iSup_erealIntegral_log_eq_iInf_klIntegral [IsFiniteMeasure P]
    (h𝓔 : Convex ℝ≥0∞ 𝓔) (h_meas : ∀ Y ∈ 𝓔, AEMeasurable Y P) (h_one : 1 ∈ 𝓔) :
    ⨆ Y ∈ 𝓔, erealIntegral P (fun x ↦ ENNReal.log (Y x)) =
      ⨅ (μ : Measure 𝓧) (_ : ∀ Y ∈ 𝓔, ∫⁻ x, Y x ∂μ ≤ P univ), P.klIntegral μ := by
  have h := (h𝓔.isLeast_klIntegral_iSup_erealIntegral_log h_meas h_one).isGLB.sInf_eq
  rw [sInf_image] at h
  exact h.symm

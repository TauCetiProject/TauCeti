/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import TauCeti.InformationTheory.RenyiDivergence.RenyiMeasure
import TauCeti.Data.ENNReal.Weights
import TauCeti.InformationTheory.Hellinger.Continuity
import TauCeti.InformationTheory.KullbackLeibler.Minimax
import TauCeti.InformationTheory.RenyiDivergence.Variational

/-!
# Chernoff's formula

The *Chernoff information* of two probability measures `μ` and `ν` is the least radius, in relative
entropy, at which a probability measure `ξ` is close to both:
`⨅ ξ, max (KL(ξ ‖ μ)) (KL(ξ ‖ ν))`. **Chernoff's formula** expresses it through the Rényi
divergences of orders in `(0, 1)`:
`⨅ ξ, max (KL(ξ ‖ μ)) (KL(ξ ‖ ν)) = ⨆ a ∈ (0, 1), (1 - a) D_a(μ ‖ ν)`.
It follows from a minimax identity for relative entropy and the variational formula for the Rényi
divergence. No hypothesis is made on the measurable space, and both sides may be infinite, which
happens exactly when `μ` and `ν` are mutually singular.

The orders that attain the supremum are described by the Rényi measure `ρ_a`, the geometric mean
of `μ` and `ν`. It is normalized to a probability measure when `D_a(μ ‖ ν) ≠ ∞`, and it is the zero
measure when `μ` and `ν` are mutually singular. An order `a` maximizes `(1 - a) D_a(μ ‖ ν)` on
`(0, 1)` exactly when `ρ_a` is equidistant from `μ` and `ν`, that is `KL(ρ_a ‖ μ) = KL(ρ_a ‖ ν)`.
If moreover `D_a(μ ‖ ν) ≠ ∞`, then `ρ_a` attains the Chernoff information. Such an order exists if
`μ` and `ν` are absolutely continuous with respect to each other. It need not exist otherwise.

## Main statements

* `MeasureTheory.Measure.iInf_max_klDiv_eq_iSup_one_sub_mul_renyiDiv`: Chernoff's formula.
* `TauCeti.klDiv_renyiMeasure_eq_klDiv_renyiMeasure_iff_isMaxOn`: the maximizing orders are those at
  which the Rényi measure is equidistant from `μ` and `ν`.
* `TauCeti.iInf_max_klDiv_eq_one_sub_mul_renyiDiv_of_isMaxOn`,
  `TauCeti.max_klDiv_renyiMeasure_eq_iInf_of_isMaxOn`: the value of the Chernoff information at a
  maximizing order, and, if `D_a(μ ‖ ν) ≠ ∞`, the Rényi measure of that order attains it.
* `MeasureTheory.Measure.exists_isMaxOn_one_sub_mul_renyiDiv`: existence of a maximizing order.
* `MeasureTheory.Measure.iInf_max_klDiv_cond`,
  `MeasureTheory.Measure.not_isMaxOn_one_sub_mul_renyiDiv_cond`: for a set `A` with `μ A ≠ 0`, the
  Chernoff information of `μ` and the conditional law `μ[|A]` is `-log (μ A)`, and if moreover
  `μ A ≠ 1`, no order in `(0, 1)` maximizes `(1 - a) D_a(μ ‖ μ[|A])`.

That the infimum is `∞` exactly for mutually singular measures is
`MeasureTheory.Measure.iInf_max_klDiv_eq_top_iff`, and that it is `0` exactly when `μ = ν` is
`MeasureTheory.Measure.iInf_max_klDiv_eq_zero_iff`.

## References

* H. Chernoff, *A measure of asymptotic efficiency for tests of a hypothesis based on the sum of
  observations*, Ann. Math. Statist. 23 (1952), 493–507.
* T. van Erven and P. Harremoës, *Rényi divergence and Kullback–Leibler divergence*,
  IEEE Trans. Inform. Theory 60 (2014), arXiv:1206.2459, Theorem 32 and equation (56).
-/

public section

open InformationTheory MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace TauCeti

variable {X : Type*} [MeasurableSpace X] {μ ν : Measure X} {a : ℝ}

/-- **Chernoff's formula.** For probability measures `μ` and `ν`, the infimum over probability
measures `ξ` of `max (KL(ξ ‖ μ)) (KL(ξ ‖ ν))` is the supremum over `a ∈ (0, 1)` of
`(1 - a) D_a(μ ‖ ν)`. Both sides may be `∞`. -/
theorem _root_.MeasureTheory.Measure.iInf_max_klDiv_eq_iSup_one_sub_mul_renyiDiv (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ⨅ (ξ : Measure X) (_ : IsProbabilityMeasure ξ), max (klDiv ξ μ) (klDiv ξ ν) =
      ⨆ a ∈ Ioo (0 : ℝ) 1, ENNReal.ofReal (1 - a) * renyiDiv a μ ν := by
  rw [μ.iInf_max_klDiv_eq_iSup_iInf ν]
  exact iSup_congr fun a ↦ iSup_congr fun ha ↦ (mul_renyiDiv_eq_iInf_klDiv μ ν ha.1 ha.2).symm

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- If the order `a` maximizes `(1 - a) D_a(μ ‖ ν)` on `(0, 1)`, then the Chernoff information of
`μ` and `ν` is `(1 - a) D_a(μ ‖ ν)`. -/
theorem iInf_max_klDiv_eq_one_sub_mul_renyiDiv_of_isMaxOn (ha₀ : 0 < a) (ha₁ : a < 1)
    (hmax : IsMaxOn (fun b : ℝ ↦ ENNReal.ofReal (1 - b) * renyiDiv b μ ν) (Ioo 0 1) a) :
    ⨅ (ξ : Measure X) (_ : IsProbabilityMeasure ξ), max (klDiv ξ μ) (klDiv ξ ν) =
      ENNReal.ofReal (1 - a) * renyiDiv a μ ν := by
  rw [μ.iInf_max_klDiv_eq_iSup_one_sub_mul_renyiDiv ν]
  rw [iSup_subtype']
  exact hmax.iSup_eq (mem_Ioo.2 ⟨ha₀, ha₁⟩)

/-- If the order `a ∈ (0, 1)` maximizes `(1 - a) D_a(μ ‖ ν)` on `(0, 1)` and `D_a(μ ‖ ν) ≠ ∞`, then
the Rényi measure of order `a` attains the Chernoff information of `μ` and `ν`. -/
theorem max_klDiv_renyiMeasure_eq_iInf_of_isMaxOn (ha₀ : 0 < a) (ha₁ : a < 1)
    (h : renyiDiv a μ ν ≠ ∞)
    (hmax : IsMaxOn (fun b : ℝ ↦ ENNReal.ofReal (1 - b) * renyiDiv b μ ν) (Ioo 0 1) a) :
    max (klDiv (renyiMeasure a μ ν) μ) (klDiv (renyiMeasure a μ ν) ν) =
      ⨅ (ξ : Measure X) (_ : IsProbabilityMeasure ξ), max (klDiv ξ μ) (klDiv ξ ν) := by
  have hV := iInf_max_klDiv_eq_one_sub_mul_renyiDiv_of_isMaxOn ha₀ ha₁ hmax
  have := nonempty_of_isProbabilityMeasure μ
  obtain ⟨ξ, _, hξ⟩ := μ.exists_isProbabilityMeasure_max_klDiv_eq_iInf ν
  -- A minimizer of the maximum also minimizes the weighted sum, so it is the Rényi measure.
  have heq : ENNReal.ofReal a * klDiv ξ μ + ENNReal.ofReal (1 - a) * klDiv ξ ν =
      ENNReal.ofReal (1 - a) * renyiDiv a μ ν := by
    refine le_antisymm ?_ (mul_renyiDiv_le_mul_klDiv_add_mul_klDiv ha₀ ha₁)
    have hadd : ENNReal.ofReal a + ENNReal.ofReal (1 - a) = 1 := by
      rw [← ENNReal.ofReal_add ha₀.le (sub_nonneg.2 ha₁.le), add_sub_cancel, ENNReal.ofReal_one]
    exact (Convex.combo_le_max (𝕜 := ℝ≥0∞) _ _ zero_le zero_le hadd).trans_eq (hξ.trans hV)
  rwa [(mul_klDiv_add_mul_klDiv_eq_mul_renyiDiv_iff ha₀ ha₁ h).1 heq] at hξ

/-- **The maximizing orders.** For probability measures `μ` and `ν` and `0 < a < 1`, the Rényi
measure of order `a` has the same relative entropy with respect to `μ` and to `ν` exactly when `a`
maximizes `(1 - a) D_a(μ ‖ ν)` on `(0, 1)`. If `μ` and `ν` are mutually singular, both properties
hold at every order. -/
theorem klDiv_renyiMeasure_eq_klDiv_renyiMeasure_iff_isMaxOn (ha₀ : 0 < a) (ha₁ : a < 1) :
    klDiv (renyiMeasure a μ ν) μ = klDiv (renyiMeasure a μ ν) ν ↔
      IsMaxOn (fun b : ℝ ↦ ENNReal.ofReal (1 - b) * renyiDiv b μ ν) (Ioo 0 1) a := by
  by_cases h : renyiDiv a μ ν = ∞
  · have hs := (renyiDiv_eq_top_iff_mutuallySingular ha₀ ha₁).1 h
    have hρ : renyiMeasure a μ ν = 0 := Measure.measure_univ_eq_zero.1 <| by
      rw [renyiMeasure_univ, (hellingerIntegral_eq_zero_iff ha₀ ha₁).2 hs, zero_mul]
    refine iff_of_true (by simp [hρ]) (isMaxOn_iff.2 fun b _ ↦ ?_)
    rw [h, ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.2 (sub_pos.2 ha₁))]
    exact le_top
  have hsum := mul_klDiv_renyiMeasure_add_mul_klDiv_renyiMeasure ha₀ ha₁ h
  have hadd : ENNReal.ofReal a + ENNReal.ofReal (1 - a) = 1 := by
    rw [← ENNReal.ofReal_add ha₀.le (sub_nonneg.2 ha₁.le), add_sub_cancel, ENNReal.ofReal_one]
  refine ⟨fun heq ↦ isMaxOn_iff.2 fun b hb ↦ ?_, fun hmax ↦ ?_⟩
  · have := isProbabilityMeasure_renyiMeasure ha₀ h
    rw [← heq, ← smul_eq_mul, ← smul_eq_mul (ENNReal.ofReal (1 - a)),
      Convex.combo_self hadd] at hsum
    calc ENNReal.ofReal (1 - b) * renyiDiv b μ ν
        ≤ ⨅ (ξ : Measure X) (_ : IsProbabilityMeasure ξ), max (klDiv ξ μ) (klDiv ξ ν) := by
          rw [μ.iInf_max_klDiv_eq_iSup_one_sub_mul_renyiDiv ν]
          exact le_iSup₂ (f := fun c (_ : c ∈ Ioo (0 : ℝ) 1) ↦
            ENNReal.ofReal (1 - c) * renyiDiv c μ ν) b hb
      _ ≤ max (klDiv (renyiMeasure a μ ν) μ) (klDiv (renyiMeasure a μ ν) ν) :=
          iInf₂_le (renyiMeasure a μ ν) this
      _ = ENNReal.ofReal (1 - a) * renyiDiv a μ ν := by rw [← heq, max_self, hsum]
  · -- Both entropies are at most their weighted mean, so they are equal to it.
    have hM := (max_klDiv_renyiMeasure_eq_iInf_of_isMaxOn ha₀ ha₁ h hmax).trans
      (iInf_max_klDiv_eq_one_sub_mul_renyiDiv_of_isMaxOn ha₀ ha₁ hmax)
    have hxM := (le_max_left _ _).trans_eq hM
    have hyM := (le_max_right _ _).trans_eq hM
    have hfin := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := 1 - a)) h
    exact (ENNReal.eq_of_convex_combination_eq (ENNReal.ofReal_pos.2 ha₀) hadd hfin hxM hyM
      hsum).trans (ENNReal.eq_of_convex_combination_eq (ENNReal.ofReal_pos.2 (sub_pos.2 ha₁))
        ((add_comm _ _).trans hadd) hfin hyM hxM ((add_comm _ _).trans hsum)).symm

/-- For probability measures `μ` and `ν` that are absolutely continuous with respect to each other,
some order in `(0, 1)` maximizes `(1 - a) D_a(μ ‖ ν)`. -/
theorem _root_.MeasureTheory.Measure.exists_isMaxOn_one_sub_mul_renyiDiv (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμν : μ ≪ ν) (hνμ : ν ≪ μ) :
    ∃ a ∈ Ioo (0 : ℝ) 1,
      IsMaxOn (fun b : ℝ ↦ ENNReal.ofReal (1 - b) * renyiDiv b μ ν) (Ioo 0 1) a := by
  -- The Hellinger integral is continuous on `[0, 1]` and equal to `1` at both ends.
  have hcont : ContinuousOn (fun b : ℝ ↦ hellingerIntegral b μ ν) (Icc 0 1) :=
    continuousOn_hellingerIntegral.mono fun b hb ↦
      ⟨.inr hνμ, .inr hμν, (hellingerIntegral_lt_top hb.1 hb.2).ne⟩
  obtain ⟨a, ha, hmin⟩ : ∃ a ∈ Ioo (0 : ℝ) 1,
      IsMinOn (fun b : ℝ ↦ hellingerIntegral b μ ν) (Icc 0 1) a := by
    obtain ⟨c, hc, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one) hcont
    by_cases hc' : c ∈ Ioo (0 : ℝ) 1
    · exact ⟨c, hc', hmin⟩
    have hc1 : hellingerIntegral c μ ν = 1 := by
      rcases hc.1.eq_or_lt with rfl | h0
      · simp [hellingerIntegral_zero]
      · obtain rfl : c = 1 := hc.2.antisymm (not_lt.1 fun h1 ↦ hc' ⟨h0, h1⟩)
        simp [hellingerIntegral_one]
    have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
    refine ⟨1 / 2, hhalf, isMinOn_iff.2 fun b hb ↦ ?_⟩
    calc hellingerIntegral (1 / 2) μ ν ≤ 1 :=
          hellingerIntegral_le_one hhalf.1.le hhalf.2.le
      _ = hellingerIntegral c μ ν := hc1.symm
      _ ≤ hellingerIntegral b μ ν := hmin hb
  have hs : ¬μ ⟂ₘ ν := fun h ↦ IsProbabilityMeasure.ne_zero μ <|
    Measure.eq_zero_of_absolutelyContinuous_of_mutuallySingular hμν h
  -- On `(0, 1)`, `(1 - b) D_b` is minus the logarithm of the Hellinger integral.
  have hg {b : ℝ} (hb : b ∈ Ioo (0 : ℝ) 1) : ENNReal.ofReal (1 - b) * renyiDiv b μ ν =
      ENNReal.ofReal (-Real.log (hellingerIntegral b μ ν).toReal) := by
    rw [← one_sub_mul_toReal_renyiDiv hb.1.le, ENNReal.ofReal_mul (sub_nonneg.2 hb.2.le),
      ENNReal.ofReal_toReal ((renyiDiv_eq_top_iff_mutuallySingular hb.1 hb.2).not.2 hs)]
  refine ⟨a, ha, isMaxOn_iff.2 fun b hb ↦ ?_⟩
  rw [hg ha, hg hb]
  exact ENNReal.ofReal_le_ofReal <| neg_le_neg <| Real.log_le_log
    (ENNReal.toReal_pos (hellingerIntegral_ne_zero_of_not_mutuallySingular hs a)
      (hellingerIntegral_lt_top ha.1.le ha.2.le).ne)
    (ENNReal.toReal_mono (hellingerIntegral_lt_top hb.1.le hb.2.le).ne
      (hmin (Ioo_subset_Icc_self hb)))

/-- For a probability measure `μ` and a set `A` with `μ A ≠ 0`, the Chernoff information of `μ` and
the conditional law `μ[|A]` is `-log (μ A)`. -/
theorem _root_.MeasureTheory.Measure.iInf_max_klDiv_cond (μ : Measure X) [IsProbabilityMeasure μ]
    {A : Set X} (h0 : μ A ≠ 0) :
    ⨅ (ξ : Measure X) (_ : IsProbabilityMeasure ξ), max (klDiv ξ μ) (klDiv ξ μ[|A]) =
      ENNReal.ofReal (-Real.log (μ.real A)) := by
  have := cond_isProbabilityMeasure (μ := μ) h0
  -- The orders in `(0, 1)` have supremum `1`.
  have hsup : ⨆ a ∈ Ioo (0 : ℝ) 1, ENNReal.ofReal a = 1 := by
    rw [← sSup_image, ← ENNReal.ofReal_mono.map_csSup_of_continuousAt
      ENNReal.continuous_ofReal.continuousAt (nonempty_Ioo.2 zero_lt_one) bddAbove_Ioo,
      csSup_Ioo zero_lt_one, ENNReal.ofReal_one]
  rw [μ.iInf_max_klDiv_eq_iSup_one_sub_mul_renyiDiv,
    biSup_congr fun a ha ↦ μ.ofReal_one_sub_mul_renyiDiv_cond h0 ha.1 ha.2]
  simp_rw [← ENNReal.iSup_mul]
  rw [hsup, one_mul]

/-- For a probability measure `μ` and a set `A` with `μ A ≠ 0` and `μ A ≠ 1`, no order
`a ∈ (0, 1)` maximizes `(1 - a) D_a(μ ‖ μ[|A])` on `(0, 1)`. -/
theorem _root_.MeasureTheory.Measure.not_isMaxOn_one_sub_mul_renyiDiv_cond (μ : Measure X)
    [IsProbabilityMeasure μ] {A : Set X} (h0 : μ A ≠ 0) (h1 : μ A ≠ 1) (ha₀ : 0 < a)
    (ha₁ : a < 1) :
    ¬IsMaxOn (fun b : ℝ ↦ ENNReal.ofReal (1 - b) * renyiDiv b μ μ[|A]) (Ioo 0 1) a := by
  intro hmax
  -- A larger order gives a larger value, since `-log (μ A)` is positive.
  obtain ⟨b, hab, hb1⟩ := exists_between ha₁
  have hb : b ∈ Ioo (0 : ℝ) 1 := ⟨ha₀.trans hab, hb1⟩
  have hc : ENNReal.ofReal (-Real.log (μ.real A)) ≠ 0 := by
    rw [measureReal_def, ENNReal.ofReal_ne_zero_iff, neg_pos]
    refine Real.log_neg (ENNReal.toReal_pos h0 (measure_ne_top _ _)) ?_
    simpa only [ENNReal.toReal_one] using
      ENNReal.toReal_strict_mono ENNReal.one_ne_top (lt_of_le_of_ne prob_le_one h1)
  have hle := isMaxOn_iff.1 hmax b hb
  rw [μ.ofReal_one_sub_mul_renyiDiv_cond h0 hb.1 hb.2,
    μ.ofReal_one_sub_mul_renyiDiv_cond h0 ha₀ ha₁,
    ENNReal.mul_le_mul_iff_left hc ENNReal.ofReal_ne_top,
    ENNReal.ofReal_le_ofReal_iff ha₀.le] at hle
  exact hab.not_ge hle

end TauCeti

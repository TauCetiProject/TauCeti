/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Copyright (c) 2026 Zixiao Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Zixiao Wang, Rajarshi Mukherjee
-/
module

public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import TauCeti.Analysis.Real.Sqrt

/-!
# Radon–Nikodym derivatives: real conversion, square roots and bounds

For a σ-finite measure `μ`, embedding the real-valued Radon–Nikodym derivative
`(μ.rnDeriv ν ·).toReal` back into `ℝ≥0∞` recovers `μ.rnDeriv ν` `ν`-almost everywhere
(`MeasureTheory.Measure.ofReal_toReal_rnDeriv`).

The square root `√(dμ/dν)` of the density of a finite measure `μ` is square-integrable with
respect to any reference measure `ν`
(`MeasureTheory.Measure.memLp_two_sqrt_toReal_rnDeriv`), since its square integrates to at most
the mass of `μ`. Square roots of densities are the objects compared in `L²(ν)` by the Hellinger
distance.

For finite `μ` and `ν` and any reference measure `κ`, the geometric mean `√(dμ/dκ · dν/dκ)` of
the two densities is integrable, being dominated by their arithmetic mean, and so is the squared
difference `(√(dμ/dκ) - √(dν/dκ))²` of their square roots.

A measure dominated by a multiple of a σ-finite measure, `μ ≤ c • ν`, has density at most `c`:
`dμ/dν ≤ c` holds `ν`-almost everywhere. For `c = ENNReal.ofReal M` this gives a measurable
real density `f` with `0 ≤ f ≤ M` everywhere and `μ = f ν`.

The likelihood ratio `TauCeti.NeymanPearson.npLikelihoodRatio P Q` divides the real-valued
Radon–Nikodym derivatives of `Q` and `P` with respect to `P + Q`; for σ-finite `P` and `Q`, it
agrees `P`-almost everywhere with `(Q.rnDeriv P ·).toReal`.

## Main results

* `MeasureTheory.Measure.ofReal_toReal_rnDeriv`: `ENNReal.ofReal ∘ (μ.rnDeriv ν ·).toReal`
  agrees `ν`-almost everywhere with `μ.rnDeriv ν` for σ-finite `μ`.
* `MeasureTheory.Measure.memLp_two_sqrt_toReal_rnDeriv`: `√(dμ/dν) ∈ L²(ν)` for finite `μ`.
* `MeasureTheory.Measure.integrable_sqrt_toReal_rnDeriv_mul`: `√(dμ/dκ · dν/dκ)` is
  `κ`-integrable for finite `μ` and `ν`.
* `MeasureTheory.Measure.integrable_sq_sqrt_toReal_rnDeriv_sub`: `(√(dμ/dκ) - √(dν/dκ))²` is
  `κ`-integrable for finite `μ` and `ν`.
* `MeasureTheory.Measure.rnDeriv_le_of_le_smul`: `dμ/dν ≤ c` almost everywhere if `μ ≤ c • ν`.
* `MeasureTheory.Measure.exists_eq_withDensity_of_le_smul`: `μ ≤ M • ν` is `f ν` for a measurable
  `f` with values in `[0, M]`.
* `TauCeti.NeymanPearson.npLikelihoodRatio`: the ratio `(dQ / d(P + Q)) / (dP / d(P + Q))`.
* `TauCeti.NeymanPearson.npLikelihoodRatio_ae_eq_toReal_rnDeriv`: for σ-finite `P` and `Q`,
  `npLikelihoodRatio P Q` agrees `P`-almost everywhere with `(Q.rnDeriv P ·).toReal`.
* `TauCeti.NeymanPearson.npLikelihoodRatio_self`: for σ-finite `P`, `npLikelihoodRatio P P = 1`
  `P`-almost everywhere.

## References

* The `TauCeti.NeymanPearson.npLikelihoodRatio` definitions and lemmas are adapted from Zixiao Wang
  and Rajarshi Mukherjee's [Mathlib PR #39791](https://github.com/leanprover-community/mathlib4/pull/39791),
  copyright (c) 2026 Zixiao Wang, licensed under Apache 2.0.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace MeasureTheory.Measure

variable {α : Type*} [MeasurableSpace α]

/-- For a σ-finite measure `μ`, embedding the real-valued Radon–Nikodym derivative
`(μ.rnDeriv ν ·).toReal` back into `ℝ≥0∞` recovers `μ.rnDeriv ν` `ν`-almost everywhere. -/
theorem ofReal_toReal_rnDeriv (μ ν : Measure α) [SigmaFinite μ] :
    (fun x ↦ ENNReal.ofReal (μ.rnDeriv ν x).toReal) =ᵐ[ν] μ.rnDeriv ν :=
  (μ.rnDeriv_lt_top ν).mono fun _ hx ↦ ENNReal.ofReal_toReal hx.ne

/-- The square root `√(dμ/dν)` of the density of a finite measure `μ` is square-integrable,
whatever the reference measure `ν`: its square integrates to at most the mass of `μ`. -/
theorem memLp_two_sqrt_toReal_rnDeriv (μ ν : Measure α) [IsFiniteMeasure μ] :
    MemLp (fun x ↦ √(μ.rnDeriv ν x).toReal) 2 ν := by
  refine (memLp_two_iff_integrable_sq
    (μ.measurable_rnDeriv _).ennreal_toReal.sqrt.aestronglyMeasurable).mpr ?_
  simpa only [Real.sq_sqrt ENNReal.toReal_nonneg] using integrable_toReal_rnDeriv

/-- The geometric mean `√(dμ/dκ · dν/dκ)` of the densities of finite measures `μ` and `ν` is
integrable, whatever the reference measure `κ`. -/
theorem integrable_sqrt_toReal_rnDeriv_mul (μ ν κ : Measure α) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] :
    Integrable (fun x ↦ √((μ.rnDeriv κ x).toReal * (ν.rnDeriv κ x).toReal)) κ := by
  have hpq : Integrable (fun x ↦ ((μ.rnDeriv κ x).toReal + (ν.rnDeriv κ x).toReal) / 2) κ :=
    (integrable_toReal_rnDeriv.add integrable_toReal_rnDeriv).div_const 2
  refine hpq.mono ?_ (ae_of_all _ fun x ↦ ?_)
  · exact ((μ.measurable_rnDeriv κ).ennreal_toReal.mul
      (ν.measurable_rnDeriv κ).ennreal_toReal).sqrt.aestronglyMeasurable
  · rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (by positivity)]
    exact Real.sqrt_mul_le_half_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg

/-- The squared difference `(√(dμ/dκ) - √(dν/dκ))²` of the square roots of the densities of
finite measures `μ` and `ν` is integrable, whatever the reference measure `κ`. -/
theorem integrable_sq_sqrt_toReal_rnDeriv_sub (μ ν κ : Measure α) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] :
    Integrable (fun x ↦ (√(μ.rnDeriv κ x).toReal - √(ν.rnDeriv κ x).toReal) ^ 2) κ := by
  simp only [Real.sq_sqrt_sub_sqrt ENNReal.toReal_nonneg ENNReal.toReal_nonneg]
  exact (integrable_toReal_rnDeriv.add integrable_toReal_rnDeriv).sub
    ((integrable_sqrt_toReal_rnDeriv_mul μ ν κ).const_mul 2)

/-- If `μ ≤ c • ν` for a σ-finite `ν`, the Radon–Nikodym derivative `dμ/dν` is at most `c`
`ν`-almost everywhere. This generalises `MeasureTheory.Measure.rnDeriv_le_one_of_le` (the case
`c = 1`), whose proof it follows. -/
theorem rnDeriv_le_of_le_smul {μ ν : Measure α} [SigmaFinite ν] {c : ℝ≥0∞} (h : μ ≤ c • ν) :
    μ.rnDeriv ν ≤ᵐ[ν] fun _ ↦ c := by
  refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (μ.measurable_rnDeriv ν) fun s _ _ ↦ ?_
  rw [setLIntegral_const, ← smul_eq_mul, ← smul_apply]
  exact (setLIntegral_rnDeriv_le s).trans (h s)

/-- A measure with `μ ≤ M • ν`, for a σ-finite `ν` and `0 ≤ M`, is `f ν` for a measurable density
`f` with `0 ≤ f ≤ M` everywhere. -/
theorem exists_eq_withDensity_of_le_smul {μ ν : Measure α} [SigmaFinite ν] {M : ℝ} (hM : 0 ≤ M)
    (h : μ ≤ ENNReal.ofReal M • ν) :
    ∃ f : α → ℝ, Measurable f ∧ (∀ x, 0 ≤ f x) ∧ (∀ x, f x ≤ M) ∧
      μ = ν.withDensity fun x ↦ ENNReal.ofReal (f x) := by
  have : SigmaFinite μ := sigmaFinite_of_le (M.toNNReal • ν) h
  refine ⟨fun x ↦ min (μ.rnDeriv ν x).toReal M,
    (μ.measurable_rnDeriv ν).ennreal_toReal.min measurable_const,
    fun x ↦ le_min ENNReal.toReal_nonneg hM, fun x ↦ min_le_right _ _, ?_⟩
  conv_lhs => rw [← withDensity_rnDeriv_eq μ ν (absolutelyContinuous_of_le_smul h)]
  refine withDensity_congr_ae ?_
  filter_upwards [rnDeriv_le_of_le_smul h] with x hx
  rw [min_eq_left (ENNReal.toReal_le_of_le_ofReal hM hx),
    ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hx)]

end MeasureTheory.Measure

namespace TauCeti.NeymanPearson

noncomputable section

variable {X : Type*} [MeasurableSpace X] (P Q : Measure X)

/-- The likelihood ratio `(dQ / d(P + Q)) / (dP / d(P + Q))` of `Q` against `P` with respect to
`P + Q`. Where `(dP / d(P + Q)).toReal = 0`, division in `ℝ` returns `0`.

Adapted from Zixiao Wang and Rajarshi Mukherjee's
[Mathlib PR #39791](https://github.com/leanprover-community/mathlib4/pull/39791),
copyright (c) 2026 Zixiao Wang, licensed under Apache 2.0. -/
def npLikelihoodRatio : X → ℝ := fun x ↦
  (Q.rnDeriv (P + Q) x).toReal / (P.rnDeriv (P + Q) x).toReal

/-- Unfolding lemma for `TauCeti.NeymanPearson.npLikelihoodRatio`. -/
theorem npLikelihoodRatio_apply (x : X) :
    npLikelihoodRatio P Q x = (Q.rnDeriv (P + Q) x).toReal / (P.rnDeriv (P + Q) x).toReal := (rfl)

/-- The likelihood ratio `npLikelihoodRatio P Q` is measurable. -/
@[fun_prop]
theorem measurable_npLikelihoodRatio : Measurable (npLikelihoodRatio P Q) :=
  (Q.measurable_rnDeriv (P + Q)).ennreal_toReal.div
    (P.measurable_rnDeriv (P + Q)).ennreal_toReal

/-- The likelihood ratio `npLikelihoodRatio P Q` is pointwise nonnegative. -/
theorem npLikelihoodRatio_nonneg (x : X) : 0 ≤ npLikelihoodRatio P Q x :=
  div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

/-- For σ-finite measures `P` and `Q`, `npLikelihoodRatio P Q` agrees `P`-almost everywhere with
the real-valued Radon–Nikodym derivative `(Q.rnDeriv P ·).toReal`. -/
theorem npLikelihoodRatio_ae_eq_toReal_rnDeriv [SigmaFinite P] [SigmaFinite Q] :
    npLikelihoodRatio P Q =ᵐ[P] fun x ↦ (Q.rnDeriv P x).toReal := by
  filter_upwards [Q.rnDeriv_eq_div_rnDeriv_add P] with x hq
  rw [npLikelihoodRatio_apply, add_comm P Q, hq, ENNReal.toReal_div]

/-- For a σ-finite measure `P`, the likelihood ratio `npLikelihoodRatio P P` equals `1`
`P`-almost everywhere. -/
theorem npLikelihoodRatio_self [SigmaFinite P] : npLikelihoodRatio P P =ᵐ[P] 1 := by
  filter_upwards [npLikelihoodRatio_ae_eq_toReal_rnDeriv P P, P.rnDeriv_self] with x h1 h2
  simp [h1, h2]

end

end TauCeti.NeymanPearson

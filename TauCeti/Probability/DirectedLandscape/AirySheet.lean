/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.LineEnsemble.Airy
public import TauCeti.Probability.Percolation.LastPassage.Semidiscrete
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import TauCeti.Probability.HasLaw

/-!
# The Airy sheet and its one-point law

The Airy sheet is a random continuous function `S` on `ℝ × ℝ`. Its law is characterised by two
conditions (Dauvergne, Ortmann and Virág, Definition 1.2):

* `S(· + c, · + c)` has the law of `S` for every real `c`;
* `S` can be coupled with a parabolic Airy line ensemble `R` so that `S(0, ·)` is the top curve of
  `R` and the differences `S(x, z) - S(x, y)`, for rational `x > 0`, `y` and `z`, are the
  differences of last passage values across `R` to `(z, 0)` and `(y, 0)` from a far away starting
  point, on line `k` at time `-√((k + 1) / (2 x))`, for all large `k`.

Here the curves of `R` are indexed by `ℕ` from `0`, with curve `0` on top, so that line `k` is the
line `k + 1` of the source. This file states the conditions as a property of a measure on
`C(ℝ × ℝ, ℝ)`; the existence and uniqueness of the law are theorems of Dauvergne, Ortmann and Virág
and are not proved here.

By the first condition `S(x, y)` has the law of `S(0, y - x)`, and by the second one this is the
value of the parabolic Airy line ensemble's top curve at time `y - x`. So `S(x, y) + (y - x)²` has
the GUE Tracy–Widom law for all `x` and `y`. The Airy sheet of scale `σ` is
`S_σ(x, y) = σ S(x / σ², y / σ²)`.

## Main definitions

* `TauCeti.IsAirySheetCoupling`: the second condition, for a random sheet and a random family of
  curves on one probability space.
* `TauCeti.IsAirySheetLaw`: the two conditions on a measure on `C(ℝ × ℝ, ℝ)`.
* `TauCeti.scaleSheet`: the sheet of scale `σ`.

## Main results

* `TauCeti.isAirySheetCoupling_map_iff`, `TauCeti.IsAirySheetCoupling.isAirySheetLaw_map`: the
  coupling condition depends on the joint law only, so the coupling may live on any probability
  space.
* `TauCeti.IsAirySheetLaw.hasLaw_add_sq`, `TauCeti.IsAirySheetLaw.measure_le`: the one-point law.
* `TauCeti.IsAirySheetLaw.hasLaw_scaleSheet`: the one-point law of the sheet of scale `σ`.

## References

* D. Dauvergne, J. Ortmann and B. Virág, *The directed landscape*, Acta Math. 229 (2022), 201–285,
  arXiv:1812.00309v7, Definition 1.2 and §1.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set

namespace TauCeti

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω}

/-- The coupling of an Airy sheet `S` with the parabolic Airy line ensemble `R` of a stationary Airy
line ensemble `A`: the row `S(0, ·)` is the top curve of `R`, and for rational `x > 0`, `y` and `z`
the difference `S(x, z) - S(x, y)` is almost surely the difference of the last passage values across
`R` from time `-√((k + 1) / (2 x))` on line `k` to the times `z` and `y` on the top line, for all
large `k`. -/
structure IsAirySheetCoupling (P : Measure Ω) (S : Ω → C(ℝ × ℝ, ℝ)) (A : Ω → C(ℕ × ℝ, ℝ)) :
    Prop where
  /-- The sheet is a random variable for the Borel structure of the compact-open topology. -/
  measurable : Measurable S
  /-- The curves form a stationary Airy line ensemble. -/
  isStationaryAiryLineEnsemble : IsStationaryAiryLineEnsemble P A
  /-- The row `S(0, ·)` is the top curve of the parabolic Airy line ensemble. -/
  ae_zero_left : ∀ᵐ ω ∂P, ∀ y : ℝ, S ω (0, y) = parabolicAiry (A ω) (0, y)
  /-- Differences along a row are differences of last passage values from far away. -/
  ae_eventually_sub_eq (x y z : ℚ) (hx : 0 < x) : ∀ᵐ ω ∂P, ∀ᶠ k : ℕ in atTop,
    LastPassage.semidiscreteValue (fun i t ↦ parabolicAiry (A ω) (i, t))
        (-√((k + 1) / (2 * x)), k) (z, 0) -
      LastPassage.semidiscreteValue (fun i t ↦ parabolicAiry (A ω) (i, t))
        (-√((k + 1) / (2 * x)), k) (y, 0) = S ω (x, z) - S ω (x, y)

/-- **The coupling condition is a property of the joint law**: it holds for the image of `P` under a
measurable map `g` exactly when it holds for `P` after composition with `g`. -/
theorem isAirySheetCoupling_map_iff {g : Ω → Ω'} {S : Ω' → C(ℝ × ℝ, ℝ)} {A : Ω' → C(ℕ × ℝ, ℝ)}
    (hg : Measurable g) (hS : Measurable S) (hA : Measurable A) :
    IsAirySheetCoupling (P.map g) S A ↔ IsAirySheetCoupling P (S ∘ g) (A ∘ g) := by
  have hR : Measurable fun ω ↦ parabolicAiry (A ω) := continuous_parabolicAiry.measurable.comp hA
  have hS' (p : ℝ × ℝ) : Measurable fun ω ↦ S ω p := (ContinuousMap.measurable_eval p).comp hS
  have hzero : MeasurableSet {ω | ∀ y : ℝ, S ω (0, y) = parabolicAiry (A ω) (0, y)} := by
    -- Both sides are random elements of the space of continuous functions of `y`.
    have h := measurableSet_eq_fun
      ((ContinuousMap.continuous_precomp (.prodMk (.const ℝ (0 : ℝ)) (.id ℝ))).measurable.comp hS)
      ((ContinuousMap.continuous_precomp (.prodMk (.const ℝ (0 : ℕ)) (.id ℝ))).measurable.comp hR)
    simpa [ContinuousMap.ext_iff] using h
  have hsub (x y z : ℚ) : MeasurableSet {ω | ∀ᶠ k : ℕ in atTop,
      LastPassage.semidiscreteValue (fun i t ↦ parabolicAiry (A ω) (i, t))
          (-√((k + 1) / (2 * x)), k) (z, 0) -
        LastPassage.semidiscreteValue (fun i t ↦ parabolicAiry (A ω) (i, t))
          (-√((k + 1) / (2 * x)), k) (y, 0) = S ω (x, z) - S ω (x, y)} := by
    simp only [eventually_atTop, ofPred_exists, ofPred_forall]
    exact .iUnion fun _ ↦ .iInter fun k ↦ .iInter fun _ ↦ measurableSet_eq_fun
      ((LastPassage.measurable_semidiscreteValue hR _ _).fun_sub
        (LastPassage.measurable_semidiscreteValue hR _ _)) ((hS' _).fun_sub (hS' _))
  refine ⟨fun h ↦ ⟨hS.comp hg,
      (isStationaryAiryLineEnsemble_map_iff hg hA).1 h.isStationaryAiryLineEnsemble,
      ae_of_ae_map hg.aemeasurable h.ae_zero_left,
      fun x y z hx ↦ ae_of_ae_map hg.aemeasurable (h.ae_eventually_sub_eq x y z hx)⟩,
    fun h ↦ ⟨hS, (isStationaryAiryLineEnsemble_map_iff hg hA).2 h.isStationaryAiryLineEnsemble,
      (ae_map_iff hg.aemeasurable hzero).2 h.ae_zero_left,
      fun x y z hx ↦ (ae_map_iff hg.aemeasurable (hsub x y z)).2
        (h.ae_eventually_sub_eq x y z hx)⟩⟩

/-- A measure on `C(ℝ × ℝ, ℝ)` is an Airy sheet law if it is invariant under the diagonal
translations `S ↦ S(· + c, · + c)` and is the law of a sheet coupled with a parabolic Airy line
ensemble as in `TauCeti.IsAirySheetCoupling`. -/
structure IsAirySheetLaw (μ : Measure C(ℝ × ℝ, ℝ)) : Prop where
  /-- The law is invariant under diagonal translations. -/
  measurePreserving_comp_addRight (c : ℝ) :
    MeasurePreserving (fun S : C(ℝ × ℝ, ℝ) ↦ S.comp (ContinuousMap.addRight (c, c))) μ μ
  /-- The law is that of a sheet coupled with a parabolic Airy line ensemble. -/
  exists_isAirySheetCoupling : ∃ ρ : Measure (C(ℝ × ℝ, ℝ) × C(ℕ × ℝ, ℝ)),
    HasLaw Prod.fst μ ρ ∧ IsAirySheetCoupling ρ Prod.fst Prod.snd

/-- A random sheet on any probability space that is coupled with a parabolic Airy line ensemble and
whose law is invariant under diagonal translations has an Airy sheet law. -/
theorem IsAirySheetCoupling.isAirySheetLaw_map {S : Ω → C(ℝ × ℝ, ℝ)} {A : Ω → C(ℕ × ℝ, ℝ)}
    (h : IsAirySheetCoupling P S A)
    (hS : ∀ c : ℝ, P.map (fun ω ↦ (S ω).comp (ContinuousMap.addRight (c, c))) = P.map S) :
    IsAirySheetLaw (P.map S) where
  measurePreserving_comp_addRight c := by
    have hc := (ContinuousMap.continuous_precomp (Z := ℝ) (.addRight (c, c) : C(ℝ × ℝ, ℝ × ℝ)))
    exact ⟨hc.measurable, (Measure.map_map hc.measurable h.measurable).trans (hS c)⟩
  exists_isAirySheetCoupling := by
    have hg := h.measurable.prodMk h.isStationaryAiryLineEnsemble.measurable
    exact ⟨P.map fun ω ↦ (S ω, A ω),
      ⟨measurable_fst.aemeasurable, Measure.map_map measurable_fst hg⟩,
      (isAirySheetCoupling_map_iff hg measurable_fst measurable_snd).2 h⟩

namespace IsAirySheetLaw

variable {μ : Measure C(ℝ × ℝ, ℝ)}

/-- An Airy sheet law is a probability measure. -/
theorem isProbabilityMeasure (h : IsAirySheetLaw μ) : IsProbabilityMeasure μ := by
  obtain ⟨ρ, hρμ, hρ⟩ := h.exists_isAirySheetCoupling
  have := hρ.isStationaryAiryLineEnsemble.isProbabilityMeasure
  exact hρμ.isProbabilityMeasure_iff.1 this

/-- **The one-point law of the Airy sheet.** For all `x` and `y`, `S(x, y) + (y - x)²` has the GUE
Tracy–Widom law. -/
theorem hasLaw_add_sq (h : IsAirySheetLaw μ) (x y : ℝ) :
    HasLaw (fun S : C(ℝ × ℝ, ℝ) ↦ S (x, y) + (y - x) ^ 2) tracyWidomTwoMeasure μ := by
  obtain ⟨ρ, hρμ, hρ⟩ := h.exists_isAirySheetCoupling
  have hm : Measurable fun S : C(ℝ × ℝ, ℝ) ↦ S (0, y - x) + (y - x) ^ 2 :=
    (ContinuousMap.measurable_eval _).add_const _
  -- On the row `x = 0` this is the one-point law of the Airy line ensemble.
  have h0 : HasLaw (fun S : C(ℝ × ℝ, ℝ) ↦ S (0, y - x) + (y - x) ^ 2) tracyWidomTwoMeasure μ := by
    refine .comp_of_hasLaw_comp hm.aemeasurable hρμ .id ?_
    refine (hρ.isStationaryAiryLineEnsemble.hasLaw_tracyWidomTwoMeasure (y - x)).congr ?_
    filter_upwards [hρ.ae_zero_left] with ω hω
    simp [hω]
  -- The other rows are translates of this one.
  simpa using h0.fun_comp (h.measurePreserving_comp_addRight x).hasLaw

/-- **The one-point distribution function of the Airy sheet**: `P(S(x, y) ≤ s) = F₂(s + (y - x)²)`.
-/
theorem measure_le (h : IsAirySheetLaw μ) (x y s : ℝ) :
    μ {S | S (x, y) ≤ s} = ENNReal.ofReal (tracyWidomTwo (s + (y - x) ^ 2)) := by
  have := h.isProbabilityMeasure
  rw [← cdf_tracyWidomTwoMeasure, ← (h.hasLaw_add_sq x y).measureReal_le_eq_cdf, ofReal_measureReal]
  simp only [add_le_add_iff_right]

end IsAirySheetLaw

/-! ### The sheet of scale `σ` -/

/-- The sheet of scale `σ`: `S_σ(x, y) = σ S(x / σ², y / σ²)`. -/
def scaleSheet (σ : ℝ) (S : C(ℝ × ℝ, ℝ)) : C(ℝ × ℝ, ℝ) :=
  σ • S.comp ⟨fun p ↦ (p.1 / σ ^ 2, p.2 / σ ^ 2), by fun_prop⟩

@[simp]
theorem scaleSheet_apply (σ : ℝ) (S : C(ℝ × ℝ, ℝ)) (p : ℝ × ℝ) :
    scaleSheet σ S p = σ * S (p.1 / σ ^ 2, p.2 / σ ^ 2) := (rfl)

/-- Scaling is continuous in the sheet, for the compact-open topology. In particular, it takes a
random sheet to a random sheet. -/
@[fun_prop]
theorem continuous_scaleSheet (σ : ℝ) : Continuous (scaleSheet σ) :=
  (ContinuousMap.continuous_precomp _).const_smul σ

@[simp]
theorem scaleSheet_one : scaleSheet 1 = id := by
  ext S p
  simp

/-- Scales multiply: `(S_σ)_τ = S_(τ σ)`. -/
@[simp]
theorem scaleSheet_scaleSheet (τ σ : ℝ) (S : C(ℝ × ℝ, ℝ)) :
    scaleSheet τ (scaleSheet σ S) = scaleSheet (τ * σ) S := by
  ext p
  simp only [scaleSheet_apply, div_div, mul_pow, mul_assoc]

/-- **The one-point law of the Airy sheet of scale `σ`**: if `S` has an Airy sheet law, then
`S_σ(x, y)` has the law of `σ T - (y - x)² / σ³`, with `T` of GUE Tracy–Widom law. -/
theorem IsAirySheetLaw.hasLaw_scaleSheet {μ : Measure C(ℝ × ℝ, ℝ)} (h : IsAirySheetLaw μ)
    (σ x y : ℝ) :
    HasLaw (fun S ↦ scaleSheet σ S (x, y))
      (tracyWidomTwoMeasure.map fun T ↦ σ * T - (y - x) ^ 2 / σ ^ 3) μ := by
  have hT : HasLaw (fun T : ℝ ↦ σ * T - (y - x) ^ 2 / σ ^ 3)
      (tracyWidomTwoMeasure.map fun T ↦ σ * T - (y - x) ^ 2 / σ ^ 3) tracyWidomTwoMeasure :=
    hasLaw_map (by fun_prop)
  convert hT.fun_comp (h.hasLaw_add_sq (x / σ ^ 2) (y / σ ^ 2)) using 2 with S
  rcases eq_or_ne σ 0 with rfl | hσ
  · simp
  · rw [scaleSheet_apply]
    field_simp
    ring

end TauCeti

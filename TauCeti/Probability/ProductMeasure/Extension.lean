/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProductMeasure
import TauCeti.Probability.Independence.Basic

/-!
# Extending a probability space by new independent coordinates

Probabilistic arguments often need randomness that the original space `(Ω, P)` does not carry:
an independent copy, a family of Rademacher signs, or a fresh uniform variable. The standard
remedy is to pass to the product `Ω × E` with `P.prod ν`. A random object `X` on `Ω` becomes
`X ∘ Prod.fst`, which keeps its law and every relationship with the other old random objects,
while the new coordinate has law `ν` and is independent of everything that came from `Ω`
(Tao, *Topics in random matrix theory*, §1.1.2). Mathlib's `ProbabilityTheory.indepFun_prod₀` and
Tau Ceti's `ProbabilityTheory.HasLaw.prod_extension` handle one new coordinate.

This file extends the construction to an arbitrary family of new coordinates at once, and checks
that independence from the old space does not make the new coordinate independent of itself.

## Main results

* `ProbabilityTheory.iIndepFun_option_rec_prod_infinitePi`: on `Ω × ∀ i, β (some i)` with
  `P.prod (Measure.infinitePi ν)`, the old random object `X ∘ Prod.fst` (indexed by `none`) and
  the new coordinates `z.2 i` (indexed by `some i`) are mutually independent, for any function
  `X`, measurable or not. The index type is arbitrary, so countably many new coordinates are added
  in one step.
* `ProbabilityTheory.not_indepFun_snd_snd_prod_half_smul_dirac_add_dirac`: the new coordinate
  is independent of the old space but need not be independent of itself. For
  `ν = (δ₀ + δ₁) / 2` on `ℝ` the event `{snd = 0} ∩ {snd = 0}` has probability `1/2`, not `1/4`.
  In general, a random variable is not independent of itself whenever its law gives some set a
  finite mass other than `0` and `1` (`ProbabilityTheory.HasLaw.not_indepFun_self`).

## References

* T. Tao, *Topics in random matrix theory*, Graduate Studies in Mathematics 132, AMS, 2012,
  §1.1.2 (extension of the sample space).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Extension by a family of new coordinates.** On `Ω × ∀ i, β (some i)` with the measure
`P.prod (Measure.infinitePi ν)`, the old random object `X ∘ Prod.fst`, indexed by `none`, and the
new coordinates `z.2 i`, indexed by `some i`, are mutually independent. The function `X` need not
be measurable. The index type `ι` is arbitrary, so this adds countably many (or more) independent
coordinates in one step. -/
theorem iIndepFun_option_rec_prod_infinitePi [IsProbabilityMeasure P] {ι : Type*}
    {β : Option ι → Type*} [∀ o, MeasurableSpace (β o)] {X : Ω → β none}
    (ν : ∀ i, Measure (β (some i))) [∀ i, IsProbabilityMeasure (ν i)] :
    iIndepFun (fun o (z : Ω × ∀ i, β (some i)) => (Option.rec (X z.1) z.2 o : β o))
      (P.prod (Measure.infinitePi ν)) := by
  classical
  refine iIndepFun_iff_measure_inter_preimage_eq_mul.2 fun S sets hsets => ?_
  -- Each coordinate has its expected marginal mass. `X` need not be measurable, since
  -- `Measure.prod_prod` holds for arbitrary rectangles.
  have hfac : ∀ o ∈ S, P.prod (Measure.infinitePi ν)
      ((fun z : Ω × ∀ i, β (some i) => (Option.rec (X z.1) z.2 o : β o)) ⁻¹' sets o) =
        Option.rec (P (X ⁻¹' sets none)) (fun i => ν i (sets (some i))) o := by
    rintro (_ | i) hi
    · have h := Measure.prod_prod (μ := P) (ν := Measure.infinitePi ν) (X ⁻¹' sets none) .univ
      rw [Set.prod_univ, measure_univ, mul_one] at h
      exact h
    · have h := Measure.prod_prod (μ := P) (ν := Measure.infinitePi ν) .univ
        (Function.eval i ⁻¹' sets (some i))
      rw [Set.univ_prod, measure_univ, one_mul,
        (measurePreserving_eval_infinitePi ν i).measure_preimage (hsets _ hi).nullMeasurableSet]
        at h
      exact h
  -- The intersection is the rectangle of the old event and the cylinder of the new ones.
  have hinter : ⋂ o ∈ S, (fun z : Ω × ∀ i, β (some i) => (Option.rec (X z.1) z.2 o : β o)) ⁻¹'
      sets o = {ω | none ∈ S → X ω ∈ sets none} ×ˢ
        Set.pi (S.eraseNone : Set ι) fun i => sets (some i) := by
    ext ⟨ω, x⟩
    simp only [Set.mem_iInter, Set.mem_preimage, Option.forall, Set.mem_prod, Set.mem_ofPred_eq,
      Set.mem_pi, Finset.mem_coe, Finset.mem_eraseNone]
  rw [Finset.prod_congr rfl hfac, hinter, Measure.prod_prod,
    Measure.infinitePi_pi ν fun i hi => hsets _ (Finset.mem_eraseNone.1 hi)]
  -- Split the product over `S` into its `none` factor, if any, and its `some` factors.
  by_cases h : none ∈ S
  · rw [← Finset.insert_eq_of_mem h, ← Finset.insertNone_eraseNone, Finset.prod_insertNone]
    simp [h, Set.preimage]
  · rw [← Finset.erase_eq_of_notMem h, ← Finset.map_some_eraseNone, Finset.prod_map]
    simp [h]

/-- For the fair Bernoulli law `ν = (δ₀ + δ₁) / 2` on `ℝ`, the new coordinate of `P.prod ν` is not
independent of itself: the event `{snd = 0} ∩ {snd = 0}` has probability `1/2`, while
independence would give `1/4`. -/
theorem not_indepFun_snd_snd_prod_half_smul_dirac_add_dirac [IsProbabilityMeasure P] :
    ¬ IndepFun (Prod.snd : Ω × ℝ → ℝ) Prod.snd
      (P.prod ((2⁻¹ : ℝ≥0∞) • (Measure.dirac 0 + Measure.dirac 1))) := by
  have : IsProbabilityMeasure ((2⁻¹ : ℝ≥0∞) • (Measure.dirac (0 : ℝ) + Measure.dirac 1)) :=
    ⟨by simp [ENNReal.inv_two_add_inv_two]⟩
  refine measurePreserving_snd.hasLaw.not_indepFun_self (s := {0}) ?_ ?_ ?_ <;> simp

end ProbabilityTheory

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.Difference.Finite
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Martingale differences on independent product spaces

A finite martingale difference sequence on either factor of a product remains a
martingale difference sequence for the filtration revealing both factors' pasts.
The measures are finite, and the exponent may be zero or infinite. Neither independence
of the increments within a factor nor a probability normalization is required.

This is the centering step for decoupling with coefficients that depend on the joint
past. Pullback along a projection alone only gives a filtration containing one past;
the results here allow a separate filtration on the other factor as well.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §4.4, Theorems 4.4.1–4.4.3, pp. 319–321.
-/

public section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace TauCeti

variable {Ω Ω' E : Type*} {m : MeasurableSpace Ω} {m' : MeasurableSpace Ω'}
  {μ : Measure Ω} {ν : Measure Ω'} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {F : Filtration ℕ m} {G : Filtration ℕ m'} {p : ℝ≥0∞} {n : ℕ}

/-- A finite Lᵖ difference sequence pulled back from the first factor remains centered
when both factors' pasts are revealed. Both measures may be arbitrary finite measures,
and the exponent is unrestricted. -/
theorem LpDifferences.prod_fst {d : Fin n → Ω → E} (hd : LpDifferences μ F p d)
    (G : Filtration ℕ m') :
    LpDifferences (μ.prod ν) (F.comap measurable_fst ⊔ G.comap measurable_snd) p
      (fun i z ↦ d i z.1) := by
  have hlevel (j : ℕ) : (F.comap measurable_fst ⊔ G.comap measurable_snd) j =
      (F j).prod (G j) := by
    rw [Filtration.coeFn_sup, Pi.sup_apply, Filtration.comap_apply, Filtration.comap_apply]
    rfl
  rw [lpDifferences_iff] at hd ⊢
  intro i
  have hint : Integrable (d i) μ := by
    simpa using ((hd i).2.2 Set.univ MeasurableSet.univ (measure_lt_top _ _)).1
  have had : AEStronglyMeasurable[(F.comap measurable_fst ⊔ G.comap measurable_snd)
      (i.val + 1)] (fun z : Ω × Ω' ↦ d i z.1) (μ.prod ν) := by
    rw [hlevel]
    obtain ⟨f, hf, heq⟩ := (hd i).1
    exact ⟨fun z ↦ f z.1,
      (hf.comp_measurable (comap_measurable Prod.fst)).mono le_sup_left,
      quasiMeasurePreserving_fst.ae_eq_comp heq⟩
  refine ⟨had, (hd i).2.1.comp_fst ν, fun s hs _ ↦ ?_⟩
  have hs' : MeasurableSet s := (F.comap measurable_fst ⊔ G.comap measurable_snd).le i s hs
  refine ⟨(hint.comp_fst ν).integrableOn, ?_⟩
  rw [← integral_indicator hs', integral_prod_symm _ ((hint.comp_fst ν).indicator hs')]
  have hsprod : MeasurableSet[(F i.val).prod (G i.val)] s := by
    rwa [hlevel] at hs
  have hsection (y : Ω') : MeasurableSet[F i.val] ((fun x ↦ (x, y)) ⁻¹' s) :=
    (@measurable_prodMk_right Ω Ω' (F i.val) (G i.val) y) hsprod
  have hzero (y : Ω') : ∫ x, s.indicator (fun z : Ω × Ω' ↦ d i z.1) (x, y) ∂μ = 0 := by
    calc
      _ = ∫ x in (fun x ↦ (x, y)) ⁻¹' s, d i x ∂μ := by
        rw [← integral_indicator (F.le i _ (hsection y))]
        exact integral_congr_ae (.of_forall fun x ↦
          (Set.indicator_comp_right (s := s) (g := fun z : Ω × Ω' ↦ d i z.1)
            (fun x : Ω ↦ (x, y)) (x := x)).symm)
      _ = 0 := ((hd i).2.2 _ (hsection y) (measure_lt_top _ _)).2
  simp_rw [hzero, integral_zero]

/-- A finite Lᵖ difference sequence pulled back from the second factor remains centered
for the filtration revealing both pasts. -/
theorem LpDifferences.prod_snd {d : Fin n → Ω' → E} (hd : LpDifferences ν G p d)
    (F : Filtration ℕ m) :
    LpDifferences (μ.prod ν) (F.comap measurable_fst ⊔ G.comap measurable_snd) p
      (fun i z ↦ d i z.2) := by
  have h := (hd.prod_fst F).comap_of_measurePreserving
    (measurePreserving_swap (μ := μ) (ν := ν))
  have heq : (G.comap measurable_fst ⊔ F.comap measurable_snd).comap measurable_swap =
      F.comap measurable_fst ⊔ G.comap measurable_snd := by
    apply Filtration.ext
    funext j
    simp only [Filtration.comap_apply, Filtration.coeFn_sup, Pi.sup_apply,
      MeasurableSpace.comap_sup, MeasurableSpace.comap_comp]
    exact sup_comm _ _
  simpa only [heq, Function.comp_def, Prod.fst_swap] using h

end TauCeti

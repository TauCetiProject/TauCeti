/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms
public import TauCeti.Probability.Martingale.RademacherMaximalFunction.OnCover
import Mathlib.MeasureTheory.Constructions.UnitInterval
import TauCeti.MeasureTheory.Measure.Atom
import TauCeti.Probability.Martingale.AtomlessFiltration

/-!
# Testing the RMF property on atomless levels

The predicate `TauCeti.RMFBound 𝕜 X p C` tests the Rademacher maximal function bound
`‖R_N f‖_p ≤ C ‖f_N‖_p` (see `TauCeti.rademacherMaximalFunction`) on martingales on finite
probability spaces. A finite probability space has atoms, so its levels cannot be cut into pieces
of arbitrary prescribed measure. This file shows that the opposite class of tests gives the same
constants: martingales taking finitely many values on a probability space each of whose filtration
levels has no atoms (`TauCeti.rmfBound_iff_forall_noAtoms_trim`).

On a level without atoms every set contains subsets of the same level of each smaller measure
(`MeasureTheory.NoAtoms.exists_measurable_subset_measure_eq_trim`). This is what is needed to
approximate a finitely-valued martingale by martingales on dyadic filtrations and then by finite
binary models, which is how an RMF bound tested on binary models is transferred to all martingales.

* A finitely-valued martingale on a probability space is tested by the RMF bound itself
  (`TauCeti.RMFBound.eLpNorm_le_of_finite_range`), whether or not its levels have atoms.
* Conversely, let `f` be a martingale on a finite probability space `(S, ν)`, and let `λ` be the
  Lebesgue measure on the unit interval, which has no atoms
  (`MeasureTheory.Measure.noAtoms_of_nullSingletonClass`). Stopped at the horizon and composed
  with `Prod.fst`, `f` is a martingale on `(S × [0, 1], ν ⊗ λ)` for a filtration whose levels have
  no atoms (`MeasureTheory.Martingale.exists_filtration_prod_forall_noAtoms_trim`). Since
  `Prod.fst` is measure preserving, the `Lᵖ` norms of the terminal value and of the Rademacher
  maximal function are unchanged.

## References

* M. Kemppainen, *On the Rademacher maximal function*, Studia Math. 203 (2011), 1–31.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*, Springer,
  2016, Section 3.6 (3.6.1–3.6.12), pp. 244–253.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace TauCeti

variable {𝕜 X : Type*} [NormedField 𝕜] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedSpace 𝕜 X] [CompleteSpace X] {p : ℝ} {C : ℝ≥0}

/-- **The RMF property is tested on atomless levels.** An RMF bound with exponent `p` and
constant `C`, tested on martingales on finite probability spaces, holds exactly when the same bound
holds for every martingale taking finitely many values on a probability space each of whose
filtration levels has no atoms. -/
theorem rmfBound_iff_forall_noAtoms_trim :
    RMFBound 𝕜 X p C ↔
      ∀ (Ω : Type) [m : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (F : Filtration ℕ m) (f : ℕ → Ω → X), Martingale f F μ →
        (∀ j, NoAtoms (μ.trim (F.le j))) → (∀ j, (range (f j)).Finite) → ∀ N : ℕ,
        eLpNorm (rademacherMaximalFunction 𝕜 f N) (.ofReal p) μ ≤
          C * eLpNorm (f N) (.ofReal p) μ := by
  refine ⟨fun h Ω _ μ _ F f hf _ hfin N ↦ h.eLpNorm_le_of_finite_range hf fun j _ ↦ hfin j,
    fun H ↦ rmfBound_iff.2 fun S _ _ ν _ F f hf N ↦ ?_⟩
  let leb : Measure unitInterval := volume
  have : NoAtoms leb := Measure.noAtoms_of_nullSingletonClass
  obtain ⟨G, hG, hGat⟩ := hf.exists_filtration_prod_forall_noAtoms_trim (ρ := leb) N
    fun j _ ↦ (finite_range (f j)).countable
  have hb := H _ _ G _ hG hGat (fun j ↦ ((finite_range (f (min j N))).subset
    (range_comp_subset_range _ _))) N
  -- Up to the horizon the stopped lifted path is the original path composed with `Prod.fst`.
  have hR : rademacherMaximalFunction 𝕜 (fun j ↦ f (min j N) ∘ Prod.fst) N =
      rademacherMaximalFunction 𝕜 f N ∘ (Prod.fst : S × unitInterval → S) :=
    funext fun ω ↦ rademacherMaximalFunction_congr fun j hj ↦ by simp [min_eq_left hj]
  have hfm (j : ℕ) : AEStronglyMeasurable (f j) ν :=
    ((hf.stronglyAdapted j).mono (F.le j)).aestronglyMeasurable
  have hfst : MeasurePreserving Prod.fst (ν.prod leb) ν := measurePreserving_fst
  rwa [hR, min_self, eLpNorm_comp_measurePreserving (hfm N) hfst,
    eLpNorm_comp_measurePreserving (aestronglyMeasurable_rademacherMaximalFunction
      fun j _ ↦ hfm j) hfst] at hb

end TauCeti

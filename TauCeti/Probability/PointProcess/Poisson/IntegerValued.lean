/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.PointProcess.Poisson.Basic
public import TauCeti.MeasureTheory.Measure.IntegerValued.Atomic
public import TauCeti.MeasureTheory.MeasurableSpace.CountablyGenerated
public import TauCeti.MeasureTheory.Measure.Typeclasses.Finite
import TauCeti.Probability.RandomMeasure.AeEq

/-!
# Poisson random measures have integer-valued realizations

A Poisson count on any fixed finite-intensity set is almost surely a natural number.
On a countably generated measurable space, these individual assertions imply that the
whole random measure is almost surely integer-valued, and allow setwise almost-everywhere
equality with a sigma-finite-intensity Poisson random measure to be upgraded to
almost-everywhere equality of measures. The exceptional event is independent
of the tested measurable set. A countable generating π-system and a finite-intensity cover
allow the finite-measure integrality and extensionality criteria to be applied on each piece.

Sigma-finite intensity also implies sigma-finiteness of almost every realization, without
any countable-generation assumption. On a Lindelöf space, a locally finite intensity implies
almost-sure local finiteness, even if open sets are not measurable. On a locally compact
sigma-compact Hausdorff space with measurable open sets and a countably generated σ-algebra,
the atoms of almost every realization then form a closed discrete set, as in a locally finite
point configuration. These statements justify passing from the independent-count definition to
point-measure realizations; they do not assert simplicity, since atomic intensities allow multiple
occurrences.

## References

* G. Last and M. Penrose, *Lectures on the Poisson Process*, Cambridge University Press,
  2018, Chapters 2–3 (integer-valued realizations of Poisson random measures).
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace TauCeti.Probability

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
  {P : Measure Ω} {N : Ω → Measure X} {Λ : Measure X}

/-- A Poisson random measure with sigma-finite intensity is almost surely sigma-finite.
No topology or countable-generation assumption on the location space is required. -/
theorem IsPoissonRandomMeasure.ae_sigmaFinite (h : IsPoissonRandomMeasure P N Λ)
    [SigmaFinite Λ] : ∀ᵐ ω ∂P, SigmaFinite (N ω) := by
  have hfinite (n : ℕ) : ∀ᵐ ω ∂P, N ω (spanningSets Λ n) < ∞ :=
    h.ae_lt_top (measurableSet_spanningSets Λ n) (measure_spanningSets_lt_top Λ n)
  filter_upwards [ae_all_iff.2 hfinite] with ω hω
  exact ⟨⟨⟨spanningSets Λ, fun _ => mem_univ _, hω, iUnion_spanningSets Λ⟩⟩⟩

/-- A Poisson random measure with sigma-finite intensity is almost surely finite on each spanning
set of its intensity. No topology or countable-generation assumption on the location space is
required. -/
theorem IsPoissonRandomMeasure.ae_ne_top_spanningSets [SigmaFinite Λ]
    (h : IsPoissonRandomMeasure P N Λ) (n : ℕ) :
    ∀ᵐ ω ∂P, N ω (spanningSets Λ n) ≠ ∞ :=
  (h.ae_lt_top (measurableSet_spanningSets Λ n) (measure_spanningSets_lt_top Λ n)).mono
    fun _ ↦ ne_of_lt

/-- On a countably generated measurable space, restricting a Poisson random measure to a
finite-intensity measurable set gives almost surely integer-valued realizations, without any
global σ-finiteness assumption on the intensity. -/
theorem IsPoissonRandomMeasure.ae_isIntegerValued_restrict [MeasurableSpace.CountablyGenerated X]
    (h : IsPoissonRandomMeasure P N Λ) {A : Set X} (hA : MeasurableSet A) (hfin : Λ A < ∞) :
    ∀ᵐ ω ∂P, ((N ω).restrict A).IsIntegerValued := by
  classical
  obtain ⟨C, hcount, hpi, huniv, hgen⟩ :=
    MeasurableSpace.exists_countable_isPiSystem_generateFrom (α := X)
  have hmeas : ∀ B ∈ C, MeasurableSet B := fun B hB => by
    rw [hgen]
    exact MeasurableSpace.measurableSet_generateFrom hB
  have hcounts : ∀ B ∈ C, ∀ᵐ ω ∂P, ∃ k : ℕ, N ω (B ∩ A) = k := fun B hB =>
    h.ae_exists_eq_natCast ((hmeas B hB).inter hA)
      ((measure_mono inter_subset_right).trans_lt hfin)
  filter_upwards [(ae_ball_iff hcount).2 hcounts] with ω hω
  refine Measure.isIntegerValued_of_isPiSystem hgen hpi (fun B hB => ?_) ?_
  · simpa only [Measure.restrict_apply (hmeas B hB)] using hω B hB
  · simpa only [Measure.restrict_apply MeasurableSet.univ, univ_inter] using hω univ huniv

/-- On a countably generated measurable space, a Poisson random measure with sigma-finite
intensity is almost surely integer-valued, simultaneously on all measurable sets. -/
theorem IsPoissonRandomMeasure.ae_isIntegerValued (h : IsPoissonRandomMeasure P N Λ)
    [MeasurableSpace.CountablyGenerated X] [SigmaFinite Λ] :
    ∀ᵐ ω ∂P, (N ω).IsIntegerValued := by
  have hpiece (n : ℕ) :=
    h.ae_isIntegerValued_restrict (measurableSet_spanningSets Λ n) (measure_spanningSets_lt_top Λ n)
  filter_upwards [ae_all_iff.2 hpiece] with ω hω
  exact Measure.isIntegerValued_of_restrict (iUnion_spanningSets Λ) hω

/-- On a countably generated measurable space, setwise almost-everywhere equality of a random
measure `M` with a sigma-finite-intensity Poisson random measure `N` upgrades to almost-everywhere
equality of measures. Neither measurability of `M` nor finite total intensity is required. -/
theorem IsPoissonRandomMeasure.ae_eq_of_forall_ae_eq [MeasurableSpace.CountablyGenerated X]
    [SigmaFinite Λ] (h : IsPoissonRandomMeasure P N Λ) {M : Ω → Measure X}
    (heq : ∀ A, MeasurableSet A → ∀ᵐ ω ∂P, M ω A = N ω A) : M =ᵐ[P] N :=
  (Measure.ae_eq_of_forall_ae_eq_of_cover (measurableSet_spanningSets Λ) (iUnion_spanningSets Λ)
    h.ae_ne_top_spanningSets fun A hA ↦ (heq A hA).mono fun _ h ↦ h.symm).symm

/-- On a Lindelöf space, a Poisson random measure with locally finite intensity has almost surely
locally finite realizations. The assertion holds simultaneously at every location; open sets need
not be measurable. -/
theorem IsPoissonRandomMeasure.ae_isLocallyFiniteMeasure [TopologicalSpace X] [LindelofSpace X]
    [IsLocallyFiniteMeasure Λ] (h : IsPoissonRandomMeasure P N Λ) :
    ∀ᵐ ω ∂P, IsLocallyFiniteMeasure (N ω) := by
  set V := Λ.finiteSpanningSetsInOpen
  have hfinite : ∀ᵐ ω ∂P, ∀ n, N ω (toMeasurable Λ (V.set n)) < ∞ :=
    ae_all_iff.2 fun n ↦ h.ae_lt_top (measurableSet_toMeasurable Λ _)
      ((measure_toMeasurable _).trans_lt (V.finite n))
  filter_upwards [hfinite] with ω hω
  refine ⟨fun y ↦ ?_⟩
  obtain ⟨n, hn⟩ := mem_iUnion.1 (V.spanning.ge (mem_univ y))
  exact ⟨_, Filter.mem_of_superset ((V.set_mem n).mem_nhds hn) (subset_toMeasurable Λ _), hω n⟩

section Atoms

variable [TopologicalSpace X] [OpensMeasurableSpace X] [T2Space X] [WeaklyLocallyCompactSpace X]
  [SigmaCompactSpace X] [MeasurableSpace.CountablyGenerated X] [IsFiniteMeasureOnCompacts Λ]

/-- If the intensity is finite on compact sets, the atoms of almost every realization of a Poisson
random measure on a countably generated, locally compact, sigma-compact Hausdorff space form a
closed set. -/
theorem IsPoissonRandomMeasure.ae_isClosed_positiveSingletons (h : IsPoissonRandomMeasure P N Λ) :
    ∀ᵐ ω ∂P, IsClosed (N ω).positiveSingletons := by
  filter_upwards [h.ae_isIntegerValued, h.ae_isLocallyFiniteMeasure] with ω hω _
  exact hω.isClosed_positiveSingletons

/-- If the intensity is finite on compact sets, the atoms of almost every realization of a Poisson
random measure on a countably generated, locally compact, sigma-compact Hausdorff space form a
discrete set. -/
theorem IsPoissonRandomMeasure.ae_isDiscrete_positiveSingletons (h : IsPoissonRandomMeasure P N Λ) :
    ∀ᵐ ω ∂P, IsDiscrete (N ω).positiveSingletons := by
  filter_upwards [h.ae_isIntegerValued, h.ae_isLocallyFiniteMeasure] with ω hω _
  exact hω.isDiscrete_positiveSingletons

end Atoms

end TauCeti.Probability

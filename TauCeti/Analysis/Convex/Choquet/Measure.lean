/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.MeasureTheory.VectorMeasure.Operations
public import TauCeti.Analysis.Convex.Choquet.Simplex
public import TauCeti.Dynamics.Ergodic.InvariantProbabilities
import TauCeti.Dynamics.Ergodic.InvariantProbabilities.Extreme
import TauCeti.Dynamics.Ergodic.MeasurePreserving.Lattice
import TauCeti.MeasureTheory.Measure.ZeroOne
import TauCeti.MeasureTheory.VectorMeasure.Convex

/-!
# Simplices of probability measures

Let `X` be a measurable space and `T : X → X`. The invariant probability measures of `T`
(`TauCeti.invariantProbabilities T`), seen as elements of the real vector space of signed measures,
form a convex set. This file shows that it is a Choquet simplex, and that its extreme points are the
ergodic measures. For `T = id` this says that all probability measures form a Choquet simplex. Its
extreme points are the zero-one measures, which are the Dirac measures if `X` is countably
separated, for instance if `X` is a separable metrizable space with its Borel sets.

The cone over the set of invariant probability measures is the cone of finite invariant measures,
and its order is the setwise order of measures. The least upper bound of two finite invariant
measures is their supremum as measures.

`TauCeti.IsChoquetSimplex` is an algebraic notion, so no topology on `X` or on the space of measures
appears here.

## Main results

* `TauCeti.convex_invariantProbabilities`: the invariant probability measures are a convex set of
  signed measures.
* `TauCeti.mem_coneOver_invariantProbabilities_iff`: the cone over this set, if it is nonempty,
  consists of the finite invariant measures, paired with their masses.
* `TauCeti.isChoquetSimplex_invariantProbabilities`: the invariant probability measures form a
  Choquet simplex.
* `TauCeti.extremePoints_invariantProbabilities`: its extreme points are the ergodic measures.
* `TauCeti.isChoquetSimplex_probabilityMeasure`: all probability measures form a Choquet simplex.
* `TauCeti.extremePoints_probabilityMeasure`: its extreme points are the zero-one measures.
* `TauCeti.extremePoints_probabilityMeasure_eq_range_dirac`: on a countably separated space, these
  are the Dirac measures.

## References

* B. Simon, *Convexity: An Analytic Viewpoint*, Cambridge Tracts in Mathematics 187, Cambridge
  University Press, 2011, Chapter 11.
* R. R. Phelps, *Lectures on Choquet's Theorem*, second edition, Lecture Notes in Mathematics 1757,
  Springer, 2001, Section 10.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace TauCeti

variable {X : Type*} [MeasurableSpace X] {T : X → X}

/-- The invariant probability measures of a map form a convex set of signed measures. -/
theorem convex_invariantProbabilities (T : X → X) :
    Convex ℝ ((fun ν : ProbabilityMeasure X ↦ (ν : Measure X).toSignedMeasure) ''
      invariantProbabilities T) := by
  rw [ProbabilityMeasure.convex_image_toSignedMeasure_iff, toMeasure_image_invariantProbabilities]
  exact convex_setOf_measurePreserving

/-- If `T` has an invariant probability measure, then the cone over the set of its invariant
probability measures consists of the finite invariant measures of `T`, each paired with its mass. -/
theorem mem_coneOver_invariantProbabilities_iff (hT : (invariantProbabilities T).Nonempty)
    {p : SignedMeasure X × ℝ} :
    p ∈ coneOver ((fun ν : ProbabilityMeasure X ↦ (ν : Measure X).toSignedMeasure) ''
        invariantProbabilities T) ↔
      ∃ μ : FiniteMeasure X, MeasurePreserving T (μ : Measure X) μ ∧
        ((μ : Measure X).toSignedMeasure, (μ.mass : ℝ)) = p := by
  rw [mem_coneOver_iff]
  constructor
  · rintro ⟨t, ht, _, ⟨ν, hν, rfl⟩, rfl⟩
    lift t to ℝ≥0 using ht
    refine ⟨t • ν.toFiniteMeasure, (mem_invariantProbabilities.1 hν).smul_measure t, ?_⟩
    exact Prod.ext (Measure.toSignedMeasure_smul (ν : Measure X) t) (by simp [FiniteMeasure.mass])
  · rintro ⟨μ, hμ, rfl⟩
    rcases eq_or_ne μ 0 with rfl | hμ₀
    · obtain ⟨ν, hν⟩ := hT
      exact ⟨0, le_rfl, _, mem_image_of_mem _ hν, by simp⟩
    have : Nonempty X := hT.elim fun ν _ ↦ ν.nonempty
    refine ⟨μ.mass, μ.mass.coe_nonneg, _, mem_image_of_mem _ (x := μ.normalize) ?_, ?_⟩
    · rw [mem_invariantProbabilities, μ.toMeasure_normalize_eq_of_ne_zero hμ₀]
      exact hμ.smul_measure _
    · refine Prod.ext ?_ rfl
      rw [← NNReal.smul_def, ← Measure.toSignedMeasure_smul]
      exact Measure.toSignedMeasure_congr
        (congrArg FiniteMeasure.toMeasure μ.self_eq_mass_smul_normalize)

/-- For finite invariant measures `μ` and `ν`, the order of the cone over the set of invariant
probability measures is the setwise order of measures. -/
private theorem sub_mem_coneOver_iff (hT : (invariantProbabilities T).Nonempty)
    {μ ν : FiniteMeasure X} (hμ : MeasurePreserving T (μ : Measure X) μ)
    (hν : MeasurePreserving T (ν : Measure X) ν) :
    ((ν : Measure X).toSignedMeasure, (ν.mass : ℝ)) -
        ((μ : Measure X).toSignedMeasure, (μ.mass : ℝ)) ∈
      coneOver ((fun ν : ProbabilityMeasure X ↦ (ν : Measure X).toSignedMeasure) ''
        invariantProbabilities T) ↔ (μ : Measure X) ≤ ν := by
  rw [mem_coneOver_invariantProbabilities_iff hT]
  -- Pairing a finite measure with its mass is additive.
  have hadd (ρ : FiniteMeasure X) : (((ρ + μ : FiniteMeasure X) : Measure X).toSignedMeasure,
      ((ρ + μ).mass : ℝ)) = ((ρ : Measure X).toSignedMeasure, (ρ.mass : ℝ)) +
        ((μ : Measure X).toSignedMeasure, (μ.mass : ℝ)) :=
    Prod.ext (Measure.toSignedMeasure_add (ρ : Measure X) μ) (by simp [FiniteMeasure.mass])
  constructor
  · rintro ⟨ρ, -, h⟩
    rw [eq_sub_iff_add_eq, ← hadd] at h
    have h : ((ρ + μ : FiniteMeasure X) : Measure X) = ν :=
      Measure.toSignedMeasure_eq_toSignedMeasure_iff.1 (congrArg Prod.fst h)
    rw [← h, FiniteMeasure.toMeasure_add]
    exact Measure.le_add_left le_rfl
  · intro h
    let ρ : FiniteMeasure X := ⟨(ν : Measure X) - μ, inferInstance⟩
    have hρ : ρ + μ = ν := FiniteMeasure.toMeasure_injective (Measure.sub_add_cancel_of_le h)
    refine ⟨ρ, hν.sub_measure hμ (by rw [sup_eq_left.2 h]; exact measure_ne_top _ _), ?_⟩
    rw [eq_sub_iff_add_eq, ← hadd, hρ]

/-- **The invariant probability measures form a Choquet simplex.** This holds for every map `T` of a
measurable space, as a set of signed measures; the set is empty if `T` has no invariant probability
measure. -/
theorem isChoquetSimplex_invariantProbabilities (T : X → X) :
    IsChoquetSimplex ((fun ν : ProbabilityMeasure X ↦ (ν : Measure X).toSignedMeasure) ''
      invariantProbabilities T) := by
  rcases (invariantProbabilities T).eq_empty_or_nonempty with hT | hT
  · simp [hT]
  have hcone {p} := mem_coneOver_invariantProbabilities_iff hT (p := p)
  refine isChoquetSimplex_iff.2 fun a ha b hb ↦ ?_
  obtain ⟨μ, hμ, rfl⟩ := hcone.1 ha
  obtain ⟨ν, hν, rfl⟩ := hcone.1 hb
  -- The least upper bound is the supremum of the two measures.
  have hfin : IsFiniteMeasure ((μ : Measure X) ⊔ ν) :=
    isFiniteMeasure_of_le ((μ : Measure X) + ν)
      (sup_le (Measure.le_add_right le_rfl) (Measure.le_add_left le_rfl))
  let σ : FiniteMeasure X := ⟨(μ : Measure X) ⊔ ν, hfin⟩
  have hσ : MeasurePreserving T (σ : Measure X) σ := hμ.sup_measure hν (measure_ne_top _ _)
  refine ⟨_, hcone.2 ⟨σ, hσ, rfl⟩, (sub_mem_coneOver_iff hT hμ hσ).2 le_sup_left,
    (sub_mem_coneOver_iff hT hν hσ).2 le_sup_right, fun d hd hμd hνd ↦ ?_⟩
  obtain ⟨ρ, hρ, rfl⟩ := hcone.1 hd
  exact (sub_mem_coneOver_iff hT hσ hρ).2
    (sup_le ((sub_mem_coneOver_iff hT hμ hρ).1 hμd) ((sub_mem_coneOver_iff hT hν hρ).1 hνd))

/-- The extreme points of the set of invariant probability measures of `T`, as a set of signed
measures, are the ergodic probability measures. -/
theorem extremePoints_invariantProbabilities (T : X → X) :
    extremePoints ℝ ((fun ν : ProbabilityMeasure X ↦ (ν : Measure X).toSignedMeasure) ''
        invariantProbabilities T) =
      (fun ν : ProbabilityMeasure X ↦ (ν : Measure X).toSignedMeasure) ''
        {ν | Ergodic T (ν : Measure X)} := by
  simp only [ProbabilityMeasure.extremePoints_image_toSignedMeasure,
    ergodic_iff_mem_extremePoints_invariantProbabilities]

/-- **The probability measures on a measurable space form a Choquet simplex**, as a set of signed
measures. -/
theorem isChoquetSimplex_probabilityMeasure (X : Type*) [MeasurableSpace X] :
    IsChoquetSimplex
      (range fun ν : ProbabilityMeasure X ↦ (ν : Measure X).toSignedMeasure) := by
  simpa using isChoquetSimplex_invariantProbabilities (id : X → X)

/-- The extreme points of the set of probability measures on a measurable space, as a set of signed
measures, are the zero-one measures. -/
theorem extremePoints_probabilityMeasure (X : Type*) [MeasurableSpace X] :
    extremePoints ℝ (range fun ν : ProbabilityMeasure X ↦ (ν : Measure X).toSignedMeasure) =
      (fun ν : ProbabilityMeasure X ↦ (ν : Measure X).toSignedMeasure) ''
        {ν | IsZeroOneMeasure (ν : Measure X)} := by
  simpa [ergodic_id_iff_isZeroOneMeasure] using
    extremePoints_invariantProbabilities (id : X → X)

/-- On a countably separated measurable space, for instance a separable metrizable space with its
Borel sets, the extreme points of the set of probability measures, as a set of signed measures, are
the Dirac measures. -/
theorem extremePoints_probabilityMeasure_eq_range_dirac (X : Type*) [MeasurableSpace X]
    [MeasurableSpace.CountablySeparated X] :
    extremePoints ℝ (range fun ν : ProbabilityMeasure X ↦ (ν : Measure X).toSignedMeasure) =
      range fun x : X ↦ (Measure.dirac x).toSignedMeasure := by
  rw [extremePoints_probabilityMeasure]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨ν, hν, rfl⟩
    have : IsZeroOneMeasure (ν : Measure X) := hν
    obtain ⟨x, hx⟩ :=
      MeasureTheory.IsZeroOneMeasure.exists_eq_dirac_of_countablySeparated (π := (ν : Measure X))
    exact ⟨x, Measure.toSignedMeasure_congr hx.symm⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨⟨Measure.dirac x, inferInstance⟩, Measure.dirac.isZeroOneMeasure, rfl⟩

end TauCeti

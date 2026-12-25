/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.MeasureTheory.Measure.Prokhorov
import TauCeti.Examples.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.TotallyBounded
import TauCeti.MeasureTheory.Measure.Tight.Basic
import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.Compactness
import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.Continuity
import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.TotallyBounded

/-!
# Compactness, completeness and tightness for compact metric probability spaces

On one compact carrier every sequence of probability measures has a convergent subsequence for the
Gromov–Hausdorff–Prokhorov distance, with a limit on the same carrier. On two points at distance
one, measures of full support converge to a point mass, so the class of spaces whose measure
has full support is not complete for this distance.

In the space of classes, those with a given carrier form a compact set. For laws on this space,
tightness depends on the carriers only: the Dirac masses at all classes with one carrier are tight,
and those at the spaces of `n + 1` points at mutual distances `1` are not. Laws whose carriers have
tight laws have compact closure for weak convergence.
-/

open Filter GromovHausdorff MeasureTheory Set TauCeti
open scoped ENNReal Topology

-- All probability measures on one compact carrier.
example {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : ℕ → ProbabilityMeasure X) :
    ∃ (ν : ProbabilityMeasure X) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun n ↦ ghpEDist (μ (φ n) : Measure X) (ν : Measure X)) atTop (𝓝 0) :=
  have : Nonempty X := (μ 0).nonempty
  exists_subseq_tendsto_ghpEDist_of_tendsto_ghDist (fun n ↦ (μ n : Measure X)) (by simp [ghDist])

-- On `{0, 1}`, the measures `(1 - 1 / (n + 2)) δ₀ + 1 / (n + 2) δ₁` have full support. They
-- converge to `δ₀`, so they form a Cauchy sequence, but no limit, on any compact Borel carrier, has
-- full support.
example :
    let o : ({0, 1} : Set ℝ) := ⟨0, by simp⟩
    let i : ({0, 1} : Set ℝ) := ⟨1, by simp⟩
    let μ (n : ℕ) : Measure ({0, 1} : Set ℝ) :=
      (1 - (n + 2 : ℝ≥0∞)⁻¹) • Measure.dirac o + (n + 2 : ℝ≥0∞)⁻¹ • Measure.dirac i
    (∀ n, IsProbabilityMeasure (μ n) ∧ (μ n).support = univ) ∧
      Tendsto (fun n ↦ ghpEDist (μ n) (Measure.dirac o)) atTop (𝓝 0) ∧
      ∀ (Y : Type) [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
        (ν : Measure Y), Tendsto (fun n ↦ ghpEDist (μ n) ν) atTop (𝓝 0) → ν.support ≠ univ := by
  intro o i μ
  have hio : o ≠ i := fun h ↦ zero_ne_one (congrArg Subtype.val h)
  have ht (n : ℕ) : (n + 2 : ℝ≥0∞)⁻¹ < 1 := by
    rw [ENNReal.inv_lt_one]
    exact_mod_cast (by lia : 1 < n + 2)
  have hμ (n : ℕ) : IsProbabilityMeasure (μ n) := ⟨by simp [μ, tsub_add_cancel_of_le (ht n).le]⟩
  have hlim : Tendsto (fun n ↦ ghpEDist (μ n) (Measure.dirac o)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ (n + 2 : ℝ≥0∞)⁻¹) atTop (𝓝 0) := by
      exact_mod_cast ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 2)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hinv (fun _ ↦ zero_le)
      fun n ↦ (ghpEDist_le_levyProkhorovEDist _ _).trans
        (Measure.levyProkhorovEDist_smul_add_smul_le prob_le_one prob_le_one
          (tsub_add_cancel_of_le (ht n).le))
  refine ⟨fun n ↦ ⟨hμ n, eq_univ_of_forall fun x ↦ ?_⟩, hlim, fun Y _ _ _ _ ν hν hsupp ↦ ?_⟩
  · rw [Measure.mem_support_iff_measure_singleton_pos (isOpen_discrete _)]
    obtain rfl | rfl : x = o ∨ x = i := x.property.imp Subtype.ext Subtype.ext
    · simp [μ, hio.symm, ht n]
    · simp [μ, hio]
  · -- Limits are unique up to measured isometry, which preserves the support.
    obtain ⟨e, -, he⟩ := (hlim.areMeasuredIsometric hν).exists_image_support
    have hi : i ∈ (Measure.dirac o).support := by
      rw [← e.injective.mem_set_image, he, hsupp]
      exact mem_univ _
    rw [Measure.mem_support_iff_measure_singleton_pos (isOpen_discrete _)] at hi
    simp [hio] at hi

section Classes

variable {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]

-- The classes with carrier isometric to `X` form a compact set.
example : IsCompact {p : GHPSpace | p.toGHSpace = toGHSpace X} :=
  (isCompact_singleton (x := toGHSpace X)).preimage_toGHSpace

-- The Dirac masses at the classes of all probability measures on `X` are tight: the images of all
-- of them on the Gromov–Hausdorff space are one Dirac mass.
example [MeasurableSpace X] [BorelSpace X] :
    IsTightMeasureSet (range fun μ : ProbabilityMeasure X ↦ Measure.dirac (toGHPSpace X μ)) := by
  borelize GHSpace
  rw [GHPSpace.isTightMeasureSet_iff, ← range_comp]
  refine (isTightMeasureSet_singleton (μ := Measure.dirac (toGHSpace X))).subset ?_
  rintro _ ⟨μ, rfl⟩
  simp [Measure.map_dirac' GHPSpace.continuous_toGHSpace.measurable]

-- The Dirac masses at the spaces of `n + 1` points at mutual distances `1` are not tight, whatever
-- the probability measures: the classes are at mutual distances at least `1 / 2`.
open Examples.GromovHausdorffProkhorov in
example (μ : ∀ n, ProbabilityMeasure (Vertices (n + 1))) :
    ¬ IsTightMeasureSet (range fun n ↦ Measure.dirac (toGHPSpace (Vertices (n + 1)) (μ n))) := by
  have : Std.Symm fun m n ↦ (1 / 2 : ℝ) ≤
      dist (toGHPSpace (Vertices (m + 1)) (μ m)) (toGHPSpace (Vertices (n + 1)) (μ n)) :=
    ⟨fun m n h ↦ h.trans_eq (dist_comm _ _)⟩
  refine not_isTightMeasureSet_range_dirac_of_pairwise_le_dist one_half_pos
    (pairwise_iff_lt.2 fun m n hmn ↦ ?_)
  by_contra! h
  have hlt : ghpEDist (μ n : Measure (Vertices (n + 1))) (μ m : Measure (Vertices (m + 1))) <
      1 / 2 := by
    rw [dist_comm, ← edist_lt_ofReal, ProbabilityMeasure.edist_toGHPSpace] at h
    simpa using h
  have hle := (Pairwise.finite_and_natCard_le_of_ghpEDist_lt
    (fun x y hne ↦ by simp [edist_dist, pairwise_dist_vertices hne]) hlt).2
  rw [natCard_vertices, natCard_vertices] at hle
  lia

-- If the laws of the carriers of random compact metric probability spaces are tight, then the laws
-- of these spaces have compact closure for weak convergence.
example {_ : MeasurableSpace GHSpace} [BorelSpace GHSpace] {ι : Type*}
    {P : ι → ProbabilityMeasure GHPSpace}
    (h : IsTightMeasureSet (range fun i ↦ (P i : Measure GHPSpace).map GHPSpace.toGHSpace)) :
    IsCompact (closure (range P)) := by
  refine isCompact_closure_of_isTightMeasureSet (GHPSpace.isTightMeasureSet_iff.2 (h.subset ?_))
  rintro _ ⟨_, ⟨_, ⟨i, rfl⟩, rfl⟩, rfl⟩
  exact mem_range_self i

end Classes

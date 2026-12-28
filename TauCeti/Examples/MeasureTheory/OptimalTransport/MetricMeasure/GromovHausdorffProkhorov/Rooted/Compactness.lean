/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.TotallyBounded
public import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.Rooted.Compactness
import Mathlib.MeasureTheory.Measure.Prokhorov
import TauCeti.MeasureTheory.Measure.Tight.Basic

/-!
# Examples: limits of roots, and tight laws of rooted spaces

Checks of the comparison between the rooted and the unrooted Gromov–Hausdorff–Prokhorov distances:
the factor `2` lost when a root is chosen in the second space is attained, and roots may converge
only along a subsequence. The rooted probability spaces with one compact carrier are sequentially
compact, and spaces of more and more points at mutual distances `1` have no convergent subsequence,
whatever their roots.

In the space of rooted classes, those with one unrooted class form a compact set. The compactness
criterion applies to any set of rooted classes, and its covering hypothesis is needed.

For laws on this space, tightness depends on the carriers only: the Dirac masses at all rooted
classes with one carrier are tight, and those at the spaces of `n + 1` points at mutual distances
`1` are not, whatever the roots and the measures. Laws whose carriers have tight laws have compact
closure for weak convergence.
-/

public section

open MeasureTheory Filter Set TauCeti TauCeti.Examples.GromovHausdorffProkhorov
open scoped ENNReal Topology unitInterval

/-- The factor `2` is attained: the interval `[-1, 1]` with its mass at `0` is at distance `1` from
a point, and at rooted distance `2` when its root is the end `1`. -/
example :
    let o : Icc (-1 : ℝ) 1 := ⟨0, by simp⟩
    let e : Icc (-1 : ℝ) 1 := ⟨1, by simp⟩
    ghpEDist (Measure.dirac o) (Measure.dirac ()) = 1 ∧
      ⨅ y₀, rootedGHPEDist (Measure.dirac o) (Measure.dirac ()) e y₀ = 2 := by
  intro o e
  have h1 : ghpEDist (Measure.dirac o) (Measure.dirac ()) ≤ 1 := by
    have h := (ghpEDist_le_rootedGHPEDist _ _ _ _).trans
      (rootedGHPEDist_dirac_dirac_le o ())
    refine h.trans (max_le (iSup_le fun z ↦ ?_) (by simp))
    rw [Subtype.edist_eq, edist_dist, Real.dist_eq, ENNReal.ofReal_le_one]
    simpa [o] using abs_le.2 z.property
  have h2 : 2 ≤ ⨅ y₀, rootedGHPEDist (Measure.dirac o) (Measure.dirac ()) e y₀ := by
    refine le_iInf fun y₀ ↦ ?_
    have h := iSup_edist_le_iSup_edist_add_rootedGHPEDist (Measure.dirac ()) (Measure.dirac o) y₀ e
    rw [rootedGHPEDist_comm] at h
    refine le_trans (le_iSup_of_le ⟨-1, by simp⟩ ?_) (h.trans_eq (by simp))
    rw [Subtype.edist_eq, edist_dist, Real.dist_eq]
    norm_num [e]
  have h3 := (Measure.dirac o).iInf_rootedGHPEDist_le_two_mul_ghpEDist (Measure.dirac ()) e
  refine ⟨h1.antisymm ?_, (h3.trans (by simpa using mul_le_mul_right h1 2)).antisymm h2⟩
  simpa using (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).1
    ((mul_one (2 : ℝ≥0∞)).trans_le (h2.trans h3))

/-- Passing to a subsequence is needed: when the root of `[0, 1]` alternates between `0` and the
midpoint, the unrooted spaces are constant, but the rooted ones have no limit, compact or not. This
holds for every measure on `[0, 1]`. -/
example (μ : Measure I) {Y : Type*} [PseudoEMetricSpace Y] [MeasurableSpace Y] (ν : Measure Y)
    (y : Y) :
    ¬ Tendsto (fun n : ℕ ↦ rootedGHPEDist μ ν (if Even n then 0 else unitInterval.half) y)
      atTop (𝓝 0) := by
  intro h
  -- The rooted distance to `(Y, y, ν)` would vanish for both roots, hence preserve the radius.
  have h0 : rootedGHPEDist μ ν 0 y = 0 := by
    have h' := h.comp (strictMono_mul_left_of_pos two_pos).tendsto_atTop
    simpa [Function.comp_def] using h'
  have h1 : rootedGHPEDist μ ν unitInterval.half y = 0 := by
    have h' := h.comp ((strictMono_mul_left_of_pos two_pos).add_const 1).tendsto_atTop
    simpa [Function.comp_def, Nat.even_add_one] using h'
  have hle : ⨆ x, edist (0 : I) x ≤ ⨆ x, edist unitInterval.half x :=
    calc ⨆ x, edist (0 : I) x ≤ ⨆ z, edist y z := by
          simpa [rootedGHPEDist_comm ν μ, h0] using
            iSup_edist_le_iSup_edist_add_rootedGHPEDist ν μ y 0
      _ ≤ ⨆ x, edist unitInterval.half x := by
          simpa [h1] using iSup_edist_le_iSup_edist_add_rootedGHPEDist μ ν unitInterval.half y
  have hhalf : ⨆ x, edist unitInterval.half x ≤ ENNReal.ofReal 2⁻¹ := iSup_le fun x ↦ by
    rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal
      (by simpa [Subtype.dist_eq] using
        Metric.mem_closedBall'.1 (unitInterval.eq_closedBall.subset x.property))
  have hone : (1 : ℝ≥0∞) ≤ ENNReal.ofReal 2⁻¹ := by
    simpa [edist_dist, Subtype.dist_eq] using (le_iSup _ (1 : I)).trans (hle.trans hhalf)
  norm_num at hone

/-- On one compact carrier, any sequence of roots and probability measures has a subsequence along
which the rooted spaces converge to a rooted space on the same carrier. -/
example {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (x : ℕ → X) (μ : ℕ → ProbabilityMeasure X) :
    ∃ (y : X) (ν : ProbabilityMeasure X) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun n ↦ rootedGHPEDist (μ (φ n) : Measure X) (ν : Measure X) (x (φ n)) y)
        atTop (𝓝 0) := by
  obtain ⟨ν, φ, hφ, hν⟩ := CompactSpace.tendsto_subseq μ
  have hLP := tendsto_iff_edist_tendsto_0.1
    ((LevyProkhorov.continuous_ofMeasure_probabilityMeasure.tendsto ν).comp hν)
  simp only [Function.comp_apply, LevyProkhorov.edist_probabilityMeasure_def] at hLP
  have h : Tendsto (fun n ↦ ghpEDist (μ (φ n) : Measure X) (ν : Measure X)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hLP (fun _ ↦ zero_le)
      fun _ ↦ ghpEDist_le_levyProkhorovEDist _ _
  obtain ⟨y, ψ, hψ, hy⟩ := h.exists_subseq_tendsto_rootedGHPEDist (x ∘ φ)
  exact ⟨y, ν, φ ∘ ψ, hφ.comp hψ, hy⟩

/-- For the rooted distance, the spaces of `n + 1` points at mutual distances `1` have no
subsequence converging to a measured space, whatever their roots and measures. The open sets of the
limit need not be measurable, as only the Hausdorff distances of the carriers are used. -/
theorem TauCeti.Examples.GromovHausdorffProkhorov.not_tendsto_rootedGHPEDist_vertices
    (x : ∀ n, Vertices (n + 1)) (μ : ∀ n, Measure (Vertices (n + 1))) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) {Y : Type*} [PseudoEMetricSpace Y] [MeasurableSpace Y] (ν : Measure Y)
    (y : Y) : ¬ Tendsto (fun n ↦ rootedGHPEDist (μ (φ n)) ν (x (φ n)) y) atTop (𝓝 0) := by
  intro h
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h.eventually_lt_const (u := 1 / 2 / 2) (by simp))
  -- Glue couplings of two consecutive spaces with `Y`, and compare the carriers with zero measures.
  obtain ⟨f, hf, hfN⟩ := rootedGHPEDist_lt_iff.1 (hN _ N.le_succ)
  obtain ⟨g, hg, hgN⟩ := rootedGHPEDist_lt_iff.1
    ((rootedGHPEDist_comm _ _ _ _).trans_lt (hN _ le_rfl))
  rw [ghpCost_def] at hfN hgN
  have hlt : ghpEDist (0 : Measure (Vertices (φ (N + 1) + 1)))
      (0 : Measure (Vertices (φ N + 1))) < 1 / 2 := by
    let := (hf.comp hg).pseudoEMetricSpace
    refine (ghpEDist_le_ghpCost (hf.comp hg) _ _).trans_lt ?_
    rw [ghpCost_def, Measure.map_zero, Measure.map_zero, levyProkhorovEDist_self, add_zero]
    refine (hf.hausdorffEDist_comp_le hg).trans_lt ?_
    exact (ENNReal.add_lt_add ((le_self_add.trans le_add_self).trans_lt hfN)
      ((le_self_add.trans le_add_self).trans_lt hgN)).trans_eq (ENNReal.add_halves _)
  exact (half_le_ghpEDist_vertices (Nat.succ_lt_succ (hφ N.lt_succ_self)) _ _).not_gt hlt

section Classes

/-- No subsequence of the rooted classes of `n + 1` points at mutual distances `1` converges,
whatever the roots and the probability measures. -/
theorem TauCeti.Examples.GromovHausdorffProkhorov.not_tendsto_toRootedGHPSpace_vertices
    (x : ∀ n, Vertices (n + 1)) (μ : ∀ n, ProbabilityMeasure (Vertices (n + 1))) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) (p : RootedGHPSpace) :
    ¬ Tendsto (fun n ↦ toRootedGHPSpace (Vertices (φ n + 1)) (x (φ n)) (μ (φ n))) atTop (𝓝 p) :=
  fun hlim ↦ not_tendsto_rootedGHPEDist_vertices x (fun n ↦ (μ n : Measure (Vertices (n + 1)))) hφ
    (p.measure : Measure p.Rep) p.root <| by
      simpa only [← edist_toRootedGHPSpace, RootedGHPSpace.toRootedGHPSpace_rep] using
        tendsto_iff_edist_tendsto_0.1 hlim

/-- The rooted classes that give one unrooted class form a compact set. -/
example (q : GHPSpace) : IsCompact {p : RootedGHPSpace | p.forgetRoot = q} :=
  isCompact_singleton.preimage_forgetRoot

/-- The compactness criterion for a set `t` of rooted classes, with the bounds on the chosen spaces
of the classes. -/
example {t : Set RootedGHPSpace} {D : ℝ} {r : ℕ → ℝ} {N : ℕ → ℕ} (hr : Tendsto r atTop (𝓝 0))
    (hdiam : ∀ p ∈ t, Metric.diam (univ : Set p.Rep) ≤ D)
    (hcover : ∀ p ∈ t, ∀ n, ∃ C : Finset p.Rep,
      C.card ≤ N n ∧ univ ⊆ ⋃ z ∈ C, Metric.ball z (r n)) :
    IsCompact (closure t) := by
  simpa using isCompact_closure_range_toRootedGHPSpace_of_uniform_finite_cover
    (fun p : t ↦ p.val.root) (fun p ↦ p.val.measure) hr (fun p ↦ hdiam p p.property)
    fun p ↦ hcover p p.property

/-- The closure of the set of rooted classes of `n + 1` points at mutual distances `1`, for all `n`,
is not compact, whatever the roots and the probability measures. -/
theorem TauCeti.Examples.GromovHausdorffProkhorov.not_isCompact_closure_toRootedGHPSpace_vertices
    (x : ∀ n, Vertices (n + 1)) (μ : ∀ n, ProbabilityMeasure (Vertices (n + 1))) :
    ¬ IsCompact (closure (range fun n ↦ toRootedGHPSpace (Vertices (n + 1)) (x n) (μ n))) := by
  intro h
  obtain ⟨p, -, φ, hφ, hlim⟩ := h.tendsto_subseq fun n ↦ subset_closure (mem_range_self n)
  exact not_tendsto_toRootedGHPSpace_vertices x μ hφ p hlim

/-- The covering hypothesis is needed: the rooted classes of `n + 1` points at mutual distances `1`
have diameters at most `1`, but their closure is not compact, whatever the roots and the
probability measures. -/
example (x : ∀ n, Vertices (n + 1)) (μ : ∀ n, ProbabilityMeasure (Vertices (n + 1))) :
    (∀ n, Metric.diam (univ : Set (Vertices (n + 1))) ≤ 1) ∧
      ¬ IsCompact (closure (range fun n ↦ toRootedGHPSpace (Vertices (n + 1)) (x n) (μ n))) := by
  refine ⟨fun n ↦ Metric.diam_le_of_forall_dist_le zero_le_one fun u _ v _ ↦ ?_,
    not_isCompact_closure_toRootedGHPSpace_vertices x μ⟩
  obtain rfl | hne := eq_or_ne u v
  · simp
  · exact (pairwise_dist_vertices hne).le

/-- The Dirac masses at the classes of `X`, with all roots and all probability measures, are tight:
the images of all of them on the Gromov–Hausdorff space are one Dirac mass. If `X` is empty, there
are none. -/
example {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] :
    IsTightMeasureSet
      (range fun z : X × ProbabilityMeasure X ↦ Measure.dirac (toRootedGHPSpace X z.1 z.2)) := by
  borelize GromovHausdorff.GHSpace
  rw [RootedGHPSpace.isTightMeasureSet_iff, ← range_comp]
  obtain _ | _ := isEmpty_or_nonempty X
  · rw [range_eq_empty]
    exact (isTightMeasureSet_singleton (μ := 0)).subset (empty_subset _)
  refine (isTightMeasureSet_singleton (μ := Measure.dirac (GromovHausdorff.toGHSpace X))).subset ?_
  rintro _ ⟨z, rfl⟩
  simp [Measure.map_dirac' RootedGHPSpace.isProperMap_toGHSpace_forgetRoot.continuous.measurable]

/-- The Dirac masses at the spaces of `n + 1` points at mutual distances `1` are not tight, whatever
the roots and the probability measures: the classes do not lie in a compact set. -/
example (x : ∀ n, Vertices (n + 1)) (μ : ∀ n, ProbabilityMeasure (Vertices (n + 1))) :
    ¬ IsTightMeasureSet
      (range fun n ↦ Measure.dirac (toRootedGHPSpace (Vertices (n + 1)) (x n) (μ n))) := by
  intro h
  obtain ⟨K, hK, hxK⟩ := h.exists_isCompact_forall_mem_of_dirac
  exact not_isCompact_closure_toRootedGHPSpace_vertices x μ
    (hK.closure_of_subset (range_subset_iff.2 hxK))

/-- If the laws of the carriers of random rooted compact metric probability spaces are tight, then
the laws of these rooted spaces have compact closure for weak convergence. -/
example {_ : MeasurableSpace GromovHausdorff.GHSpace} [BorelSpace GromovHausdorff.GHSpace]
    {ι : Type*} {P : ι → ProbabilityMeasure RootedGHPSpace}
    (h : IsTightMeasureSet
      (range fun i ↦ (P i : Measure RootedGHPSpace).map fun p ↦ p.forgetRoot.toGHSpace)) :
    IsCompact (closure (range P)) := by
  refine isCompact_closure_of_isTightMeasureSet
    (RootedGHPSpace.isTightMeasureSet_iff.2 (h.subset ?_))
  rintro _ ⟨_, ⟨_, ⟨i, rfl⟩, rfl⟩, rfl⟩
  exact mem_range_self i

end Classes

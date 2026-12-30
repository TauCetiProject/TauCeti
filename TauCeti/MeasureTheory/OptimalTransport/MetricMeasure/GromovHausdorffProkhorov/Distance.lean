/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.Realization
public import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.MeasuredIsometric
import TauCeti.MeasureTheory.Constructions.BorelSpace.Basic
import TauCeti.MeasureTheory.MeasurableSpace.Selection.MetricCoupling
import TauCeti.MeasureTheory.Measure.LevyProkhorovMetric
import TauCeti.Topology.MetricSpace.GromovHausdorff.MetricCoupling.Distance

/-!
# The Gromov–Hausdorff–Prokhorov distance

The **Gromov–Hausdorff–Prokhorov distance** between a measure `μ` on `X` and a measure `ν` on `Y`
is the infimum, over the metric couplings `f` of `X` and `Y` (`TauCeti.IsMetricCoupling`), of the
cost `TauCeti.ghpCost hf μ ν`: the Hausdorff edistance between the two whole carriers plus the
Lévy–Prokhorov edistance between the two measures, in the disjoint union `X ⊕ Y` glued by `f`
(Abraham–Delmas–Hoscheit, (6), p. 4, for rooted spaces, with an extra term for the distance of the
roots that is dropped here). The infimum is taken in `[0, ∞]`; the real distance is its
`toReal`. Points outside the supports of the measures count, through the Hausdorff term.

* Common isometric embeddings bound the distance: embeddings into any common space whose open
  sets are measurable bound it (`TauCeti.ghpEDist_le_of_isometry`). For compact spaces whose open
  sets are measurable it is moreover approached by embeddings into compact Borel metric common
  spaces in the universe of the two carriers (`TauCeti.exists_isometry_of_ghpEDist_lt`), so it is
  the infimum over such compact common spaces (the rooted form is Abraham–Delmas–Hoscheit, Lemma
  4.1).
* It is symmetric (`TauCeti.ghpEDist_comm`) and satisfies the triangle inequality when the open
  sets of the middle space are measurable (`TauCeti.ghpEDist_triangle`), by gluing two metric
  couplings along the middle space (the rooted form is Abraham–Delmas–Hoscheit, Lemma 4.2).
* On a single space it is at most the Lévy–Prokhorov edistance
  (`TauCeti.ghpEDist_le_levyProkhorovEDist`), so a self-map moving almost every point by at most
  `r` moves a measure by at most `r` (`MeasureTheory.Measure.ghpEDist_map_le_of_edist_le`).
  Between nonempty spaces carrying measures of equal mass it is at most the larger of the two
  diameters (`TauCeti.ghpEDist_le_max_ediam`, `TauCeti.ghpEDist_le_max_diam`), so it is finite when
  both spaces are moreover bounded (`TauCeti.ghpEDist_ne_top`), and it vanishes between one-point
  spaces (`TauCeti.ghpEDist_eq_zero_of_subsingleton`).
* If two nonempty compact metric spaces are at Gromov–Hausdorff distance less than `δ`, and the open
  sets of the first are measurable, one measurable map between them moves every measure on the first
  by at most `2 * δ` (`TauCeti.exists_measurable_forall_ghpEDist_map_le`).
* On a space with measurable singletons, the point mass at `p` and the measure that moves a mass
  `t ≤ 1 / 2` from `p` to a point at distance at least `2 * t` are at distance exactly `t`
  (`TauCeti.ghpEDist_dirac_smul_dirac_add_smul_dirac`).
* Measured-isometric metric spaces are at distance `0`
  (`TauCeti.AreMeasuredIsometric.ghpEDist_eq_zero`). Hence, by the triangle inequality, the distance
  between metric spaces only depends on their measured-isometry classes, when the open sets of the
  spaces that replace them are measurable (`TauCeti.ghpEDist_congr`).

## Main definitions

* `TauCeti.ghpEDist μ ν`: the Gromov–Hausdorff–Prokhorov distance in `[0, ∞]`.
* `TauCeti.ghpDist μ ν`: its real version, `(ghpEDist μ ν).toReal`.

## References

* R. Abraham, J.-F. Delmas and P. Hoscheit, *A note on the Gromov–Hausdorff–Prokhorov distance
  between (locally) compact metric measure spaces*, Electron. J. Probab. 18 (2013), paper
  no. 14; read in arXiv:1202.5464v1: (6), p. 4, for the distance, Lemma 4.1, pp. 6–7, for the
  reduction to metrics on the disjoint union, and Lemma 4.2, pp. 7–8, for the triangle
  inequality.
* G. Miermont, *Tessellations of random maps of arbitrary genus*, Ann. Sci. Éc. Norm. Supér. 42
  (2009), 725–781, §6.2, where the cost takes the maximum of the two terms instead of their sum.
-/

public section

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal

universe u v w

namespace TauCeti

variable {X : Type u} {Y : Type v} {Z : Type w}

section PseudoEMetric

variable [PseudoEMetricSpace X] [MeasurableSpace X] [PseudoEMetricSpace Y] [MeasurableSpace Y]
  [PseudoEMetricSpace Z] [MeasurableSpace Z]

/-- The **Gromov–Hausdorff–Prokhorov distance** of `μ` and `ν`, in `[0, ∞]`: the infimum of the
costs `TauCeti.ghpCost` of all metric couplings of `X` and `Y`, that is, of the Hausdorff
edistance between the two whole carriers plus the Lévy–Prokhorov edistance between the two
measures in the disjoint union glued by the coupling. -/
def ghpEDist (μ : Measure X) (ν : Measure Y) : ℝ≥0∞ :=
  ⨅ (f : X → Y → ℝ≥0∞) (hf : IsMetricCoupling f), ghpCost hf μ ν

/-- The real **Gromov–Hausdorff–Prokhorov distance**, the `toReal` of `TauCeti.ghpEDist`. It is
`0` when the extended distance is infinite. -/
def ghpDist (μ : Measure X) (ν : Measure Y) : ℝ :=
  (ghpEDist μ ν).toReal

/-- The defining formula for `ghpDist`. -/
theorem ghpDist_def (μ : Measure X) (ν : Measure Y) : ghpDist μ ν = (ghpEDist μ ν).toReal :=
  (rfl)

/-- The real distance recovers the extended distance when the latter is finite. -/
theorem ofReal_ghpDist {μ : Measure X} {ν : Measure Y} (h : ghpEDist μ ν ≠ ∞) :
    ENNReal.ofReal (ghpDist μ ν) = ghpEDist μ ν :=
  ENNReal.ofReal_toReal h

/-- Every metric coupling bounds the distance by its cost. -/
theorem ghpEDist_le_ghpCost {f : X → Y → ℝ≥0∞} (hf : IsMetricCoupling f) (μ : Measure X)
    (ν : Measure Y) : ghpEDist μ ν ≤ ghpCost hf μ ν :=
  iInf₂_le f hf

/-- Lower bounds on the distance are lower bounds on the costs of all metric couplings. -/
theorem le_ghpEDist_iff {μ : Measure X} {ν : Measure Y} {r : ℝ≥0∞} :
    r ≤ ghpEDist μ ν ↔ ∀ (f : X → Y → ℝ≥0∞) (hf : IsMetricCoupling f), r ≤ ghpCost hf μ ν :=
  le_iInf₂_iff

/-- The distance is less than `r` exactly when some metric coupling has cost less than `r`. -/
theorem ghpEDist_lt_iff {μ : Measure X} {ν : Measure Y} {r : ℝ≥0∞} :
    ghpEDist μ ν < r ↔ ∃ (f : X → Y → ℝ≥0∞) (hf : IsMetricCoupling f), ghpCost hf μ ν < r := by
  simp only [ghpEDist, iInf_lt_iff]

/-- **Symmetry.** Exchanging the two measures does not change the distance. -/
theorem ghpEDist_comm (μ : Measure X) (ν : Measure Y) : ghpEDist μ ν = ghpEDist ν μ :=
  le_antisymm (le_ghpEDist_iff.2 fun _ hg ↦ (ghpEDist_le_ghpCost hg.swap μ ν).trans_eq
      (ghpCost_swap hg ν μ))
    (le_ghpEDist_iff.2 fun _ hf ↦ (ghpEDist_le_ghpCost hf.swap ν μ).trans_eq
      (ghpCost_swap hf μ ν))

/-- **Symmetry** of the real distance. -/
theorem ghpDist_comm (μ : Measure X) (ν : Measure Y) : ghpDist μ ν = ghpDist ν μ := by
  rw [ghpDist_def, ghpDist_def, ghpEDist_comm]

/-- **Common isometric embeddings.** Isometric embeddings `T` and `S` into any common space whose
open sets are measurable bound the distance by the Hausdorff edistance of their images plus the
Lévy–Prokhorov edistance of the pushed measures, for a.e.-measurable `T` and `S`. -/
theorem ghpEDist_le_of_isometry [OpensMeasurableSpace Z] {T : X → Z} {S : Y → Z}
    (hT : Isometry T) (hS : Isometry S) {μ : Measure X} {ν : Measure Y}
    (hTm : AEMeasurable T μ) (hSm : AEMeasurable S ν) :
    ghpEDist μ ν ≤ hausdorffEDist (range T) (range S) + levyProkhorovEDist (μ.map T) (ν.map S) :=
  (ghpEDist_le_ghpCost _ μ ν).trans_eq (ghpCost_of_isometry hT hS hTm hSm)

/-- On a single space, the distance is at most the Lévy–Prokhorov edistance. -/
theorem ghpEDist_le_levyProkhorovEDist (μ ν : Measure X) :
    ghpEDist μ ν ≤ levyProkhorovEDist μ ν :=
  (ghpEDist_le_ghpCost isMetricCoupling_edist μ ν).trans_eq (ghpCost_isMetricCoupling_edist μ ν)

/-- A measure is at distance at most `r` from its image under an a.e.-measurable self-map that moves
almost every point by at most `r`. -/
theorem _root_.MeasureTheory.Measure.ghpEDist_map_le_of_edist_le (μ : Measure X) {g : X → X}
    (hg : AEMeasurable g μ) {r : ℝ≥0∞} (h : ∀ᵐ x ∂μ, edist x (g x) ≤ r) :
    ghpEDist μ (μ.map g) ≤ r := by
  refine (ghpEDist_le_levyProkhorovEDist _ _).trans ?_
  simpa only [Measure.map_id] using
    μ.levyProkhorovEDist_map_le_of_edist_le aemeasurable_id hg h

/-- On a single space, the real distance is at most the real Lévy–Prokhorov distance, when the
Lévy–Prokhorov edistance is finite, for instance for finite measures. -/
theorem ghpDist_le_levyProkhorovDist {μ ν : Measure X} (h : levyProkhorovEDist μ ν ≠ ∞) :
    ghpDist μ ν ≤ levyProkhorovDist μ ν :=
  ENNReal.toReal_mono h (ghpEDist_le_levyProkhorovEDist μ ν)

/-- The distance from a measure to itself vanishes. -/
@[simp]
theorem ghpEDist_self (μ : Measure X) : ghpEDist μ μ = 0 :=
  nonpos_iff_eq_zero.1 <| (ghpEDist_le_levyProkhorovEDist μ μ).trans_eq (levyProkhorovEDist_self μ)

/-- The real distance from a measure to itself vanishes. -/
@[simp]
theorem ghpDist_self (μ : Measure X) : ghpDist μ μ = 0 := by
  rw [ghpDist_def, ghpEDist_self, ENNReal.toReal_zero]

/-- **Moving a small mass far away.** On a space with measurable singletons, if `s + t = 1` with
`t ≤ s`, and `q` is at distance at least `2 * t` from `p`, then the point mass at `p` and the
measure with masses `s` at `p` and `t` at `q` are at distance exactly `t`. The value does not depend
on the distance of `p` and `q`. -/
theorem ghpEDist_dirac_smul_dirac_add_smul_dirac [MeasurableSingletonClass X] {p q : X}
    {s t : ℝ≥0∞} (hst : s + t = 1) (hts : t ≤ s) (hpq : 2 * t ≤ edist p q) :
    ghpEDist (Measure.dirac p) (s • Measure.dirac p + t • Measure.dirac q) = t := by
  have hs : s ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (le_self_add.trans_eq hst)
  apply le_antisymm
  · -- On one carrier, the masses of every set differ by at most `t`.
    refine (ghpEDist_le_levyProkhorovEDist _ _).trans
      (levyProkhorovEDist_le_of_forall _ _ _ fun ε B hε hεtop hB ↦ ?_)
    have hsub : B ⊆ thickening ε.toReal B :=
      self_subset_thickening (ENNReal.toReal_pos (bot_le.trans_lt hε).ne' hεtop.ne) B
    have hs1 : s ≤ 1 + t := (le_self_add.trans_eq hst).trans le_self_add
    constructor <;> refine le_trans ?_ (add_le_add (measure_mono hsub) hε.le)
    · by_cases hp : p ∈ B <;> simp [hB, hp, add_right_comm, hst]
    · by_cases hp : p ∈ B <;> by_cases hq : q ∈ B <;> simp [hB, hp, hq, hst, hs1]
  · refine le_of_not_gt fun hlt ↦ ?_
    obtain ⟨r, hr, hrt⟩ := exists_between hlt
    obtain ⟨f, hf, hcost⟩ := ghpEDist_lt_iff.1 hr
    -- The points close to `p` have mass more than `s`, so they include both `p` and `q`.
    have hmass := (measure_le_of_levyProkhorovEDist_map_inl_inr_lt hf
      ((le_add_self.trans_eq (ghpCost_def hf _ _).symm).trans_lt hcost)).1 {p}
      (measurableSet_singleton p)
    rw [Measure.dirac_apply_of_mem (mem_singleton p)] at hmass
    have hr1 : s + r < 1 := hst ▸ ENNReal.add_lt_add_left hs hrt
    have hp : f p p < r := by
      by_contra hp
      refine (hmass.trans (add_le_add_left ?_ r)).not_gt hr1
      by_cases hq : f p q < r <;> simp [hp, hq, hts]
    have hq : f p q < r := by
      by_contra hq
      exact (hmass.trans_eq (by simp [hp, hq])).not_gt hr1
    exact (hpq.trans (hf.edist_right_le p p q)).not_gt
      ((ENNReal.add_lt_add (hp.trans hrt) (hq.trans hrt)).trans_eq (two_mul t).symm)

/-- **The diameter bound.** Two nonempty spaces carrying measures of equal total mass are at
distance at most the larger of their extended diameters: place them at the constant distance
half that diameter. -/
theorem ghpEDist_le_max_ediam [Nonempty X] [Nonempty Y] {μ : Measure X} {ν : Measure Y}
    (h : μ univ = ν univ) :
    ghpEDist μ ν ≤ max (ediam (univ : Set X)) (ediam (univ : Set Y)) := by
  have hc : 2 * (max (ediam (univ : Set X)) (ediam (univ : Set Y)) / 2) =
      max (ediam (univ : Set X)) (ediam (univ : Set Y)) :=
    ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top
  have hX := (le_max_left (ediam (univ : Set X)) (ediam (univ : Set Y))).trans_eq hc.symm
  have hY := (le_max_right (ediam (univ : Set X)) (ediam (univ : Set Y))).trans_eq hc.symm
  exact (ghpEDist_le_ghpCost (isMetricCoupling_const hX hY) μ ν).trans
    ((ghpCost_isMetricCoupling_const_le hX hY h).trans_eq hc)

/-- Two one-point spaces carrying measures of equal total mass are at distance `0`. -/
theorem ghpEDist_eq_zero_of_subsingleton [Subsingleton X] [Nonempty X] [Subsingleton Y] [Nonempty Y]
    {μ : Measure X} {ν : Measure Y} (h : μ univ = ν univ) : ghpEDist μ ν = 0 :=
  nonpos_iff_eq_zero.1 <| (ghpEDist_le_max_ediam h).trans_eq
    (by simp [ediam_subsingleton subsingleton_univ])

/-- **The triangle inequality.** It holds whenever the open sets of the middle space are
measurable: two metric couplings glue along the middle space, and the glued coupling costs at most
the sum of the two costs. -/
theorem ghpEDist_triangle [OpensMeasurableSpace Y] (μ : Measure X) (ν : Measure Y)
    (ρ : Measure Z) : ghpEDist μ ρ ≤ ghpEDist μ ν + ghpEDist ν ρ :=
  ENNReal.le_iInf₂_add_iInf₂ fun _ hf _ hg ↦
    (ghpEDist_le_ghpCost (hf.comp hg) μ ρ).trans (ghpCost_comp_le hf hg μ ν ρ)

/-- **The triangle inequality** for the real distance, when the two distances on the right are
finite. -/
theorem ghpDist_triangle [OpensMeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
    {ρ : Measure Z} (hμν : ghpEDist μ ν ≠ ∞) (hνρ : ghpEDist ν ρ ≠ ∞) :
    ghpDist μ ρ ≤ ghpDist μ ν + ghpDist ν ρ :=
  ENNReal.toReal_le_add (ghpEDist_triangle μ ν ρ) hμν hνρ

end PseudoEMetric

section PseudoMetric

variable [PseudoMetricSpace X] [MeasurableSpace X] [PseudoMetricSpace Y] [MeasurableSpace Y]

/-- **The diameter bound** for bounded nonempty spaces carrying measures of equal total mass, such
as compact metric probability spaces: their distance is at most the larger of the two
diameters. -/
theorem ghpEDist_le_max_diam [BoundedSpace X] [BoundedSpace Y] [Nonempty X] [Nonempty Y]
    {μ : Measure X} {ν : Measure Y} (h : μ univ = ν univ) :
    ghpEDist μ ν ≤ ENNReal.ofReal (max (diam (univ : Set X)) (diam (univ : Set Y))) := by
  rw [ENNReal.ofReal_max, diam, diam,
    ENNReal.ofReal_toReal (BoundedSpace.bounded_univ (α := X)).ediam_ne_top,
    ENNReal.ofReal_toReal (BoundedSpace.bounded_univ (α := Y)).ediam_ne_top]
  exact ghpEDist_le_max_ediam h

/-- Bounded nonempty spaces carrying measures of equal total mass are at finite distance. -/
theorem ghpEDist_ne_top [BoundedSpace X] [BoundedSpace Y] [Nonempty X] [Nonempty Y]
    {μ : Measure X} {ν : Measure Y} (h : μ univ = ν univ) : ghpEDist μ ν ≠ ∞ :=
  ne_top_of_le_ne_top (max_ne_top BoundedSpace.bounded_univ.ediam_ne_top
    BoundedSpace.bounded_univ.ediam_ne_top)
    (ghpEDist_le_max_ediam h)

/-- **Compact common spaces approach the distance.** For compact spaces whose open sets are
measurable, every bound `r` above the distance is beaten by isometric embeddings into some compact
metric space with its Borel σ-algebra, in the universe of the two carriers. -/
theorem exists_isometry_of_ghpEDist_lt [CompactSpace X] [OpensMeasurableSpace X] [CompactSpace Y]
    [OpensMeasurableSpace Y] {μ : Measure X} {ν : Measure Y} {r : ℝ≥0∞} (h : ghpEDist μ ν < r) :
    ∃ (W : Type (max u v)) (_ : MetricSpace W) (_ : CompactSpace W) (_ : MeasurableSpace W)
      (_ : BorelSpace W) (T : X → W) (S : Y → W), Isometry T ∧ Isometry S ∧
      hausdorffEDist (range T) (range S) + levyProkhorovEDist (μ.map T) (ν.map S) < r := by
  obtain ⟨f, hf, hlt⟩ := ghpEDist_lt_iff.1 h
  obtain ⟨W, _, _, _, _, T, S, hT, hS, -, hcost⟩ :=
    exists_compact_realization hf (hf.ne_top_of_ghpCost_ne_top hlt.ne_top) μ ν
  exact ⟨W, inferInstance, inferInstance, inferInstance, inferInstance, T, S, hT, hS,
    hcost.trans_lt hlt⟩

end PseudoMetric

/-- If `X` and `Y` are nonempty compact metric spaces at Gromov–Hausdorff distance less than `δ`,
and the open sets of `X` are measurable, then one measurable map `X → Y` moves every measure on `X`
by at most `2 * δ` for the Gromov–Hausdorff–Prokhorov distance. -/
theorem exists_measurable_forall_ghpEDist_map_le [MetricSpace X] [CompactSpace X] [Nonempty X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
    [MeasurableSpace Y] {δ : ℝ≥0∞} (h : ENNReal.ofReal (GromovHausdorff.ghDist X Y) < δ) :
    ∃ T : X → Y, Measurable T ∧ ∀ μ : Measure X, ghpEDist μ (μ.map T) ≤ 2 * δ := by
  rw [ofReal_ghDist_eq_iInf_hausdorffEDist] at h
  obtain ⟨f, hf, hlt⟩ := by simpa only [iInf_lt_iff] using h
  have hC := (isCorrespondence_and_distortion_le_two_mul_of_hausdorffEDist_lt hf hlt).1
  obtain ⟨T, hT, hTlt⟩ := hf.exists_measurable_forall_lt (isCorrespondence_iff.1 hC).1
  refine ⟨T, hT, fun μ ↦ (ghpEDist_le_ghpCost hf _ _).trans ?_⟩
  refine (hf.ghpCost_map_le hT.aemeasurable (.of_forall fun x ↦ (hTlt x).le)).trans ?_
  rw [two_mul]
  gcongr

section Invariance

variable {X' : Type*} {Y' : Type*} [MetricSpace X] [MeasurableSpace X] [MetricSpace X']
  [MeasurableSpace X'] [MetricSpace Y] [MeasurableSpace Y] [MetricSpace Y'] [MeasurableSpace Y']

/-- **Measured-isometric spaces are at distance zero**: the measured isometry and the identity embed
both spaces onto the second one. -/
theorem AreMeasuredIsometric.ghpEDist_eq_zero {μ : Measure X} {ν : Measure Y}
    (h : AreMeasuredIsometric μ ν) : ghpEDist μ ν = 0 := by
  obtain ⟨e, he⟩ := areMeasuredIsometric_iff.1 h
  exact nonpos_iff_eq_zero.1 <| (ghpEDist_le_ghpCost _ μ ν).trans_eq (e.ghpCost_eq_zero he)

/-- **Invariance in the first space.** Replacing `μ` by a measured-isometric measure `μ'` does not
change its distance to any measure, when the open sets of the space of `μ'` are measurable. -/
theorem ghpEDist_congr_left [OpensMeasurableSpace X'] {μ : Measure X} {μ' : Measure X'}
    (h : AreMeasuredIsometric μ μ') [PseudoEMetricSpace Z] [MeasurableSpace Z] (ρ : Measure Z) :
    ghpEDist μ ρ = ghpEDist μ' ρ := by
  obtain ⟨e, he⟩ := areMeasuredIsometric_iff.1 h
  have : OpensMeasurableSpace X :=
    e.isometry.isUniformInducing.isInducing.opensMeasurableSpace he.measurable
  refine le_antisymm ?_ ?_
  · calc ghpEDist μ ρ ≤ ghpEDist μ μ' + ghpEDist μ' ρ := ghpEDist_triangle μ μ' ρ
      _ = ghpEDist μ' ρ := by rw [h.ghpEDist_eq_zero, zero_add]
  · calc ghpEDist μ' ρ ≤ ghpEDist μ' μ + ghpEDist μ ρ := ghpEDist_triangle μ' μ ρ
      _ = ghpEDist μ ρ := by rw [ghpEDist_comm, h.ghpEDist_eq_zero, zero_add]

/-- **Invariance in the second space.** Replacing `ν` by a measured-isometric measure `ν'` does not
change its distance to any measure, when the open sets of the space of `ν'` are measurable. -/
theorem ghpEDist_congr_right [OpensMeasurableSpace Y'] {ν : Measure Y} {ν' : Measure Y'}
    (h : AreMeasuredIsometric ν ν') [PseudoEMetricSpace Z] [MeasurableSpace Z] (ρ : Measure Z) :
    ghpEDist ρ ν = ghpEDist ρ ν' := by
  rw [ghpEDist_comm, ghpEDist_congr_left h, ghpEDist_comm]

/-- **Invariance.** The distance only depends on the measured-isometry classes of the two spaces,
which may lie in other universes, when the open sets of the spaces of `μ'` and `ν'` are
measurable. -/
theorem ghpEDist_congr [OpensMeasurableSpace X'] [OpensMeasurableSpace Y'] {μ : Measure X}
    {μ' : Measure X'} {ν : Measure Y} {ν' : Measure Y'}
    (hμ : AreMeasuredIsometric μ μ') (hν : AreMeasuredIsometric ν ν') :
    ghpEDist μ ν = ghpEDist μ' ν' :=
  (ghpEDist_congr_left hμ ν).trans (ghpEDist_congr_right hν μ')

/-- **Invariance** of the real distance, when the open sets of the spaces of `μ'` and `ν'` are
measurable. -/
theorem ghpDist_congr [OpensMeasurableSpace X'] [OpensMeasurableSpace Y'] {μ : Measure X}
    {μ' : Measure X'} {ν : Measure Y} {ν' : Measure Y'}
    (hμ : AreMeasuredIsometric μ μ') (hν : AreMeasuredIsometric ν ν') :
    ghpDist μ ν = ghpDist μ' ν' := by
  rw [ghpDist_def, ghpDist_def, ghpEDist_congr hμ hν]

end Invariance

end TauCeti

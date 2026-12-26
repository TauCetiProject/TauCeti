/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.Rooted.Space
public import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.Support.Convergence
public import TauCeti.Topology.MetricSpace.RealTree.Star
import TauCeti.Analysis.SpecificLimits.Basic
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Dirac
import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.LowerBounds
import TauCeti.Topology.MetricSpace.GromovHausdorff.Diameter
import TauCeti.Topology.UnitInterval.Distance

/-!
# Trees measured on their leaves

Let `T n` be the tree made of a segment of length `1`, the stem, and of `n + 1` edges of length
`1 / (n + 1)` attached to its upper end, rooted at the lower end of the stem and carrying the
uniform measure on the upper ends of the edges, its leaves other than the root. It is a star tree
with `n + 2` arms.

The rooted Gromov–Hausdorff–Prokhorov distance sees the whole tree: `T n` converges to the stem
`[0, 1]`, rooted at `0`, with a unit mass at `1`, outside of which the root lies. The support of the
measures forgets the stem: on supports, `T n` converges to a point. The stem and the point are at
Gromov–Prokhorov distance `0`, at Gromov–Hausdorff distance `1 / 2`, at
Gromov–Hausdorff–Prokhorov distance `1` and at rooted distance `3 / 2`. The height, the largest
distance to the root, is continuous for the rooted distance: that of `T n` is `1 + 1 / (n + 1)`, and
tends to the height `1` of the stem. The height of the point is `0`, so the height is not a function
of the support.
-/

public section

noncomputable section

open Filter Topology MeasureTheory Set Metric ProbabilityTheory GromovHausdorff
open scoped ENNReal NNReal unitInterval

namespace TauCeti.Examples.LeafTree

/-- The lengths of the arms of the tree `T n`: `1` for the stem `none`, and `1 / (n + 1)` for each
of the `n + 1` edges `some i`. -/
abbrev armLength (n : ℕ) (i : Option (Fin (n + 1))) : ℝ≥0 :=
  i.elim 1 fun _ ↦ 1 / (n + 1)

/-- The tree `T n`: a stem of length `1` and `n + 1` edges of length `1 / (n + 1)` attached to its
upper end. -/
abbrev Tree (n : ℕ) : Type :=
  StarTree (armLength n)

/-- The root of `T n`, the lower end of the stem. -/
abbrev root (n : ℕ) : Tree n :=
  .leaf _ none

/-- The leaves of `T n` other than the root. -/
abbrev leaf (n : ℕ) (i : Fin (n + 1)) : Tree n :=
  .leaf _ (some i)

/-- The uniform probability measure on the `n + 1` leaves of `T n` other than the root. -/
def leafLaw (n : ℕ) : ProbabilityMeasure (Tree n) :=
  .map ⟨uniformOn univ, inferInstance⟩ (leaf n)

/-- The measure of `T n` is the image of the uniform measure on `Fin (n + 1)`. -/
theorem toMeasure_leafLaw (n : ℕ) :
    (leafLaw n : Measure (Tree n)) = (uniformOn univ).map (leaf n) :=
  ProbabilityMeasure.toMeasure_map ..

/-- `T n` is a compact real tree. -/
example (n : ℕ) : CompactSpace (Tree n) ∧ IsRealTree (Tree n) :=
  ⟨inferInstance, isRealTree_starTree _⟩

/-- Two leaves other than the root are at distance `2 / (n + 1)`. -/
theorem dist_leaf_leaf (n : ℕ) {i j : Fin (n + 1)} (h : i ≠ j) :
    dist (leaf n i) (leaf n j) = 2 / (n + 1) := by
  rw [StarTree.dist_leaf_leaf ((Option.some_injective _).ne h)]
  simp [← two_mul, div_eq_mul_inv]

/-- The stem of `T n`, parametrized by the distance to the root. -/
def stem (n : ℕ) (t : I) : Tree n :=
  .arm none ⟨1 - t, by simpa using ⟨t.property.2, t.property.1⟩⟩

/-- The stem is embedded isometrically. -/
theorem isometry_stem (n : ℕ) : Isometry (stem n) :=
  .of_dist_eq fun s t ↦ by
    rw [stem, stem, StarTree.dist_arm_arm, Subtype.dist_eq, Real.dist_eq, sub_sub_sub_cancel_left,
      abs_sub_comm]

/-- The stem starts at the root. -/
theorem stem_zero (n : ℕ) : stem n 0 = root n :=
  StarTree.arm_eq_leaf_iff.2 (by simp)

/-- The stem ends at the centre of the star, where the other edges are attached. -/
theorem stem_one (n : ℕ) : stem n 1 = StarTree.center _ :=
  StarTree.arm_eq_center_iff.2 (by simp)

/-- Every point of `T n` is at distance at most `1 / (n + 1)` from the stem. -/
theorem exists_edist_stem_le (n : ℕ) (x : Tree n) :
    ∃ t, edist x (stem n t) ≤ ENNReal.ofReal (1 / (n + 1)) := by
  obtain ⟨_ | i, t, rfl⟩ := StarTree.exists_arm_eq x
  · have ht : (t : ℝ) ∈ I := by simpa using t.property
    refine ⟨unitInterval.symm ⟨t, ht⟩, ?_⟩
    have h : stem n (unitInterval.symm ⟨t, ht⟩) = .arm none t := by
      simp only [stem, unitInterval.coe_symm_eq, sub_sub_cancel]
    simp [h]
  · refine ⟨1, ?_⟩
    rw [stem_one, edist_comm, edist_dist, StarTree.dist_center_arm]
    exact ENNReal.ofReal_le_ofReal (by simpa using t.property.2)

/-- **The limit keeps the stem.** `T n` is at rooted distance at most `2 / (n + 1)` from the stem
`[0, 1]`, rooted at `0`, with a unit mass at `1`. -/
theorem rootedGHPEDist_leafLaw_le (n : ℕ) :
    rootedGHPEDist (leafLaw n : Measure (Tree n)) (.dirac (1 : I)) (root n) 0 ≤
      ENNReal.ofReal (2 / (n + 1)) := by
  have hstem := (isometry_stem n).continuous.measurable
  have hH : hausdorffEDist (range (id : Tree n → Tree n)) (range (stem n)) ≤
      ENNReal.ofReal (1 / (n + 1)) := by
    refine hausdorffEDist_le_of_mem_edist ?_ ?_
    · rintro _ ⟨x, rfl⟩
      obtain ⟨t, ht⟩ := exists_edist_stem_le n x
      exact ⟨_, mem_range_self t, ht⟩
    · rintro _ ⟨t, rfl⟩
      exact ⟨_, mem_range_self (stem n t), by simp⟩
  have hLP : levyProkhorovEDist ((leafLaw n : Measure (Tree n)).map id)
      ((Measure.dirac (1 : I)).map (stem n)) ≤ ENNReal.ofReal (1 / (n + 1)) := by
    have hdirac : (Measure.dirac (1 : I)).map (stem n) =
        (uniformOn (univ : Set (Fin (n + 1)))).map fun _ ↦ StarTree.center (armLength n) := by
      rw [Measure.map_dirac' hstem, stem_one, Measure.map_const, measure_univ, one_smul]
    rw [Measure.map_id, toMeasure_leafLaw, hdirac]
    refine Measure.levyProkhorovEDist_map_le_of_edist_le _ (measurable_of_finite _).aemeasurable
      measurable_const.aemeasurable (.of_forall fun i ↦ ?_)
    rw [edist_comm, edist_dist, StarTree.dist_center_leaf]
    simp
  calc _ ≤ edist (root n) (stem n 0) + (ENNReal.ofReal (1 / (n + 1)) +
          ENNReal.ofReal (1 / (n + 1))) :=
        (rootedGHPEDist_le_of_isometry isometry_id (isometry_stem n) aemeasurable_id
          hstem.aemeasurable _ _).trans (by gcongr; rfl)
    _ = ENNReal.ofReal (2 / (n + 1)) := by
        rw [stem_zero, edist_self, zero_add, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        ring_nf

/-- The bound `2 / (n + 1)` tends to `0`. -/
private theorem tendsto_ofReal_two_div_add_one :
    Tendsto (fun n : ℕ ↦ ENNReal.ofReal (2 / (n + 1))) atTop (𝓝 0) := by
  simpa using ENNReal.tendsto_ofReal ((tendsto_const_nhds (x := (0 : ℝ))).add_div_natCast_add_one 2)

/-- `T n` converges to the stem for the rooted distance. -/
theorem tendsto_rootedGHPEDist_leafLaw :
    Tendsto (fun n ↦ rootedGHPEDist (leafLaw n : Measure (Tree n)) (.dirac (1 : I)) (root n) 0)
      atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tendsto_ofReal_two_div_add_one
    (fun _ ↦ zero_le) rootedGHPEDist_leafLaw_le

/-- The class of `T n` converges to that of the stem in the rooted Gromov–Hausdorff–Prokhorov
space. -/
example : Tendsto (fun n ↦ toRootedGHPSpace (Tree n) (root n) (leafLaw n)) atTop
    (𝓝 (toRootedGHPSpace I 0 (diracProba 1))) := by
  simpa only [tendsto_toRootedGHPSpace_iff_tendsto_rootedGHPEDist, diracProba_toMeasure] using
    tendsto_rootedGHPEDist_leafLaw

/-- **The supports forget the stem.** On supports, `T n` converges to a one-point space, and as well
to the stem with its unit mass at `1`, whose support is a point. -/
example : TendstoMeasuredGHOnSupports leafLaw (diracProba ()) ∧
    TendstoMeasuredGHOnSupports leafLaw (diracProba (1 : I)) := by
  suffices h : Tendsto (fun n ↦ ediam (leafLaw n : Measure (Tree n)).support) atTop (𝓝 0) from
    ⟨tendstoMeasuredGHOnSupports_diracProba_iff.2 h, tendstoMeasuredGHOnSupports_diracProba_iff.2 h⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    tendsto_ofReal_two_div_add_one (fun _ ↦ zero_le) fun n ↦ ?_
  have hsub : (leafLaw n : Measure (Tree n)).support ⊆ range (leaf n) := by
    refine Measure.support_subset_of_isClosed (finite_range _).isClosed ?_
    rw [toMeasure_leafLaw]
    exact ae_map_mem_range (finite_range _).measurableSet (measurable_of_finite _).aemeasurable
  refine (ediam_mono hsub).trans (ediam_le ?_)
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
  obtain rfl | h := eq_or_ne i j
  · simp
  · rw [edist_dist, dist_leaf_leaf n h]

/-- **The stem against a point.** The stem with its unit mass at `1` is at Gromov–Prokhorov distance
`0`, at Gromov–Hausdorff distance `1 / 2` and at Gromov–Hausdorff–Prokhorov distance `1` from a
one-point space. -/
example : gromovProkhorovEDist (Measure.dirac (1 : I)) (.dirac ()) = 0 ∧ ghDist I Unit = 1 / 2 ∧
    ghpEDist (Measure.dirac (1 : I)) (.dirac ()) = 1 := by
  refine ⟨gromovProkhorovEDist_dirac_dirac _ _, ghDist_unitInterval_unit, ?_⟩
  rw [ghpEDist_dirac_dirac_of_subsingleton, unitInterval.iSup_edist_one, min_eq_left le_add_self]

/-- **The roots add to the distance.** The stem, rooted at `0` with its unit mass at `1`, is at
rooted distance `3 / 2` from a one-point space: the best position of the point is the midpoint of
the stem. -/
example : rootedGHPEDist (Measure.dirac ()) (.dirac (1 : I)) () 0 = 3 / 2 := by
  have h01 : edist (0 : I) 1 = 1 := by simp [edist_dist, Subtype.dist_eq]
  have hsup : ⨆ t, edist unitInterval.half t = ENNReal.ofReal (1 / 2) := by
    rw [unitInterval.iSup_edist, unitInterval.coe_half]
    norm_num
  have hhalf (t : I) : edist unitInterval.half t ≤ ENNReal.ofReal (1 / 2) := hsup ▸ le_iSup _ t
  have h32 : ENNReal.ofReal (1 / 2) + (ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2)) =
      3 / 2 := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.toReal_eq_toReal_iff' (by simp) (by finiteness)]
    norm_num
  refine le_antisymm ?_ ?_
  · refine (rootedGHPEDist_dirac_dirac_le_add () () () _ _ unitInterval.half).trans ?_
    simp only [edist_self, zero_add, ciSup_unique, zero_le, max_eq_right]
    rw [← h32]
    exact add_le_add (hhalf 0) (add_le_add hsup.le ((min_le_left _ _).trans (hhalf 1)))
  · refine le_trans (le_of_eq ?_)
      (edist_add_min_le_rootedGHPEDist_dirac_dirac_of_subsingleton () () (1 : I) 0)
    rw [h01, min_eq_left ENNReal.half_le_self, ← two_add_one_eq_three, ENNReal.add_div,
      ENNReal.div_self two_ne_zero ENNReal.ofNat_ne_top]

/-- **The height is continuous.** The height of `T n` is `1 + 1 / (n + 1)`, and tends to the height
`1` of the stem. The height of a one-point space is `0`, although `T n` converges to it on supports:
the height is not a function of the support. -/
example : (∀ n, ⨆ x, edist (root n) x = ENNReal.ofReal (1 + 1 / (n + 1))) ∧
    Tendsto (fun n ↦ ⨆ x, edist (root n) x) atTop (𝓝 1) ∧ ⨆ t, edist (0 : I) t = 1 ∧
    ⨆ x, edist () x = 0 := by
  refine ⟨fun n ↦ le_antisymm (iSup_le fun x ↦ ?_) ?_,
    unitInterval.iSup_edist_zero ▸ tendsto_rootedGHPEDist_leafLaw.iSup_edist_root,
    unitInterval.iSup_edist_zero, by simp⟩
  · obtain ⟨t, ht⟩ := exists_edist_stem_le n x
    calc edist (root n) x ≤ edist (root n) (stem n t) + edist x (stem n t) :=
          edist_triangle_right _ _ _
      _ ≤ 1 + ENNReal.ofReal (1 / (n + 1)) := by
        rw [← stem_zero, (isometry_stem n).edist_eq, ← unitInterval.iSup_edist_zero]
        exact add_le_add (le_iSup (edist (0 : I)) t) ht
      _ = ENNReal.ofReal (1 + 1 / (n + 1)) := by
        rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one]
  · refine le_iSup_of_le (leaf n 0) ?_
    rw [edist_dist, StarTree.dist_leaf_leaf (by simp)]
    simp

end TauCeti.Examples.LeafTree

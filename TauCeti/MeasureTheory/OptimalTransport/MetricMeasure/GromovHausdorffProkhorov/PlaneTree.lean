/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.Rooted.CodedTree
public import TauCeti.Topology.MetricSpace.RealTree.PlaneTree
import TauCeti.Combinatorics.TreeWalk.PlaneTree
import TauCeti.MeasureTheory.Constructions.UnitInterval

/-!
# Plane trees and the trees coded by their contours, as measured metric spaces

Let `t` be a plane tree with contour function `C`, and let `a ≥ 0`. The vertices of `t`, with edges
of length `a`, embed isometrically in the real tree `T_{a C}` coded by `a C`
(`TauCeti.ScaledTree.isometry_toCodedTree`). Here the uniform probability measure on the vertices is
compared with the mass measure of `T_{a C}`, the image of Lebesgue measure on `[0, 1]`. They are at
Lévy–Prokhorov distance at most `a`. The embedding sends the root of `t` to the root of `T_{a C}`.
Hence the two rooted measured metric spaces are at rooted Gromov–Hausdorff–Prokhorov distance at
most `2 a`, whatever the number of vertices of `t`, and the same bound holds without the roots.

So for plane trees `t_n` and edge lengths `a_n ≥ 0` that tend to `0`, this distance tends to `0`: in
the rooted Gromov–Hausdorff–Prokhorov space, the classes of the rescaled trees
(`TauCeti.scaledTreeClass`) and those of the trees coded by their rescaled contours
(`TauCeti.codedTreeClass`) have the same limits.

If `t` has at least one edge, the mass measure is spread evenly over the edges of `t`, while the
uniform measure charges each vertex. A proper set `A` of vertices is touched by at least as many
edges as it has elements, there are fewer edges than vertices, and the set of all vertices is
touched by all edges. So the edges that touch a set `A` of vertices have at least the mass of `A`,
and all their points are at distance at most `a` from `A`. If `t` has only one vertex, both spaces
are points.

## Main definition

* `TauCeti.scaledTreeClass t a`: the class of `t`, with edges of length `|a|`, its root and the
  uniform probability measure on its vertices, in the rooted Gromov–Hausdorff–Prokhorov space.

## Main statements

* `TauCeti.height_scaledTreeClass`: the height of the class of `t`, with edges of length `|a|`, is
  `|a|` times the height of `t`.
* `TauCeti.ScaledTree.levyProkhorovEDist_map_toCodedTree_mass_le`: the Lévy–Prokhorov distance
  between the two measures is at most `a`.
* `TauCeti.rootedGHPEDist_scaledTree_codedTree_le`,
  `TauCeti.rootedGHPDist_scaledTree_codedTree_le`,
  `TauCeti.dist_scaledTreeClass_codedTreeClass_le`: the rooted
  Gromov–Hausdorff–Prokhorov distance is at most `2 a`, for the spaces and for their classes.
* `TauCeti.ghpEDist_scaledTree_codedTree_le`, `TauCeti.ghpDist_scaledTree_codedTree_le`: the
  Gromov–Hausdorff–Prokhorov distance without roots is at most `2 a`.
* `TauCeti.scale_scaledTreeClass`: multiplying all distances by `|b|` in the class of `t` with edges
  of length `|a|` gives the class of `t` with edges of length `|b * a|`.

## References

* J.-F. Le Gall and G. Miermont, *Scaling limits of random trees and planar maps*, Clay
  Mathematics Proceedings 15 (2012), arXiv:1101.4856v2, proof of Theorem 3.9 and (8), p. 21, for
  the comparison of the metric spaces without measures.
* I. Kortchemski, *random-trees-lean* v1.0.1, github.com/igor-kortchemski/random-trees-lean,
  module `BGW.ContinuumTrees.ContourComparison`, theorem `rooted_distance_scale_contour_le`: an
  earlier formalization of a comparison of the two spaces, for the rooted distance and with the
  bound `6 ε`, when the scaled contour oscillates by at most `ε` on a time scale given by the height
  and the size of the tree. Here the bound is `2 a`, also for the rooted distance, and comes from
  counting the edges that touch a set of vertices.
-/

public section

noncomputable section

open MeasureTheory Metric Set unitInterval

namespace TauCeti

variable {α : Type*} {t : PlaneTree α} {a : ℝ}

namespace ScaledTree

/-- For a tree with at least one edge, the mass measure of the points at distance at most `a` from
`B` is at least the proportion of vertices sent to `B`. -/
private theorem uniformVertex_real_preimage_toCodedTree_le_of_pos (ha : 0 ≤ a) {m : ℕ}
    (hm : t.size = m + 1) (hm0 : 0 < m) (B : Set (CodedTree (a • t.contourFunction))) :
    (uniformVertex t a : Measure (ScaledTree t a)).real (toCodedTree t ha ⁻¹' B) ≤
      (CodedTree.mass (a • t.contourFunction) : Measure _).real (cthickening a B) := by
  classical
  have : NeZero (2 * m) := ⟨by omega⟩
  -- `A` is the set of vertices sent to `B`, and `S` is the set of steps that start or end in `A`.
  let A : Finset (List ℕ) := Finset.image Subtype.val
    {u : TreeVertex t | vertex t a u ∈ toCodedTree t ha ⁻¹' B}
  let S : Finset (Fin (2 * m)) := {i | t.contourAddr i ∈ A ∨ t.contourAddr (i + 1) ∈ A}
  have hAS : A.card * (2 * m) ≤ S.card * (m + 1) :=
    PlaneTree.card_mul_le_card_filter_contourAddr_mul hm fun u hu ↦ by
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hu
      exact List.mem_toFinset.2 v.property
  have hS : unitInterval.cellFin (2 * m) ⁻¹' S ⊆
      CodedTree.proj (a • t.contourFunction) ⁻¹' cthickening a B := by
    intro s hs
    obtain ⟨u, hu, huB⟩ : ∃ u : TreeVertex t,
        (t.contourAddr (unitInterval.cellIdx (2 * m) s) = u ∨
          t.contourAddr (unitInterval.cellIdx (2 * m) s + 1) = u) ∧
        toCodedTree t ha (vertex t a u) ∈ B := by
      have hsA := (Finset.mem_filter.1 (Finset.mem_coe.1 (mem_preimage.1 hs))).2
      rw [unitInterval.coe_cellFin] at hsA
      rcases hsA with h | h <;>
        obtain ⟨u, hu, hus⟩ := Finset.mem_image.1 h
      · exact ⟨u, .inl hus.symm, (Finset.mem_filter.1 hu).2⟩
      · exact ⟨u, .inr hus.symm, (Finset.mem_filter.1 hu).2⟩
    refine mem_cthickening_of_dist_le _ _ _ _ huB (dist_proj_toCodedTree_vertex_le ha ?_ hu)
    rw [hm, Nat.add_sub_cancel]
    exact unitInterval.mul_mem_Icc_cellIdx _ s
  calc _ = (A.card : ℝ) / (m + 1 : ℕ) := by
        rw [measureReal_def, uniformVertex_apply, hm, ENNReal.toReal_div,
          Finset.card_image_of_injective _ Subtype.val_injective, ENNReal.toReal_natCast,
          ENNReal.toReal_natCast]
    _ ≤ S.card / (2 * m : ℕ) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        exact_mod_cast hAS
    _ = volume.real (unitInterval.cellFin (2 * m) ⁻¹' S) :=
        (unitInterval.volume_real_preimage_cellFin S).symm
    _ ≤ volume.real (CodedTree.proj (a • t.contourFunction) ⁻¹' cthickening a B) :=
        measureReal_mono hS
    _ = _ := (CodedTree.measurePreserving_proj _).measureReal_preimage
        isClosed_cthickening.measurableSet.nullMeasurableSet

/-- The mass measure of the points at distance at most `a` from `B` is at least the proportion of
vertices sent to `B`. -/
private theorem uniformVertex_real_preimage_toCodedTree_le (ha : 0 ≤ a)
    (B : Set (CodedTree (a • t.contourFunction))) :
    (uniformVertex t a : Measure (ScaledTree t a)).real (toCodedTree t ha ⁻¹' B) ≤
      (CodedTree.mass (a • t.contourFunction) : Measure _).real (cthickening a B) := by
  obtain ⟨m, hm⟩ : ∃ m, t.size = m + 1 := Nat.exists_eq_add_one.2 t.size_pos
  rcases m.eq_zero_or_pos with rfl | hm0
  · -- The only vertex is at distance at most `a` from every point.
    have : Subsingleton (TreeVertex t) := Fintype.card_le_one_iff_subsingleton.1 (by simp [hm])
    rcases (toCodedTree t ha ⁻¹' B).eq_empty_or_nonempty with hB | ⟨x, hx⟩
    · simp [hB]
    obtain ⟨u, rfl⟩ := surjective_vertex t a x
    have hB : cthickening a B = univ := eq_univ_of_forall fun y ↦ by
      obtain ⟨v, hv⟩ := exists_dist_toCodedTree_vertex_le ha y
      exact mem_cthickening_of_dist_le _ _ _ _ hx (Subsingleton.elim v u ▸ hv)
    rw [hB, probReal_univ]
    exact measureReal_le_one
  · exact uniformVertex_real_preimage_toCodedTree_le_of_pos ha hm hm0 B

/-- **The uniform measure on the vertices is close to the mass measure.** For `a ≥ 0`, in the tree
coded by `a` times the contour function of `t`, the image of the uniform probability measure on the
vertices of `t` is at Lévy–Prokhorov distance at most `a` from the mass measure. -/
theorem levyProkhorovEDist_map_toCodedTree_mass_le (t : PlaneTree α) (ha : 0 ≤ a) :
    levyProkhorovEDist ((uniformVertex t a : Measure (ScaledTree t a)).map (toCodedTree t ha))
      (CodedTree.mass (a • t.contourFunction)) ≤ ENNReal.ofReal a := by
  have hT : Measurable (toCodedTree t ha) := (isometry_toCodedTree t ha).continuous.measurable
  refine levyProkhorovEDist_le_of_forall_le _ _ _ fun ε B hε hεt hB ↦ le_add_right ?_
  have hε' : a < ε.toReal := (ENNReal.ofReal_lt_iff_lt_toReal ha hεt.ne).1 hε
  have h := (uniformVertex_real_preimage_toCodedTree_le ha B).trans
    (measureReal_mono (cthickening_subset_thickening' (ha.trans_lt hε') hε' B))
  rwa [measureReal_def, measureReal_def, ENNReal.toReal_le_toReal (measure_ne_top _ _)
    (measure_ne_top _ _), ← Measure.map_apply hT hB] at h

end ScaledTree

/-- **A rooted plane tree with its uniform measure is close to the tree coded by its contour
function**: with edges of length `a ≥ 0`, it is at rooted Gromov–Hausdorff–Prokhorov distance at
most `2 a` from the tree coded by `a` times its contour function, with its root and its mass
measure. -/
theorem rootedGHPEDist_scaledTree_codedTree_le (t : PlaneTree α) (ha : 0 ≤ a) :
    rootedGHPEDist (ScaledTree.uniformVertex t a : Measure (ScaledTree t a))
        (CodedTree.mass (a • t.contourFunction) : Measure (CodedTree (a • t.contourFunction)))
        (ScaledTree.root t a) (CodedTree.root _) ≤ ENNReal.ofReal (2 * a) := by
  have hT := ScaledTree.isometry_toCodedTree t ha
  refine (rootedGHPEDist_le_of_isometry hT isometry_id hT.continuous.aemeasurable
    aemeasurable_id _ _).trans ?_
  rw [ScaledTree.toCodedTree_root, id_eq, edist_self, zero_add, range_id, Measure.map_id, two_mul,
    ENNReal.ofReal_add ha ha]
  exact add_le_add (ScaledTree.hausdorffEDist_range_toCodedTree_le t ha)
    (ScaledTree.levyProkhorovEDist_map_toCodedTree_mass_le t ha)

/-- The real form of `TauCeti.rootedGHPEDist_scaledTree_codedTree_le`: for `a ≥ 0`, the rooted
Gromov–Hausdorff–Prokhorov distance is at most `2 a`. -/
theorem rootedGHPDist_scaledTree_codedTree_le (t : PlaneTree α) (ha : 0 ≤ a) :
    rootedGHPDist (ScaledTree.uniformVertex t a : Measure (ScaledTree t a))
        (CodedTree.mass (a • t.contourFunction) : Measure (CodedTree (a • t.contourFunction)))
        (ScaledTree.root t a) (CodedTree.root _) ≤ 2 * a := by
  rw [rootedGHPDist_def]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) (rootedGHPEDist_scaledTree_codedTree_le t ha)

/-- **A plane tree with its uniform measure is close to the tree coded by its contour function**:
with edges of length `a ≥ 0`, it is at Gromov–Hausdorff–Prokhorov distance at most `2 a` from the
tree coded by `a` times its contour function, with its mass measure. -/
theorem ghpEDist_scaledTree_codedTree_le (t : PlaneTree α) (ha : 0 ≤ a) :
    ghpEDist (ScaledTree.uniformVertex t a : Measure (ScaledTree t a))
        (CodedTree.mass (a • t.contourFunction) : Measure (CodedTree (a • t.contourFunction))) ≤
      ENNReal.ofReal (2 * a) :=
  (ghpEDist_le_rootedGHPEDist _ _ _ _).trans (rootedGHPEDist_scaledTree_codedTree_le t ha)

/-- The real form of `TauCeti.ghpEDist_scaledTree_codedTree_le`: for `a ≥ 0`, the
Gromov–Hausdorff–Prokhorov distance is at most `2 a`. -/
theorem ghpDist_scaledTree_codedTree_le (t : PlaneTree α) (ha : 0 ≤ a) :
    ghpDist (ScaledTree.uniformVertex t a : Measure (ScaledTree t a))
        (CodedTree.mass (a • t.contourFunction) : Measure (CodedTree (a • t.contourFunction))) ≤
      2 * a := by
  rw [ghpDist_def]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) (ghpEDist_scaledTree_codedTree_le t ha)

/-! ### The class of a plane tree -/

/-- The class of the plane tree `t` with edges of length `|a|`, its root and the uniform probability
measure on its vertices, in the rooted Gromov–Hausdorff–Prokhorov space. For `a = 0` it is the class
of a point. -/
def scaledTreeClass (t : PlaneTree α) (a : ℝ) : RootedGHPSpace :=
  toRootedGHPSpace (ScaledTree t a) (ScaledTree.root t a) (ScaledTree.uniformVertex t a)

/-- The class of a plane tree is the class of `ScaledTree t a` with its root and its uniform
measure. -/
theorem scaledTreeClass_def (t : PlaneTree α) (a : ℝ) :
    scaledTreeClass t a =
      toRootedGHPSpace (ScaledTree t a) (ScaledTree.root t a) (ScaledTree.uniformVertex t a) :=
  (rfl)

/-- Forgetting the root gives the class of `ScaledTree t a` with its uniform measure. -/
@[simp]
theorem forgetRoot_scaledTreeClass (t : PlaneTree α) (a : ℝ) :
    (scaledTreeClass t a).forgetRoot =
      toGHPSpace (ScaledTree t a) (ScaledTree.uniformVertex t a) := by
  rw [scaledTreeClass_def, RootedGHPSpace.forgetRoot_toRootedGHPSpace]

/-- The height of the class of the plane tree `t`, with edges of length `|a|`, is `|a|` times the
height of `t`. -/
@[simp]
theorem height_scaledTreeClass (t : PlaneTree α) (a : ℝ) :
    (scaledTreeClass t a).height = |a| * t.height := by
  rw [scaledTreeClass_def, RootedGHPSpace.height_toRootedGHPSpace, ScaledTree.iSup_dist_root]

/-- With edges of length `0`, every plane tree has the class of a point. -/
@[simp]
theorem scaledTreeClass_zero (t : PlaneTree α) :
    scaledTreeClass t 0 = toRootedGHPSpace Unit () (diracProba ()) :=
  (scaledTreeClass_def t 0).trans (toRootedGHPSpace_eq_of_subsingleton _ _ _ _)

/-- A tree with one vertex has the class of a point, whatever the edge length. -/
@[simp]
theorem scaledTreeClass_leaf (b : α) (a : ℝ) :
    scaledTreeClass (PlaneTree.leaf b) a = toRootedGHPSpace Unit () (diracProba ()) :=
  (scaledTreeClass_def _ a).trans (toRootedGHPSpace_eq_of_subsingleton _ _ _ _)

/-- **Scaling a plane tree.** Multiplying all distances by `|b|` in the class of `t` with edges of
length `|a|` gives the class of `t` with edges of length `|b * a|`. If `a = 0` or `b = 0`, both are
the class of a point. -/
@[simp]
theorem scale_scaledTreeClass (t : PlaneTree α) (a b : ℝ) :
    (scaledTreeClass t a).scale b = scaledTreeClass t (b * a) := by
  -- The identity of the vertices multiplies all distances by `|b|`.
  let g : ScaledTree t a → ScaledTree t (b * a) := ScaledTree.lift t a (ScaledTree.vertex t (b * a))
    fun u v h ↦ by
      rw [ScaledTree.vertex_eq_vertex_iff] at h ⊢
      exact h.imp_left (mul_eq_zero_of_right b)
  have hgv (u : TreeVertex t) : g (ScaledTree.vertex t a u) = ScaledTree.vertex t (b * a) u :=
    ScaledTree.lift_vertex ..
  have hg : Function.Surjective g := .of_comp (g := ScaledTree.vertex t a) <| by
    simpa only [Function.comp_def, hgv] using ScaledTree.surjective_vertex t (b * a)
  have hgd (x y : ScaledTree t a) : dist (g x) (g y) = |b| * dist x y := by
    obtain ⟨u, rfl⟩ := ScaledTree.surjective_vertex t a x
    obtain ⟨v, rfl⟩ := ScaledTree.surjective_vertex t a y
    simp [hgv, abs_mul, mul_assoc]
  have hμ : (ScaledTree.uniformVertex t a).map g = ScaledTree.uniformVertex t (b * a) := by
    ext1
    rw [ProbabilityMeasure.toMeasure_map, ScaledTree.coe_uniformVertex,
      ScaledTree.coe_uniformVertex, Measure.map_map .of_discrete .of_discrete, ← funext hgv,
      Function.comp_def]
  have hroot : g (ScaledTree.root t a) = ScaledTree.root t (b * a) := by
    simp only [ScaledTree.root_def, hgv]
  rw [scaledTreeClass_def, RootedGHPSpace.scale_toRootedGHPSpace _ _ hg hgd, hμ, hroot,
    ← scaledTreeClass_def]

/-- Opposite edge lengths give the same class. -/
@[simp]
theorem scaledTreeClass_neg (t : PlaneTree α) (a : ℝ) :
    scaledTreeClass t (-a) = scaledTreeClass t a := by
  rw [← neg_one_mul, ← scale_scaledTreeClass, RootedGHPSpace.scale_neg, RootedGHPSpace.scale_one]

/-- **Plane trees and coded trees in the rooted Gromov–Hausdorff–Prokhorov space**: for `a ≥ 0`, the
class of `t` with edges of length `a` is at distance at most `2 a` from the class of the tree coded
by `a` times the contour function of `t`. -/
theorem dist_scaledTreeClass_codedTreeClass_le (t : PlaneTree α) (ha : 0 ≤ a) :
    dist (scaledTreeClass t a) (codedTreeClass (a • t.contourFunction)) ≤ 2 * a := by
  rw [scaledTreeClass_def, codedTreeClass_def, dist_toRootedGHPSpace]
  exact rootedGHPDist_scaledTree_codedTree_le t ha

end TauCeti

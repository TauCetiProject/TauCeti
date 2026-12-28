/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Edgewise.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.LinearExtension.Basic

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Finsupp.Pi
import TauCeti.Data.Fintype.Card.FilterOrder

/-!
# The realization map of an edgewise subdivision

Every vertex `u` of the `k`-th edgewise subdivision of a simplicial complex `K` with linearly
ordered vertices is a monotone `k`-tuple of vertices of `K`. Send it to the average
`edgewisePoint u` of its entries and extend linearly in barycentric coordinates over every
simplex. The entries of the vertices of a face of the subdivision span a face of `K`, so this
lands in the realization of `K`. This file constructs that continuous map
`|K.edgewiseSubdivision k| → |K|` and proves that it is injective.

Injectivity says that a point `y` of `|K|` determines the face of the subdivision carrying a
preimage, together with its barycentric coordinates there. Let `y` be the image of a point with
coordinates `x u > 0` on the vertices `u⁰ < u¹ < ⋯ < uᵐ` of a face. For a vertex `i` of `K`, `k`
times the coordinate sum of `y` over the vertices `≤ i` is `∑ a, x uᵃ * c uᵃ i`, where `c u i` is
the number of entries of `u` that are `≤ i`. Along the chain these counts drop by at most one in
total. So for an offset `θ` in the interval `[x u⁰ + ⋯ + x uᵃ⁻¹, x u⁰ + ⋯ + x uᵃ)`, the count
`c uᵃ i` is the integer `⌈k * (∑ j ≤ i, y j) - θ⌉` for every `i`. Hence `uᵃ` is the unique
monotone tuple with these counts, and is determined by `y` and `θ`. These intervals cover
`[0, 1)`. So the vertices of the face and the intervals, whose lengths are the coordinates, can
be read off from `y`.

The edgewise subdivision is how a smooth triangulation is refined into simplices that are both
small and uniformly fat, which Whitehead's secant approximation needs. Surjectivity of the map,
and the resulting homeomorphism, are proved in
`TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Edgewise.Homeomorph`.

## Main definitions

* `AbstractSimplicialComplex.edgewiseSubdivisionFaceMap`: the map from the closed simplex on a
  face of the edgewise subdivision to the closed simplex on a set `σ` containing the entries of
  its vertices, sending each vertex `u` to `edgewisePoint u`.
* `AbstractSimplicialComplex.edgewiseVertexPoint`: a vertex `a` of a face of the edgewise
  subdivision, placed at `edgewisePoint a` in the closed simplex on such a set `σ`.
* `AbstractSimplicialComplex.edgewiseSubdivisionRealizationMap`: the canonical continuous map
  from the realization of the edgewise subdivision to the realization of `K`.

## Main results

* `AbstractSimplicialComplex.edgewiseSubdivisionRealizationMap_vertex`: a vertex `u` of the
  subdivision is sent to `edgewisePoint u`.
* `AbstractSimplicialComplex.val_edgewiseSubdivisionRealizationMap_eq_linearExtension`: the
  realization map is linear in barycentric coordinates on every closed simplex.
* `AbstractSimplicialComplex.edgewiseSubdivisionRealizationMap_comp_faceInclusion`: on a simplex
  of the subdivision, the realization map is the face map followed by a face inclusion.
* `AbstractSimplicialComplex.support_edgewiseSubdivisionRealizationMap_vertex_subset`: the
  vertices of the carrier of a point are sent into the closed carrier simplex of its image.
* `AbstractSimplicialComplex.continuous_edgewiseSubdivisionRealizationMap`: the realization map
  is continuous.
* `AbstractSimplicialComplex.edgewiseSubdivisionRealizationMap_injective`: the realization map is
  injective.

## References

* H. Freudenthal, *Simplizialzerlegungen von beschränkter Flachheit*, Ann. of Math. 43 (1942),
  580–582.
* G. Segal, *Configuration-spaces and iterated loop-spaces*, Invent. Math. 21 (1973), 213–221,
  Appendix 1.
* H. Edelsbrunner, D. R. Grayson, *Edgewise subdivision of a simplex*, Discrete Comput. Geom. 24
  (2000), 707–719.
-/

public section

noncomputable section

open Finset TauCeti TauCeti.SetLike PreAbstractSimplicialComplex

namespace AbstractSimplicialComplex

variable {ι : Type*} [LinearOrder ι] {K : AbstractSimplicialComplex ι} {k : ℕ}

/-! ### The face map -/

private theorem linearCombination_edgewisePoint_mem {ρ : Finset (K.EdgewiseVertex k)}
    {σ : Finset ι} (hρσ : ∀ u ∈ ρ, ∀ l, u.val l ∈ σ) (x : StandardSimplex ρ) :
    Finsupp.linearCombination ℝ (fun u : K.EdgewiseVertex k => edgewisePoint u.val) x.val ∈
      convexHull ℝ ((fun v => Finsupp.single v (1 : ℝ)) '' (σ : Set ι)) := by
  rw [Finsupp.linearCombination_apply, Finsupp.sum]
  refine (convex_convexHull ℝ _).sum_mem (fun u _ => StandardSimplex.nonneg x u)
    (by simpa [Finsupp.sum] using StandardSimplex.sum_eq_one x) fun u hu => ?_
  exact edgewisePoint_mem_convexHull u.ne_zero
    (hρσ u (StandardSimplex.support_subset x hu))

/-- The map from the closed simplex on a set `ρ` of vertices of the edgewise subdivision to the
closed simplex on a set `σ` of vertices of `K` containing all their entries. It is linear in
barycentric coordinates and sends the vertex `u` to `edgewisePoint u`. -/
def edgewiseSubdivisionFaceMap {ρ : Finset (K.EdgewiseVertex k)} {σ : Finset ι}
    (hρσ : ∀ u ∈ ρ, ∀ l, u.val l ∈ σ) : StandardSimplex ρ → StandardSimplex σ :=
  fun x => ⟨Finsupp.linearCombination ℝ (fun u : K.EdgewiseVertex k => edgewisePoint u.val) x.val,
      by
    simpa only [coe_image] using linearCombination_edgewisePoint_mem hρσ x⟩

/-- The edgewise face map is the linear combination of the points `edgewisePoint u`. -/
@[simp]
theorem edgewiseSubdivisionFaceMap_val {ρ : Finset (K.EdgewiseVertex k)} {σ : Finset ι}
    (hρσ : ∀ u ∈ ρ, ∀ l, u.val l ∈ σ) (x : StandardSimplex ρ) :
    (edgewiseSubdivisionFaceMap hρσ x : ι →₀ ℝ) =
      Finsupp.linearCombination ℝ (fun u : K.EdgewiseVertex k => edgewisePoint u.val) x.val :=
  (rfl)

/-- The coordinates of the edgewise face map: the coordinate at `i` is the combination of the
coordinates at `i` of the points `edgewisePoint u`, weighted by the barycentric coordinates. -/
theorem edgewiseSubdivisionFaceMap_apply {ρ : Finset (K.EdgewiseVertex k)} {σ : Finset ι}
    (hρσ : ∀ u ∈ ρ, ∀ l, u.val l ∈ σ) (x : StandardSimplex ρ) (i : ι) :
    (edgewiseSubdivisionFaceMap hρσ x : ι →₀ ℝ) i = ∑ u ∈ ρ, x.val u * edgewisePoint u.val i := by
  have hsupp : x.val ∈ Finsupp.supported ℝ ℝ (↑ρ : Set (K.EdgewiseVertex k)) :=
    (Finsupp.mem_supported ℝ x.val).mpr (StandardSimplex.support_subset x)
  rw [edgewiseSubdivisionFaceMap_val, Finsupp.linearCombination_apply_of_mem_supported ℝ hsupp]
  simp only [sum_apply, smul_apply, smul_eq_mul]

/-- The edgewise face map is continuous. -/
theorem continuous_edgewiseSubdivisionFaceMap {ρ : Finset (K.EdgewiseVertex k)} {σ : Finset ι}
    (hρσ : ∀ u ∈ ρ, ∀ l, u.val l ∈ σ) : Continuous (edgewiseSubdivisionFaceMap hρσ) := by
  refine continuous_induced_rng.mpr (continuous_pi fun i => ?_)
  simp only [Function.comp_apply, edgewiseSubdivisionFaceMap_apply]
  have hcoe : Continuous fun x : StandardSimplex ρ => (x.val : K.EdgewiseVertex k → ℝ) :=
    continuous_induced_dom
  exact continuous_finsetSum _ fun u _ => ((continuous_apply u).comp hcoe).mul continuous_const

/-- The edgewise face map carries a segment of the closed simplex on `ρ` to the segment between the
images of its endpoints: it is linear in barycentric coordinates. -/
@[simp]
theorem edgewiseSubdivisionFaceMap_lineMap {ρ : Finset (K.EdgewiseVertex k)} {σ : Finset ι}
    (hρσ : ∀ u ∈ ρ, ∀ l, u.val l ∈ σ) (b x : StandardSimplex ρ) (t : unitInterval) :
    edgewiseSubdivisionFaceMap hρσ (StandardSimplex.lineMap b x t) =
      StandardSimplex.lineMap (edgewiseSubdivisionFaceMap hρσ b) (edgewiseSubdivisionFaceMap hρσ x)
        t := by
  apply Subtype.ext
  simp only [edgewiseSubdivisionFaceMap_val, StandardSimplex.coe_lineMap,
    AffineMap.lineMap_apply_module, map_add, map_smul]

/-- The vertex `a` of a simplex `ρ` of the edgewise subdivision, placed at `edgewisePoint a` in
the closed simplex on a set `σ` containing the entries of all vertices of `ρ`. -/
def edgewiseVertexPoint {ρ : Finset (K.EdgewiseVertex k)} {σ : Finset ι}
    (hρσ : ∀ u ∈ ρ, ∀ l, u.val l ∈ σ) (a : ρ) : StandardSimplex σ :=
  ⟨edgewisePoint a.val.val, by
    simpa only [coe_image] using edgewisePoint_mem_convexHull a.val.ne_zero (hρσ a.val a.property)⟩

/-- The placed vertex `edgewiseVertexPoint hρσ a` has coordinates `edgewisePoint a`. -/
@[simp]
theorem coe_edgewiseVertexPoint {ρ : Finset (K.EdgewiseVertex k)} {σ : Finset ι}
    (hρσ : ∀ u ∈ ρ, ∀ l, u.val l ∈ σ) (a : ρ) :
    (edgewiseVertexPoint hρσ a : ι →₀ ℝ) = edgewisePoint a.val.val :=
  (rfl)

/-- The coordinates of the edgewise face map are the combinations of the coordinates of the placed
vertices `edgewiseVertexPoint hρσ a`, weighted by the barycentric coordinates. -/
theorem edgewiseSubdivisionFaceMap_apply_eq_sum_edgewiseVertexPoint
    {ρ : Finset (K.EdgewiseVertex k)} {σ : Finset ι} (hρσ : ∀ u ∈ ρ, ∀ l, u.val l ∈ σ)
    (x : StandardSimplex ρ) (i : ι) :
    (edgewiseSubdivisionFaceMap hρσ x : ι →₀ ℝ) i =
      ∑ a : ρ, x.val a • (edgewiseVertexPoint hρσ a : ι →₀ ℝ) i := by
  rw [edgewiseSubdivisionFaceMap_apply]
  simp only [coe_edgewiseVertexPoint, smul_eq_mul]
  exact (Finset.sum_coe_sort ρ fun a => x.val a * edgewisePoint a.val i).symm

/-! ### The realization map -/

/-- Every entry of a vertex of `ρ` is an entry of some vertex of `ρ`. -/
private theorem mem_biUnion_image (ρ : Finset (K.EdgewiseVertex k)) :
    ∀ u ∈ ρ, ∀ l, u.val l ∈ ρ.biUnion fun u => univ.image u.val :=
  fun u hu l => mem_biUnion.mpr ⟨u, hu, mem_image_of_mem _ (mem_univ l)⟩

private theorem linearCombination_edgewisePoint_mem_realization
    (x : Realization (K.edgewiseSubdivision k)) :
    Finsupp.linearCombination ℝ (fun u : K.EdgewiseVertex k => edgewisePoint u.val) x.val ∈
      (standardGeometricComplex K).space :=
  mem_realization_iff.mpr ⟨_, biUnion_image_mem_of_mem_edgewiseSubdivision (support_mem _ x), by
    simpa only [coe_image] using linearCombination_edgewisePoint_mem (mem_biUnion_image _)
      ⟨x.val, by simpa only [carrier_val] using mem_convexHull_carrier _ x⟩⟩

variable (K k) in
/-- The canonical map from the realization of the `k`-th edgewise subdivision of `K` to the
realization of `K`. It sends each vertex `u` of the subdivision to `edgewisePoint u`, the average
of its entries, and is linear in barycentric coordinates on every simplex. -/
def edgewiseSubdivisionRealizationMap :
    Realization (K.edgewiseSubdivision k) → Realization K :=
  fun x => ⟨(K.edgewiseSubdivision k).linearExtension (fun u => edgewisePoint u.val) x,
    by simpa only [linearExtension_apply] using linearCombination_edgewisePoint_mem_realization x⟩

/-- The edgewise realization map is the linear combination of the points `edgewisePoint u`. -/
@[simp]
theorem edgewiseSubdivisionRealizationMap_val (x : Realization (K.edgewiseSubdivision k)) :
    (edgewiseSubdivisionRealizationMap K k x : ι →₀ ℝ) =
      Finsupp.linearCombination ℝ (fun u : K.EdgewiseVertex k => edgewisePoint u.val) x.val :=
  linearExtension_apply _ x

/-- A vertex `u` of the edgewise subdivision is sent to `edgewisePoint u`, the average of its
entries. -/
theorem edgewiseSubdivisionRealizationMap_vertex (u : K.EdgewiseVertex k) :
    (edgewiseSubdivisionRealizationMap K k (vertex _ u) : ι →₀ ℝ) = edgewisePoint u.val := by
  simp

/-- In barycentric coordinates, the edgewise realization map is the linear extension of its
values at the vertices of the subdivision. -/
theorem val_edgewiseSubdivisionRealizationMap_eq_linearExtension
    (x : Realization (K.edgewiseSubdivision k)) :
    (edgewiseSubdivisionRealizationMap K k x : ι →₀ ℝ) = (K.edgewiseSubdivision k).linearExtension
      (fun u => (edgewiseSubdivisionRealizationMap K k (vertex _ u) : ι →₀ ℝ)) x := by
  rw [linearExtension_apply, edgewiseSubdivisionRealizationMap_val]
  simp only [edgewiseSubdivisionRealizationMap_vertex]

/-- On a simplex `ρ` of the edgewise subdivision whose vertices have their entries in a face `σ`
of `K`, the edgewise realization map is the edgewise face map followed by the face inclusion
of `σ`. -/
theorem edgewiseSubdivisionRealizationMap_comp_faceInclusion (ρ : Face (K.edgewiseSubdivision k))
    (σ : Face K) (hρσ : ∀ u ∈ ρ.val, ∀ l, u.val l ∈ σ.val) :
    edgewiseSubdivisionRealizationMap K k ∘ faceInclusion _ ρ =
      faceInclusion K σ ∘ edgewiseSubdivisionFaceMap hρσ := by
  funext x
  apply Subtype.ext
  simp only [Function.comp_apply, edgewiseSubdivisionRealizationMap_val, faceInclusion_val,
    edgewiseSubdivisionFaceMap_val]

/-- The realization map sends every vertex of the carrier of a point `y` of the subdivision into
the closed carrier simplex of the image of `y`: the barycentric support of the image of such a
vertex lies in the support of the image of `y`. -/
theorem support_edgewiseSubdivisionRealizationMap_vertex_subset
    {y : Realization (K.edgewiseSubdivision k)} {u : K.EdgewiseVertex k}
    (hu : u ∈ y.val.support) :
    (edgewiseSubdivisionRealizationMap K k (vertex _ u)).val.support ⊆
      (edgewiseSubdivisionRealizationMap K k y).val.support := by
  have h := support_subset_support_linearExtension
    (fun u => edgewiseSubdivisionRealizationMap K k (vertex _ u)) hu
  rwa [← val_edgewiseSubdivisionRealizationMap_eq_linearExtension] at h

open Set in
/-- In the original coordinates, the image of a closed subdivided simplex is the convex hull
of the points assigned to its vertices. This statement does not require finitely many original
vertices. -/
theorem range_edgewiseSubdivisionRealizationMap_faceInclusion
    (ρ : Face (K.edgewiseSubdivision k)) :
    range (fun x : StandardSimplex ρ.val =>
      ((edgewiseSubdivisionRealizationMap K k (faceInclusion _ ρ x)).val : ι → ℝ)) =
      convexHull ℝ (range fun a : ρ.val => (edgewisePoint a.val.val : ι → ℝ)) := by
  rw [← range_linearExtension_comp_faceInclusion
    (fun u : K.EdgewiseVertex k => (edgewisePoint u.val : ι → ℝ)) ρ]
  congr 1
  funext x
  simp only [Function.comp_apply, edgewiseSubdivisionRealizationMap_val, linearExtension_apply,
    Finsupp.linearCombination_apply, Finsupp.coe_sum, FunLike.coe_smul]

/-- The edgewise realization map is continuous for the weak topologies on both realizations. -/
theorem continuous_edgewiseSubdivisionRealizationMap :
    Continuous (edgewiseSubdivisionRealizationMap K k) := by
  refine continuous_iff_faceInclusion.mpr fun ρ => ?_
  rw [edgewiseSubdivisionRealizationMap_comp_faceInclusion ρ
    ⟨_, biUnion_image_mem_of_mem_edgewiseSubdivision ρ.property⟩ (mem_biUnion_image ρ.val)]
  exact (continuous_faceInclusion K _).comp
    (continuous_edgewiseSubdivisionFaceMap (mem_biUnion_image ρ.val))

/-! ### Injectivity -/

/-- `k` times the coordinate sum over the vertices `≤ i` of the image of a point of the edgewise
subdivision is the combination of the numbers of entries `≤ i` of the vertices of its carrier. -/
private theorem mul_sum_le_edgewiseSubdivisionRealizationMap
    (x : Realization (K.edgewiseSubdivision k)) (i : ι) :
    (k : ℝ) * Finsupp.linearCombination ℝ (fun j : ι => if j ≤ i then (1 : ℝ) else 0)
        (edgewiseSubdivisionRealizationMap K k x : ι →₀ ℝ) =
      ∑ w ∈ x.val.support, x.val w * #{l | w.val l ≤ i} := by
  rw [edgewiseSubdivisionRealizationMap_val, Finsupp.apply_linearCombination,
    Finsupp.linearCombination_apply, Finsupp.sum, mul_sum]
  refine sum_congr rfl fun w _ => ?_
  have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr w.ne_zero
  rw [Function.comp_apply, linearCombination_edgewisePoint, sum_boole, smul_eq_mul]
  field_simp

open scoped Classical in
/-- Let `c` be a count function on the vertices of the carrier of `x`, `u` a vertex of the carrier,
with `c u ≤ c w ≤ c u + 1` below `u` and `c` constant above `u`. Then the weighted deviation of
`c` from `c u` lies in `[0, ∑ w < u, x w]`. -/
private theorem deviation_bounds_of_forall_card_eq (x : Realization (K.edgewiseSubdivision k))
    {u : K.EdgewiseVertex k} (hu : u ∈ x.val.support) (c : K.EdgewiseVertex k → ℕ)
    (hbelow : ∀ w ∈ x.val.support, w ≤ u → c u ≤ c w ∧ c w ≤ c u + 1)
    (hA : ∀ w ∈ x.val.support, u < w → c w = c u) :
    0 ≤ ∑ w ∈ x.val.support, x.val w * ((c w : ℝ) - c u) ∧
      ∑ w ∈ x.val.support, x.val w * ((c w : ℝ) - c u) ≤ ∑ w ∈ x.val.support with w < u, x.val w
          := by
  have hρ : x.val.support ∈ K.edgewiseSubdivision k := support_mem _ x
  have hx0 (w : K.EdgewiseVertex k) : 0 ≤ x.val w := Realization.nonneg _ x w
  have hD : ∀ w ∈ x.val.support, 0 ≤ x.val w * ((c w : ℝ) - c u) ∧
      x.val w * ((c w : ℝ) - c u) ≤ if w < u then x.val w else 0 := by
    intro w hw
    rcases lt_or_eq_or_lt_of_mem_edgewiseSubdivision hρ hw hu with h | rfl | h
    · obtain ⟨h₁, h₂⟩ := hbelow w hw h.le
      have h₁' : (c u : ℝ) ≤ c w := by exact_mod_cast h₁
      have h₂' : (c w : ℝ) ≤ c u + 1 := by exact_mod_cast h₂
      rw [ite_eq_left h]
      exact ⟨mul_nonneg (hx0 w) (by linarith), mul_le_of_le_one_right (hx0 w) (by linarith)⟩
    · simp
    · simp [hA w hw h, h.not_gt]
  have h₂ := sum_le_sum fun w hw => (hD w hw).2
  rw [← sum_filter] at h₂
  exact ⟨sum_nonneg fun w hw => (hD w hw).1, h₂⟩

open scoped Classical in
/-- Let `c` be a count function on the vertices of the carrier of `x`, `u < w'` vertices of the
carrier with `c w' ≠ c u` and `c w ≤ c w' + 1` on the carrier, `c u ≤ c w ≤ c u + 1` below `u`, and
`c w ≤ c u ≤ c w + 1` above `u`. Then the weighted deviation of `c` from `c u` lies in
`[-∑ w > u, x w, 0]`. -/
private theorem deviation_bounds_of_exists_card_ne (x : Realization (K.edgewiseSubdivision k))
    {u : K.EdgewiseVertex k} (hu : u ∈ x.val.support) (c : K.EdgewiseVertex k → ℕ)
    (hbelow : ∀ w ∈ x.val.support, w ≤ u → c u ≤ c w ∧ c w ≤ c u + 1)
    (habove : ∀ w ∈ x.val.support, u ≤ w → c w ≤ c u ∧ c u ≤ c w + 1)
    {w' : K.EdgewiseVertex k} (hw' : w' ∈ x.val.support) (huw' : u < w')
    (hrise : ∀ w ∈ x.val.support, c w ≤ c w' + 1) (hne : c w' ≠ c u) :
    -∑ w ∈ x.val.support with u < w, x.val w ≤
        ∑ w ∈ x.val.support, x.val w * ((c w : ℝ) - c u) ∧
      ∑ w ∈ x.val.support, x.val w * ((c w : ℝ) - c u) ≤ 0 := by
  have hρ : x.val.support ∈ K.edgewiseSubdivision k := support_mem _ x
  have hx0 (w : K.EdgewiseVertex k) : 0 ≤ x.val w := Realization.nonneg _ x w
  have hw'u : c w' + 1 = c u := by
    have := habove w' hw' huw'.le
    omega
  have hD : ∀ w ∈ x.val.support, -(if u < w then x.val w else 0) ≤ x.val w * ((c w : ℝ) - c u) ∧
      x.val w * ((c w : ℝ) - c u) ≤ 0 := by
    intro w hw
    rcases lt_or_eq_or_lt_of_mem_edgewiseSubdivision hρ hw hu with h | rfl | h
    · have h₁ := (hbelow w hw h.le).1
      have h₂ := hrise w hw
      have hcw : c w = c u := by omega
      simp [hcw, h.not_gt]
    · simp
    · obtain ⟨h₁, h₂⟩ := habove w hw h.le
      have h₁' : (c w : ℝ) ≤ c u := by exact_mod_cast h₁
      have h₂' : (c u : ℝ) ≤ c w + 1 := by exact_mod_cast h₂
      rw [ite_eq_left h]
      constructor
      · nlinarith [hx0 w]
      · exact mul_nonpos_of_nonneg_of_nonpos (hx0 w) (by linarith)
  have h₁ := sum_le_sum fun w hw => (hD w hw).1
  rw [sum_neg_distrib, ← sum_filter] at h₁
  exact ⟨h₁, sum_nonpos fun w hw => (hD w hw).2⟩

open scoped Classical in
/-- Let `x` be a point of the edgewise subdivision, `u` a vertex of its carrier, and `θ` an offset
in the interval `[∑ w < u, x w, ∑ w ≤ u, x w)`. Then `k` times the coordinate sum over the
vertices `≤ i` of the image of `x`, minus `θ`, lies in `(c - 1, c]`, where `c` is the number of
entries of `u` that are `≤ i`. -/
private theorem card_sub_one_lt_and_le (x : Realization (K.edgewiseSubdivision k))
    {u : K.EdgewiseVertex k} (hu : u ∈ x.val.support) {θ : ℝ}
    (hθ : ∑ w ∈ x.val.support with w < u, x.val w ≤ θ)
    (hθ' : θ < ∑ w ∈ x.val.support with w < u, x.val w + x.val u) (i : ι) :
    (#{l | u.val l ≤ i} : ℝ) - 1 < ∑ w ∈ x.val.support, x.val w * #{l | w.val l ≤ i} - θ ∧
      ∑ w ∈ x.val.support, x.val w * #{l | w.val l ≤ i} - θ ≤ #{l | u.val l ≤ i} := by
  set s := x.val.support
  have hρ : s ∈ K.edgewiseSubdivision k := support_mem _ x
  set c : K.EdgewiseVertex k → ℕ := fun w => #{l | w.val l ≤ i}
  have hx0 (w : K.EdgewiseVertex k) : 0 ≤ x.val w := Realization.nonneg _ x w
  have hsum : ∑ w ∈ s, x.val w = 1 := Realization.sum_eq_one _ x
  have hbelow : ∀ w ∈ s, w ≤ u → c u ≤ c w ∧ c w ≤ c u + 1 := fun _ hw hwu =>
    ⟨card_filter_le_card_filter_of_le hwu (p := (· ≤ i)) antitone_le,
      card_filter_le_card_filter_add_one_of_mem_edgewiseSubdivision hρ hw hu
        (p := (· ≤ i)) antitone_le⟩
  have habove : ∀ w ∈ s, u ≤ w → c w ≤ c u ∧ c u ≤ c w + 1 := fun _ hw huw =>
    ⟨card_filter_le_card_filter_of_le huw (p := (· ≤ i)) antitone_le,
      card_filter_le_card_filter_add_one_of_mem_edgewiseSubdivision hρ hu hw
        (p := (· ≤ i)) antitone_le⟩
  -- The mass of `x` splits into the parts below `u`, at `u`, and above `u`.
  have hsplit : ∑ w ∈ s with w < u, x.val w + x.val u + ∑ w ∈ s with u < w, x.val w = 1 := by
    rw [← hsum, sum_filter, sum_filter, ← sum_ite_eq_of_mem' s u (fun w => x.val w) hu,
      ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun w hw => ?_
    rcases lt_or_eq_or_lt_of_mem_edgewiseSubdivision hρ hw hu with h | rfl | h
    · simp [h, h.ne, h.not_gt]
    · simp
    · simp [h, h.ne', h.not_gt]
  have hT0 : 0 ≤ ∑ w ∈ s with w < u, x.val w := sum_nonneg fun w _ => hx0 w
  have hR0 : 0 ≤ ∑ w ∈ s with u < w, x.val w := sum_nonneg fun w _ => hx0 w
  -- The combination of counts is `c u` plus the weighted deviations from `c u`.
  have hdev : ∑ w ∈ s, x.val w * (c w : ℝ) =
      c u + ∑ w ∈ s, x.val w * ((c w : ℝ) - c u) := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hsum, one_mul, add_sub_cancel]
  rw [hdev]
  by_cases hA : ∀ w ∈ s, u < w → c w = c u
  · -- No count drops above `u`, so the deviation lies in `[0, ∑ w < u, x w]`.
    have := deviation_bounds_of_forall_card_eq x hu c hbelow hA
    constructor <;> linarith
  · -- Some count drops above `u`, so none rises below `u`, and the deviation lies in
    -- `[-∑ w > u, x w, 0]`.
    push Not at hA
    obtain ⟨w', hw', huw', hne⟩ := hA
    have := deviation_bounds_of_exists_card_ne x hu c hbelow habove hw' huw'
      (fun w hw => card_filter_le_card_filter_add_one_of_mem_edgewiseSubdivision hρ hw hw'
        (p := (· ≤ i)) antitone_le) hne
    constructor <;> linarith

open scoped Classical in
/-- The intervals `[∑ w < u, x w, ∑ w ≤ u, x w)`, for the vertices `u` of the carrier of a point
`x` of the edgewise subdivision, cover `[0, 1)`. -/
private theorem exists_mem_support_sum_le_lt (x : Realization (K.edgewiseSubdivision k))
    {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1) :
    ∃ u ∈ x.val.support, ∑ w ∈ x.val.support with w < u, x.val w ≤ θ ∧
      θ < ∑ w ∈ x.val.support with w < u, x.val w + x.val u := by
  set s := x.val.support
  have hρ : s ∈ K.edgewiseSubdivision k := support_mem _ x
  have hsum : ∑ w ∈ s, x.val w = 1 := Realization.sum_eq_one _ x
  have hle (u) (hu : u ∈ s) : ∑ w ∈ s with w ≤ u, x.val w = ∑ w ∈ s with w < u, x.val w + x.val u
      := by
    rw [show {w ∈ s | w ≤ u} = insert u {w ∈ s | w < u} by
      ext w
      simp only [mem_filter, mem_insert, le_iff_lt_or_eq]
      constructor
      · rintro ⟨hw, h | rfl⟩
        exacts [Or.inr ⟨hw, h⟩, Or.inl rfl]
      · rintro (rfl | ⟨hw, h⟩)
        exacts [⟨hu, Or.inr rfl⟩, ⟨hw, Or.inl h⟩],
      sum_insert (by simp), add_comm]
  -- A minimal vertex has nothing below it; take the largest vertex whose interval starts by `θ`.
  obtain ⟨m, hm⟩ := Finset.exists_minimal (mem_edgewiseSubdivision_iff.mp hρ).1
  obtain ⟨u, hu⟩ := Finset.exists_maximal (s := {u ∈ s | ∑ w ∈ s with w < u, x.val w ≤ θ})
    ⟨m, mem_filter.mpr ⟨hm.prop, by
      rw [filter_eq_empty_iff.mpr fun w hw hwm => hwm.not_ge (hm.2 hw hwm.le), sum_empty]
      exact hθ₀⟩⟩
  obtain ⟨hus, huθ⟩ := mem_filter.mp hu.prop
  refine ⟨u, hus, huθ, lt_of_not_ge fun hlt => ?_⟩
  rcases {w ∈ s | u < w}.eq_empty_or_nonempty with hB | hB
  · -- Every vertex is at most `u`, so the interval of `u` ends at `1`.
    have hall : {w ∈ s | w ≤ u} = s := filter_true_of_mem fun w hw => by
      rcases lt_or_eq_or_lt_of_mem_edgewiseSubdivision hρ hw hus with h | rfl | h
      · exact h.le
      · exact le_rfl
      · exact absurd h (filter_eq_empty_iff.mp hB hw)
    rw [← hle u hus, hall, hsum] at hlt
    linarith
  · -- The next vertex `w` after `u` has its interval starting where that of `u` ends.
    obtain ⟨w, hw⟩ := Finset.exists_minimal hB
    obtain ⟨hws, huw⟩ := mem_filter.mp hw.prop
    have heq : {w' ∈ s | w' < w} = {w' ∈ s | w' ≤ u} := by
      ext w'
      simp only [mem_filter]
      refine ⟨fun ⟨hw's, hw'w⟩ => ⟨hw's, ?_⟩, fun ⟨hw's, hw'u⟩ => ⟨hw's, hw'u.trans_lt huw⟩⟩
      rcases lt_or_eq_or_lt_of_mem_edgewiseSubdivision hρ hw's hus with h | rfl | h
      · exact h.le
      · exact le_rfl
      · exact absurd (hw.2 (mem_filter.mpr ⟨hw's, h⟩) hw'w.le) hw'w.not_ge
    have hwθ : ∑ w' ∈ s with w' < w, x.val w' ≤ θ := by
      rw [heq, hle u hus]
      exact hlt
    exact huw.not_ge (hu.2 (mem_filter.mpr ⟨hws, hwθ⟩) huw.le)

/-- A vertex of the edgewise subdivision is determined by a real vector `z` and an offset `θ` for
which, for every `i`, `z i - θ` lies in `(c - 1, c]`, where `c` is the number of its entries
`≤ i`. -/
private theorem eq_of_card_sub_one_lt_and_le {u w : K.EdgewiseVertex k} {z : ι → ℝ} {θ : ℝ}
    (hu : ∀ i, (#{l | u.val l ≤ i} : ℝ) - 1 < z i - θ ∧ z i - θ ≤ #{l | u.val l ≤ i})
    (hw : ∀ i, (#{l | w.val l ≤ i} : ℝ) - 1 < z i - θ ∧ z i - θ ≤ #{l | w.val l ≤ i}) :
    u = w := by
  -- Both counts are the least integer `≥ z i - θ`, and a monotone tuple is determined by its
  -- counts.
  have hle (u w : K.EdgewiseVertex k)
      (hu : ∀ i, (#{l | u.val l ≤ i} : ℝ) - 1 < z i - θ ∧ z i - θ ≤ #{l | u.val l ≤ i})
      (hw : ∀ i, (#{l | w.val l ≤ i} : ℝ) - 1 < z i - θ ∧ z i - θ ≤ #{l | w.val l ≤ i}) :
      u ≤ w := fun j => by
    have h : (#{l | w.val l ≤ w.val j} : ℝ) < #{l | u.val l ≤ w.val j} + 1 := by
      linarith [hu (w.val j), hw (w.val j)]
    have h' : #{l | w.val l ≤ w.val j} ≤ #{l | u.val l ≤ w.val j} :=
      Nat.lt_add_one_iff.mp (by exact_mod_cast h)
    exact (Tuple.lt_card_le_iff_apply_le_of_monotone u.property.1).mp
      (((Tuple.lt_card_le_iff_apply_le_of_monotone w.property.1).mpr le_rfl).trans_le h')
  exact le_antisymm (hle u w hu hw) (hle w u hw hu)

open scoped Classical in
/-- If two points of the edgewise subdivision have the same image, then every vertex `u` of the
carrier of the first is a vertex of the carrier of the second, and its interval
`[∑ w < u, x w, ∑ w ≤ u, x w)` for the first is contained in that for the second. -/
private theorem mem_support_and_Ico_subset {x x' : Realization (K.edgewiseSubdivision k)}
    (h : edgewiseSubdivisionRealizationMap K k x = edgewiseSubdivisionRealizationMap K k x')
    {u : K.EdgewiseVertex k} (hu : u ∈ x.val.support) :
    u ∈ x'.val.support ∧
      Set.Ico (∑ w ∈ x.val.support with w < u, x.val w)
          (∑ w ∈ x.val.support with w < u, x.val w + x.val u) ⊆
        Set.Ico (∑ w ∈ x'.val.support with w < u, x'.val w)
          (∑ w ∈ x'.val.support with w < u, x'.val w + x'.val u) := by
  -- Every offset `θ` in the interval of `u` for `x` lies in the interval of some vertex `w` for
  -- `x'`, and the counts of both `u` and `w` are then determined by the common image.
  have key : ∀ θ ∈ Set.Ico (∑ w ∈ x.val.support with w < u, x.val w)
      (∑ w ∈ x.val.support with w < u, x.val w + x.val u), u ∈ x'.val.support ∧
        θ ∈ Set.Ico (∑ w ∈ x'.val.support with w < u, x'.val w)
          (∑ w ∈ x'.val.support with w < u, x'.val w + x'.val u) := by
    rintro θ ⟨hθ, hθ'⟩
    have hsplit : ∑ w ∈ x.val.support with w < u, x.val w + x.val u ≤ 1 := by
      refine (?_ : _ ≤ ∑ w ∈ x.val.support, x.val w).trans_eq (Realization.sum_eq_one _ x)
      rw [← sum_filter_add_sum_filter_not x.val.support (· < u)]
      gcongr
      · exact single_le_sum (fun w _ => Realization.nonneg _ x w)
          (mem_filter.mpr ⟨hu, lt_irrefl u⟩)
    obtain ⟨w, hw, hwθ, hwθ'⟩ := exists_mem_support_sum_le_lt x'
      ((sum_nonneg fun w _ => Realization.nonneg _ x w).trans hθ) (hθ'.trans_le hsplit)
    have hcu := card_sub_one_lt_and_le x hu hθ hθ'
    have hcw := card_sub_one_lt_and_le x' hw hwθ hwθ'
    simp only [← mul_sum_le_edgewiseSubdivisionRealizationMap, h] at hcu hcw
    obtain rfl := eq_of_card_sub_one_lt_and_le hcw hcu
    exact ⟨hw, hwθ, hwθ'⟩
  exact ⟨(key _ ⟨le_rfl, lt_add_of_pos_right _ (Realization.pos_of_mem_support _ x hu)⟩).1,
    fun θ hθ => (key θ hθ).2⟩

/-- The edgewise realization map is injective: a point of the realization of `K` determines the
simplex of the edgewise subdivision carrying a preimage, and its barycentric coordinates
there. -/
theorem edgewiseSubdivisionRealizationMap_injective :
    Function.Injective (edgewiseSubdivisionRealizationMap K k) := by
  classical
  intro x x' h
  refine Subtype.ext (Finsupp.ext fun u => ?_)
  by_cases hu : u ∈ x.val.support
  · obtain ⟨hu', h₁⟩ := mem_support_and_Ico_subset h hu
    obtain ⟨-, h₂⟩ := mem_support_and_Ico_subset h.symm hu'
    have hpos := Realization.pos_of_mem_support _ x hu
    have := (Set.Ico_eq_Ico_iff (Or.inl (lt_add_of_pos_right _ hpos))).mp (h₁.antisymm h₂)
    linarith [this.1, this.2]
  · have hu' : u ∉ x'.val.support := fun hu' => hu (mem_support_and_Ico_subset h.symm hu').1
    rw [Finsupp.notMem_support_iff.mp hu, Finsupp.notMem_support_iff.mp hu']

end AbstractSimplicialComplex

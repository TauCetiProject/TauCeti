/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.Homotopy.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Basic
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Topology.Homotopy.Affine
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.LinearExtension.Basic
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.PartitionOfUnity
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.SimplicialApproximation
import TauCeti.Topology.PartitionOfUnity.Shrink

/-!
# Polyhedra and open subsets of normed spaces

The realization `|K|` of an abstract simplicial complex, with the weak topology, is in general not
metrizable, so it does not embed in a normed space. Up to homotopy it is nevertheless a retract of
an open subset of a real normed space, and conversely every such open subset is up to homotopy a
retract of a polyhedron.

* A polyhedron `|K|` is dominated by an open subset `U` of a normed space
  (`TauCeti.AbstractSimplicialComplex.exists_isOpen_homotopic_id`). The barycentric coordinates map
  `|K|` continuously to the bounded real functions on the vertex set. The functions which exceed
  half of their norm only at the vertices of a face, uniformly, form an open neighbourhood `U` of
  the image. Subtracting half of the norm from the coordinates and normalizing defines a map
  `U → |K|`, and the composite `|K| → U → |K|` moves each point inside its closed simplex.
* An open subset `U` of a normed space is dominated by a polyhedron
  (`IsOpen.exists_realization_homotopic_id`). Cover `U` by balls so small that any finite family of
  them with a common point has its centres in a convex subset of `U` which also contains that point.
  A partition of unity subordinate to the cover maps `U` to the nerve, the centres of the balls map
  the nerve back to `U`, linearly on simplices, and the composite of the two maps is joined to the
  identity of `U` by straight lines.

## Main results

* `TauCeti.AbstractSimplicialComplex.exists_isOpen_homotopic_id`: every polyhedron is dominated by
  an open subset of a real normed space.
* `IsOpen.exists_realization_homotopic_id`: every open subset of a real normed space is dominated by
  a polyhedron.
* `Topology.IsOpenEmbedding.exists_realization_homotopic_id`: so is every space with an open
  embedding into a real normed space.

## References

* J. Milnor, *On spaces having the homotopy type of a CW-complex*, Trans. Amer. Math. Soc. 90
  (1959), 272–280, Theorem 2.
* R. S. Palais, *Homotopy theory of infinite dimensional manifolds*, Topology 5 (1966), 1–16.
-/

public section

open Set Metric AbstractSimplicialComplex Topology
open scoped ENNReal

universe u

namespace TauCeti

/-! ### Polyhedra -/

variable {ι : Type u}

/-- The Banach space of bounded real functions on the vertex set. -/
private abbrev Coord (ι : Type u) := lp (fun _ : ι ↦ ℝ) ∞

private theorem abs_apply_sub_le (x y : Coord ι) (w : ι) : |x w| ≤ |y w| + dist x y := by
  have h := lp.norm_apply_le_norm ENNReal.top_ne_zero (x - y) w
  rw [← dist_eq_norm, FunLike.coe_sub, Pi.sub_apply, Real.norm_eq_abs] at h
  linarith [abs_sub_abs_le_abs_sub (x w) (y w)]

/-- The nonzero bounded functions whose coordinates outside some face of `K` stay below half of the
norm by a fixed positive amount: an open neighbourhood of the points of `|K|`. -/
private def coordNhd (K : AbstractSimplicialComplex ι) : Set (Coord ι) :=
  {x | x ≠ 0 ∧ ∃ s ∈ K, ∃ ε > 0, ∀ w ∉ s, |x w| + ε ≤ ‖x‖ / 2}

private theorem eventually_add_half_le {x : Coord ι}
    {s : Finset ι} {ε : ℝ} (hε : 0 < ε) (h : ∀ w ∉ s, |x w| + ε ≤ ‖x‖ / 2) :
    ∀ᶠ y in 𝓝 x, ∀ w ∉ s, |y w| + ε / 2 ≤ ‖y‖ / 2 := by
  filter_upwards [ball_mem_nhds x (show 0 < ε / 4 by positivity)] with y hy w hw
  have h₁ := abs_apply_sub_le y x w
  have h₂ : ‖x‖ - ‖y‖ ≤ dist y x := by
    rw [dist_comm, dist_eq_norm]; exact norm_sub_norm_le x y
  linarith [h w hw, mem_ball.1 hy]

private theorem isOpen_coordNhd (K : AbstractSimplicialComplex ι) : IsOpen (coordNhd K) := by
  refine isOpen_iff_mem_nhds.2 fun x ⟨hx, s, hs, ε, hε, h⟩ ↦ ?_
  filter_upwards [isOpen_ne.mem_nhds hx, eventually_add_half_le hε h] with y hy hy'
  exact ⟨hy, s, hs, ε / 2, half_pos hε, hy'⟩

/-- The absolute value of the coordinate at the vertex `w`. -/
private def coord (K : AbstractSimplicialComplex ι) (w : ι) : C(coordNhd K, ℝ) :=
  ⟨fun x ↦ |x.val w|, continuous_iff_continuousAt.2 fun x ↦ by
    refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
    filter_upwards [ball_mem_nhds x hε] with y hy
    rw [Real.dist_eq, abs_sub_lt_iff]
    have h₁ := abs_apply_sub_le y.val x.val w
    have h₂ := abs_apply_sub_le x.val y.val w
    have h₃ : dist y.val x.val < ε := hy
    rw [dist_comm] at h₂
    constructor <;> linarith⟩

private theorem exists_half_norm_lt {x : Coord ι} (hx : x ≠ 0) : ∃ w, ‖x‖ / 2 < |x w| := by
  by_contra! h
  have := lp.norm_le_of_forall_le (half_pos (norm_pos_iff.2 hx)).le
    fun w ↦ (Real.norm_eq_abs _).trans_le (h w)
  linarith [norm_pos_iff.2 hx]

open scoped Classical in
/-- The point of `|K|` read as the bounded function of its barycentric coordinates. -/
private noncomputable def realizationCoord (K : AbstractSimplicialComplex ι) (y : Realization K) :
    Coord ι :=
  K.linearExtension (fun v ↦ lp.single ∞ v (1 : ℝ)) y

private theorem realizationCoord_apply (K : AbstractSimplicialComplex ι) (y : Realization K)
    (w : ι) : realizationCoord K y w = y.val w := by
  classical
  have h (a : ι →₀ ℝ) : (Finsupp.linearCombination ℝ (fun v ↦ lp.single ∞ v (1 : ℝ)) a :
      Coord ι) w = a w := by
    induction a using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp [ha, hb]
    | single v c =>
      rw [Finsupp.linearCombination_single, FunLike.coe_smul, Pi.smul_apply, lp.single_apply]
      simp [Pi.single_apply, Finsupp.single_apply]
  rw [realizationCoord, linearExtension_apply]
  exact h y.val

private theorem realizationCoord_mem (K : AbstractSimplicialComplex ι) (y : Realization K) :
    realizationCoord K y ∈ coordNhd K := by
  have h0 : realizationCoord K y ≠ 0 := fun h ↦ by
    obtain ⟨v, hv⟩ := support_nonempty K y
    exact Finsupp.mem_support_iff.1 hv (by rw [← realizationCoord_apply, h]; rfl)
  refine ⟨h0, y.val.support, support_mem K y, _, half_pos (norm_pos_iff.2 h0), fun w hw ↦ ?_⟩
  rw [realizationCoord_apply, Finsupp.notMem_support_iff.1 hw, abs_zero, zero_add]

/-- **A polyhedron is dominated by an open subset of a normed space.** For every abstract simplicial
complex `K` there are an open subset `U` of a real normed space and maps `i : |K| → U` and
`r : U → |K|` with `r ∘ i ≃ id`. -/
theorem AbstractSimplicialComplex.exists_isOpen_homotopic_id (K : AbstractSimplicialComplex ι) :
    ∃ (E : Type u) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (U : Set E) (_ : IsOpen U)
      (i : C(Realization K, U)) (r : C(U, Realization K)),
      (r.comp i).Homotopic (.id _) := by
  let m : C(coordNhd K, ℝ) := ⟨fun x ↦ ‖x.val‖, by fun_prop⟩
  have hlt (x : coordNhd K) : ∃ i, m x / 2 < coord K i x := exists_half_norm_lt x.property.1
  have hlf : LocallyFinite fun i ↦ Function.support (halfThresholdTrunc (coord K) m i) := by
    intro x
    obtain ⟨-, s, -, ε, hε, h⟩ := x.property
    refine ⟨_, continuousAt_subtypeVal.eventually (eventually_add_half_le hε h),
      s.finite_toSet.subset ?_⟩
    rintro w ⟨y, hyw, hy⟩
    by_contra hw
    have h₁ := mem_support_halfThresholdTrunc_iff.1 hyw
    have h₂ : |y.val w| + ε / 2 ≤ ‖y.val‖ / 2 := hy w hw
    have h₃ : ‖y.val‖ / 2 < |y.val w| := h₁
    linarith
  let ρ := PartitionOfUnity.shrinkOfThreshold (coord K) m hlf hlt
  have hρ (x : coordNhd K) (w : ι) : w ∈ ρ.finsupport x ↔ ‖x.val‖ / 2 < |x.val w| := by
    rw [ρ.mem_finsupport]
    exact Set.ext_iff.1 (PartitionOfUnity.support_shrinkOfThreshold (coord K) m hlf hlt w) x
  have hK (x : coordNhd K) : ρ.finsupport x ∈ K := by
    obtain ⟨-, s, hs, ε, hε, h⟩ := x.property
    refine K.isRelLowerSet_faces.mem_of_le hs (fun w hw ↦ ?_)
      ((hlt x).imp fun w hw ↦ (hρ x w).2 hw)
    by_contra hws
    linarith [h w hws, (hρ x w).1 hw]
  classical
  let i : C(Realization K, coordNhd K) := ⟨fun y ↦ ⟨_, realizationCoord_mem K y⟩,
    (continuous_linearExtension _).subtype_mk _⟩
  have hi (y : Realization K) (w : ι) : (i y).val w = y.val w := realizationCoord_apply K y w
  refine ⟨Coord ι, inferInstance, inferInstance, coordNhd K, isOpen_coordNhd K, i,
    ρ.toRealization hK, ⟨affineHomotopy _ _ fun y ↦ ?_⟩⟩
  have hsub : (ρ.toRealization hK (i y)).val.support ⊆ y.val.support := fun w hw ↦ by
    have h := (hρ (i y) w).1 (by simpa using hw)
    rw [hi] at h
    exact Finsupp.mem_support_iff.2 (abs_pos.1 (lt_of_le_of_lt (by positivity) h))
  exact (Finset.union_eq_right.2 hsub).symm ▸ support_mem K y

/-! ### Open subsets of normed spaces -/

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E}

/-- The finite nonempty sets of points of `U` for which the balls of radius `r x / 3` about their
members `x` have a common point, a simplicial complex with vertex set `U`. -/
private def ballNerve (r : U → ℝ) (hr : ∀ x, 0 < r x) : AbstractSimplicialComplex U where
  faces := {s | s.Nonempty ∧ ∃ z : E, ∀ x ∈ s, dist z x < r x / 3}
  isRelLowerSet_faces := by
    refine fun s hs ↦ ⟨hs.1, fun t hts ht ↦ ⟨ht, ?_⟩⟩
    obtain ⟨-, z, hz⟩ := hs
    exact ⟨z, fun x hx ↦ hz x (hts hx)⟩
  singleton_mem v := ⟨by simp, v, by simpa using hr v⟩

private theorem exists_convex {r : U → ℝ} (hrU : ∀ x : U, ball (x : E) (r x) ⊆ U)
    {s : Finset U} (hs : s.Nonempty) {z : E} (hz : ∀ x ∈ s, dist z x < r x / 3) :
    ∃ C ⊆ U, Convex ℝ C ∧ z ∈ C ∧ ∀ x ∈ s, (x : E) ∈ C := by
  obtain ⟨m, hm, hmax⟩ := s.exists_max_image r hs
  have hzm := hz m hm
  refine ⟨ball (m : E) (r m), hrU m, convex_ball _ _, ?_, fun x hx ↦ ?_⟩
  · rw [mem_ball]
    linarith [dist_nonneg (x := z) (y := (m : E))]
  · have h₁ := hz x hx
    have h₂ := hmax x hx
    have h₃ := dist_triangle_left (x : E) m z
    rw [mem_ball]
    linarith [dist_nonneg (x := z) (y := (m : E))]

/-- **An open subset of a normed space is dominated by a polyhedron.** For every open subset `U` of
a real normed space there are an abstract simplicial complex `K` with vertex set `U` and maps
`u : U → |K|` and `v : |K| → U` with `v ∘ u ≃ id`. -/
theorem _root_.IsOpen.exists_realization_homotopic_id (hU : IsOpen U) :
    ∃ (K : AbstractSimplicialComplex U) (u : C(U, Realization K)) (v : C(Realization K, U)),
      (v.comp u).Homotopic (.id U) := by
  choose r hr hrU using fun x : U ↦ Metric.isOpen_iff.1 hU x x.property
  let K := ballNerve r hr
  let V (x : U) : Set U := {z | dist (z : E) x < r x / 3}
  have hV (x : U) : IsOpen (V x) :=
    isOpen_lt (continuous_subtypeVal.dist continuous_const) continuous_const
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ V hV
    fun z _ ↦ mem_iUnion.2 ⟨z, by simpa [V] using hr z⟩
  have hρV (z x : U) (hx : x ∈ ρ.finsupport z) : dist (z : E) x < r x / 3 :=
    hρ x (subset_tsupport _ ((ρ.mem_finsupport z).1 hx))
  have hne (z : U) : (ρ.finsupport z).Nonempty :=
    let ⟨x, hx⟩ := ρ.exists_pos (mem_univ z); ⟨x, (ρ.mem_finsupport z).2 hx.ne'⟩
  have hK (z : U) : ρ.finsupport z ∈ K := ⟨hne z, z, hρV z⟩
  let u : C(U, Realization K) := ρ.toRealization hK
  have hvU (y : Realization K) : K.linearExtension ((↑) : U → E) y ∈ U := by
    obtain ⟨hs, z, hz⟩ := support_mem K y
    obtain ⟨C, hCU, hC, -, hsC⟩ := exists_convex hrU hs hz
    exact hCU (hC.linearExtension_mem hsC)
  let v : C(Realization K, U) :=
    ⟨fun y ↦ ⟨_, hvU y⟩, (continuous_linearExtension _).subtype_mk _⟩
  let ι : C(U, E) := ⟨Subtype.val, continuous_subtypeVal⟩
  let H := ContinuousMap.Homotopy.affine (ι.comp (v.comp u)) ι
  have hH (p) : H p ∈ U := by
    obtain ⟨C, hCU, hC, hzC, hsC⟩ := exists_convex hrU (hne p.2) (hρV p.2)
    have h₁ : K.linearExtension ((↑) : U → E) (u p.2) ∈ C :=
      hC.linearExtension_mem (by simpa [u] using hsC)
    have h₂ : H p ∈ segment ℝ (K.linearExtension ((↑) : U → E) (u p.2)) (p.2 : E) := by
      rw [← Path.range_segment]
      exact mem_range_self p.1
    exact hCU (hC.segment_subset h₁ hzC h₂)
  exact ⟨K, u, v,
    ⟨{ toFun p := ⟨H p, hH p⟩
       continuous_toFun := H.continuous.subtype_mk _
       map_zero_left z := Subtype.ext (H.apply_zero z)
       map_one_left z := Subtype.ext (H.apply_one z) }⟩⟩

/-- A space `Z` with an open embedding into a real normed space is dominated by a polyhedron: there
are an abstract simplicial complex `K` and maps `u : Z → |K|` and `v : |K| → Z` with
`v ∘ u ≃ id`. -/
theorem _root_.Topology.IsOpenEmbedding.exists_realization_homotopic_id {Z : Type*}
    [TopologicalSpace Z] {f : Z → E} (hf : IsOpenEmbedding f) :
    ∃ (κ : Type u) (K : AbstractSimplicialComplex κ) (u : C(Z, Realization K))
      (v : C(Realization K, Z)), (v.comp u).Homotopic (.id Z) := by
  obtain ⟨K, u, v, h⟩ := hf.isOpen_range.exists_realization_homotopic_id
  let e : Z ≃ₜ range f := hf.toHomeomorph
  refine ⟨_, K, u.comp e.toContinuousMap, e.symm.toContinuousMap.comp v, ?_⟩
  have h' := ((ContinuousMap.Homotopic.refl e.symm.toContinuousMap).comp h).comp
    (.refl e.toContinuousMap)
  rwa [ContinuousMap.comp_id, Homeomorph.symm_comp_toContinuousMap] at h'

end TauCeti

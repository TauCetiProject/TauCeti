/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Basic
public import Mathlib.Topology.OpenPartialHomeomorph.Defs
public import TauCeti.Analysis.Convex.CoordinateSimplex

/-!
# The affine chart of an open simplex of a polyhedron

Let `p : Fin (q + 1) ↪ ι` be an injective enumeration of a face `σ = {p 0, …, p q}` of an abstract
simplicial complex `K`, an ordered `q`-simplex of `K`. The **open simplex** of `σ` consists of the
points of `|K|` with support exactly `σ`. It is not open in `|K|` when `σ` is a proper face of a
larger simplex, but it is open in the `q`-skeleton `|K⁽q⁾|`, the subspace of points with at most
`q + 1` nonzero barycentric coordinates: there it is the set of points whose coordinates at the
vertices of `σ` are positive. Reading off the coordinates at `p 1, …, p q` identifies it with the
interior of the coordinate simplex (`TauCeti.coordinateSimplex`)

`{z : Fin q → ℝ | (∀ i, 0 < z i) ∧ ∑ i, z i < 1}`,

the inverse sending `z` to the point with coordinate `z i` at `p (i + 1)` and `1 - ∑ i, z i` at
`p 0` (`AbstractSimplicialComplex.openSimplexChart`). This is an open partial homeomorphism from
`|K⁽q⁾|` to `ℝ^q`, affine in barycentric coordinates, so maps of `|K|` that preserve the
skeleta can be read near the open `q`-simplices in Euclidean coordinates. The order of the
vertices fixes the orientation of the chart.

A point of `|K|` supported in `σ` is determined by its coordinates at `p 1, …, p q`, since its
coordinate at `p 0` is `1` minus their sum
(`AbstractSimplicialComplex.Realization.apply_zero_eq_one_sub_sum`).

## Main definitions

* `AbstractSimplicialComplex.openSimplexChart`: the chart of the open simplex of an ordered
  simplex, defined on the skeleton of its dimension.

## Main results

* `AbstractSimplicialComplex.mem_openSimplexChart_source_iff`: the source of the chart is the open
  simplex, the points of the skeleton with support `σ`.
* `AbstractSimplicialComplex.openSimplexChart_symm_apply_zero`,
  `AbstractSimplicialComplex.openSimplexChart_symm_apply_succ`: the coordinates of the inverse
  chart.
-/

public section

noncomputable section

open Set Topology

namespace AbstractSimplicialComplex

variable {ι : Type*} {K : AbstractSimplicialComplex ι} {q : ℕ} {p : Fin (q + 1) ↪ ι}

attribute [local instance] Classical.decEq

/-- The coordinates of a point supported on the vertices of an ordered simplex `p`, at the
vertices `p 1, …, p q`, determine its coordinate at `p 0`: the coordinates sum to `1`. -/
theorem Realization.apply_zero_eq_one_sub_sum {x : Realization K}
    (hx : x.val.support ⊆ Finset.univ.map p) :
    x.val (p 0) = 1 - ∑ i : Fin q, x.val (p i.succ) := by
  have h := Realization.sum_eq_one_of_support_subset K x hx
  rw [Finset.sum_map, Fin.sum_univ_succ] at h
  linarith

/-- Two points supported on the vertices of an ordered simplex `p` that have the same coordinates
at `p 1, …, p q` are equal. -/
theorem Realization.eq_of_forall_apply_succ_eq {x y : Realization K}
    (hx : x.val.support ⊆ Finset.univ.map p) (hy : y.val.support ⊆ Finset.univ.map p)
    (h : ∀ i : Fin q, x.val (p i.succ) = y.val (p i.succ)) : x = y := by
  refine Subtype.ext (Finsupp.ext fun v ↦ ?_)
  by_cases hv : v ∈ Finset.univ.map p
  · obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hv
    induction j using Fin.cases with
    | zero =>
      rw [Realization.apply_zero_eq_one_sub_sum hx, Realization.apply_zero_eq_one_sub_sum hy,
        Finset.sum_congr rfl fun i _ ↦ h i]
    | succ i => exact h i
  · rw [Finsupp.notMem_support_iff.mp fun h ↦ hv (hx h),
      Finsupp.notMem_support_iff.mp fun h ↦ hv (hy h)]

/-- Let `x` and `y` be supported on the vertices of an ordered simplex `p`. If the coordinates of
`y` at `p 1, …, p q` are those of the point at parameter `t` on the segment from the barycentre of
the simplex to `x`, then so is its coordinate at `p 0`. -/
theorem Realization.apply_eq_of_forall_apply_succ_eq {x y : Realization K}
    (hx : x.val.support ⊆ Finset.univ.map p) (hy : y.val.support ⊆ Finset.univ.map p) {t : ℝ}
    (hxy : ∀ i : Fin q, y.val (p i.succ) = (1 - t) * ((q : ℝ) + 1)⁻¹ + t * x.val (p i.succ))
    (j : Fin (q + 1)) : y.val (p j) = (1 - t) * ((q : ℝ) + 1)⁻¹ + t * x.val (p j) := by
  induction j using Fin.cases with
  | zero =>
    rw [Realization.apply_zero_eq_one_sub_sum hy, Realization.apply_zero_eq_one_sub_sum hx,
      Finset.sum_congr rfl fun i _ ↦ hxy i, Finset.sum_add_distrib, Finset.sum_const,
      ← Finset.mul_sum, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  | succ i => exact hxy i

/-- A point with at most `q + 1` nonzero coordinates whose coordinates at the vertices of an
ordered `q`-simplex `p` are positive is supported exactly on those vertices. -/
theorem Realization.support_eq_map_of_forall_pos {x : Realization K}
    (hx : x.val.support.card ≤ q + 1) (hpos : ∀ j, 0 < x.val (p j)) :
    x.val.support = Finset.univ.map p := by
  have hsub : Finset.univ.map p ⊆ x.val.support := fun v hv ↦ by
    obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hv
    exact Finsupp.mem_support_iff.mpr (hpos j).ne'
  exact (Finset.eq_of_subset_of_card_le hsub (by simpa using hx)).symm

/-- The barycentric coordinates `1 - ∑ i, z i, z 0, …, z (q - 1)` of the point of the closed
simplex of `p` with chart coordinates `z`. -/
private def simplexWeights (z : Fin q → ℝ) : Fin (q + 1) → ℝ :=
  Fin.cons (1 - ∑ i, z i) z

/-- The point of `ι →₀ ℝ` with coordinate `z i` at `p i.succ` and `1 - ∑ i, z i` at `p 0`. -/
private def simplexPoint (p : Fin (q + 1) ↪ ι) (z : Fin q → ℝ) : ι →₀ ℝ :=
  ∑ j, Finsupp.single (p j) (simplexWeights z j)

private theorem simplexPoint_apply_map (z : Fin q → ℝ) (j : Fin (q + 1)) :
    simplexPoint p z (p j) = simplexWeights z j := by
  simp [simplexPoint, Finsupp.finsetSum_apply, Finsupp.single_apply]

private theorem simplexPoint_apply_of_notMem {z : Fin q → ℝ} {v : ι}
    (hv : v ∉ Finset.univ.map p) : simplexPoint p z v = 0 := by
  refine (Finsupp.finsetSum_apply _ _ _).trans (Finset.sum_eq_zero fun j _ ↦ ?_)
  rw [Finsupp.single_apply, ite_eq_right_iff]
  exact fun h ↦ absurd (Finset.mem_map.mpr ⟨j, Finset.mem_univ _, h⟩) hv

private theorem support_simplexPoint_subset (z : Fin q → ℝ) :
    (simplexPoint p z).support ⊆ Finset.univ.map p := fun v hv ↦ by
  by_contra h
  exact Finsupp.mem_support_iff.mp hv (simplexPoint_apply_of_notMem h)

private theorem continuous_simplexPoint_apply (v : ι) :
    Continuous fun z : Fin q → ℝ ↦ simplexPoint p z v := by
  simp only [simplexPoint, Finsupp.finsetSum_apply]
  refine continuous_finsetSum _ fun j _ ↦ ?_
  simp only [Finsupp.single_apply]
  split_ifs
  · induction j using Fin.cases with
    | zero => exact continuous_const.sub (continuous_finsetSum _ fun i _ ↦ continuous_apply i)
    | succ i => exact continuous_apply i
  · exact continuous_const

/-- The point with chart coordinates `z` in the coordinate simplex lies in the closed simplex of
`p`. -/
private theorem simplexPoint_mem_standardSimplex {z : Fin q → ℝ}
    (hz : z ∈ TauCeti.coordinateSimplex (Fin q)) :
    simplexPoint p z ∈ convexHull ℝ
      (((Finset.univ.map p).image fun v ↦ Finsupp.single v (1 : ℝ)) : Set (ι →₀ ℝ)) := by
  rw [Finset.coe_image]
  refine mem_standardSimplex_iff.2 ⟨fun v ↦ ?_, ?_, support_simplexPoint_subset z⟩
  · by_cases hv : v ∈ Finset.univ.map p
    · obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hv
      rw [simplexPoint_apply_map]
      induction j using Fin.cases with
      | zero => simpa [simplexWeights] using ((TauCeti.mem_coordinateSimplex _ z).mp hz).2
      | succ i => simpa [simplexWeights] using ((TauCeti.mem_coordinateSimplex _ z).mp hz).1 i
    · rw [simplexPoint_apply_of_notMem hv]
  · rw [Finsupp.sum_of_support_subset _ (support_simplexPoint_subset z) _ fun _ _ ↦ rfl,
      Finset.sum_map]
    simp [simplexPoint_apply_map, Fin.sum_univ_succ, simplexWeights]

open scoped Classical in
/-- The point of `|K|` with chart coordinates `z`, or the vertex `p 0` when `z` lies outside the
coordinate simplex. -/
private def simplexRealizationPoint (hσ : Finset.univ.map p ∈ K) (z : Fin q → ℝ) :
    Realization K :=
  if h : z ∈ TauCeti.coordinateSimplex (Fin q) then
    ⟨simplexPoint p z, mem_realization_iff.2 ⟨_, hσ, simplexPoint_mem_standardSimplex h⟩⟩
  else vertex K (p 0)

private theorem simplexRealizationPoint_val (hσ : Finset.univ.map p ∈ K) {z : Fin q → ℝ}
    (hz : z ∈ TauCeti.coordinateSimplex (Fin q)) :
    (simplexRealizationPoint hσ z).val = simplexPoint p z := by
  rw [simplexRealizationPoint, dite_eq_left hz]

private theorem support_simplexRealizationPoint_subset (hσ : Finset.univ.map p ∈ K)
    (z : Fin q → ℝ) : (simplexRealizationPoint hσ z).val.support ⊆ Finset.univ.map p := by
  unfold simplexRealizationPoint
  split_ifs
  · exact support_simplexPoint_subset z
  · simp

/-- The inverse chart is continuous on the coordinate simplex: there it is the face inclusion of
the closed simplex of `p`, composed with an affine map. -/
private theorem continuousOn_simplexRealizationPoint (hσ : Finset.univ.map p ∈ K) :
    ContinuousOn (simplexRealizationPoint hσ) (TauCeti.coordinateSimplex (Fin q)) := by
  rw [continuousOn_iff_continuous_domRestrict]
  -- On the coordinate simplex, the map factors through the closed simplex of `p`.
  let F : TauCeti.coordinateSimplex (Fin q) → StandardSimplex (Finset.univ.map p) :=
    fun z ↦ ⟨simplexPoint p z, simplexPoint_mem_standardSimplex z.property⟩
  have hF : Continuous F :=
    continuous_induced_rng.2 (continuous_pi fun v ↦
      (continuous_simplexPoint_apply v).comp continuous_subtypeVal)
  refine ((continuous_faceInclusion K ⟨_, hσ⟩).comp hF).congr fun z ↦ ?_
  exact Subtype.ext ((faceInclusion_val K _ _).trans
    (simplexRealizationPoint_val hσ z.property).symm)

/-- The **affine chart of the open simplex of an ordered simplex** `p : Fin (q + 1) ↪ ι` of `K`,
on the `q`-skeleton of `|K|`, the points with at most `q + 1` nonzero coordinates. Its source is
the open simplex of `p`, the points whose coordinates at every vertex `p j` are positive, which
are those with support `{p 0, …, p q}`
(`AbstractSimplicialComplex.mem_openSimplexChart_source_iff`). It sends a point `x` to its
coordinates `(x (p 1), …, x (p q))` (`AbstractSimplicialComplex.openSimplexChart_apply`), and its
target is the interior of the coordinate simplex, `{z | (∀ i, 0 < z i) ∧ ∑ i, z i < 1}`. -/
def openSimplexChart (hσ : Finset.univ.map p ∈ K) :
    OpenPartialHomeomorph {x : Realization K | x.val.support.card ≤ q + 1} (Fin q → ℝ) where
  toFun x i := (x : Realization K).val (p i.succ)
  invFun z := ⟨simplexRealizationPoint hσ z, (Finset.card_le_card
    (support_simplexRealizationPoint_subset hσ z)).trans (by simp)⟩
  source := {x | ∀ j, 0 < (x : Realization K).val (p j)}
  target := interior (TauCeti.coordinateSimplex (Fin q))
  map_source' x hx := by
    rw [TauCeti.interior_coordinateSimplex]
    refine ⟨fun i ↦ hx i.succ, ?_⟩
    have h := Realization.apply_zero_eq_one_sub_sum
      (Realization.support_eq_map_of_forall_pos x.property hx).subset
    linarith [hx 0]
  map_target' z hz j := by
    rw [TauCeti.interior_coordinateSimplex] at hz
    rw [simplexRealizationPoint_val hσ
      ((TauCeti.mem_coordinateSimplex _ z).mpr ⟨fun i ↦ (hz.1 i).le, hz.2.le⟩),
      simplexPoint_apply_map]
    induction j using Fin.cases with
    | zero => simpa [simplexWeights] using hz.2
    | succ i => simpa [simplexWeights] using hz.1 i
  left_inv' x hx := by
    have hsupp := Realization.support_eq_map_of_forall_pos x.property hx
    have h₀ := Realization.apply_zero_eq_one_sub_sum hsupp.subset
    have hz₀ (i : Fin q) : 0 ≤ (x : Realization K).val (p i.succ) := Realization.nonneg K _ _
    have hz₁ : ∑ i : Fin q, (x : Realization K).val (p i.succ) ≤ 1 := by linarith [hx 0]
    refine Subtype.ext (Realization.eq_of_forall_apply_succ_eq
      (support_simplexRealizationPoint_subset hσ _) hsupp.subset fun i ↦ ?_)
    rw [simplexRealizationPoint_val hσ ((TauCeti.mem_coordinateSimplex _ _).mpr ⟨hz₀, hz₁⟩),
      simplexPoint_apply_map]
    simp [simplexWeights]
  right_inv' z hz := by
    funext i
    -- The chart reads the coordinates of the underlying point of `|K|`.
    change (simplexRealizationPoint hσ z).val (p i.succ) = z i
    rw [simplexRealizationPoint_val hσ (interior_subset hz), simplexPoint_apply_map]
    simp [simplexWeights]
  open_source := by
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun j ↦ isOpen_lt continuous_const
      ((continuous_apply (p j)).comp ((continuous_realization_coe K).comp continuous_subtypeVal))
  open_target := isOpen_interior
  continuousOn_toFun := (continuous_pi fun i ↦ (continuous_apply _).comp
    ((continuous_realization_coe K).comp continuous_subtypeVal)).continuousOn
  continuousOn_invFun := Topology.IsInducing.subtypeVal.continuousOn_iff.2 <|
    (continuousOn_simplexRealizationPoint hσ).mono interior_subset

variable (hσ : Finset.univ.map p ∈ K)

/-- The chart of an open simplex reads off the coordinates at the vertices `p 1, …, p q`. -/
@[simp]
theorem openSimplexChart_apply (x : {x : Realization K | x.val.support.card ≤ q + 1})
    (i : Fin q) : openSimplexChart hσ x i = (x : Realization K).val (p i.succ) :=
  (rfl)

/-- The source of the chart of an open simplex: the points of the skeleton whose coordinates at
all vertices of the simplex are positive. -/
theorem mem_openSimplexChart_source {x : {x : Realization K | x.val.support.card ≤ q + 1}} :
    x ∈ (openSimplexChart hσ).source ↔ ∀ j, 0 < (x : Realization K).val (p j) :=
  Iff.rfl

/-- The target of the chart of an open simplex is the interior of the coordinate simplex. -/
theorem openSimplexChart_target :
    (openSimplexChart hσ).target = interior (TauCeti.coordinateSimplex (Fin q)) :=
  (rfl)

/-- A point lies in the target of the chart of an open simplex exactly when its coordinates are
positive with sum less than one. -/
theorem mem_openSimplexChart_target {z : Fin q → ℝ} :
    z ∈ (openSimplexChart hσ).target ↔ (∀ i, 0 < z i) ∧ ∑ i, z i < 1 := by
  rw [openSimplexChart_target, TauCeti.interior_coordinateSimplex, mem_ofPred_eq]

/-- **The source of the chart is the open simplex**: a point of the `q`-skeleton lies in the source
of the chart of the ordered `q`-simplex `p` exactly when its support is `{p 0, …, p q}`. -/
theorem mem_openSimplexChart_source_iff {x : {x : Realization K | x.val.support.card ≤ q + 1}} :
    x ∈ (openSimplexChart hσ).source ↔ (x : Realization K).val.support = Finset.univ.map p := by
  rw [mem_openSimplexChart_source]
  refine ⟨Realization.support_eq_map_of_forall_pos x.property, fun h j ↦ ?_⟩
  exact Realization.pos_of_mem_support K _ (h ▸ Finset.mem_map_of_mem _ (Finset.mem_univ j))

/-- The inverse chart sends the open standard simplex into the open simplex of `p`. -/
theorem support_openSimplexChart_symm {z : Fin q → ℝ} (hz : z ∈ (openSimplexChart hσ).target) :
    ((openSimplexChart hσ).symm z : Realization K).val.support = Finset.univ.map p :=
  (mem_openSimplexChart_source_iff hσ).mp ((openSimplexChart hσ).map_target hz)

/-- The coordinates of the inverse chart at the vertices `p 1, …, p q`. -/
theorem openSimplexChart_symm_apply_succ {z : Fin q → ℝ} (hz : z ∈ (openSimplexChart hσ).target)
    (i : Fin q) : ((openSimplexChart hσ).symm z : Realization K).val (p i.succ) = z i :=
  congrFun ((openSimplexChart hσ).right_inv hz) i

/-- The coordinate of the inverse chart at the vertex `p 0`. -/
theorem openSimplexChart_symm_apply_zero {z : Fin q → ℝ} (hz : z ∈ (openSimplexChart hσ).target) :
    ((openSimplexChart hσ).symm z : Realization K).val (p 0) = 1 - ∑ i, z i := by
  rw [Realization.apply_zero_eq_one_sub_sum (support_openSimplexChart_symm hσ hz).subset]
  simp_rw [openSimplexChart_symm_apply_succ hσ hz]

end AbstractSimplicialComplex

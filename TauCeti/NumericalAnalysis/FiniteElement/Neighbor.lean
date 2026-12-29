/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Euclidean.Volume.Basic
public import TauCeti.Geometry.Euclidean.Altitude
public import TauCeti.NumericalAnalysis.FiniteElement.BoundaryFacet
import Mathlib.Geometry.Euclidean.Volume.MeasureSimplex
import TauCeti.Geometry.Euclidean.Volume.Simplex
import TauCeti.LinearAlgebra.AffineSpace.Simplex.Basic

/-!
# Neighbours across the facets of a simplicial mesh

An *oriented facet* of a simplicial mesh of `ℝᵈ`, `d ≥ 1`, is a pair `(i, a)` of a cell and one of
its vertices, standing for the facet of the cell `i` opposite its vertex `a`. In a conforming mesh
such a facet is either a boundary facet (`TauCeti.SimplicialMesh.IsBoundaryFacet`), or the facet
of exactly one other cell `j`, opposite exactly one vertex `b` of `j`. The partner
`TauCeti.SimplicialMesh.neighborFacet i a` is `some (j, b)` in the second case and `none` in the
first, and `TauCeti.SimplicialMesh.neighbor i a` is the neighbouring cell `j` alone.

The two orientations of an interior facet see the same closed facet
(`TauCeti.SimplicialMesh.closedInterior_faceOpposite_eq_of_neighborFacet_eq_some`) with opposite
outward unit normals (`TauCeti.SimplicialMesh.facetNormal_eq_neg_of_neighborFacet_eq_some`), and
passing to the partner is an involution
(`TauCeti.SimplicialMesh.neighborFacet_eq_some_symm`). So a sum over all oriented facets of a
quantity attached to an interior facet and its partner may exchange the two
(`TauCeti.SimplicialMesh.sum_elim_neighborFacet_comm`): every interior facet is seen once from
each of its two cells. This is the bookkeeping behind the jumps and averages across facets of
nonconforming and discontinuous Galerkin methods, behind the bound of facet terms by the data of
the two adjacent cells (`TauCeti.SimplicialMesh.sum_elim_neighborFacet_add_le`), and behind the
continuity of normal components across facets that characterizes the global Raviart–Thomas space.

From any cell, a finite chain of neighbours leads to a boundary facet
(`TauCeti.SimplicialMesh.exists_reflTransGen_neighbor_isBoundaryFacet`). This allows a boundary
condition to determine cellwise constants that agree across interior facets, even when the
mesh domain is disconnected.

Uniqueness of the partner comes from the disjointness of the open cells
(`TauCeti.SimplicialMesh.disjoint_interior`), not from conformity: two cells other than `i`
containing the facet would both lie on the side of its hyperplane opposite to `i`, so their open
cells would meet near the facet (`Affine.Simplex.nonempty_interior_inter_of_inner_facetNormal_ne`).
Conformity is what lets the neighbour be characterised by containment of the closed facet
(`TauCeti.SimplicialMesh.neighbor_eq_some_iff_closedInterior_subset`), and two neighbouring cells
meet exactly in their common facet
(`TauCeti.SimplicialMesh.closedInterior_inter_eq_of_neighborFacet_eq_some`). All other cells meet
the facet in a null set
(`TauCeti.SimplicialMesh.neighbor_eq_some_or_euclideanHausdorffMeasure_inter_eq_zero`). Two cells
share a facet in the sense of counting common vertices iff they are neighbours
(`TauCeti.SimplicialMesh.sharesFacet_iff_exists_neighborFacet_eq_some`).

The facet patch `TauCeti.SimplicialMesh.facetPatch` of a cell consists of the cell and its
neighbours. It is the region on which local a posteriori error bounds are stated. Such bounds are
summed over the mesh using that membership in a facet patch is symmetric
(`TauCeti.SimplicialMesh.mem_facetPatch_comm`) and that a facet patch has at most `d + 2` cells
(`TauCeti.SimplicialMesh.card_facetPatch_le`).

## References

* A. Ern and J.-L. Guermond, *Finite Elements I: Approximation and Interpolation*, Springer,
  2021, Section 8.2 (mesh faces and their orientation).
* A. Ern and J.-L. Guermond, *Finite Elements II: Galerkin Approximation, Elliptic and Mixed
  PDEs*, Springer, 2021, Section 38.1 (jumps and averages across interior faces).
-/

public section

open MeasureTheory Set Affine.Simplex

namespace TauCeti

namespace SimplicialMesh

variable {d : ℕ} [NeZero d] (M : SimplicialMesh d)

/-- A cell other than `i` sharing the facet of `i` opposite `a` has the opposite outward unit
normal on it. -/
private theorem facetNormal_eq_neg_of_range_eq {i j : Fin M.numCells} {a b : Fin (d + 1)}
    (hj : j ≠ i)
    (h : range ((M.cell j).faceOpposite b).points = range ((M.cell i).faceOpposite a).points) :
    (M.cell j).facetNormal b = -(M.cell i).facetNormal a :=
  Affine.Simplex.facetNormal_eq_neg_of_disjoint_interior (M.affineSpan_cell_eq_top i)
    (M.affineSpan_cell_eq_top j) h.symm (M.disjoint_interior_closedInterior hj.symm)

/-- In a mesh at most one cell other than `i` has the facet of `i` opposite `a` as one
of its facets, and that facet is opposite a unique vertex of it. -/
private theorem eq_of_range_faceOpposite_eq_of_range_faceOpposite_eq {i j j' : Fin M.numCells}
    {a b b' : Fin (d + 1)} (hj : j ≠ i) (hj' : j' ≠ i)
    (h : range ((M.cell j).faceOpposite b).points = range ((M.cell i).faceOpposite a).points)
    (h' : range ((M.cell j').faceOpposite b').points = range ((M.cell i).faceOpposite a).points) :
    j = j' ∧ b = b' := by
  have hjj' : j = j' := by
    by_contra hne
    refine (Affine.Simplex.nonempty_interior_inter_of_inner_facetNormal_ne
      (M.affineSpan_cell_eq_top j) (M.affineSpan_cell_eq_top j') (h.trans h'.symm) ?_).not_disjoint
      (M.disjoint_interior_closedInterior hne)
    rw [M.facetNormal_eq_neg_of_range_eq hj h, M.facetNormal_eq_neg_of_range_eq hj' h',
      inner_neg_neg, real_inner_self_eq_norm_sq, Affine.Simplex.norm_facetNormal]
    norm_num
  subst hjj'
  exact ⟨rfl, (M.cell j).range_faceOpposite_points_injective (h.trans h'.symm)⟩

open Classical in
/-- The partner of the oriented facet `(i, a)`, the facet of the cell `i` opposite its vertex `a`:
the other cell `j` containing that facet together with the vertex `b` of `j` opposite it, or
`none` if the facet is a boundary facet. -/
noncomputable def neighborFacet (i : Fin M.numCells) (a : Fin (d + 1)) :
    Option (Fin M.numCells × Fin (d + 1)) :=
  if h : ∃ p : Fin M.numCells × Fin (d + 1), p.1 ≠ i ∧
      range ((M.cell p.1).faceOpposite p.2).points = range ((M.cell i).faceOpposite a).points
  then some h.choose else none

/-- The partner of the oriented facet `(i, a)` is `(j, b)` iff `j` is another cell whose facet
opposite `b` has the same vertices. -/
theorem neighborFacet_eq_some_iff {i j : Fin M.numCells} {a b : Fin (d + 1)} :
    M.neighborFacet i a = some (j, b) ↔ j ≠ i ∧
      range ((M.cell j).faceOpposite b).points = range ((M.cell i).faceOpposite a).points := by
  classical
  rw [neighborFacet]
  split_ifs with h
  · rw [Option.some.injEq]
    refine ⟨fun hp => ?_, fun hjb => ?_⟩
    · have := h.choose_spec
      rwa [hp] at this
    obtain ⟨h₁, h₂⟩ := M.eq_of_range_faceOpposite_eq_of_range_faceOpposite_eq h.choose_spec.1
      hjb.1 h.choose_spec.2 hjb.2
    exact Prod.ext h₁ h₂
  · exact ⟨False.elim, fun hjb => (h ⟨(j, b), hjb⟩).elim⟩

/-- A facet whose vertices belong to another facet is this facet or its partner. -/
theorem eq_or_neighborFacet_eq_of_subset {i j : Fin M.numCells} {b c : Fin (d + 1)}
    (h : range ((M.cell i).faceOpposite b).points ⊆ range ((M.cell j).faceOpposite c).points) :
    (j, c) = (i, b) ∨ M.neighborFacet i b = some (j, c) := by
  by_cases hj : j = i
  · subst hj
    exact Or.inl (congrArg (Prod.mk j) ((M.cell j).range_faceOpposite_points_injective
      (((M.cell j).faceOpposite b).independent.injective.range_eq_range_iff_subset.2 h)).symm)
  · exact Or.inr (M.neighborFacet_eq_some_iff.2 ⟨hj,
      (((M.cell i).faceOpposite b).independent.injective.range_eq_range_iff_subset.2 h).symm⟩)

/-- An oriented facet has no partner iff it is a boundary facet. -/
@[simp]
theorem neighborFacet_eq_none_iff {i : Fin M.numCells} {a : Fin (d + 1)} :
    M.neighborFacet i a = none ↔ M.IsBoundaryFacet i a := by
  classical
  rw [neighborFacet, dite_eq_right_iff, isBoundaryFacet_iff]
  simp only [reduceCtorEq, imp_false, not_exists, not_and, Prod.forall]
  refine ⟨fun h j hj hsub => ?_, fun h j b hj heq => h j hj (heq ▸ ?_)⟩
  · obtain ⟨b, hb⟩ := exists_range_faceOpposite_points_eq_of_subset hsub
    exact h j b hj hb
  · rw [range_faceOpposite_points]
    exact image_subset_range _ _

/-- Passing to the partner is an involution on the interior oriented facets. -/
theorem neighborFacet_eq_some_symm {i j : Fin M.numCells} {a b : Fin (d + 1)}
    (h : M.neighborFacet i a = some (j, b)) : M.neighborFacet j b = some (i, a) := by
  rw [neighborFacet_eq_some_iff] at h ⊢
  exact ⟨h.1.symm, h.2.symm⟩

/-- The partner of an oriented facet lies in another cell. -/
theorem ne_of_neighborFacet_eq_some {i j : Fin M.numCells} {a b : Fin (d + 1)}
    (h : M.neighborFacet i a = some (j, b)) : j ≠ i :=
  ((M.neighborFacet_eq_some_iff).1 h).1

/-- The two orientations of an interior facet see the same closed facet. -/
theorem closedInterior_faceOpposite_eq_of_neighborFacet_eq_some {i j : Fin M.numCells}
    {a b : Fin (d + 1)} (h : M.neighborFacet i a = some (j, b)) :
    ((M.cell j).faceOpposite b).closedInterior = ((M.cell i).faceOpposite a).closedInterior := by
  rw [← convexHull_eq_closedInterior, ← convexHull_eq_closedInterior,
    ((M.neighborFacet_eq_some_iff).1 h).2]

/-- The two orientations of a shared facet give the same intrinsic volume. -/
theorem volume_faceOpposite_eq_of_neighborFacet_eq_some {i j : Fin M.numCells}
    {a b : Fin (d + 1)} (h : M.neighborFacet i a = some (j, b)) :
    ((M.cell j).faceOpposite b).volume = ((M.cell i).faceOpposite a).volume := by
  simp_rw [Affine.Simplex.volume_eq_euclideanHausdorffMeasure_real_closedInterior,
    M.closedInterior_faceOpposite_eq_of_neighborFacet_eq_some h]

/-- **Opposite normals across an interior facet.** The outward unit normals of the two cells
sharing an interior facet are opposite. -/
theorem facetNormal_eq_neg_of_neighborFacet_eq_some {i j : Fin M.numCells} {a b : Fin (d + 1)}
    (h : M.neighborFacet i a = some (j, b)) :
    (M.cell j).facetNormal b = -(M.cell i).facetNormal a := by
  rw [neighborFacet_eq_some_iff] at h
  exact M.facetNormal_eq_neg_of_range_eq h.1 h.2

/-- Two cells sharing an interior facet meet exactly in it. -/
theorem closedInterior_inter_eq_of_neighborFacet_eq_some {i j : Fin M.numCells}
    {a b : Fin (d + 1)} (h : M.neighborFacet i a = some (j, b)) :
    (M.cell i).closedInterior ∩ (M.cell j).closedInterior =
      ((M.cell i).faceOpposite a).closedInterior := by
  have hF : ((M.cell i).faceOpposite a).closedInterior ⊆
      (M.cell i).closedInterior ∩ (M.cell j).closedInterior :=
    subset_inter ((M.cell i).closedInterior_faceOpposite_subset_closedInterior a)
      (M.closedInterior_faceOpposite_eq_of_neighborFacet_eq_some h ▸
        (M.cell j).closedInterior_faceOpposite_subset_closedInterior b)
  obtain ⟨a', ha'⟩ := M.exists_closedInterior_inter_subset_faceOpposite
    (M.ne_of_neighborFacet_eq_some h).symm
  -- The facet opposite `a` lies in the one opposite `a'`, so they agree.
  obtain rfl : a = a' := by
    by_contra hne
    refine (M.cell i).points_notMem_affineSpan_faceOpposite a'
      (closedInterior_subset_affineSpan (ha' (hF ?_)))
    rw [← convexHull_eq_closedInterior, range_faceOpposite_points]
    exact subset_convexHull ℝ _ (mem_image_of_mem _ (Ne.symm hne))
  exact ha'.antisymm hF

/-- **Each interior facet is seen from both of its cells.** For a quantity `f p q` attached to an
oriented facet `p` and its partner `q`, summing over the oriented facets with a partner gives the
same result as summing `f q p`. -/
theorem sum_elim_neighborFacet_comm {A : Type*} [AddCommMonoid A]
    (f : Fin M.numCells × Fin (d + 1) → Fin M.numCells × Fin (d + 1) → A) :
    ∑ p, (M.neighborFacet p.1 p.2).elim 0 (f p) =
      ∑ p, (M.neighborFacet p.1 p.2).elim 0 (fun q => f q p) := by
  -- The partner map, extended by the identity on boundary facets, is an involution.
  set τ : Fin M.numCells × Fin (d + 1) → Fin M.numCells × Fin (d + 1) :=
    fun p => (M.neighborFacet p.1 p.2).getD p
  have hτ (p : Fin M.numCells × Fin (d + 1)) (q) (h : M.neighborFacet p.1 p.2 = some q) :
      τ p = q := by
    simp [τ, h]
  have hinv : Function.Involutive τ := by
    intro p
    cases h : M.neighborFacet p.1 p.2 with
    | none => simp [τ, h]
    | some q => rw [hτ p q h, hτ q p (M.neighborFacet_eq_some_symm h)]
  refine Fintype.sum_equiv hinv.toPerm _ _ fun p => ?_
  rw [Function.Involutive.coe_toPerm]
  cases h : M.neighborFacet p.1 p.2 with
  | none => simp [τ, h]
  | some q => rw [Option.elim_some, hτ p q h, M.neighborFacet_eq_some_symm h, Option.elim_some]

/-- Replacing the values on each interior facet by their mean across its two orientations
preserves the sum over oriented facets. Boundary values stay unchanged. -/
theorem sum_elim_neighborFacet_mean {K : Type*} [Field K] [NeZero (2 : K)]
    (T : Fin M.numCells × Fin (d + 1) → K) :
    ∑ p, (M.neighborFacet p.1 p.2).elim (T p) (fun q ↦ (T p + T q) / 2) = ∑ p, T p := by
  have h := M.sum_elim_neighborFacet_comm fun _ q ↦ T q
  rw [← sub_eq_zero, ← mul_right_inj' (NeZero.ne (2 : K)), mul_zero,
    ← sub_eq_zero.mpr h, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  cases M.neighborFacet p.1 p.2 with
  | none => simp only [Option.elim_none, sub_self, mul_zero]
  | some q =>
    simp only [Option.elim_some, mul_sub, mul_div_cancel₀ _ (NeZero.ne (2 : K))]
    ring

/-- For nonnegative data, taking half the mean on each interior facet and leaving boundary
values unchanged can only decrease the sum over oriented facets. -/
theorem sum_elim_neighborFacet_le {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (T : Fin M.numCells × Fin (d + 1) → K) (hT : ∀ p, 0 ≤ T p) :
    ∑ p, (M.neighborFacet p.1 p.2).elim (T p) (fun q ↦ (T p + T q) / 4) ≤ ∑ p, T p := by
  refine le_trans ?_ (M.sum_elim_neighborFacet_mean T).le
  refine Finset.sum_le_sum fun p _ ↦ ?_
  cases M.neighborFacet p.1 p.2 with
  | none => exact le_rfl
  | some q =>
    simp only [Option.elim_some]
    exact div_le_div_of_nonneg_left (add_nonneg (hT p) (hT q)) (by norm_num) (by norm_num)

/-- For nonnegative data on the cells of a mesh in `ℝᵈ`, summing the data of the two cells of every
interior facet over all oriented facets counts each cell at most `2 (d + 1)` times. -/
theorem sum_elim_neighborFacet_add_le {K : Type*} [Semiring K] [PartialOrder K]
    [IsOrderedAddMonoid K] {E : Fin M.numCells → K} (hE : ∀ i, 0 ≤ E i) :
    ∑ i, ∑ a, (M.neighborFacet i a).elim 0 (fun p ↦ E i + E p.1) ≤ 2 * (d + 1) * ∑ i, E i := by
  -- Exchanging the two orientations turns the data of the neighbours into those of the cells.
  have h := M.sum_elim_neighborFacet_comm fun _ q ↦ E q.1
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  have hle : ∑ i, ∑ a, (M.neighborFacet i a).elim 0 (fun _ ↦ E i) ≤ (d + 1) * ∑ i, E i := by
    calc _ ≤ ∑ i, ∑ _a : Fin (d + 1), E i := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun a _ ↦ ?_
          cases M.neighborFacet i a with
          | none => exact hE i
          | some p => exact le_rfl
      _ = _ := by simp [Finset.mul_sum]
  calc _ = ∑ i, ∑ a, (M.neighborFacet i a).elim 0 (fun _ ↦ E i) +
        ∑ i, ∑ a, (M.neighborFacet i a).elim 0 (fun p ↦ E p.1) := by
        simp only [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
        cases M.neighborFacet i a <;> simp
    _ ≤ _ := by
        rw [h, mul_assoc, two_mul]
        exact add_le_add hle hle

section

local notation "𝔼" => EuclideanSpace ℝ (Fin d)
local notation "F" => Fin M.numCells → Fin (d + 1) → 𝔼 → ℝ
local notation "face(" i ", " a ")" =>
  Affine.Simplex.closedInterior (Affine.Simplex.faceOpposite (M.cell i) a)
local notation "μF(" i ", " a ")" => Measure.restrict (μHE[d - 1] : Measure 𝔼) face(i, a)

/-- To bound a sum of facet integrals by a sum of local contributions, it suffices
to dominate the integrand by the local contribution on the boundary and by the
mean of the two local contributions on the interior. -/
theorem sum_setIntegral_le_of_neighborFacet {f g : F}
    (hf : ∀ i a, Integrable (f i a) μF(i, a))
    (hg : ∀ i a, Integrable (g i a) μF(i, a))
    (hb : ∀ i a, M.IsBoundaryFacet i a → f i a ≤ᵐ[μF(i, a)] g i a)
    (hi : ∀ i a j b, M.neighborFacet i a = some (j, b) →
      ∀ᵐ x ∂μF(i, a), 2 * f i a x ≤ g i a x + g j b x) :
    ∑ i, ∑ a, ∫ x in face(i, a), f i a x ∂μHE[d - 1] ≤
      ∑ i, ∑ a, ∫ x in face(i, a), g i a x ∂μHE[d - 1] := by
  -- Moving half the local contribution to the other side preserves the total.
  let T := fun (p : Fin M.numCells × Fin (d + 1)) ↦
    (∫ x in face(p.1, p.2), g p.1 p.2 x ∂μHE[d - 1]) / 2
  have h := M.sum_elim_neighborFacet_comm fun p _ ↦ T p
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  rw [← sub_nonpos, ← sub_eq_zero.mpr h.symm]
  simp only [← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun a _ ↦ ?_
  cases hn : M.neighborFacet i a with
  | none =>
    simpa only [Option.elim_none, sub_zero, sub_nonpos] using
      integral_mono_ae (hf i a) (hg i a) (hb i a (M.neighborFacet_eq_none_iff.mp hn))
  | some q =>
    obtain ⟨j, b⟩ := q
    have he := M.closedInterior_faceOpposite_eq_of_neighborFacet_eq_some hn
    have hj := hg j b
    rw [he] at hj
    have hle := integral_mono_ae ((hf i a).const_mul 2) ((hg i a).add hj) (hi i a j b hn)
    rw [integral_const_mul, integral_add' (hg i a) hj] at hle
    simp only [Option.elim_some, T, he]
    linarith only [hle]

end

/-- The cell across the facet of the cell `i` opposite its vertex `a`, or `none` if that facet is
a boundary facet. -/
noncomputable def neighbor (i : Fin M.numCells) (a : Fin (d + 1)) : Option (Fin M.numCells) :=
  (M.neighborFacet i a).map Prod.fst

theorem neighbor_def (i : Fin M.numCells) (a : Fin (d + 1)) :
    M.neighbor i a = (M.neighborFacet i a).map Prod.fst :=
  (rfl)

/-- If the facet of the cell `i` opposite `a` is the facet of the cell `j` opposite `b`, then `j`
is the cell across that facet. -/
theorem neighbor_eq_some_of_neighborFacet_eq_some {i j : Fin M.numCells} {a b : Fin (d + 1)}
    (h : M.neighborFacet i a = some (j, b)) : M.neighbor i a = some j := by
  rw [neighbor_def, h, Option.map_some]

/-- The cell across the facet of the cell `i` opposite `a` is `j` iff `j` is another cell having
all vertices of that facet. -/
theorem neighbor_eq_some_iff {i j : Fin M.numCells} {a : Fin (d + 1)} :
    M.neighbor i a = some j ↔
      j ≠ i ∧ range ((M.cell i).faceOpposite a).points ⊆ range (M.cell j).points := by
  rw [neighbor_def, Option.map_eq_some_iff]
  refine ⟨?_, fun ⟨hj, hsub⟩ => ?_⟩
  · rintro ⟨⟨j', b⟩, hp, rfl⟩
    obtain ⟨hj, hb⟩ := (M.neighborFacet_eq_some_iff).1 hp
    refine ⟨hj, ?_⟩
    rw [← hb, range_faceOpposite_points]
    exact image_subset_range _ _
  · obtain ⟨b, hb⟩ := exists_range_faceOpposite_points_eq_of_subset hsub
    exact ⟨(j, b), (M.neighborFacet_eq_some_iff).2 ⟨hj, hb⟩, rfl⟩

/-- A facet has no cell across it iff it is a boundary facet. -/
@[simp]
theorem neighbor_eq_none_iff {i : Fin M.numCells} {a : Fin (d + 1)} :
    M.neighbor i a = none ↔ M.IsBoundaryFacet i a := by
  rw [neighbor_def, Option.map_eq_none_iff, neighborFacet_eq_none_iff]

/-- The cell across the facet of the cell `i` opposite `a` is `j` iff `j` is another cell
containing that closed facet. -/
theorem neighbor_eq_some_iff_closedInterior_subset {i j : Fin M.numCells} {a : Fin (d + 1)} :
    M.neighbor i a = some j ↔
      j ≠ i ∧ ((M.cell i).faceOpposite a).closedInterior ⊆ (M.cell j).closedInterior := by
  rw [neighbor_eq_some_iff, closedInterior_faceOpposite_subset_iff]

/-- **A facet meets another cell in all of itself or in a null set.** Another cell `j` either lies
across the facet of the cell `i` opposite `a`, or meets it in a null set for the
`(d - 1)`-dimensional Hausdorff measure: by conformity it then meets it in faces of codimension
two. -/
theorem neighbor_eq_some_or_euclideanHausdorffMeasure_inter_eq_zero {i j : Fin M.numCells}
    (hij : j ≠ i) (a : Fin (d + 1)) :
    M.neighbor i a = some j ∨
      (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))
        (((M.cell i).faceOpposite a).closedInterior ∩ (M.cell j).closedInterior) = 0 := by
  rw [M.neighbor_eq_some_iff, range_faceOpposite_points, image_subset_iff]
  refine or_iff_not_imp_left.2 fun h ↦ ?_
  -- Some vertex `l ≠ a` of `i` is not a vertex of `j`, so `j` meets `i` in the facet opposite `l`.
  obtain ⟨l, hla, hl⟩ : ∃ l, l ≠ a ∧ (M.cell i).points l ∉ range (M.cell j).points := by
    by_contra! hall
    exact h ⟨hij, hall⟩
  refine measure_mono_null (fun x hx ↦ ?_)
    ((M.cell i).euclideanHausdorffMeasure_setOf_coord_eq_zero_and_coord_eq_zero
      (M.affineSpan_cell_eq_top i) hla)
  refine ⟨(M.cell i).coord_affineBasis_eq_zero_of_mem_closedInterior_faceOpposite _
    (M.closedInterior_inter_subset_faceOpposite_of_points_notMem hl
      ⟨(M.cell i).closedInterior_faceOpposite_subset_closedInterior a hx.1, hx.2⟩),
    (M.cell i).coord_affineBasis_eq_zero_of_mem_closedInterior_faceOpposite _ hx.1⟩

open Classical in
/-- The facet patch of a cell: the cell itself and its neighbours across facets. -/
noncomputable def facetPatch (i : Fin M.numCells) : Finset (Fin M.numCells) :=
  insert i (Finset.univ.filter fun j ↦ ∃ a, M.neighbor i a = some j)

@[simp]
theorem mem_facetPatch {i j : Fin M.numCells} :
    j ∈ M.facetPatch i ↔ j = i ∨ ∃ a, M.neighbor i a = some j := by
  simp [facetPatch]

/-- A cell belongs to its facet patch. -/
theorem self_mem_facetPatch (i : Fin M.numCells) : i ∈ M.facetPatch i :=
  M.mem_facetPatch.2 (Or.inl rfl)

/-- Two cells share a facet iff one of them lies across some facet of the other. -/
theorem sharesFacet_iff_exists_neighborFacet_eq_some {i j : Fin M.numCells} :
    M.SharesFacet i j ↔ ∃ a b, M.neighborFacet i a = some (j, b) := by
  classical
  refine ⟨fun h => ?_, fun ⟨a, b, h⟩ => ?_⟩
  · -- The `d` common vertices are the vertices of a facet of each of the two cells.
    have hne : j ≠ i := h.ne.symm
    rw [sharesFacet_iff_card_inter, ← Set.ncard_coe_finset] at h
    obtain ⟨a, ha⟩ := (M.cell i).exists_range_faceOpposite_points_eq_of_ncard_eq
      (fun _ hx => M.mem_cellVertices.1 (Finset.mem_inter.1 hx).1) h
    obtain ⟨b, hb⟩ := (M.cell j).exists_range_faceOpposite_points_eq_of_ncard_eq
      (fun _ hx => M.mem_cellVertices.1 (Finset.mem_inter.1 hx).2) h
    exact ⟨a, b, M.neighborFacet_eq_some_iff.2 ⟨hne, hb.trans ha.symm⟩⟩
  · obtain ⟨hne, hsub⟩ := M.neighbor_eq_some_iff.1 (M.neighbor_eq_some_of_neighborFacet_eq_some h)
    exact M.sharesFacet_of_range_faceOpposite_subset hne hsub

/-- The facet patch of a cell consists of the cell and the cells sharing a facet with it. -/
theorem mem_facetPatch_iff_sharesFacet {i j : Fin M.numCells} :
    j ∈ M.facetPatch i ↔ j = i ∨ M.SharesFacet i j := by
  simp [sharesFacet_iff_exists_neighborFacet_eq_some, neighbor_def]

/-- Lying in the facet patch of one another is a symmetric relation between cells. -/
theorem mem_facetPatch_comm {i j : Fin M.numCells} :
    j ∈ M.facetPatch i ↔ i ∈ M.facetPatch j := by
  rw [mem_facetPatch_iff_sharesFacet, mem_facetPatch_iff_sharesFacet, eq_comm]
  exact or_congr_right ⟨SharesFacet.symm, SharesFacet.symm⟩

/-- A facet patch has at most `d + 2` cells: the cell and one neighbour across each of its `d + 1`
facets. By symmetry (`TauCeti.SimplicialMesh.mem_facetPatch_comm`) a cell lies in at most `d + 2`
facet patches. -/
theorem card_facetPatch_le (i : Fin M.numCells) : (M.facetPatch i).card ≤ d + 2 := by
  classical
  have hsub : M.facetPatch i ⊆
      insert i (Finset.univ.image fun a ↦ (M.neighbor i a).getD i) := fun j hj ↦ by
    obtain rfl | ⟨a, ha⟩ := M.mem_facetPatch.1 hj
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨a, Finset.mem_univ a, by simp [ha]⟩)
  calc (M.facetPatch i).card ≤ _ := Finset.card_le_card hsub
    _ ≤ (Finset.univ.image fun a ↦ (M.neighbor i a).getD i).card + 1 := Finset.card_insert_le _ _
    _ ≤ d + 2 := Nat.add_le_add_right (Finset.card_image_le.trans_eq (by simp)) 1

/-- In dimension one a facet is a point, so any cell containing a point of a facet of another cell
has that facet. -/
theorem exists_neighborFacet_eq_some_of_mem {d : ℕ} (M : SimplicialMesh (d + 1)) (hd : d = 0)
    {i j : Fin M.numCells} (hij : j ≠ i) {a : Fin (d + 2)} {x : EuclideanSpace ℝ (Fin (d + 1))}
    (hi : x ∈ ((M.cell i).faceOpposite a).closedInterior) (hj : x ∈ (M.cell j).closedInterior) :
    ∃ b, M.neighborFacet i a = some (j, b) := by
  subst hd
  -- The facet is a vertex of the cell `i`, lying in the cell `j`.
  have hsub : range ((M.cell i).faceOpposite a).points ⊆ range (M.cell j).points := by
    rw [← M.closedInterior_faceOpposite_subset_iff]
    have hF : ((M.cell i).faceOpposite a).closedInterior.Subsingleton := by
      rw [closedInterior_eq_singleton]
      exact subsingleton_singleton
    exact fun y hy => hF hi hy ▸ hj
  obtain ⟨b, hb⟩ := exists_range_faceOpposite_points_eq_of_subset hsub
  exact ⟨b, M.neighborFacet_eq_some_iff.2 ⟨hij, hb⟩⟩

/-- The weight of the oriented facet `(i, a)`, the facet of the cell `i` opposite its vertex `a`:
`1 / 2` on an interior facet, which is seen once from each of its two cells, and `1` on a
boundary facet. -/
noncomputable def faceWeight (i : Fin M.numCells) (a : Fin (d + 1)) : ℝ :=
  (M.neighbor i a).elim 1 fun _ ↦ 1 / 2

theorem faceWeight_def (i : Fin M.numCells) (a : Fin (d + 1)) :
    M.faceWeight i a = (M.neighbor i a).elim 1 fun _ ↦ 1 / 2 := (rfl)

/-- A boundary facet has weight `1`. -/
@[simp]
theorem faceWeight_of_isBoundaryFacet {i : Fin M.numCells} {a : Fin (d + 1)}
    (h : M.IsBoundaryFacet i a) : M.faceWeight i a = 1 := by
  rw [faceWeight, (M.neighbor_eq_none_iff).2 h, Option.elim_none]

/-- An interior facet has weight `1 / 2` from each of its two cells. -/
theorem faceWeight_of_neighbor_eq_some {i j : Fin M.numCells} {a : Fin (d + 1)}
    (h : M.neighbor i a = some j) : M.faceWeight i a = 1 / 2 := by
  rw [faceWeight, h, Option.elim_some]

/-- Facet weights are positive. -/
theorem faceWeight_pos (i : Fin M.numCells) (a : Fin (d + 1)) : 0 < M.faceWeight i a := by
  rw [faceWeight]
  cases M.neighbor i a <;> norm_num

theorem faceWeight_le_one (i : Fin M.numCells) (a : Fin (d + 1)) : M.faceWeight i a ≤ 1 := by
  rw [faceWeight_def]
  cases M.neighbor i a <;> norm_num

/-- A point on the frontier of a union of closed cells lies on a facet of one of them.
If there is a neighbour across this facet, it is outside the selected family. -/
theorem exists_facet_of_mem_frontier_iUnion {s : Set (Fin M.numCells)}
    {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ frontier (⋃ i : s, (M.cell i).closedInterior)) :
    ∃ i ∈ s, ∃ a, x ∈ ((M.cell i).faceOpposite a).closedInterior ∧
      ∀ j, M.neighbor i a = some j → j ∉ s := by
  classical
  -- Reindex the selected cells to apply the mesh frontier theorem.
  let e := (Fintype.equivFin s).symm
  let N : SimplicialMesh d := {
    numCells := Fintype.card s
    cell := fun k => M.cell (e k)
    disjoint_interior := fun _ _ h => M.disjoint_interior
      ((Subtype.val_injective.comp e.injective).ne h)
    conforming := fun k l => M.conforming (e k) (e l) }
  have hN : N.domain = ⋃ i : s, (M.cell i).closedInterior :=
    N.domain_eq_iUnion.trans (e.surjective.iUnion_comp fun i : s => (M.cell i).closedInterior)
  rw [← hN] at hx
  obtain ⟨k, a, ha, hxk⟩ := N.exists_isBoundaryFacet_of_mem_frontier hx
  refine ⟨e k, (e k).property, a, hxk, ?_⟩
  intro j hstep hj'
  obtain ⟨hj, hsub⟩ := M.neighbor_eq_some_iff.1 hstep
  obtain ⟨l, hl⟩ := e.surjective ⟨j, hj'⟩
  have he : (e l).val = j := congrArg Subtype.val hl
  apply (N.isBoundaryFacet_iff.1 ha) l
  · rintro rfl
    exact hj he.symm
  · rw [← he] at hsub
    exact hsub

/-- Every cell can reach a cell with a boundary facet by crossing shared facets.
No connectivity assumption on the mesh or its vertex stars is needed. -/
theorem exists_reflTransGen_neighbor_isBoundaryFacet (i : Fin M.numCells) :
    ∃ j a, Relation.ReflTransGen (fun k l => ∃ b, M.neighbor k b = some l) i j ∧
      M.IsBoundaryFacet j a := by
  let s := {j | Relation.ReflTransGen (fun k l => ∃ b, M.neighbor k b = some l) i j}
  have hne : (⋃ j : s, (M.cell j).closedInterior).Nonempty :=
    (M.cell i).nonempty_closedInterior.mono (subset_iUnion _ (⟨i, .refl⟩ : s))
  have hc := isCompact_iUnion fun j : s => (M.cell j).isCompact_closedInterior
  obtain ⟨x, hx⟩ := nonempty_frontier_iff.2 ⟨hne, hc.ne_univ⟩
  obtain ⟨j, hj, a, -, ha⟩ := M.exists_facet_of_mem_frontier_iUnion hx
  refine ⟨j, a, hj, M.neighbor_eq_none_iff.1 ?_⟩
  exact Option.eq_none_iff_forall_ne_some.2 fun l hl =>
    ha l hl (Relation.ReflTransGen.tail hj ⟨a, hl⟩)

end SimplicialMesh

end TauCeti

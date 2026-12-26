/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.VectorPartition.Basic
public import TauCeti.Analysis.Convex.Polyhedron.Basic
public import TauCeti.LinearAlgebra.Matrix.ColumnBasis
import TauCeti.Topology.Algebra.Module.AddSMul
import TauCeti.Topology.Algebra.Module.Baire
import TauCeti.LinearAlgebra.Matrix.NonnegSolution
import Mathlib.Algebra.Order.Group.Indicator

/-!
# Basis cones and chambers of vector partition functions

Let `A` be an integer matrix with rows indexed by `κ` and columns by `ι`, and let `e` be a column
basis of `A` (`Matrix.ColumnBasis`, in `TauCeti.LinearAlgebra.Matrix.ColumnBasis`). The basic
solution of `A *ᵥ x = b` for `e` is nonnegative exactly when `b` lies in the basis cone of `e`
(`Matrix.ColumnBasis.basicSolution_mem_partitionPolyhedron_iff`). If `A` has linearly independent
rows, Carathéodory's theorem shows that the basis cones cover the cone spanned by all columns
(`Matrix.exists_mem_basisCone_iff`).

A vector is *generic* if none of its basis coordinates, for any column basis, vanishes. A *chamber*
(`Matrix.Chamber`) is the intersection of all basis cones containing a given generic vector of the
column cone; it is recorded by the set of these column bases. The chambers are the maximal cones of
the chamber complex of De Loera–Sturmfels, the common refinement of the basis cones. They are
convex polyhedra with nonempty interior, and a chamber either lies in a basis cone or its interior
misses it (`Matrix.Chamber.subset_basisCone_or_disjoint_interior`). If `A` has linearly independent
rows, the chambers cover the cone spanned by the columns (`Matrix.iUnion_chamber`): a vector of this
cone is a limit of generic vectors of a basis cone.

The *chamber arrangement* of `A` (`Matrix.chamberArrangement`) is the finite family of all basis
coordinates `b ↦ ((A_e)⁻¹ *ᵥ b) k`. Its regions in the column cone refine the chambers, and can be
strictly smaller: for the columns `e₁, e₂, e₃, e₁ + e₂ + e₃` there are three chambers and six
regions.

That the interior of a chamber misses every basis cone not containing the chamber is a statement
about linear programming. Let `b` and `y` be generic, let every basis cone containing `b` contain
`y`, and suppose `y` lies in the basis cone of `e`. Among the nonnegative basic solutions for `b`,
take one, for `f` say, putting the least total weight outside the columns of `e`. Moving from `b` a
little away from `y` stays in the basis cone of `f`, and mixing the resulting solution with the one
for `y` supported on `e` would lower that weight unless the columns of `f` are those of `e`.

On the interior of a chamber, the column bases whose basic solution is nonnegative are therefore
the same for every right-hand side. This is the chamber decomposition on which, for unimodular
`A`, the vector partition function is a polynomial on each chamber (De Loera–Sturmfels,
Theorem 1.1).

## Main definitions

* `Matrix.chamberArrangement A`: the arrangement of all basis coordinates.
* `Matrix.Chamber A`: the chambers of `A`, as sets of vectors.

## Main results

* `Matrix.ColumnBasis.basicSolution_mem_partitionPolyhedron_iff`: the basic solution is feasible
  exactly on the basis cone.
* `Matrix.exists_mem_basisCone_iff`: the basis cones cover the column cone.
* `Matrix.Chamber.isConvexPolyhedron`, `Matrix.Chamber.nonempty_interior`: chambers are
  full-dimensional convex polyhedra.
* `Matrix.Chamber.subset_basisCone_or_disjoint_interior`: chambers refine the basis cones.
* `Matrix.iUnion_chamber`: the chambers cover the column cone.

## References

* B. Sturmfels, *On vector partition functions*, J. Combin. Theory Ser. A **72** (1995), 302–309.
* J. A. De Loera and B. Sturmfels, *Algebraic unimodular counting*, Math. Program. **96** (2003),
  183–203, §§1 and 3.
-/

public section

open Function

namespace Matrix

variable {κ ι : Type*} [Fintype κ] [DecidableEq κ]

namespace ColumnBasis

variable {A : Matrix κ ι ℤ} [Fintype ι]

/-- The basic solution of `e` for `b` lies in the partition polyhedron of `b` exactly when `b` lies
in the basis cone of `e`. -/
theorem basicSolution_mem_partitionPolyhedron_iff (e : A.ColumnBasis) {b : κ → ℝ} :
    e.basicSolution b ∈ A.partitionPolyhedron b ↔ b ∈ e.basisCone := by
  rw [mem_partitionPolyhedron, e.mem_basisCone_iff, and_iff_left (e.mulVec_basicSolution b)]
  refine ⟨fun h k => by simpa using h (e k), fun h j => ?_⟩
  by_cases hj : j ∈ Set.range e
  · obtain ⟨k, rfl⟩ := hj
    simpa using h k
  · simp [e.basicSolution_apply_of_notMem_range b hj]

/-- Every vector of a basis cone lies in the cone spanned by all columns. -/
theorem nonempty_partitionPolyhedron_of_mem_basisCone (e : A.ColumnBasis) {b : κ → ℝ}
    (hb : b ∈ e.basisCone) : (A.partitionPolyhedron b).Nonempty :=
  ⟨_, e.basicSolution_mem_partitionPolyhedron_iff.2 hb⟩

end ColumnBasis

/-- **Basic solutions.** If `A` has linearly independent rows, the cone spanned by its columns is
the union of the basis cones of its column bases: whenever `A *ᵥ x = b` has a nonnegative solution,
some basic solution is nonnegative. -/
theorem exists_mem_basisCone_iff [Fintype ι] {A : Matrix κ ι ℤ} (hA : LinearIndependent ℤ A.row)
    {b : κ → ℝ} : (∃ e : A.ColumnBasis, b ∈ e.basisCone) ↔ (A.partitionPolyhedron b).Nonempty := by
  refine ⟨fun ⟨e, he⟩ => e.nonempty_partitionPolyhedron_of_mem_basisCone he, ?_⟩
  rintro ⟨x, hx⟩
  obtain ⟨hx, hxb⟩ := mem_partitionPolyhedron.1 hx
  obtain ⟨e, z, hz, hzb⟩ := exists_columnBasis_submatrix_mulVec_eq_of_nonneg hA hx
  rw [hxb, ← e.basisCoordinates_eq_iff] at hzb
  exact ⟨e, e.mem_basisCone_iff.2 (hzb ▸ hz)⟩

/-! ### Chambers -/

/-- The *chamber arrangement* of `A`: the family of all basis coordinates `b ↦ (A_e)⁻¹ *ᵥ b`,
indexed by a column basis `e` and a row index `k`, as continuous affine functions of `b`. A vector
is generic when none of these functions vanishes at it. The regions into which their zero sets cut
the column cone refine the chambers of `A`, and can be strictly smaller. -/
noncomputable def chamberArrangement (A : Matrix κ ι ℤ) (p : A.ColumnBasis × κ) :
    (κ → ℝ) →ᴬ[ℝ] ℝ :=
  (LinearMap.toContinuousLinearMap (p.1.basis.coord p.2)).toContinuousAffineMap

@[simp] theorem chamberArrangement_apply (A : Matrix κ ι ℤ) (p : A.ColumnBasis × κ) (b : κ → ℝ) :
    A.chamberArrangement p b = p.1.basisCoordinates b p.2 := by
  simp [chamberArrangement]

namespace ColumnBasis

variable {A : Matrix κ ι ℤ}

private theorem continuous_basisCoordinates_apply (e : A.ColumnBasis) (k : κ) :
    Continuous fun b => e.basisCoordinates b k :=
  (A.chamberArrangement (e, k)).continuous.congr (A.chamberArrangement_apply (e, k))

/-- The vectors with positive coordinates in a given column basis form an open set. -/
private theorem isOpen_setOf_basisCoordinates_pos (e : A.ColumnBasis) :
    IsOpen {b : κ → ℝ | ∀ k, 0 < e.basisCoordinates b k} := by
  simp only [Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun k =>
    isOpen_lt continuous_const (e.continuous_basisCoordinates_apply k)

/-- Every vector of a basis cone is a limit of vectors with positive coordinates, moving into the
cone along the sum of the columns of the basis. -/
private theorem mem_closure_setOf_basisCoordinates_pos (e : A.ColumnBasis) {b : κ → ℝ}
    (hb : b ∈ e.basisCone) : b ∈ closure {b : κ → ℝ | ∀ k, 0 < e.basisCoordinates b k} := by
  set w := (A.map (Int.cast : ℤ → ℝ)).submatrix id e *ᵥ fun _ => 1
  refine mem_closure_of_tendsto
    (TauCeti.tendsto_add_smul_nhdsWithin_zero (Set.Ioi (0 : ℝ)) b w) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht k
  have := e.mem_basisCone_iff.1 hb k
  simp only [basisCoordinates_add, basisCoordinates_smul, w, basisCoordinates_submatrix_mulVec,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one, Pi.zero_apply] at this ⊢
  linarith [Set.mem_Ioi.1 ht]

/-- Generic vectors are dense. -/
private theorem dense_setOf_generic [Finite ι] (A : Matrix κ ι ℤ) :
    Dense {b : κ → ℝ | ∀ (e : A.ColumnBasis) k, e.basisCoordinates b k ≠ 0} := by
  simpa [Prod.forall] using ContinuousLinearMap.dense_setOf_forall_apply_ne_zero
    (f := fun p : A.ColumnBasis × κ => LinearMap.toContinuousLinearMap (p.1.basis.coord p.2))
    fun p h => by simpa using DFunLike.congr_fun h (p.1.basis p.2)

/-- If a generic vector `b` lies in the basis cone of `f`, then for some `ε > 0` the vector
`(1 + ε) • b - ε • y`, reached by moving from `b` away from `y`, still does. -/
private theorem exists_pos_mem_basisCone {b : κ → ℝ} (y : κ → ℝ) {f : A.ColumnBasis}
    (hf : b ∈ f.basisCone) (hb : ∀ k, f.basisCoordinates b k ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ (1 + ε) • b + (-ε) • y ∈ f.basisCone := by
  have hmem : {b : κ → ℝ | ∀ k, 0 < f.basisCoordinates b k} ∈ nhds b :=
    f.isOpen_setOf_basisCoordinates_pos.mem_nhds fun k =>
      (f.mem_basisCone_iff.1 hf k).lt_of_ne' (hb k)
  have hc : Continuous fun ε : ℝ => (1 + ε) • b + (-ε) • y := by fun_prop
  have hev := (hc.tendsto' 0 b (by simp)).eventually hmem
  obtain ⟨ε, hε, hε0⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
  exact ⟨ε, hε0, f.mem_basisCone_iff.2 fun k => (hε k).le⟩

/-- The cost of a basic solution is the cost of the basis coordinates. -/
private theorem sum_mul_basicSolution [Fintype ι] (e : A.ColumnBasis) (w : ι → ℝ) (b : κ → ℝ) :
    ∑ j, w j * e.basicSolution b j = ∑ k, w (e k) * e.basisCoordinates b k :=
  (Fintype.sum_of_injective e e.injective _ _
    (fun j hj => by simp [e.basicSolution_apply_of_notMem_range _ hj]) fun k => by simp).symm

/-- Let `f` have the least cost among the basic solutions for `b` that are nonnegative, with no
coordinate of `b` zero, and let `y` lie in the basis cone of a column basis `e` whose columns are
free. Then the coordinates of `y` for `f` have cost at most zero. -/
private theorem sum_mul_basisCoordinates_nonpos [Finite ι] {w : ι → ℝ} (hw : 0 ≤ w)
    {b y : κ → ℝ} {e f : A.ColumnBasis} (hf : b ∈ f.basisCone)
    (hb : ∀ k, f.basisCoordinates b k ≠ 0)
    (hmin : ∀ g : A.ColumnBasis, b ∈ g.basisCone →
      ∑ k, w (f k) * f.basisCoordinates b k ≤ ∑ k, w (g k) * g.basisCoordinates b k)
    (he : y ∈ e.basisCone) (hwe : ∀ k, w (e k) = 0) :
    ∑ k, w (f k) * f.basisCoordinates y k ≤ 0 := by
  classical
  have := Fintype.ofFinite ι
  -- `u` solves `A *ᵥ u = (1 + ε) • b - ε • y`, and `v` solves `A *ᵥ v = y` at no cost.
  obtain ⟨ε, hε, hεf⟩ := exists_pos_mem_basisCone y hf hb
  obtain ⟨hu, hAu⟩ := mem_partitionPolyhedron.1 (f.basicSolution_mem_partitionPolyhedron_iff.2 hεf)
  obtain ⟨hv, hAv⟩ := mem_partitionPolyhedron.1 (e.basicSolution_mem_partitionPolyhedron_iff.2 he)
  -- `u + ε • v` solves the system for `(1 + ε) • b`; compare it with a basic solution for `g`.
  obtain ⟨g, z, hz, hgz, hle⟩ := exists_columnBasis_submatrix_mulVec_eq_and_sum_mul_le
    e.linearIndependent_row hw (add_nonneg hu (smul_nonneg hε.le hv))
  rw [mulVec_add, mulVec_smul, hAu, hAv, neg_smul, neg_add_cancel_right,
    ← g.basisCoordinates_eq_iff, basisCoordinates_smul] at hgz
  have h1 : 0 < 1 + ε := by linarith
  have hg : b ∈ g.basisCone := g.mem_basisCone_iff.2 fun k =>
    nonneg_of_mul_nonneg_right (by simpa [← hgz] using hz k) h1
  -- Expand all costs in the coordinates of `b` and `y`.
  simp only [← hgz, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
    mul_left_comm _ ε, ← Finset.mul_sum, sum_mul_basicSolution, hwe, zero_mul,
    Finset.sum_const_zero, mul_zero, add_zero, basisCoordinates_add, basisCoordinates_smul,
    mul_left_comm _ (1 + ε), mul_left_comm _ (-ε)] at hle
  have := mul_le_mul_of_nonneg_left (hmin g hg) h1.le
  exact nonpos_of_mul_nonpos_right (by linarith) hε

/-- Let `b` and `y` be generic, and let every basis cone containing `b` contain `y`. If `b` lies in
some basis cone, it lies in every basis cone containing `y`. -/
private theorem mem_basisCone_of_generic [Finite ι] {b y : κ → ℝ}
    (hb : ∀ (e : A.ColumnBasis) k, e.basisCoordinates b k ≠ 0)
    (hy : ∀ (e : A.ColumnBasis) k, e.basisCoordinates y k ≠ 0)
    (h : ∀ e : A.ColumnBasis, b ∈ e.basisCone → y ∈ e.basisCone) {e₀ : A.ColumnBasis}
    (h₀ : b ∈ e₀.basisCone) {e : A.ColumnBasis} (he : y ∈ e.basisCone) : b ∈ e.basisCone := by
  classical
  have := Fintype.ofFinite ι
  -- The weight `w` counts the columns outside `e`; `f` is a basis of least weight for `b`.
  let w : ι → ℝ := (Set.range e)ᶜ.indicator 1
  have hw : 0 ≤ w := Set.indicator_nonneg fun _ _ => zero_le_one
  obtain ⟨f, hf, hmin⟩ := Set.exists_min_image {f : A.ColumnBasis | b ∈ f.basisCone}
    (fun f => ∑ k, w (f k) * f.basisCoordinates b k) (Set.toFinite _) ⟨e₀, h₀⟩
  have hnonneg (k : κ) : 0 ≤ w (f k) * f.basisCoordinates y k :=
    mul_nonneg (hw _) (f.mem_basisCone_iff.1 (h f hf) k)
  have hzero : ∑ k, w (f k) * f.basisCoordinates y k = 0 :=
    (sum_mul_basisCoordinates_nonpos hw hf (hb f) hmin he fun k => by simp [w]).antisymm
      (Finset.sum_nonneg fun k _ => hnonneg k)
  -- Hence the coordinates of `y` for `f`, all positive, are carried by columns of `e`.
  have hsub : Set.range f ⊆ Set.range e := by
    rintro _ ⟨k, rfl⟩
    by_contra hk
    have := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hnonneg k).1 hzero k (Finset.mem_univ k)
    simp [w, hk, hy f k] at this
  have hrange : Set.range f = Set.range e := Set.eq_of_subset_of_ncard_le hsub (by
    rw [Set.ncard_range_of_injective f.injective, Set.ncard_range_of_injective e.injective])
  exact basisCone_eq_of_range_eq hrange ▸ hf

end ColumnBasis

/-- A *chamber* of the integer matrix `A`: the intersection of all basis cones containing a given
generic vector `b` of the cone spanned by the columns of `A`, where `b` is generic if none of its
basis coordinates, for any column basis, is zero. The chambers are the maximal cones of the chamber
complex of De Loera–Sturmfels. A chamber is recorded by the set `bases` of the column bases whose
cones contain it; as a set of vectors (`Matrix.Chamber.mem_iff`) it is the intersection of these
cones, and so is closed. Two generic vectors in the same basis cones give the same chamber. -/
@[ext]
structure Chamber (A : Matrix κ ι ℤ) where
  /-- The column bases whose basis cones contain the chamber. -/
  bases : Set A.ColumnBasis
  nonempty_bases : bases.Nonempty
  exists_generic : ∃ b : κ → ℝ, (∀ (e : A.ColumnBasis) k, e.basisCoordinates b k ≠ 0) ∧
    bases = {e | b ∈ e.basisCone}

namespace Chamber

variable {A : Matrix κ ι ℤ}

/-- A chamber is determined by its set of vectors. -/
theorem iInter_basisCone_injective :
    Injective fun D : A.Chamber => ⋂ e ∈ D.bases, (e.basisCone : Set (κ → ℝ)) := by
  have key {D D' : A.Chamber} (h : ⋂ e ∈ D.bases, (e.basisCone : Set (κ → ℝ)) =
      ⋂ e ∈ D'.bases, (e.basisCone : Set (κ → ℝ))) : D'.bases ⊆ D.bases := by
    obtain ⟨b, -, hb⟩ := D.exists_generic
    have hbD : b ∈ ⋂ e ∈ D.bases, (e.basisCone : Set (κ → ℝ)) :=
      Set.mem_iInter₂.2 fun e he => by rwa [hb] at he
    exact fun e he => by
      rw [hb]
      exact Set.mem_iInter₂.1 (h ▸ hbD) e he
  exact fun D D' h => Chamber.ext ((key h.symm).antisymm (key h))

noncomputable instance : SetLike A.Chamber (κ → ℝ) where
  coe D := ⋂ e ∈ D.bases, (e.basisCone : Set (κ → ℝ))
  coe_injective := iInter_basisCone_injective

theorem coe_def (D : A.Chamber) :
    (D : Set (κ → ℝ)) = ⋂ e ∈ D.bases, (e.basisCone : Set (κ → ℝ)) := (rfl)

/-- A vector lies in a chamber exactly when it lies in the basis cones of all its column bases. -/
theorem mem_iff (D : A.Chamber) {b : κ → ℝ} : b ∈ D ↔ ∀ e ∈ D.bases, b ∈ e.basisCone := by
  rw [← SetLike.mem_coe, coe_def]
  simp

instance [Finite ι] : Finite A.Chamber :=
  Finite.of_injective _ fun _ _ => Chamber.ext

/-- Every chamber is a convex polyhedron. -/
theorem isConvexPolyhedron [Finite ι] (D : A.Chamber) :
    TauCeti.IsConvexPolyhedron (D : Set (κ → ℝ)) := by
  have h := TauCeti.isConvexPolyhedron_setOf_forall fun p : D.bases × κ =>
    -A.chamberArrangement (p.1, p.2)
  convert h using 1
  ext b
  simp [D.mem_iff, ColumnBasis.mem_basisCone_iff, Pi.le_def]

/-- Every chamber is full-dimensional: it has nonempty interior. -/
theorem nonempty_interior [Finite ι] (D : A.Chamber) : (interior (D : Set (κ → ℝ))).Nonempty := by
  obtain ⟨b, hb, hbases⟩ := D.exists_generic
  have hopen : IsOpen (⋂ e ∈ D.bases, {b : κ → ℝ | ∀ k, 0 < e.basisCoordinates b k}) :=
    (Set.toFinite _).isOpen_biInter fun e _ => e.isOpen_setOf_basisCoordinates_pos
  refine ⟨b, interior_maximal (fun y hy => D.mem_iff.2 fun e he => ?_) hopen
    (Set.mem_iInter₂.2 fun e he k => ?_)⟩
  · exact e.mem_basisCone_iff.2 fun k => (Set.mem_iInter₂.1 hy e he k).le
  · rw [hbases] at he
    exact (e.mem_basisCone_iff.1 he k).lt_of_ne' (hb e k)

/-- A chamber lies in the basis cone of each of its column bases. -/
theorem subset_basisCone (D : A.Chamber) {e : A.ColumnBasis} (he : e ∈ D.bases) :
    (D : Set (κ → ℝ)) ⊆ e.basisCone := fun _ hb => D.mem_iff.1 hb e he

/-- Every chamber lies in the basis cone of some column basis. -/
theorem exists_subset_basisCone (D : A.Chamber) :
    ∃ e : A.ColumnBasis, (D : Set (κ → ℝ)) ⊆ e.basisCone :=
  D.nonempty_bases.imp fun _ => D.subset_basisCone

/-- Every chamber lies in the cone spanned by the columns of `A`. -/
theorem nonempty_partitionPolyhedron [Fintype ι] (D : A.Chamber) {b : κ → ℝ} (hb : b ∈ D) :
    (A.partitionPolyhedron b).Nonempty := by
  obtain ⟨e, he⟩ := D.exists_subset_basisCone
  exact e.nonempty_partitionPolyhedron_of_mem_basisCone (he hb)

/-- **The chambers refine the basis cones.** A chamber either lies in the basis cone of a column
basis `e`, or its interior is disjoint from that cone. -/
theorem subset_basisCone_or_disjoint_interior [Finite ι] (D : A.Chamber) (e : A.ColumnBasis) :
    (D : Set (κ → ℝ)) ⊆ e.basisCone ∨ Disjoint (interior (D : Set (κ → ℝ))) e.basisCone := by
  by_cases he : e ∈ D.bases
  · exact Or.inl (D.subset_basisCone he)
  refine Or.inr (Set.disjoint_left.2 fun b hb hbe => he ?_)
  -- Near a common vector `b` there is a generic one, `y`, still in the chamber and in the cone.
  obtain ⟨b₀, hb₀, hbases⟩ := D.exists_generic
  obtain ⟨y, ⟨hyD, hye⟩, hy⟩ := (ColumnBasis.dense_setOf_generic A).inter_open_nonempty _
    (isOpen_interior.inter e.isOpen_setOf_basisCoordinates_pos)
    (mem_closure_iff.1 (e.mem_closure_setOf_basisCoordinates_pos hbe) _ isOpen_interior hb)
  obtain ⟨e₀, he₀⟩ := D.nonempty_bases
  have hyD' := D.mem_iff.1 (interior_subset hyD)
  rw [hbases] at he₀ hyD' ⊢
  exact ColumnBasis.mem_basisCone_of_generic hb₀ hy hyD' he₀
    (e.mem_basisCone_iff.2 fun k => (hye k).le)

end Chamber

/-- **The chambers cover the column cone.** If `A` has linearly independent rows, every vector of
the cone spanned by the columns of `A` lies in some chamber, and the chambers lie in that cone. -/
theorem iUnion_chamber [Fintype ι] {A : Matrix κ ι ℤ} (hA : LinearIndependent ℤ A.row) :
    ⋃ D : A.Chamber, (D : Set (κ → ℝ)) = {b | (A.partitionPolyhedron b).Nonempty} := by
  refine Set.Subset.antisymm
    (Set.iUnion_subset fun D _ hb => D.nonempty_partitionPolyhedron hb) fun b hb => ?_
  obtain ⟨e, he⟩ := (exists_mem_basisCone_iff hA).2 hb
  -- Every generic vector with positive coordinates in the basis `e` lies in a chamber.
  have hsub : {y : κ → ℝ | ∀ k, 0 < e.basisCoordinates y k} ∩
      {y | ∀ (f : A.ColumnBasis) k, f.basisCoordinates y k ≠ 0} ⊆
        ⋃ D : A.Chamber, (D : Set (κ → ℝ)) := by
    rintro y ⟨hye, hy⟩
    let D : A.Chamber :=
      { bases := {f | y ∈ f.basisCone}
        nonempty_bases := ⟨e, e.mem_basisCone_iff.2 fun k => (hye k).le⟩
        exists_generic := ⟨y, hy, rfl⟩ }
    exact Set.mem_iUnion.2 ⟨D, D.mem_iff.2 fun _ => id⟩
  have hclosed : IsClosed (⋃ D : A.Chamber, (D : Set (κ → ℝ))) :=
    isClosed_iUnion_of_finite fun D => D.isConvexPolyhedron.isClosed
  -- Such vectors are dense in the basis cone of `e`, which contains `b`.
  exact closure_minimal hsub hclosed (closure_minimal
    ((ColumnBasis.dense_setOf_generic A).open_subset_closure_inter
      e.isOpen_setOf_basisCoordinates_pos) isClosed_closure
    (e.mem_closure_setOf_basisCoordinates_pos he))

end Matrix

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.Element
public import TauCeti.NumericalAnalysis.FiniteElement.Mesh
import TauCeti.Analysis.Convex.Combination
import TauCeti.Analysis.Convex.Topology
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.NumericalAnalysis.FiniteElement.BoundaryFacet

/-!
# Global Lagrange finite element spaces

The Lagrange space on a conforming simplicial mesh consists of functions that vanish outside
the mesh region and are polynomial of degree at most `k` on each closed cell. Continuity on
the mesh region follows from continuity on the finitely many closed cells. Each cell polynomial
is uniquely determined, even at degree zero, since the cells have nonempty topological interior.
For the same reason a Lagrange function is determined by its values almost everywhere on the open
mesh domain (`TauCeti.SimplicialMesh.eq_of_ae_eq_of_mem_lagrangeSpace`). A polynomial of degree at
most `k`, cut off outside the mesh region, is a Lagrange function
(`TauCeti.SimplicialMesh.lagrangeOfPolynomial`).

Refining a mesh enlarges its Lagrange spaces
(`TauCeti.SimplicialMesh.lagrangeSpace_le_of_closedInterior_subset`).

For positive degree the global degrees of freedom are evaluations at the union of all local
Lagrange nodes. The local interpolants of common nodal data agree on cell intersections by
face unisolvence and conformity. Consequently the global Lagrange element, the Ciarlet element
with the Lagrange space as shape functions and evaluations at the global nodes as degrees of
freedom, is unisolvent. Its nodal equivalence, nodal basis and interpolation operator are those
of `TauCeti.CiarletElement`, and the dimension of the space is the number of global nodes.

A function of pairs of points defines a Lagrange function of degree two through the products of the
barycentric coordinates of the cells (`TauCeti.SimplicialMesh.exists_mem_lagrangeSpace_two_eq_sum`).
It vanishes on the frontier of the mesh region if the given function vanishes on the edges contained
in the frontier (`TauCeti.SimplicialMesh.eqOn_zero_frontier_of_eq_sum`).

At degree one the global nodes are the vertices of the cells. On a cell a continuous piecewise
linear function is the affine interpolant of its vertex values
(`TauCeti.SimplicialMesh.eq_sum_mul_coord_of_mem_lagrangeSpace_one`), so such functions are ordered
by their vertex values (`TauCeti.SimplicialMesh.le_of_forall_points_le`).

## References

* A. Ern and J.-L. Guermond, *Finite Elements I: Approximation and Interpolation*, Springer,
  2021, Proposition 19.4 (global unisolvence).
* S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed.,
  Springer, 2008, Section 3.3.
-/

public section

noncomputable section

open MeasureTheory Set Module
open scoped ENNReal

namespace TauCeti

variable {d : ℕ} (M : SimplicialMesh d) (k : ℕ)

namespace SimplicialMesh

/-- The continuous piecewise polynomial space of degree at most `k` on the mesh, represented
by functions defined to be zero outside the mesh region. Continuity on the region is a consequence
of the closed-cell polynomial restrictions. -/
def lagrangeSpace : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ) where
  carrier := {f | EqOn f 0 M.domainᶜ ∧
    ∀ i, ∃ q ∈ polynomialsDegLE (Fin d) k, EqOn f q (M.cell i).closedInterior}
  zero_mem' := ⟨eqOn_refl _ _, fun _ ↦ ⟨0, zero_mem _, eqOn_refl _ _⟩⟩
  add_mem' := by
    rintro f g ⟨hf, hf'⟩ ⟨hg, hg'⟩
    refine ⟨fun x hx ↦ ?_, fun i ↦ ?_⟩
    · simp [Pi.add_apply, hf hx, hg hx]
    · obtain ⟨p, hp, hfp⟩ := hf' i
      obtain ⟨q, hq, hgq⟩ := hg' i
      exact ⟨p + q, add_mem hp hq, fun x hx ↦ by simp [Pi.add_apply, hfp hx, hgq hx]⟩
  smul_mem' := by
    rintro a f ⟨hf, hf'⟩
    refine ⟨fun x hx ↦ ?_, fun i ↦ ?_⟩
    · simp [Pi.smul_apply, hf hx]
    · obtain ⟨q, hq, hfq⟩ := hf' i
      exact ⟨a • q, Submodule.smul_mem _ _ hq, fun x hx ↦ by simp [Pi.smul_apply, hfq hx]⟩

variable {k} in
/-- Membership means vanishing outside the mesh region and agreement with a degree-at-most-`k`
polynomial function on every closed cell. -/
theorem mem_lagrangeSpace_iff {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    f ∈ M.lagrangeSpace k ↔ EqOn f 0 M.domainᶜ ∧
      ∀ i, ∃ q ∈ polynomialsDegLE (Fin d) k, EqOn f q (M.cell i).closedInterior :=
  Iff.rfl

/-- The Lagrange spaces increase with the degree. -/
theorem lagrangeSpace_mono : Monotone M.lagrangeSpace := fun _ _ h _ hf ↦
  (M.mem_lagrangeSpace_iff).2 ⟨((M.mem_lagrangeSpace_iff).1 hf).1, fun i ↦
    (((M.mem_lagrangeSpace_iff).1 hf).2 i).imp fun _ hq ↦ ⟨polynomialsDegLE_mono _ h hq.1, hq.2⟩⟩

/-- **Lagrange spaces on nested meshes.** If every closed cell of `M'` lies in a closed cell of `M`
and the region of `M` lies in that of `M'`, then the Lagrange space of `M` is contained in that of
`M'`. -/
theorem lagrangeSpace_le_of_closedInterior_subset {M M' : SimplicialMesh d}
    (hdom : M.domain ⊆ M'.domain)
    (h : ∀ i, ∃ j, (M'.cell i).closedInterior ⊆ (M.cell j).closedInterior) :
    M.lagrangeSpace k ≤ M'.lagrangeSpace k := fun _ hf ↦
  (M'.mem_lagrangeSpace_iff).2 ⟨((M.mem_lagrangeSpace_iff).1 hf).1.mono (compl_subset_compl.2 hdom),
    fun i ↦ (h i).elim fun j hj ↦
      (((M.mem_lagrangeSpace_iff).1 hf).2 j).imp fun _ hq ↦ ⟨hq.1, hq.2.mono hj⟩⟩

/-- Every piecewise polynomial function is continuous on the mesh region, including its
boundary. -/
theorem continuousOn_of_mem_lagrangeSpace {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : f ∈ M.lagrangeSpace k) : ContinuousOn f M.domain := by
  rw [M.domain_eq_iUnion]
  apply (locallyFinite_of_finite _).continuousOn_iUnion
    (fun i ↦ (M.cell i).isClosed_closedInterior)
  intro i
  obtain ⟨q, hq, heq⟩ := ((M.mem_lagrangeSpace_iff).mp hf).2 i
  exact (contDiff_of_mem_polynomialsDegLE (n := 0) hq).continuous.continuousOn.congr heq

/-- A Lagrange function is in every `Lᵖ` of each closed cell. -/
theorem memLp_closedInterior_of_mem_lagrangeSpace {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : f ∈ M.lagrangeSpace k) (i : Fin M.numCells) (p : ℝ≥0∞) :
    MemLp f p (volume.restrict (M.cell i).closedInterior) :=
  ((M.continuousOn_of_mem_lagrangeSpace k hf).mono
    (M.closedInterior_subset_domain i)).memLp_restrict_of_subset_isCompact
      (M.cell i).isCompact_closedInterior (M.cell i).isClosed_closedInterior.measurableSet
      Subset.rfl p

/-- Every cell of a Lagrange function has a unique polynomial extension of degree at most
`k` to the ambient space. -/
theorem existsUnique_cellPolynomial (f : M.lagrangeSpace k) (i : Fin M.numCells) :
    ∃! q : polynomialsDegLE (Fin d) k, EqOn (f : EuclideanSpace ℝ (Fin d) → ℝ)
      (q : EuclideanSpace ℝ (Fin d) → ℝ) (M.cell i).closedInterior := by
  obtain ⟨q, hq, heq⟩ := ((M.mem_lagrangeSpace_iff).mp f.property).2 i
  refine ⟨⟨q, hq⟩, heq, fun p hp ↦ ?_⟩
  apply Subtype.ext
  exact eq_of_mem_polynomialsDegLE_of_eqOn_isOpen p.property hq isOpen_interior
    ((M.cell i).interior_closedInterior_nonempty finrank_euclideanSpace_fin)
    ((hp.symm.trans heq).mono interior_subset)

/-- The polynomial on a given cell, as a linear map from the Lagrange space to the ambient
polynomial function space. -/
def cellPolynomial (i : Fin M.numCells) : M.lagrangeSpace k →ₗ[ℝ]
    polynomialsDegLE (Fin d) k where
  toFun f := (M.existsUnique_cellPolynomial k f i).exists.choose
  map_add' f g := by
    apply (M.existsUnique_cellPolynomial k (f + g) i).unique
    · exact (M.existsUnique_cellPolynomial k (f + g) i).exists.choose_spec
    · intro x hx
      simp only [Submodule.coe_add, Pi.add_apply]
      exact congrArg₂ (· + ·)
        ((M.existsUnique_cellPolynomial k f i).exists.choose_spec hx)
        ((M.existsUnique_cellPolynomial k g i).exists.choose_spec hx)
  map_smul' a f := by
    apply (M.existsUnique_cellPolynomial k (a • f) i).unique
    · exact (M.existsUnique_cellPolynomial k (a • f) i).exists.choose_spec
    · intro x hx
      simp only [RingHom.id_apply, Submodule.coe_smul, Pi.smul_apply]
      exact congrArg (a • ·) ((M.existsUnique_cellPolynomial k f i).exists.choose_spec hx)

/-- The cell polynomial agrees with the original Lagrange function on the closed cell. -/
theorem eqOn_cellPolynomial (f : M.lagrangeSpace k) (i : Fin M.numCells) :
    EqOn (f : EuclideanSpace ℝ (Fin d) → ℝ)
      (M.cellPolynomial k i f : EuclideanSpace ℝ (Fin d) → ℝ) (M.cell i).closedInterior :=
  by simpa only [cellPolynomial, LinearMap.coe_mk, AddHom.coe_mk] using
    (M.existsUnique_cellPolynomial k f i).exists.choose_spec

/-- The absolute value of a piecewise affine function at a point of a closed cell is bounded
by its absolute value at some vertex of the cell. -/
theorem exists_abs_le_abs_vertex (v : M.lagrangeSpace 1) {i : Fin M.numCells}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ (M.cell i).closedInterior) :
    ∃ a, |v.val x| ≤ |v.val ((M.cell i).points a)| := by
  obtain ⟨A, hA⟩ := mem_polynomialsDegLE_one_iff.1 (M.cellPolynomial 1 i v).property
  have h := M.eqOn_cellPolynomial 1 v i
  rw [← hA] at h
  have hc := (convexOn_norm (convex_univ : Convex ℝ (univ : Set ℝ))).comp_affineMap A
  obtain ⟨_, ⟨a, rfl⟩, ha⟩ := hc.exists_ge_of_mem_convexHull
    (t := range (M.cell i).points) (by simp)
    (by rw [Affine.Simplex.convexHull_eq_closedInterior]; exact hx)
  refine ⟨a, ?_⟩
  rw [h hx, h ((M.cell i).point_mem_closedInterior a)]
  simpa only [Function.comp_apply, Real.norm_eq_abs] using ha

variable {k} in
/-- On a closed cell, the absolute value of a Lagrange function of positive degree is bounded
by a constant times its absolute value at some node of the cell. The constant depends only on
the dimension and degree and equals one for linear elements. -/
theorem exists_abs_le_mul_abs_node (hk : 0 < k) (v : M.lagrangeSpace k) {i : Fin M.numCells}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ (M.cell i).closedInterior) :
    ∃ α, |v.val x| ≤ (if k = 1 then 1 else Fintype.card (LatticeIndex d k) * (k : ℝ) ^ k) *
      |v.val ((M.cell i).node k α)| := by
  by_cases h : k = 1
  · subst k
    obtain ⟨a, ha⟩ := M.exists_abs_le_abs_vertex v hx
    have hn : (M.cell i).points a ∈ range ((M.cell i).node 1) := by
      rw [Affine.Simplex.range_node_one]
      exact mem_range_self a
    obtain ⟨α, hα⟩ := hn
    exact ⟨α, by simpa only [ite_true, one_mul, hα] using ha⟩
  let K := M.cell i
  obtain ⟨α, -, hα⟩ := Finset.exists_max_image Finset.univ
    (fun β ↦ |v.val (K.node k β)|) Finset.univ_nonempty
  refine ⟨α, ?_⟩
  rw [ite_eq_right h, M.eqOn_cellPolynomial k v i hx]
  refine K.abs_le_of_forall_abs_node_le (M.cellPolynomial k i v).property (fun β ↦ ?_) hx
  rw [← M.eqOn_cellPolynomial k v i (K.node_mem_closedInterior hk β)]
  exact hα β (Finset.mem_univ β)

/-- The cell polynomial is characterized by agreement on the closed cell. -/
theorem cellPolynomial_eq_iff (f : M.lagrangeSpace k) (i : Fin M.numCells)
    (q : polynomialsDegLE (Fin d) k) :
    M.cellPolynomial k i f = q ↔
      EqOn (f : EuclideanSpace ℝ (Fin d) → ℝ) (q : EuclideanSpace ℝ (Fin d) → ℝ)
        (M.cell i).closedInterior := by
  refine ⟨fun h ↦ h ▸ M.eqOn_cellPolynomial k f i, fun h ↦ ?_⟩
  exact (M.existsUnique_cellPolynomial k f i).unique (M.eqOn_cellPolynomial k f i) h

/-- A Lagrange function is determined by its cell polynomials. -/
theorem pi_cellPolynomial_injective : Function.Injective
    (LinearMap.pi (M.cellPolynomial k)) := by
  intro f g h
  apply Subtype.ext
  funext x
  by_cases hx : x ∈ M.domain
  · obtain ⟨i, hi⟩ := M.mem_domain.mp hx
    have hfg := congrFun h i
    simp only [LinearMap.pi_apply] at hfg
    rw [M.eqOn_cellPolynomial k f i hi, M.eqOn_cellPolynomial k g i hi, hfg]
  · rw [((M.mem_lagrangeSpace_iff).mp f.property).1 hx,
      ((M.mem_lagrangeSpace_iff).mp g.property).1 hx]

/-- The Lagrange space is finite-dimensional for every degree. -/
instance finiteDimensional_lagrangeSpace : FiniteDimensional ℝ (M.lagrangeSpace k) :=
  FiniteDimensional.of_injective (LinearMap.pi (M.cellPolynomial k))
    (M.pi_cellPolynomial_injective k)

/-- A polynomial of degree at most `k`, cut off outside the mesh region, as a function of the
Lagrange space, linearly in the polynomial. -/
def lagrangeOfPolynomial : polynomialsDegLE (Fin d) k →ₗ[ℝ] M.lagrangeSpace k where
  toFun q := ⟨M.domain.indicator q, fun _ hx ↦ indicator_of_notMem hx _, fun i ↦
    ⟨q, q.property, fun _ hx ↦ indicator_of_mem (M.closedInterior_subset_domain i hx) _⟩⟩
  map_add' q r := Subtype.ext (indicator_add _ (q : EuclideanSpace ℝ (Fin d) → ℝ) r)
  map_smul' c q := Subtype.ext (indicator_const_smul _ c (q : EuclideanSpace ℝ (Fin d) → ℝ))

/-- The Lagrange function of a polynomial is the polynomial on the mesh region and zero
outside it. -/
theorem coe_lagrangeOfPolynomial (q : polynomialsDegLE (Fin d) k) :
    (M.lagrangeOfPolynomial k q : EuclideanSpace ℝ (Fin d) → ℝ) = M.domain.indicator q :=
  (rfl)

/-- The Lagrange function of a polynomial agrees with it on the mesh region. -/
theorem eqOn_lagrangeOfPolynomial (q : polynomialsDegLE (Fin d) k) :
    EqOn (M.lagrangeOfPolynomial k q : EuclideanSpace ℝ (Fin d) → ℝ) q M.domain := by
  rw [coe_lagrangeOfPolynomial]
  exact eqOn_indicator

/-- On every cell, the cell polynomial of the Lagrange function of a polynomial is that
polynomial. -/
@[simp]
theorem cellPolynomial_lagrangeOfPolynomial (q : polynomialsDegLE (Fin d) k)
    (i : Fin M.numCells) : M.cellPolynomial k i (M.lagrangeOfPolynomial k q) = q :=
  (M.cellPolynomial_eq_iff k _ i q).2
    ((M.eqOn_lagrangeOfPolynomial k q).mono (M.closedInterior_subset_domain i))

variable {k} in
/-- Two Lagrange functions that agree almost everywhere on the open mesh domain, for a measure
that charges every nonempty open set, are equal. -/
theorem eq_of_ae_eq_of_mem_lagrangeSpace {μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d))}
    [μ.IsOpenPosMeasure] {f g : EuclideanSpace ℝ (Fin d) → ℝ} (hf : f ∈ M.lagrangeSpace k)
    (hg : g ∈ M.lagrangeSpace k) (hfg : f =ᵐ[μ.restrict M.domainOpens] g) : f = g := by
  refine congrArg Subtype.val (M.pi_cellPolynomial_injective k (a₁ := ⟨f, hf⟩) (a₂ := ⟨g, hg⟩) <|
    funext fun i ↦ ?_)
  simp only [LinearMap.pi_apply]
  -- The two cell polynomials agree almost everywhere on the nonempty open interior of the cell.
  refine Subtype.ext (eq_of_mem_polynomialsDegLE_of_ae_eq_isOpen (mu := μ)
    (M.cellPolynomial k i _).property (M.cellPolynomial k i _).property isOpen_interior
    ((M.cell i).interior_closedInterior_nonempty finrank_euclideanSpace_fin) ?_)
  filter_upwards [MeasureTheory.ae_restrict_of_ae_restrict_of_subset
      (M.interior_closedInterior_subset_domainOpens i) hfg,
    MeasureTheory.ae_restrict_mem measurableSet_interior] with y hy hyi
  rw [← M.eqOn_cellPolynomial k _ i (interior_subset hyi),
    ← M.eqOn_cellPolynomial k _ i (interior_subset hyi)]
  exact hy

/-- The global Lagrange nodes are the union of the individual cells' nodes. -/
def globalNodes : Set (EuclideanSpace ℝ (Fin d)) :=
  ⋃ i, range ((M.cell i).node k)

@[simp]
theorem mem_globalNodes {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ M.globalNodes k ↔ ∃ i, ∃ α : LatticeIndex d k, (M.cell i).node k α = x := by
  simp [globalNodes]

/-- Every local node is a global node. -/
theorem range_node_subset_globalNodes (i : Fin M.numCells) :
    range ((M.cell i).node k) ⊆ M.globalNodes k := by
  rintro x ⟨α, rfl⟩
  exact (M.mem_globalNodes k).mpr ⟨i, α, rfl⟩

/-- The global node set is finite, including at degree zero. -/
theorem finite_globalNodes : (M.globalNodes k).Finite := by
  rw [globalNodes]
  exact finite_iUnion fun _ ↦ finite_range _

instance : Finite (M.globalNodes k) := (M.finite_globalNodes k).to_subtype

/-- At positive degree all global nodes lie in the mesh region. -/
theorem globalNodes_subset_domain (hk : 0 < k) : M.globalNodes k ⊆ M.domain := by
  intro x hx
  obtain ⟨i, α, rfl⟩ := (M.mem_globalNodes k).mp hx
  exact M.closedInterior_subset_domain i ((M.cell i).node_mem_closedInterior hk α)

variable {k} in
/-- On a mesh with at most one cell, all nodes of degrees one through the dimension
lie on the boundary. An interior node needs a positive weight at every vertex. -/
theorem globalNodes_subset_frontier_of_subsingleton [Subsingleton (Fin M.numCells)]
    (hk : 0 < k) (hkd : k ≤ d) : M.globalNodes k ⊆ frontier M.domain := by
  have : NeZero d := ⟨by omega⟩
  intro x hx
  obtain ⟨i, α, rfl⟩ := (M.mem_globalNodes k).mp hx
  obtain ⟨j, -, hj⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ)
    (f := α.val) (g := fun _ ↦ 1) (by simpa [α.sum_eq] using Nat.lt_succ_of_le hkd)
  have hb : M.IsBoundaryFacet i j :=
    M.isBoundaryFacet_iff.mpr fun i' hne ↦ (hne (Subsingleton.elim i' i)).elim
  exact hb.closedInterior_subset_frontier
    (((M.cell i).node_mem_closedInterior_faceOpposite_iff hk α j).mpr (Nat.lt_one_iff.mp hj))

/-- At positive degree, the local node sets of two cells coincide on their common closed-cell
intersection. -/
theorem range_node_inter_eq (hk : 0 < k) (i j : Fin M.numCells) :
    range ((M.cell i).node k) ∩ ((M.cell i).closedInterior ∩ (M.cell j).closedInterior) =
      range ((M.cell j).node k) ∩ ((M.cell i).closedInterior ∩ (M.cell j).closedInterior) := by
  rw [M.conforming i j]
  exact (M.cell i).range_node_inter_convexHull_eq (M.cell j) hk inter_subset_left inter_subset_right

/-- At positive degree the global nodes on each closed cell are exactly its local nodes. -/
theorem globalNodes_inter_closedInterior (hk : 0 < k) (i : Fin M.numCells) :
    M.globalNodes k ∩ (M.cell i).closedInterior = range ((M.cell i).node k) := by
  ext x
  constructor
  · rintro ⟨hx, hi⟩
    obtain ⟨j, α, rfl⟩ := (M.mem_globalNodes k).mp hx
    have hmem : (M.cell j).node k α ∈ range ((M.cell j).node k) ∩
        ((M.cell j).closedInterior ∩ (M.cell i).closedInterior) :=
      ⟨mem_range_self α, (M.cell j).node_mem_closedInterior hk α, hi⟩
    rw [M.range_node_inter_eq k hk j i] at hmem
    exact hmem.1
  · rintro ⟨α, rfl⟩
    exact ⟨M.range_node_subset_globalNodes k i (mem_range_self α),
      (M.cell i).node_mem_closedInterior hk α⟩

variable {k} in
/-- At positive degree, two Lagrange functions that agree at all global nodes on the
convex hull of a subset of a cell's vertices agree on that hull. -/
theorem eqOn_convexHull_of_eqOn_globalNodes (hk : 0 < k)
    {v w : EuclideanSpace ℝ (Fin d) → ℝ} (hv : v ∈ M.lagrangeSpace k)
    (hw : w ∈ M.lagrangeSpace k) (i : Fin M.numCells) {t : Set (EuclideanSpace ℝ (Fin d))}
    (ht : t ⊆ range (M.cell i).points) (heq : EqOn v w (M.globalNodes k ∩ convexHull ℝ t)) :
    EqOn v w (convexHull ℝ t) := by
  have hs : convexHull ℝ t ⊆ (M.cell i).closedInterior := by
    rw [← Affine.Simplex.convexHull_eq_closedInterior]
    exact convexHull_mono ht
  let q := M.cellPolynomial k i ⟨v, hv⟩
  let r := M.cellPolynomial k i ⟨w, hw⟩
  refine ((M.eqOn_cellPolynomial k ⟨v, hv⟩ i).mono hs).trans
    (EqOn.trans ?_ ((M.eqOn_cellPolynomial k ⟨w, hw⟩ i).mono hs).symm)
  apply (M.cell i).eqOn_convexHull_of_eqOn_nodes
    (M.affineSpan_cell_eq_top i) hk q.property r.property ht
  intro x hx
  rw [← M.eqOn_cellPolynomial k ⟨v, hv⟩ i (hs hx.2),
    ← M.eqOn_cellPolynomial k ⟨w, hw⟩ i (hs hx.2)]
  exact heq ⟨M.range_node_subset_globalNodes k i hx.1, hx.2⟩

variable {k} in
/-- At positive degree, two Lagrange functions agree on the frontier of the mesh region
if and only if they agree at the global nodes on that frontier. -/
theorem eqOn_frontier_iff_eqOn_globalNodes (hk : 0 < k)
    {v w : EuclideanSpace ℝ (Fin d) → ℝ} (hv : v ∈ M.lagrangeSpace k)
    (hw : w ∈ M.lagrangeSpace k) :
    EqOn v w (frontier M.domain) ↔ EqOn v w (M.globalNodes k ∩ frontier M.domain) := by
  refine ⟨fun h ↦ h.mono inter_subset_right, fun h x hx ↦ ?_⟩
  by_cases hd : d = 0
  · subst d
    have hfrontier := isClopen_iff_frontier_eq_empty.mp (isClopen_discrete M.domain)
    simp only [hfrontier, mem_empty_iff_false] at hx
  let : NeZero d := ⟨hd⟩
  obtain ⟨i, j, hxi, hj⟩ := M.mem_frontier_domain_iff.mp hx
  rw [← Affine.Simplex.convexHull_eq_closedInterior] at hxi hj
  exact M.eqOn_convexHull_of_eqOn_globalNodes hk hv hw i
    (by rw [Affine.Simplex.range_faceOpposite_points]; exact image_subset_range _ _)
    (h.mono (inter_subset_inter_right _ hj)) hxi

/-- Compatible cell polynomials glue to a Lagrange function. Compatibility is equality on every
pairwise intersection of closed cells. -/
theorem exists_mem_lagrangeSpace_of_compatible
    (q : Fin M.numCells → polynomialsDegLE (Fin d) k)
    (h : ∀ i j, EqOn (q i : EuclideanSpace ℝ (Fin d) → ℝ) (q j : EuclideanSpace ℝ (Fin d) → ℝ)
      ((M.cell i).closedInterior ∩ (M.cell j).closedInterior)) :
    ∃ f : M.lagrangeSpace k, ∀ i, EqOn (f : EuclideanSpace ℝ (Fin d) → ℝ)
      (q i : EuclideanSpace ℝ (Fin d) → ℝ) (M.cell i).closedInterior := by
  classical
  let g := iUnionLift (fun i ↦ (M.cell i).closedInterior)
    (fun i x ↦ (q i : EuclideanSpace ℝ (Fin d) → ℝ) x) (fun i j x hi hj ↦ h i j ⟨hi, hj⟩)
    M.domain M.domain_eq_iUnion.subset
  let f := Function.extend (Subtype.val : M.domain → EuclideanSpace ℝ (Fin d)) g 0
  have heq : ∀ i, EqOn f (q i : EuclideanSpace ℝ (Fin d) → ℝ) (M.cell i).closedInterior := by
    intro i x hx
    exact (Subtype.val_injective.extend_apply g 0 ⟨x, M.closedInterior_subset_domain i hx⟩).trans
      (iUnionLift_of_mem _ hx)
  have hf : f ∈ M.lagrangeSpace k :=
    (M.mem_lagrangeSpace_iff).mpr ⟨fun x hx ↦ Function.extend_apply'
      _ _ _ fun ⟨y, hy⟩ ↦ hx (hy ▸ y.property), fun i ↦ ⟨q i, (q i).property, heq i⟩⟩
  exact ⟨⟨f, hf⟩, heq⟩

/-- The global Lagrange element of degree `k` on the mesh: the Lagrange space as shape functions
and evaluations at the global nodes as degrees of freedom, defined on every function. -/
def lagrangeGlobalElement :
    CiarletElement ℝ (EuclideanSpace ℝ (Fin d) → ℝ) (M.globalNodes k) where
  P := M.lagrangeSpace k
  D := ⊤
  P_le_D := le_top
  dof x := (LinearMap.proj x.val).comp (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)).subtype

@[simp]
theorem lagrangeGlobalElement_P : (M.lagrangeGlobalElement k).P = M.lagrangeSpace k :=
  (rfl)

@[simp]
theorem lagrangeGlobalElement_D : (M.lagrangeGlobalElement k).D = ⊤ :=
  (rfl)

/-- The degrees of freedom of the global Lagrange element are the evaluations at the global
nodes. -/
@[simp]
theorem lagrangeGlobalElement_dof_apply (x : M.globalNodes k) (f : (M.lagrangeGlobalElement k).D) :
    (M.lagrangeGlobalElement k).dof x f = (f : EuclideanSpace ℝ (Fin d) → ℝ) x :=
  (rfl)

/-- For positive degree, a Lagrange function is determined by its global nodal values. -/
theorem lagrangeGlobalElement_evalDof_injective (hk : 0 < k) :
    Function.Injective (M.lagrangeGlobalElement k).evalDof := by
  rintro ⟨f, hf⟩ ⟨g, hg⟩ h
  rw [lagrangeGlobalElement_P] at hf hg
  have hfg := M.pi_cellPolynomial_injective k (a₁ := ⟨f, hf⟩) (a₂ := ⟨g, hg⟩) <| funext fun i ↦ by
    simp only [LinearMap.pi_apply]
    apply Subtype.ext
    apply (M.cell i).eq_of_forall_node_eq
      (M.affineSpan_cell_eq_top i)
      (M.cellPolynomial k i _).property (M.cellPolynomial k i _).property
    intro α
    have hx := (M.cell i).node_mem_closedInterior hk α
    have hn : (M.cell i).node k α ∈ M.globalNodes k :=
      M.range_node_subset_globalNodes k i (mem_range_self α)
    rw [← M.eqOn_cellPolynomial k _ i hx, ← M.eqOn_cellPolynomial k _ i hx]
    simpa using congrFun h ⟨_, hn⟩
  exact Subtype.ext (congrArg Subtype.val hfg)

/-- At positive degree, the local interpolants of a common function agree on every closed-cell
intersection. -/
theorem eqOn_inter_of_isLagrangeInterpolant (hk : 0 < k)
    {f p q : EuclideanSpace ℝ (Fin d) → ℝ} {i j : Fin M.numCells}
    (hp : (M.cell i).IsLagrangeInterpolant k f p)
    (hq : (M.cell j).IsLagrangeInterpolant k f q) :
    EqOn p q ((M.cell i).closedInterior ∩ (M.cell j).closedInterior) := by
  rw [Affine.Simplex.isLagrangeInterpolant_iff] at hp hq
  rw [M.conforming i j]
  apply (M.cell i).eqOn_convexHull_of_eqOn_nodes
    (M.affineSpan_cell_eq_top i) hk hp.1 hq.1 inter_subset_left
  intro x hx
  have hx' := hx
  rw [← M.conforming i j, M.range_node_inter_eq k hk i j] at hx'
  obtain ⟨α, rfl⟩ := hx.1
  obtain ⟨β, hβ⟩ := hx'.1
  rw [hp.2 α, ← hβ, hq.2 β]

/-- The affine interpolants `∑ₐ f(vₐ) λₐ` of a function at the vertices of two cells agree at every
common point of the cells. -/
theorem sum_mul_coord_eq_of_mem_of_mem (f : EuclideanSpace ℝ (Fin d) → ℝ) {i j : Fin M.numCells}
    {x : EuclideanSpace ℝ (Fin d)} (hi : x ∈ (M.cell i).closedInterior)
    (hj : x ∈ (M.cell j).closedInterior) :
    ∑ a, f ((M.cell i).points a) *
        ((M.cell i).affineBasis (M.affineSpan_cell_eq_top i)).coord a x =
      ∑ a, f ((M.cell j).points a) *
        ((M.cell j).affineBasis (M.affineSpan_cell_eq_top j)).coord a x :=
  M.eqOn_inter_of_isLagrangeInterpolant 1 one_pos
    ((M.cell i).isLagrangeInterpolant_one (M.affineSpan_cell_eq_top i) f)
    ((M.cell j).isLagrangeInterpolant_one (M.affineSpan_cell_eq_top j) f) ⟨hi, hj⟩

/-- **Quadratic Lagrange functions from data on pairs of vertices.** For every function `G` of two
points there is a Lagrange function of degree two equal to `∑ₐ ∑_b G(vₐ, v_b) λₐ λ_b` on every cell,
in the barycentric coordinates `λₐ` of its vertices `vₐ`. For instance, if `G` is the indicator of
an edge `{y, z}` of the mesh as an unordered pair, this is half the nodal basis function of the
midpoint of the edge. -/
theorem exists_mem_lagrangeSpace_two_eq_sum
    (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    ∃ v ∈ M.lagrangeSpace 2, ∀ i, ∀ x ∈ (M.cell i).closedInterior,
      v x = ∑ a, ∑ b, G ((M.cell i).points a) ((M.cell i).points b) *
        (((M.cell i).affineBasis (M.affineSpan_cell_eq_top i)).coord a x *
          ((M.cell i).affineBasis (M.affineSpan_cell_eq_top i)).coord b x) := by
  let l (i : Fin M.numCells) := ((M.cell i).affineBasis (M.affineSpan_cell_eq_top i)).coord
  let q (i : Fin M.numCells) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
    ∑ a, ∑ b, G ((M.cell i).points a) ((M.cell i).points b) * (l i a x * l i b x)
  have hq (i : Fin M.numCells) : q i ∈ polynomialsDegLE (Fin d) 2 := by
    have h : q i = ∑ a, ∑ b, G ((M.cell i).points a) ((M.cell i).points b) •
        (⇑(l i a) * ⇑(l i b)) := by
      ext x
      simp [q]
    rw [h]
    refine Submodule.sum_mem _ fun a _ ↦ Submodule.sum_mem _ fun b _ ↦ Submodule.smul_mem _ _ ?_
    exact mul_mem_polynomialsDegLE (m := 1) (k := 1) (l i a).coe_mem_polynomialsDegLE
      (l i b).coe_mem_polynomialsDegLE
  refine M.exists_mem_lagrangeSpace_of_compatible 2 (fun i ↦ ⟨q i, hq i⟩) (fun i j x hx ↦ ?_)
    |>.elim fun v hv ↦ ⟨v, v.property, hv⟩
  -- exchange the vertices of the two cells in one variable at a time
  calc q i x = ∑ a, (∑ b, G ((M.cell i).points a) ((M.cell i).points b) * l i b x) * l i a x :=
        Finset.sum_congr rfl fun a _ ↦ by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun b _ ↦ by ring
    _ = ∑ a, (∑ b, G ((M.cell i).points a) ((M.cell j).points b) * l j b x) * l i a x := by
        simp only [l, M.sum_mul_coord_eq_of_mem_of_mem _ hx.1 hx.2]
    _ = ∑ a, (∑ b, G ((M.cell j).points a) ((M.cell j).points b) * l j b x) * l j a x :=
        M.sum_mul_coord_eq_of_mem_of_mem
          (fun y ↦ ∑ b, G y ((M.cell j).points b) * l j b x) hx.1 hx.2
    _ = q j x := Finset.sum_congr rfl fun a _ ↦ by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun b _ ↦ by ring

/-- A function equal to `∑ₐ ∑_b G(vₐ, v_b) λₐ λ_b` on every cell, as in
`TauCeti.SimplicialMesh.exists_mem_lagrangeSpace_two_eq_sum`, vanishes on the frontier of the mesh
region if `G` vanishes on the edges contained in that frontier. -/
theorem eqOn_zero_frontier_of_eq_sum
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : ∀ y z, segment ℝ y z ⊆ frontier M.domain → G y z = 0)
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ i, ∀ x ∈ (M.cell i).closedInterior,
      f x = ∑ a, ∑ b, G ((M.cell i).points a) ((M.cell i).points b) *
        (((M.cell i).affineBasis (M.affineSpan_cell_eq_top i)).coord a x *
          ((M.cell i).affineBasis (M.affineSpan_cell_eq_top i)).coord b x)) :
    EqOn f 0 (frontier M.domain) := by
  intro x hx
  obtain rfl | hd := eq_or_ne d 0
  · simp at hx
  have : NeZero d := ⟨hd⟩
  obtain ⟨i, j, hxj, hj⟩ := M.mem_frontier_domain_iff.1 hx
  have hxj' := ((M.cell i).mem_closedInterior_faceOpposite_iff_coord
    (M.affineSpan_cell_eq_top i) j).1 hxj
  rw [hf i x (((M.cell i).mem_closedInterior_iff_coord_nonneg (M.affineSpan_cell_eq_top i)).2
    hxj'.1)]
  refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
  by_cases ha : a = j
  · simp [ha, hxj'.2]
  by_cases hb : b = j
  · simp [hb, hxj'.2]
  have hmem {c : Fin (d + 1)} (hc : c ≠ j) :
      (M.cell i).points c ∈ ((M.cell i).faceOpposite j).closedInterior :=
    (Affine.Simplex.point_mem_closedInterior_faceOpposite_iff _).2 hc
  rw [hG _ _ (((Affine.Simplex.convex_closedInterior _).segment_subset (hmem ha) (hmem hb)).trans
    hj), zero_mul]

/-- At positive degree, every assignment of global nodal values is attained by a Lagrange
function. -/
theorem lagrangeGlobalElement_evalDof_surjective (hk : 0 < k) :
    Function.Surjective (M.lagrangeGlobalElement k).evalDof := by
  classical
  intro c
  let f := Function.extend (Subtype.val : M.globalNodes k → EuclideanSpace ℝ (Fin d)) c 0
  have hlocal (i : Fin M.numCells) := (M.cell i).existsUnique_isLagrangeInterpolant
    (k := k) (M.affineSpan_cell_eq_top i) f
  let q (i : Fin M.numCells) : polynomialsDegLE (Fin d) k :=
    ⟨(hlocal i).exists.choose, ((Affine.Simplex.isLagrangeInterpolant_iff _).mp
      (hlocal i).exists.choose_spec).1⟩
  have hq (i : Fin M.numCells) : (M.cell i).IsLagrangeInterpolant k f
      (q i : EuclideanSpace ℝ (Fin d) → ℝ) := by
    simpa only [q, Subtype.coe_mk] using (hlocal i).exists.choose_spec
  obtain ⟨u, hu⟩ := M.exists_mem_lagrangeSpace_of_compatible k q fun i j ↦
    M.eqOn_inter_of_isLagrangeInterpolant k hk (hq i) (hq j)
  refine ⟨⟨u, (M.lagrangeGlobalElement_P k).symm ▸ u.property⟩, funext fun x ↦ ?_⟩
  obtain ⟨i, α, hα⟩ := (M.mem_globalNodes k).mp x.property
  have hv := hu i ((M.cell i).node_mem_closedInterior hk α)
  have hnode := ((Affine.Simplex.isLagrangeInterpolant_iff _).mp (hq i)).2 α
  rw [hα] at hv hnode
  simp [hv, hnode, f]

variable {k} in
/-- At positive degree, arbitrary function data have a global Lagrange interpolant. -/
theorem exists_mem_lagrangeSpace_eqOn_nodes (hk : 0 < k) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∃ v ∈ M.lagrangeSpace k, EqOn v f (M.globalNodes k) := by
  obtain ⟨v, hv⟩ := M.lagrangeGlobalElement_evalDof_surjective k hk (fun x => f x)
  let w := Submodule.inclusion (M.lagrangeGlobalElement_P k).le v
  refine ⟨w, w.property, fun x hx => ?_⟩
  have h := congrFun hv ⟨x, hx⟩
  simpa only [CiarletElement.evalDof_apply, M.lagrangeGlobalElement_dof_apply, w,
    Submodule.coe_inclusion] using h

/-- **Global unisolvence:** for positive degree, evaluation at the global nodes is bijective, so
the global Lagrange element is unisolvent. -/
theorem isUnisolvent_lagrangeGlobalElement (hk : 0 < k) :
    (M.lagrangeGlobalElement k).IsUnisolvent :=
  (CiarletElement.isUnisolvent_iff_bijective _).mpr ⟨M.lagrangeGlobalElement_evalDof_injective k hk,
    M.lagrangeGlobalElement_evalDof_surjective k hk⟩

/-- At positive degree, evaluation of a Lagrange function at the global mesh nodes
is a linear equivalence with the space of nodal data. -/
def lagrangeNodesEquiv (hk : 0 < k) : M.lagrangeSpace k ≃ₗ[ℝ] (M.globalNodes k → ℝ) :=
  (LinearEquiv.ofEq _ _ (M.lagrangeGlobalElement_P k).symm).trans
    ((M.lagrangeGlobalElement k).dofEquiv (M.isUnisolvent_lagrangeGlobalElement k hk))

@[simp]
theorem lagrangeNodesEquiv_apply (hk : 0 < k) (v : M.lagrangeSpace k) (a : M.globalNodes k) :
    M.lagrangeNodesEquiv k hk v a = v.val a := by
  simp [lagrangeNodesEquiv]

@[simp]
theorem lagrangeNodesEquiv_symm_apply (hk : 0 < k) (c : M.globalNodes k → ℝ)
    (a : M.globalNodes k) : ((M.lagrangeNodesEquiv k hk).symm c).val a = c a := by
  rw [← M.lagrangeNodesEquiv_apply k hk, LinearEquiv.apply_symm_apply]

/-- The cell polynomial of the global interpolant of a function, for positive degree,
is its local Lagrange interpolant on that cell. -/
theorem isLagrangeInterpolant_cellPolynomial (hk : 0 < k)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin M.numCells) :
    (M.cell i).IsLagrangeInterpolant k f
      (M.cellPolynomial k i (Submodule.inclusion (M.lagrangeGlobalElement_P k).le
        ((M.lagrangeGlobalElement k).localInterpolant (M.isUnisolvent_lagrangeGlobalElement k hk)
          ⟨f, by simp⟩)) : EuclideanSpace ℝ (Fin d) → ℝ) := by
  rw [Affine.Simplex.isLagrangeInterpolant_iff]
  refine ⟨Submodule.coe_mem _, fun α ↦ ?_⟩
  have hx := (M.cell i).node_mem_closedInterior hk α
  have hn : (M.cell i).node k α ∈ M.globalNodes k :=
    M.range_node_subset_globalNodes k i (mem_range_self α)
  rw [← M.eqOn_cellPolynomial k _ i hx]
  simpa only [lagrangeGlobalElement_dof_apply, Submodule.coe_inclusion] using
    (M.lagrangeGlobalElement k).dof_localInterpolant
      (M.isUnisolvent_lagrangeGlobalElement k hk) ⟨f, by simp⟩ ⟨_, hn⟩

/-- At positive degree the dimension of the global Lagrange space is the number of distinct
global nodes. -/
theorem finrank_lagrangeSpace (hk : 0 < k) :
    finrank ℝ (M.lagrangeSpace k) = Nat.card (M.globalNodes k) := by
  let := Fintype.ofFinite (M.globalNodes k)
  rw [← lagrangeGlobalElement_P,
    (CiarletElement.dofEquiv (M.isUnisolvent_lagrangeGlobalElement k hk)).finrank_eq,
    Module.finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card]

/-! ### Piecewise linear functions and their vertex values -/

/-- Every vertex of a cell is a global node of degree one. -/
theorem points_mem_globalNodes_one (i : Fin M.numCells) (a : Fin (d + 1)) :
    (M.cell i).points a ∈ M.globalNodes 1 :=
  M.range_node_subset_globalNodes 1 i ((M.cell i).range_node_one ▸ mem_range_self a)

/-- On every closed cell, a continuous piecewise linear function `v` is the affine interpolant
`∑ₐ v(vₐ) λₐ` of its values at the vertices `vₐ` of the cell. -/
theorem eq_sum_mul_coord_of_mem_lagrangeSpace_one {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv : v ∈ M.lagrangeSpace 1) {i : Fin M.numCells} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ (M.cell i).closedInterior) :
    v x = ∑ a, v ((M.cell i).points a) *
      ((M.cell i).affineBasis (M.affineSpan_cell_eq_top i)).coord a x := by
  obtain ⟨q, hq, hqe⟩ := (M.mem_lagrangeSpace_iff.1 hv).2 i
  have hqv : (M.cell i).IsLagrangeInterpolant 1 v q :=
    (M.cell i).isLagrangeInterpolant_iff.2
      ⟨hq, fun α ↦ (hqe ((M.cell i).node_mem_closedInterior one_pos α)).symm⟩
  rw [hqe hx, ((M.cell i).existsUnique_isLagrangeInterpolant (M.affineSpan_cell_eq_top i) v).unique
    hqv ((M.cell i).isLagrangeInterpolant_one (M.affineSpan_cell_eq_top i) v)]

/-- **Piecewise linear functions are ordered by their vertex values**: a continuous piecewise linear
function that is at most another one at the vertices of the mesh is at most the other one
everywhere. -/
theorem le_of_forall_points_le {v w : EuclideanSpace ℝ (Fin d) → ℝ} (hv : v ∈ M.lagrangeSpace 1)
    (hw : w ∈ M.lagrangeSpace 1)
    (h : ∀ i a, v ((M.cell i).points a) ≤ w ((M.cell i).points a)) : v ≤ w := by
  intro x
  by_cases hx : x ∈ M.domain
  swap
  · exact ((M.mem_lagrangeSpace_iff.1 hv).1 hx).trans_le
      ((M.mem_lagrangeSpace_iff.1 hw).1 hx).ge
  obtain ⟨i, hi⟩ := M.mem_domain.1 hx
  rw [M.eq_sum_mul_coord_of_mem_lagrangeSpace_one hv hi,
    M.eq_sum_mul_coord_of_mem_lagrangeSpace_one hw hi]
  exact Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_right (h i a)
    (((M.cell i).mem_closedInterior_iff_coord_nonneg (M.affineSpan_cell_eq_top i)).1 hi a)

end SimplicialMesh

end TauCeti

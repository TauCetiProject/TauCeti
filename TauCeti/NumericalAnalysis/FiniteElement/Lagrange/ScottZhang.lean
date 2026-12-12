/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.Conformity
public import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.Moments.Facet
import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.Moments.Bounds

/-!
# The averaged Lagrange projection

For positive degree and finite Sobolev exponent, each global Lagrange node admits a
continuous linear degree of freedom on the Sobolev space of the mesh domain.
The degree of freedom is a polynomial moment over an incident cell or, whenever
possible, an incident facet. Facets lying in the frontier of the mesh region have
priority. This choice ensures that zero-boundary functions have zero coefficients
at the nodes on all such facets.

Global Lagrange unisolvence and Sobolev conformity assemble the nodal coefficients
into a bounded linear projection onto the discrete Sobolev space. Its restriction
to a cell depends only on the input on the closed-cell patch of that cell. It
preserves the zero-boundary Sobolev subspace. On a shape-regular mesh the nodal
coefficients have scaled bounds in terms of the value and gradient norms on the
supporting cells.

## References

* S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*,
  3rd ed., Springer, 2008, §4.8, (4.8.7)–(4.8.8).
* L. R. Scott and S. Zhang, *Finite element interpolation of nonsmooth functions satisfying
  boundary conditions*, Math. Comp. 54 (1990), Lemma 3.1 and (3.6)–(3.7).
-/

public section

noncomputable section

open Affine MeasureTheory Module Set
open scoped ENNReal

namespace TauCeti.SimplicialMesh

variable {n k : ℕ} (M : SimplicialMesh (n + 1))
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- A Scott–Zhang nodal functional is a polynomial moment representing evaluation at a
node. It is supported on an incident facet (using the cell's Sobolev trace), or on an open
cell containing the node if no facet contains it. Facets contained in the frontier of the
mesh region have priority over other facets. -/
inductive IsScottZhangNodeFunctional (hp : p ≠ ⊤) (a : M.globalNodes k) :
    StrongDual ℝ (W1p volume M.domainOpens p) → Prop
  | facet (i : Fin M.numCells) (j : Fin (n + 2))
      (ha : a.val ∈ ((M.cell i).faceOpposite j).closedInterior)
      (hb : (∃ i' : Fin M.numCells, ∃ j' : Fin (n + 2),
        a.val ∈ ((M.cell i').faceOpposite j').closedInterior ∧
        ((M.cell i').faceOpposite j').closedInterior ⊆ frontier M.domain) →
        ((M.cell i).faceOpposite j).closedInterior ⊆ frontier M.domain)
      (g : polynomialsDegLE (Fin (n + 1)) k)
      (T : StrongDual ℝ (W1p volume (M.cell i).cellOpen p))
      (hT : ∀ u, T u = ∫ x in ((M.cell i).faceOpposite j).closedInterior,
        g.val x * (M.cell i).facetTrace finrank_euclideanSpace_fin hp j u x ∂μHE[n])
      (hrep : ∀ (f : polynomialsDegLE (Fin (n + 1)) k) (u : W1p volume (M.cell i).cellOpen p),
        W1p.value u =ᵐ[volume.restrict ((M.cell i).cellOpen : Set _)] f → T u = f.val a) :
      IsScottZhangNodeFunctional hp a (T.comp (W1p.restrictL (M.cellOpen_le_domainOpens i)))
  | cell (i : Fin M.numCells) (ha : a.val ∈ (M.cell i).closedInterior)
      (hface : ∀ i' : Fin M.numCells, ∀ j : Fin (n + 2),
        a.val ∉ ((M.cell i').faceOpposite j).closedInterior)
      (g : polynomialsDegLE (Fin (n + 1)) k)
      (T : StrongDual ℝ (Lp ℝ p (volume.restrict ((M.cell i).cellOpen : Set _))))
      (hT : ∀ u, T u = ∫ x in ((M.cell i).cellOpen : Set _), g.val x * u x)
      (hrep : ∀ (f : polynomialsDegLE (Fin (n + 1)) k)
        (u : Lp ℝ p (volume.restrict ((M.cell i).cellOpen : Set (EuclideanSpace ℝ (Fin (n + 1)))))),
        u =ᵐ[volume.restrict ((M.cell i).cellOpen : Set _)] f → T u = f.val a) :
      IsScottZhangNodeFunctional hp a
        ((T.comp W1p.value).comp (W1p.restrictL (M.cellOpen_le_domainOpens i)))

/-- At positive degree and finite Sobolev exponent, each global node admits a
Scott–Zhang moment functional. -/
theorem exists_scottZhangNodeFunctional (hk : 0 < k) (hp : p ≠ ⊤)
    (a : M.globalNodes k) :
    ∃ L : StrongDual ℝ (W1p volume M.domainOpens p), M.IsScottZhangNodeFunctional hp a L := by
  classical
  by_cases hface : ∃ i : Fin M.numCells, ∃ j : Fin (n + 2),
    a.val ∈ ((M.cell i).faceOpposite j).closedInterior
  · have hchoose : ∃ i : Fin M.numCells, ∃ j : Fin (n + 2),
        a.val ∈ ((M.cell i).faceOpposite j).closedInterior ∧
        ((∃ i' : Fin M.numCells, ∃ j' : Fin (n + 2),
          a.val ∈ ((M.cell i').faceOpposite j').closedInterior ∧
          ((M.cell i').faceOpposite j').closedInterior ⊆ frontier M.domain) →
          ((M.cell i).faceOpposite j).closedInterior ⊆ frontier M.domain) := by
      by_cases hb : ∃ i : Fin M.numCells, ∃ j : Fin (n + 2),
        a.val ∈ ((M.cell i).faceOpposite j).closedInterior ∧
        ((M.cell i).faceOpposite j).closedInterior ⊆ frontier M.domain
      · obtain ⟨i, j, ha, hj⟩ := hb
        exact ⟨i, j, ha, fun _ ↦ hj⟩
      · obtain ⟨i, j, ha⟩ := hface
        exact ⟨i, j, ha, fun h ↦ (hb h).elim⟩
    obtain ⟨i, j, ha, hj⟩ := hchoose
    obtain ⟨g, hg, T, hT, hrep, -⟩ := (M.cell i).exists_polynomial_facet_moment_functional
      finrank_euclideanSpace_fin hp j k ha
    exact ⟨_, .facet i j ha hj ⟨g, hg⟩ T hT fun f u hu ↦ hrep f.val f.property u hu⟩
  · obtain ⟨i, α, hα⟩ := (M.mem_globalNodes k).mp a.property
    have ha : a.val ∈ (M.cell i).closedInterior := hα ▸ (M.cell i).node_mem_closedInterior hk α
    obtain ⟨g, hg, T, hT, hrep⟩ := (M.cell i).exists_polynomial_cell_moment_functional k ha p
    exact ⟨_, .cell i ha (fun i' j hj ↦ hface ⟨i', j, hj⟩) ⟨g, hg⟩ T hT
      fun f u hu ↦ hrep f.val f.property u hu⟩

variable {M} {hp : p ≠ ⊤} {a : M.globalNodes k}
  {L : StrongDual ℝ (W1p volume M.domainOpens p)}

/-- A Scott–Zhang nodal functional recovers the nodal value of any Sobolev function
represented by a Lagrange function. -/
theorem IsScottZhangNodeFunctional.apply_eq_of_value_ae_eq (h : M.IsScottZhangNodeFunctional hp a L)
    (v : M.lagrangeSpace k) {u : W1p volume M.domainOpens p}
    (hu : W1p.value u =ᵐ[volume.restrict M.domainOpens] v) : L u = v.val a := by
  cases h with
  | facet i j ha _ _ T _ hrep =>
    rw [ContinuousLinearMap.comp_apply, hrep (M.cellPolynomial k i v) _
      (M.value_restrictL_ae_cellPolynomial v hu i)]
    exact (M.eqOn_cellPolynomial k v i
      ((M.cell i).closedInterior_faceOpposite_subset_closedInterior j ha)).symm
  | cell i ha _ _ T _ hrep =>
    simp only [ContinuousLinearMap.comp_apply]
    rw [hrep (M.cellPolynomial k i v) _ (M.value_restrictL_ae_cellPolynomial v hu i)]
    exact (M.eqOn_cellPolynomial k v i ha).symm

/-- A Scott–Zhang nodal functional vanishes on a zero-boundary Sobolev function
if the node belongs to the mesh region's frontier. -/
theorem IsScottZhangNodeFunctional.apply_eq_zero_of_mem_w1p0Submodule
    (h : M.IsScottZhangNodeFunctional hp a L) {u : W1p volume M.domainOpens p}
    (hu : u ∈ w1p0Submodule volume M.domainOpens p)
    (hb : a.val ∈ frontier M.domain) : L u = 0 := by
  have hb' := M.mem_frontier_domain_iff.mp hb
  cases h with
  | facet i j _ hboundary g T hT _ =>
    rw [ContinuousLinearMap.comp_apply, hT,
      (M.cell i).facetTrace_restrictL_eq_zero_of_mem_w1p0Submodule
        finrank_euclideanSpace_fin hp j (M.cellOpen_le_domainOpens i)
        (by simpa only [M.coe_domainOpens, M.frontier_interior_domain] using hboundary hb') hu]
    have hμ : (μHE[finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) - 1] :
        Measure (EuclideanSpace ℝ (Fin (n + 1)))) = μHE[n] := by
      simp
    rw [← hμ]
    apply integral_eq_zero_of_ae
    filter_upwards [Lp.coeFn_zero (E := ℝ) (p := p)
      (μ := μHE[finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) - 1].restrict
        ((M.cell i).faceOpposite j).closedInterior)] with x hx
    rw [hx]
    simp
  | cell _ _ hface _ _ _ _ =>
    obtain ⟨i, j, ha, -⟩ := hb'
    exact (hface i j ha).elim

/-- A Scott–Zhang nodal functional depends only on the restrictions of the input to
the cells containing the node. -/
theorem IsScottZhangNodeFunctional.apply_eq_of_restrictL_eq
    (h : M.IsScottZhangNodeFunctional hp a L) {u v : W1p volume M.domainOpens p}
    (heq : ∀ i, a.val ∈ (M.cell i).closedInterior →
      W1p.restrictL (M.cellOpen_le_domainOpens i) u =
        W1p.restrictL (M.cellOpen_le_domainOpens i) v) : L u = L v := by
  cases h with
  | facet i j ha _ _ T _ _ =>
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      heq i ((M.cell i).closedInterior_faceOpposite_subset_closedInterior j ha)]
  | cell i ha _ _ T _ _ =>
    simp only [ContinuousLinearMap.comp_apply, heq i ha]

variable (M)

/-- For positive degree and finite Sobolev exponent there exists a continuous linear
projection from the first-order Sobolev space of a mesh domain onto its conforming
Lagrange subspace. The nodal values of the output are Scott–Zhang moment functionals
of the input. The output on each cell depends only on the input restrictions to cells
meeting it. For zero-boundary input, the continuous Lagrange representative of the
output vanishes on the full frontier of the mesh region, and the output belongs to
the zero-boundary Sobolev subspace. -/
theorem exists_scottZhangProjection (hk : 0 < k) (hp : p ≠ ⊤) :
    ∃ (I : W1p volume M.domainOpens p →L[ℝ] M.lagrangeSubmoduleW1p k M.domainOpens p)
      (L : M.globalNodes k → StrongDual ℝ (W1p volume M.domainOpens p)),
      (∀ a, M.IsScottZhangNodeFunctional hp a (L a)) ∧
      (∀ u (a : M.globalNodes k), ((M.lagrangeEquivW1p k p).symm (I u)).val a = L a u) ∧
      (∀ v : M.lagrangeSubmoduleW1p k M.domainOpens p, I v = v) ∧
      (∀ u v : W1p volume M.domainOpens p, ∀ i : Fin M.numCells,
        (∀ j : Fin M.numCells, ((M.cell i).closedInterior ∩ (M.cell j).closedInterior).Nonempty →
          W1p.restrictL (M.cellOpen_le_domainOpens j) u =
            W1p.restrictL (M.cellOpen_le_domainOpens j) v) →
        EqOn ((M.lagrangeEquivW1p k p).symm (I u)).val
          ((M.lagrangeEquivW1p k p).symm (I v)).val (M.cell i).closedInterior) ∧
      ∀ u ∈ w1p0Submodule volume M.domainOpens p,
        EqOn ((M.lagrangeEquivW1p k p).symm (I u)).val 0 (frontier M.domain) ∧
        (I u : W1p volume M.domainOpens p) ∈ w1p0Submodule volume M.domainOpens p := by
  classical
  choose L hL using M.exists_scottZhangNodeFunctional hk hp
  let _ := Fintype.ofFinite (M.globalNodes k)
  let R := (M.lagrangeNodesEquiv k hk).symm.trans (M.lagrangeEquivW1p k p)
  let I : W1p volume M.domainOpens p →L[ℝ] M.lagrangeSubmoduleW1p k M.domainOpens p :=
    (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := M.globalNodes k → ℝ)
      (F' := M.lagrangeSubmoduleW1p k M.domainOpens p) R.toLinearMap).comp
      (ContinuousLinearMap.pi L)
  have hI (u : W1p volume M.domainOpens p) (a : M.globalNodes k) :
      ((M.lagrangeEquivW1p k p).symm (I u)).val a = L a u := by
    simp [I, R]
  refine ⟨I, L, hL, hI, ?_, ?_, ?_⟩
  · intro v
    apply (M.lagrangeEquivW1p k p).symm.injective
    apply (M.lagrangeNodesEquiv k hk).injective
    ext a
    simp only [lagrangeNodesEquiv_apply, hI]
    exact (hL a).apply_eq_of_value_ae_eq _ (by
      simpa only [LinearEquiv.apply_symm_apply] using
        M.value_lagrangeEquivW1p_ae (p := p) ((M.lagrangeEquivW1p k p).symm v))
  · intro u v i heq
    rw [← Affine.Simplex.convexHull_eq_closedInterior]
    refine M.eqOn_convexHull_of_eqOn_globalNodes hk
      ((M.lagrangeEquivW1p k p).symm (I u)).property
      ((M.lagrangeEquivW1p k p).symm (I v)).property i subset_rfl ?_
    intro x hx
    rw [Affine.Simplex.convexHull_eq_closedInterior] at hx
    exact (hI u ⟨x, hx.1⟩).trans
      (((hL ⟨x, hx.1⟩).apply_eq_of_restrictL_eq fun j hj ↦
        heq j ⟨x, hx.2, hj⟩).trans (hI v ⟨x, hx.1⟩).symm)
  · intro u hu
    have hzero : EqOn ((M.lagrangeEquivW1p k p).symm (I u)).val 0 (frontier M.domain) := by
      apply (M.eqOn_frontier_iff_eqOn_globalNodes hk
        ((M.lagrangeEquivW1p k p).symm (I u)).property (zero_mem _)).mpr
      intro x hx
      exact (hI u ⟨x, hx.1⟩).trans
        ((hL ⟨x, hx.1⟩).apply_eq_zero_of_mem_w1p0Submodule hu hx.2)
    exact ⟨hzero, by simpa only [LinearEquiv.apply_symm_apply] using
      M.coe_lagrangeEquivW1p_mem_w1p0Submodule hp ((M.lagrangeEquivW1p k p).symm (I u)) hzero⟩

/-- For a finite Sobolev exponent, every Scott–Zhang nodal functional is bounded by
`C h^(-d/p) (‖u‖_{Lᵖ(K)} + h ‖∇u‖_{Lᵖ(K)})` on a supporting cell `K` containing the node,
provided the cells containing that node satisfy the shape bound. The constant depends
only on the dimension, polynomial degree, exponent and shape bound. -/
theorem exists_norm_scottZhangNodeFunctional_apply_le (hp : p ≠ ⊤) (σ : ℝ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : SimplicialMesh (n + 1)),
      ∀ (a : M.globalNodes k),
      (∀ i, a.val ∈ (M.cell i).closedInterior → (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) →
      ∀ (L : StrongDual ℝ (W1p volume M.domainOpens p)),
      M.IsScottZhangNodeFunctional hp a L →
      ∃ i : Fin M.numCells, a.val ∈ (M.cell i).closedInterior ∧
        ∀ u : W1p volume M.domainOpens p,
          let v := W1p.restrictL (M.cellOpen_le_domainOpens i) u
          let h := (M.cell i).cellDiam
          ‖L u‖ ≤ C * h ^ (-(n + 1 : ℝ) * p⁻¹.toReal) *
            (‖W1p.value v‖ + h * ‖W1p.gradient v‖) := by
  obtain ⟨A, hA, hcell⟩ := exists_norm_integral_cell_moment_le (n + 1) k σ p
  obtain ⟨B, _, hfacet⟩ := exists_norm_integral_facet_moment_le (n := n) hp k σ
  refine ⟨max A B, hA.trans (le_max_left _ _), fun M a hσ L hL ↦ ?_⟩
  cases hL with
  | cell i ha _ g T hT hrep =>
    refine ⟨i, ha, fun u ↦ ?_⟩
    let K := M.cell i
    let v := W1p.restrictL (M.cellOpen_le_domainOpens i) u
    have hweight := (K.integral_cell_moment_eq_eval_iff (k := k) a g T hT).mpr
      (fun f hf u hu ↦ hrep ⟨f, hf⟩ u hu)
    have hbound := hcell K (hσ i ha) a ha g.val g.property hweight (W1p.value v)
    rw [Nat.cast_add, Nat.cast_one] at hbound
    simp only [ContinuousLinearMap.comp_apply, hT]
    have hdiam := Real.rpow_nonneg K.cellDiam_nonneg (-(n + 1 : ℝ) * p⁻¹.toReal)
    refine hbound.trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) hdiam)
      (le_add_of_nonneg_right (mul_nonneg K.cellDiam_nonneg (norm_nonneg _))) (norm_nonneg _)
      (mul_nonneg (hA.trans (le_max_left _ _)) hdiam)
  | facet i j ha _ g T hT hrep =>
    have haK := (M.cell i).closedInterior_faceOpposite_subset_closedInterior j ha
    refine ⟨i, haK, fun u ↦ ?_⟩
    let K := M.cell i
    let v := W1p.restrictL (M.cellOpen_le_domainOpens i) u
    simp only [ContinuousLinearMap.comp_apply, hT]
    have hweight := (K.integral_facet_moment_eq_eval_iff (k := k) finrank_euclideanSpace_fin
      (hp := hp) j a g T hT).mpr (fun f hf u hu ↦ hrep ⟨f, hf⟩ u hu)
    refine (hfacet K (hσ i haK) j a ha g.val g.property hweight v).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg K.cellDiam_nonneg _))
      (add_nonneg (norm_nonneg _) (mul_nonneg K.cellDiam_nonneg (norm_nonneg _)))

end TauCeti.SimplicialMesh

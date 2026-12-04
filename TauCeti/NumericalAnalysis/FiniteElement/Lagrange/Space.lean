/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.Element
public import TauCeti.NumericalAnalysis.FiniteElement.Mesh
import TauCeti.Analysis.Convex.Topology

/-!
# Global Lagrange finite element spaces

The Lagrange space on a conforming simplicial mesh consists of functions that vanish outside
the mesh region and are polynomial of degree at most `k` on each closed cell. Continuity on
the mesh region follows from continuity on the finitely many closed cells. Each cell polynomial
is uniquely determined, even at degree zero, since the cells have nonempty topological interior.

For positive degree the global degrees of freedom are evaluations at the union of all local
Lagrange nodes. The local interpolants of common nodal data agree on cell intersections by
face unisolvence and conformity. Consequently evaluation at the global nodes is a linear
equivalence, giving a nodal basis and a dimension formula.

## References

* A. Ern and J.-L. Guermond, *Finite Elements I: Approximation and Interpolation*, Springer,
  2021, Proposition 19.4 (global unisolvence).
* S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed.,
  Springer, 2008, Section 3.3.
-/

public section

noncomputable section

open Set Module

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

/-- Compatible cell polynomials glue to a Lagrange function. Compatibility is equality on every
pairwise intersection of closed cells. -/
theorem exists_mem_lagrangeSpace_of_compatible
    (q : Fin M.numCells → polynomialsDegLE (Fin d) k)
    (h : ∀ i j, EqOn (q i : EuclideanSpace ℝ (Fin d) → ℝ) (q j : EuclideanSpace ℝ (Fin d) → ℝ)
      ((M.cell i).closedInterior ∩ (M.cell j).closedInterior)) :
    ∃ f : M.lagrangeSpace k, ∀ i, EqOn (f : EuclideanSpace ℝ (Fin d) → ℝ)
      (q i : EuclideanSpace ℝ (Fin d) → ℝ) (M.cell i).closedInterior := by
  classical
  let f (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
    if hx : x ∈ M.domain then
      (q (M.mem_domain.mp hx).choose : EuclideanSpace ℝ (Fin d) → ℝ) x else 0
  have heq : ∀ i, EqOn f (q i : EuclideanSpace ℝ (Fin d) → ℝ) (M.cell i).closedInterior := by
    intro i x hx
    have hd := M.closedInterior_subset_domain i hx
    simp only [f, dite_eq_left hd]
    exact h _ i ⟨(M.mem_domain.mp hd).choose_spec, hx⟩
  have hf : f ∈ M.lagrangeSpace k :=
    (M.mem_lagrangeSpace_iff).mpr ⟨fun x hx ↦ by
      rw [mem_compl_iff] at hx
      simp only [f, dite_eq_right hx, Pi.zero_apply], fun i ↦
      ⟨q i, (q i).property, heq i⟩⟩
  exact ⟨⟨f, hf⟩, heq⟩

/-- Evaluation at the global nodes as a linear map. -/
def evalGlobalNodes : M.lagrangeSpace k →ₗ[ℝ] (M.globalNodes k → ℝ) :=
  LinearMap.pi fun x ↦ (LinearMap.proj x.val).comp (M.lagrangeSpace k).subtype

@[simp]
theorem evalGlobalNodes_apply (f : M.lagrangeSpace k) (x : M.globalNodes k) :
    M.evalGlobalNodes k f x = (f : EuclideanSpace ℝ (Fin d) → ℝ) x := by
  simp [evalGlobalNodes]

/-- For positive degree, a Lagrange function is determined by its global nodal values. -/
theorem evalGlobalNodes_injective (hk : 0 < k) :
    Function.Injective (M.evalGlobalNodes k) := by
  intro f g h
  apply M.pi_cellPolynomial_injective k
  funext i
  simp only [LinearMap.pi_apply]
  apply Subtype.ext
  apply (M.cell i).eq_of_forall_node_eq ((M.cell i).affineSpan_eq_top finrank_euclideanSpace_fin)
    (M.cellPolynomial k i f).property (M.cellPolynomial k i g).property
  intro α
  have hx := (M.cell i).node_mem_closedInterior hk α
  have hn : (M.cell i).node k α ∈ M.globalNodes k :=
    M.range_node_subset_globalNodes k i (mem_range_self α)
  have hval := congrFun h ⟨_, hn⟩
  simpa only [evalGlobalNodes_apply, M.eqOn_cellPolynomial k f i hx,
    M.eqOn_cellPolynomial k g i hx] using hval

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
    ((M.cell i).affineSpan_eq_top finrank_euclideanSpace_fin) hk hp.1 hq.1 inter_subset_left
  intro x hx
  have hx' := hx
  rw [← M.conforming i j, M.range_node_inter_eq k hk i j] at hx'
  obtain ⟨α, rfl⟩ := hx.1
  obtain ⟨β, hβ⟩ := hx'.1
  rw [hp.2 α, ← hβ, hq.2 β]

/-- At positive degree, every assignment of global nodal values is attained by a Lagrange
function. -/
theorem evalGlobalNodes_surjective (hk : 0 < k) :
    Function.Surjective (M.evalGlobalNodes k) := by
  classical
  intro c
  let f := Function.extend (Subtype.val : M.globalNodes k → EuclideanSpace ℝ (Fin d)) c 0
  have hlocal (i : Fin M.numCells) := (M.cell i).existsUnique_isLagrangeInterpolant
    (k := k) ((M.cell i).affineSpan_eq_top finrank_euclideanSpace_fin) f
  let q (i : Fin M.numCells) : polynomialsDegLE (Fin d) k :=
    ⟨(hlocal i).exists.choose, ((Affine.Simplex.isLagrangeInterpolant_iff _).mp
      (hlocal i).exists.choose_spec).1⟩
  have hq (i : Fin M.numCells) : (M.cell i).IsLagrangeInterpolant k f
      (q i : EuclideanSpace ℝ (Fin d) → ℝ) := by
    simpa only [q, Subtype.coe_mk] using (hlocal i).exists.choose_spec
  obtain ⟨u, hu⟩ := M.exists_mem_lagrangeSpace_of_compatible k q fun i j ↦
    M.eqOn_inter_of_isLagrangeInterpolant k hk (hq i) (hq j)
  refine ⟨u, funext fun x ↦ ?_⟩
  obtain ⟨i, α, hα⟩ := (M.mem_globalNodes k).mp x.property
  have hv := hu i ((M.cell i).node_mem_closedInterior hk α)
  have hnode := ((Affine.Simplex.isLagrangeInterpolant_iff _).mp (hq i)).2 α
  rw [hα] at hv hnode
  rw [evalGlobalNodes_apply, hv, hnode]
  exact Subtype.val_injective.extend_apply _ _ x

/-- **Global unisolvence:** for positive degree, evaluation at the global nodes is bijective. -/
theorem evalGlobalNodes_bijective (hk : 0 < k) :
    Function.Bijective (M.evalGlobalNodes k) :=
  ⟨M.evalGlobalNodes_injective k hk, M.evalGlobalNodes_surjective k hk⟩

/-- The nodal coordinate equivalence of the global Lagrange space at positive degree. -/
def evalGlobalNodesEquiv (hk : 0 < k) : M.lagrangeSpace k ≃ₗ[ℝ] (M.globalNodes k → ℝ) :=
  LinearEquiv.ofBijective (M.evalGlobalNodes k) (M.evalGlobalNodes_bijective k hk)

/-- The nodal coordinate equivalence evaluates a function at the node. -/
@[simp]
theorem evalGlobalNodesEquiv_apply (hk : 0 < k) (f : M.lagrangeSpace k) (x : M.globalNodes k) :
    M.evalGlobalNodesEquiv k hk f x = (f : EuclideanSpace ℝ (Fin d) → ℝ) x := by
  simp [evalGlobalNodesEquiv]

/-- The inverse nodal coordinate equivalence interpolates the prescribed values. -/
@[simp]
theorem evalGlobalNodesEquiv_symm_apply (hk : 0 < k) (c : M.globalNodes k → ℝ)
    (x : M.globalNodes k) :
    ((M.evalGlobalNodesEquiv k hk).symm c : EuclideanSpace ℝ (Fin d) → ℝ) x = c x := by
  rw [← M.evalGlobalNodesEquiv_apply k hk, LinearEquiv.apply_symm_apply]

/-- The cell polynomial of the global interpolant of a function, for positive degree,
is its local Lagrange interpolant on that cell. -/
theorem isLagrangeInterpolant_cellPolynomial (hk : 0 < k)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin M.numCells) :
    (M.cell i).IsLagrangeInterpolant k f
      (M.cellPolynomial k i ((M.evalGlobalNodesEquiv k hk).symm
        (fun x ↦ f x)) : EuclideanSpace ℝ (Fin d) → ℝ) := by
  rw [Affine.Simplex.isLagrangeInterpolant_iff]
  refine ⟨Submodule.coe_mem _, fun α ↦ ?_⟩
  have hx := (M.cell i).node_mem_closedInterior hk α
  have hn : (M.cell i).node k α ∈ M.globalNodes k :=
    M.range_node_subset_globalNodes k i (mem_range_self α)
  rw [← M.eqOn_cellPolynomial k _ i hx]
  exact M.evalGlobalNodesEquiv_symm_apply k hk (fun x ↦ f x) ⟨_, hn⟩

/-- At positive degree the dimension of the global Lagrange space is the number of distinct
global nodes. -/
theorem finrank_lagrangeSpace (hk : 0 < k) :
    finrank ℝ (M.lagrangeSpace k) = Nat.card (M.globalNodes k) := by
  let := Fintype.ofFinite (M.globalNodes k)
  rw [(M.evalGlobalNodesEquiv k hk).finrank_eq, Module.finrank_fintype_fun_eq_card,
    Nat.card_eq_fintype_card]

/-- The global nodal basis of the positive-degree Lagrange space. -/
def lagrangeBasis (hk : 0 < k) : Basis (M.globalNodes k) ℝ (M.lagrangeSpace k) :=
  Basis.ofEquivFun (M.evalGlobalNodesEquiv k hk)

/-- The global Lagrange basis functions have Kronecker delta values at the global nodes. -/
@[simp]
theorem lagrangeBasis_apply_node (hk : 0 < k) [DecidableEq (M.globalNodes k)]
    (x y : M.globalNodes k) : (M.lagrangeBasis k hk x : EuclideanSpace ℝ (Fin d) → ℝ) y =
      (Pi.single x (1 : ℝ) : M.globalNodes k → ℝ) y := by
  simp [lagrangeBasis, Basis.coe_ofEquivFun]

end SimplicialMesh

end TauCeti

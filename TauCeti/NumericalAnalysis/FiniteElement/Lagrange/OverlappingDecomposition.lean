/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.NodalProduct
import Mathlib.Topology.Separation.Connected
import TauCeti.NumericalAnalysis.FiniteElement.CellwiseEnergy
import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.BoundaryValues

/-!
# Overlapping decompositions of Lagrange finite element spaces

Overlapping domain decomposition methods for `H¹₀(Ω)`-conforming finite elements split the finite
element space `V_h` on a mesh of `Ω` into the subspaces `V_j` of the functions supported in
overlapping subdomains `Ω_j`, each a union of cells of the mesh. Here a subdomain is given by its
set `S j` of cells, and `V_j` is
`TauCeti.SimplicialMesh.localLagrangeSubmoduleW1p0`, the Lagrange functions in `W^{1,p}_0(Ω)` that
vanish on every cell outside `S j`.

This file proves the properties of this splitting that involve only the fine mesh.

* For `p < ∞`, the local spaces span `V_h` as soon as every node inside `Ω` has
  all cells around it in one of the subdomains
  (`TauCeti.SimplicialMesh.iSup_localLagrangeSubmoduleW1p0`).
* Let `p = 2`, and let the dimension and the degree be positive. Let `θ_j` be a partition of unity
  on `Ω` with `|θ_j| ≤ 1`, with `θ_j` zero on the cells outside `S j` and `L`-Lipschitz on the
  others (`TauCeti.SimplicialMesh.IsNodalPartitionOfUnity`), and let every cell belong to at most
  `N` subdomains. On a mesh with `h_K ≤ σ ρ_K`, every `u ∈ V_h` is a sum of functions `u_j ∈ V_j`
  with `∑_j ‖∇u_j‖² ≤ C N (‖∇u‖² + L² ‖u‖²)`
  (`TauCeti.SimplicialMesh.exists_sum_eq_and_sum_norm_gradient_sq_le`). The functions `u_j` are the
  nodal interpolants of `θ_j u`, so that only the values of `θ_j` at the nodes inside `Ω` matter,
  and `C` depends only on the dimension, the degree and `σ`. When neighbouring subdomains overlap by
  a width `δ`, one can take `L` proportional to `1/δ`.

Conversely, for `p = 2` and at most `N` subdomains per cell, `‖∇ ∑_j u_j‖² ≤ N ∑_j ‖∇u_j‖²` for all
`u_j ∈ V_j`, by the general estimate `TauCeti.SimplicialMesh.norm_gradient_sum_sq_le` for functions
on the mesh.

In the abstract theory of additive Schwarz preconditioners the last two estimates bound the
spectrum of the preconditioned operator from below and from above. For the two-level method the
first of them is applied to the difference of a finite element function and its approximation in
a coarse space.

## References

* S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed.,
  Springer, 2008, Section 7.4: (7.4.1)–(7.4.10) for the setting and Lemma 7.4.12 for the spanning
  property.
* A. Toselli and O. Widlund, *Domain Decomposition Methods – Algorithms and Theory*, Springer,
  2005, Sections 3.1–3.3.
-/

public section

noncomputable section

open Set MeasureTheory
open scoped ENNReal NNReal

namespace TauCeti

namespace SimplicialMesh

variable {d : ℕ} (M : SimplicialMesh d) {k : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-! ### The local spaces -/

variable (k p) in
/-- The Lagrange finite element functions in `W^{1,p}_0` of the open mesh domain that vanish on
every cell outside the set `S` of cells: the local space of the subdomain formed by the cells
of `S`. -/
def localLagrangeSubmoduleW1p0 (S : Set (Fin M.numCells)) :
    Submodule ℝ (W1p0 volume M.domainOpens p) :=
  M.lagrangeSubmoduleW1p0 k M.domainOpens p ⊓ ⨅ i ∈ Sᶜ,
    (LinearMap.ker (W1p.restrictL (mu := volume) (p := p)
      (M.cellOpen_le_domainOpens i)).toLinearMap).comap (W1p0 volume M.domainOpens p).subtype

/-- Membership in a local space: a Lagrange function in `W^{1,p}_0` whose restriction to each open
cell outside `S` is zero. -/
@[simp]
theorem mem_localLagrangeSubmoduleW1p0_iff {S : Set (Fin M.numCells)}
    {u : W1p0 volume M.domainOpens p} :
    u ∈ M.localLagrangeSubmoduleW1p0 k p S ↔ u ∈ M.lagrangeSubmoduleW1p0 k M.domainOpens p ∧
      ∀ i ∉ S,
        W1p.restrictL (M.cellOpen_le_domainOpens i) (u : W1p volume M.domainOpens p) = 0 := by
  simp [localLagrangeSubmoduleW1p0, Submodule.mem_iInf]

/-- The local spaces lie in the Lagrange space on the whole mesh. -/
theorem localLagrangeSubmoduleW1p0_le (S : Set (Fin M.numCells)) :
    M.localLagrangeSubmoduleW1p0 k p S ≤ M.lagrangeSubmoduleW1p0 k M.domainOpens p :=
  inf_le_left

/-- A larger subdomain has a larger local space. -/
theorem localLagrangeSubmoduleW1p0_mono : Monotone (M.localLagrangeSubmoduleW1p0 k p) :=
  fun _ _ h _ hu ↦ (M.mem_localLagrangeSubmoduleW1p0_iff).2
    ((M.mem_localLagrangeSubmoduleW1p0_iff.1 hu).imp_right fun hS i hi ↦ hS i fun hi' ↦ hi (h hi'))

/-- The local space of the subdomain of all cells is the Lagrange space on the whole mesh. -/
@[simp]
theorem localLagrangeSubmoduleW1p0_univ :
    M.localLagrangeSubmoduleW1p0 k p univ = M.lagrangeSubmoduleW1p0 k M.domainOpens p := by
  ext u
  simp

/-- The local spaces are finite-dimensional. -/
instance finiteDimensional_localLagrangeSubmoduleW1p0 (S : Set (Fin M.numCells)) :
    FiniteDimensional ℝ (M.localLagrangeSubmoduleW1p0 k p S) :=
  Submodule.finiteDimensional_of_le (M.localLagrangeSubmoduleW1p0_le S)

/-! ### Splitting by nodal cutoffs -/

/-- A point of the mesh region where a function with zero boundary values is not zero lies inside
the mesh domain. -/
private theorem mem_domainOpens_of_apply_ne_zero {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv : EqOn v 0 (frontier M.domain)) {a : EuclideanSpace ℝ (Fin d)} (ha : a ∈ M.domain)
    (h : v a ≠ 0) : a ∈ M.domainOpens := by
  by_contra hint
  refine h (hv ?_)
  rw [M.isClosed_domain.frontier_eq]
  exact ⟨ha, by rwa [← M.coe_domainOpens]⟩

/-- **Splitting a finite element function by nodal cutoffs.** Let `v` be a Lagrange function of
positive degree representing `u ∈ W^{1,p}_0`, `p < ∞`, and let `θ_j` be finitely many functions
that sum to `1` at the global nodes inside the mesh domain where `v` is not zero. If `θ_j` vanishes
at those of these nodes that lie in a closed cell outside `S j`, then the nodal interpolants of
`θ_j v` represent functions in the local spaces of the `S j` with sum `u`. -/
theorem exists_mem_localLagrangeSubmoduleW1p0_eq_nodalMul {ι : Type*} [Fintype ι] (hp : p ≠ ∞)
    (hk : 0 < k) {S : ι → Set (Fin M.numCells)} {θ : ι → EuclideanSpace ℝ (Fin d) → ℝ}
    {v : M.lagrangeSpace k} {u : W1p0 volume M.domainOpens p}
    (hθ : ∀ a ∈ M.globalNodes k ∩ M.domainOpens, v.val a ≠ 0 → ∑ j, θ j a = 1)
    (hS : ∀ j, ∀ i ∉ S j, ∀ a ∈ M.globalNodes k ∩ M.domainOpens ∩ (M.cell i).closedInterior,
      v.val a ≠ 0 → θ j a = 0)
    (hu : (M.lagrangeEquivW1p k p v : W1p volume M.domainOpens p) = u) :
    ∃ w : ι → W1p0 volume M.domainOpens p, (∀ j, w j ∈ M.localLagrangeSubmoduleW1p0 k p (S j)) ∧
      (∀ j, (w j : W1p volume M.domainOpens p) =
        M.lagrangeEquivW1p k p (M.nodalMul hk (θ j) v)) ∧ ∑ j, w j = u := by
  have hv : EqOn v.val 0 (frontier M.domain) :=
    M.eqOn_zero_frontier_of_mem_w1p0Submodule (p := p) v (hu ▸ u.property)
  have hint {a} (ha : a ∈ M.globalNodes k) (h : v.val a ≠ 0) : a ∈ M.domainOpens :=
    M.mem_domainOpens_of_apply_ne_zero hv (M.globalNodes_subset_domain k hk ha) h
  have hmem (j : ι) := M.coe_lagrangeEquivW1p_mem_w1p0Submodule hp (M.nodalMul hk (θ j) v)
    (M.eqOn_nodalMul_zero_frontier hk (θ j) hv)
  refine ⟨fun j ↦ ⟨_, hmem j⟩, fun j ↦ ?_, fun j ↦ rfl, Subtype.ext ?_⟩
  · simp only [mem_localLagrangeSubmoduleW1p0_iff, mem_lagrangeSubmoduleW1p0_iff, SetLike.coe_mem,
      restrictL_lagrangeEquivW1p_eq_zero_iff, true_and]
    refine fun i hi ↦ M.eqOn_nodalMul_zero_closedInterior hk fun a ha ↦ ?_
    by_cases h : v.val a = 0
    · rw [h, mul_zero]
    · rw [hS j i hi a ⟨⟨ha.1, hint ha.1 h⟩, ha.2⟩ h, zero_mul]
  · -- The interpolants sum to `v`, whose values at the nodes on the frontier are zero.
    have hsum : ∑ j, M.nodalMul hk (θ j) v = v := by
      rw [← LinearMap.sum_apply, ← map_sum, nodalMul_eq_iff]
      intro a ha
      by_cases h : v.val a = 0
      · rw [h, mul_zero]
      · rw [Finset.sum_apply, hθ a ⟨ha, hint ha h⟩ h, one_mul]
    rw [← hu]
    conv_rhs => rw [← hsum]
    simp [map_sum]

/-- In positive dimension, a Lagrange function of degree `0` that vanishes on the frontier of the
mesh region is zero: it is continuous and has only finitely many values. -/
private theorem eq_zero_of_mem_lagrangeSpace_zero [NeZero d] {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv : v ∈ M.lagrangeSpace 0) (h0 : EqOn v 0 (frontier M.domain)) : v = 0 := by
  obtain ⟨hout, hcell⟩ := M.mem_lagrangeSpace_iff.1 hv
  have hcont : Continuous v := by
    have h := continuous_indicator h0
      (M.isClosed_domain.closure_eq.symm ▸ M.continuousOn_of_mem_lagrangeSpace 0 hv)
    rwa [indicator_eq_self.2 fun x hx ↦ by_contra fun h ↦ hx (hout h)] at h
  have hconst (i) : ∃ c : ℝ, EqOn v (fun _ ↦ c) (M.cell i).closedInterior := by
    obtain ⟨q, hq, hvq⟩ := hcell i
    obtain ⟨c, rfl⟩ := (mem_polynomialsDegLE_zero_iff _).1 hq
    exact ⟨c, hvq⟩
  choose c hc using hconst
  have hfin : (range v).Finite := by
    refine ((finite_range c).insert 0).subset (range_subset_iff.2 fun x ↦ ?_)
    by_cases hx : x ∈ M.domain
    · obtain ⟨i, hi⟩ := M.mem_domain.1 hx
      exact .inr ⟨i, (hc i hi).symm⟩
    · exact .inl (hout hx)
  have hsub : (range v).Subsingleton := by
    by_contra h
    exact (isPreconnected_range hcont).infinite_of_nontrivial (not_subsingleton_iff.1 h) hfin
  obtain ⟨y, hy⟩ := (ne_univ_iff_exists_notMem _).1 M.isCompact_domain.ne_univ
  exact funext fun x ↦ (hsub ⟨x, rfl⟩ ⟨y, rfl⟩).trans (hout hy)

/-- Let `v` be a Lagrange function representing `u ∈ W^{1,p}_0`, `p < ∞`. If every global node
inside the mesh domain where `v` is not zero has all the cells containing it in one of the
subdomains `S j`, then `u` lies in the span of the local spaces of the `S j`. -/
theorem mem_iSup_localLagrangeSubmoduleW1p0 {ι : Type*} (hp : p ≠ ∞)
    {S : ι → Set (Fin M.numCells)} {v : M.lagrangeSpace k} {u : W1p0 volume M.domainOpens p}
    (hu : (M.lagrangeEquivW1p k p v : W1p volume M.domainOpens p) = u)
    (hS : ∀ a ∈ M.globalNodes k ∩ M.domainOpens, v.val a ≠ 0 →
      ∃ j, ∀ i, a ∈ (M.cell i).closedInterior → i ∈ S j) :
    u ∈ ⨆ j, M.localLagrangeSubmoduleW1p0 k p (S j) := by
  classical
  obtain rfl | hk := k.eq_zero_or_pos
  · by_cases hv : v = 0
    · obtain rfl : u = 0 := Subtype.ext (by simp [← hu, hv])
      exact zero_mem _
    have h0 := M.eqOn_zero_frontier_of_mem_w1p0Submodule v (hu ▸ u.property)
    obtain rfl | _ := eq_zero_or_neZero d
    · -- In dimension zero all cells are the same point, so one local space is the whole space.
      obtain ⟨x, hx⟩ := Function.ne_iff.1 fun h ↦ hv (Subtype.ext h)
      have hxM : x ∈ M.domain := by_contra fun h ↦ hx ((M.mem_lagrangeSpace_iff.1 v.property).1 h)
      obtain ⟨i, -⟩ := M.mem_domain.1 hxM
      have hxN : x ∈ M.globalNodes 0 :=
        (M.mem_globalNodes 0).2 ⟨i, Classical.arbitrary _, Subsingleton.elim _ _⟩
      obtain ⟨j, hj⟩ := hS x ⟨hxN, M.mem_domainOpens_of_apply_ne_zero h0 hxM hx⟩ hx
      refine Submodule.mem_iSup_of_mem j (M.mem_localLagrangeSubmoduleW1p0_iff.2
        ⟨M.mem_lagrangeSubmoduleW1p0_iff.2 (hu ▸ SetLike.coe_mem _), fun i' hi' ↦ ?_⟩)
      obtain ⟨y, hy⟩ := (M.cell i').nonempty_closedInterior
      exact absurd (hj i' (Subsingleton.elim y x ▸ hy)) hi'
    · exact absurd (Subtype.ext (M.eq_zero_of_mem_lagrangeSpace_zero v.property h0)) hv
  -- Split the nodal values into single nodes, each assigned to a subdomain around it.
  let N : Set (EuclideanSpace ℝ (Fin d)) := {a ∈ M.globalNodes k ∩ M.domainOpens | v.val a ≠ 0}
  have := ((M.finite_globalNodes k).subset fun a (ha : a ∈ N) ↦ ha.1.1).fintype
  choose c hc using hS
  let θ (b : N) (a : EuclideanSpace ℝ (Fin d)) : ℝ := if a = b then 1 else 0
  obtain ⟨w, hw, -, hsum⟩ := M.exists_mem_localLagrangeSubmoduleW1p0_eq_nodalMul (θ := θ)
    (S := fun b : N ↦ S (c b b.property.1 b.property.2)) hp hk
    (fun a ha hv ↦ (Fintype.sum_eq_single ⟨a, ha, hv⟩ fun b hb ↦
      ite_eq_right fun h ↦ hb (Subtype.ext h.symm)).trans (ite_eq_left rfl))
    (fun b i hi a ha _ ↦ ite_eq_right fun h : a = b ↦
      hi (hc b b.property.1 b.property.2 i (h ▸ ha.2))) hu
  rw [← hsum]
  exact Submodule.sum_mem _ fun b _ ↦ Submodule.mem_iSup_of_mem _ (hw b)

/-- **The local spaces span the finite element space** (Brenner–Scott, Lemma 7.4.12). If every
global node inside the mesh domain has all the cells containing it in one of the subdomains `S j`,
then the local spaces of the `S j` span the Lagrange functions in `W^{1,p}_0`, for `p < ∞`.
Subdomains that carry a partition of unity vanishing on the cells outside `S j` have this property,
because some `θ_j` is not zero at the node. -/
theorem iSup_localLagrangeSubmoduleW1p0 {ι : Type*} (hp : p ≠ ∞) {S : ι → Set (Fin M.numCells)}
    (hS : ∀ a ∈ M.globalNodes k ∩ M.domainOpens,
      ∃ j, ∀ i, a ∈ (M.cell i).closedInterior → i ∈ S j) :
    ⨆ j, M.localLagrangeSubmoduleW1p0 k p (S j) = M.lagrangeSubmoduleW1p0 k M.domainOpens p := by
  refine le_antisymm (iSup_le fun j ↦ M.localLagrangeSubmoduleW1p0_le (S j)) fun u hu ↦ ?_
  obtain ⟨v, hv⟩ := (M.lagrangeEquivW1p k p).surjective
    ⟨u, M.mem_lagrangeSubmoduleW1p0_iff.1 hu⟩
  exact M.mem_iSup_localLagrangeSubmoduleW1p0 hp (congrArg Subtype.val hv)
    fun a ha _ ↦ hS a ha

/-! ### Nodal partitions of unity -/

/-- Functions `θ_j` that form a partition of unity at the global nodes inside the mesh domain,
subordinate to the subdomains with cells `S j`. The `θ_j` sum to `1` at these nodes, `θ_j` vanishes
at those in a closed cell outside `S j`, and on those in each closed cell of `S j` it is
`L`-Lipschitz and at most `1` in absolute value. When neighbouring subdomains overlap by a width
`δ`, there are such functions with `L` proportional to `1/δ`. -/
structure IsNodalPartitionOfUnity (k : ℕ) {ι : Type*} [Fintype ι] (S : ι → Set (Fin M.numCells))
    (θ : ι → EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ≥0) : Prop where
  /-- The functions sum to `1` at the global nodes inside the mesh domain. -/
  sum_eq_one : ∀ a ∈ M.globalNodes k ∩ M.domainOpens, ∑ j, θ j a = 1
  /-- `θ_j` vanishes at the nodes inside the mesh domain in a closed cell outside `S j`. -/
  eq_zero : ∀ j, ∀ i ∉ S j, ∀ a ∈ M.globalNodes k ∩ M.domainOpens ∩ (M.cell i).closedInterior,
    θ j a = 0
  /-- `θ_j` is `L`-Lipschitz on the nodes inside the mesh domain in each closed cell of `S j`. -/
  lipschitzOnWith : ∀ j, ∀ i ∈ S j, LipschitzOnWith L (θ j)
    (M.globalNodes k ∩ M.domainOpens ∩ (M.cell i).closedInterior)
  /-- `|θ_j| ≤ 1` at the nodes inside the mesh domain in each closed cell of `S j`. -/
  abs_le_one : ∀ j, ∀ i ∈ S j,
    ∀ a ∈ M.globalNodes k ∩ M.domainOpens ∩ (M.cell i).closedInterior, |θ j a| ≤ 1

/-- A nonnegative partition of unity on the mesh domain by functions that are `L`-Lipschitz on it,
with `θ_j` zero in the mesh domain on every closed cell outside `S j`, is a nodal partition of
unity (the setting of Brenner–Scott, (7.4.1)–(7.4.10)). -/
theorem isNodalPartitionOfUnity_of_nonneg {ι : Type*} [Fintype ι]
    {S : ι → Set (Fin M.numCells)} {θ : ι → EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ≥0}
    (h₀ : ∀ j, ∀ x ∈ M.domainOpens, 0 ≤ θ j x) (h₁ : ∀ x ∈ M.domainOpens, ∑ j, θ j x = 1)
    (hS : ∀ j, ∀ i ∉ S j, ∀ x ∈ M.domainOpens, x ∈ (M.cell i).closedInterior → θ j x = 0)
    (hL : ∀ j, LipschitzOnWith L (θ j) M.domainOpens) : M.IsNodalPartitionOfUnity k S θ L where
  sum_eq_one a ha := h₁ a ha.2
  eq_zero j i hi a ha := hS j i hi a ha.1.2 ha.2
  lipschitzOnWith j _ _ := (hL j).mono fun _ ha ↦ ha.1.2
  abs_le_one j _ _ a ha := by
    rw [abs_of_nonneg (h₀ j a ha.1.2), ← h₁ a ha.1.2]
    exact Finset.single_le_sum (fun i _ ↦ h₀ i a ha.1.2) (Finset.mem_univ j)

/-! ### Energy estimates -/

/-- If `θ` is `L`-Lipschitz and bounded by `1` at the global nodes of a closed cell inside the mesh
domain, then there is `c` with `|c| ≤ 1` such that `|θ a - c| ≤ L h_K` at these nodes. -/
private theorem exists_abs_le_one_and_forall_abs_sub_le {i : Fin M.numCells}
    {θ : EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ≥0}
    (hL : LipschitzOnWith L θ (M.globalNodes k ∩ M.domainOpens ∩ (M.cell i).closedInterior))
    (hθ : ∀ a ∈ M.globalNodes k ∩ M.domainOpens ∩ (M.cell i).closedInterior, |θ a| ≤ 1) :
    ∃ c : ℝ, |c| ≤ 1 ∧ ∀ a ∈ M.globalNodes k ∩ M.domainOpens ∩ (M.cell i).closedInterior,
      |θ a - c| ≤ L * (M.cell i).cellDiam := by
  rcases (M.globalNodes k ∩ M.domainOpens ∩ (M.cell i).closedInterior).eq_empty_or_nonempty with
    h | ⟨x, hx⟩
  · exact ⟨0, by simp, fun a ha ↦ (h.subset ha).elim⟩
  · exact ⟨θ x, hθ x hx, fun a ha ↦ (hL.dist_le_mul a ha x hx).trans
      (mul_le_mul_of_nonneg_left ((M.cell i).dist_le_cellDiam ha.2 hx.2) L.coe_nonneg)⟩

/-- **Stability of the overlapping decomposition.** For `0 < k` and every real `σ` there is `C ≥ 0`
with the following property. Consider a mesh of `ℝᵈ` with `h_K ≤ σ ρ_K` for every cell, finitely
many sets `S j` of cells such that every cell belongs to at most `N` of them, and a nodal partition
of unity `θ_j` subordinate to them with Lipschitz constant `L`. Then every Lagrange function `u` of
degree `k` in `W^{1,2}_0` is the sum of functions `u_j` in the local spaces of the `S j` with
`∑_j ‖∇u_j‖² ≤ C N (‖∇u‖² + L² ‖u‖²)`. -/
theorem exists_sum_eq_and_sum_norm_gradient_sq_le [NeZero d] (hk : 0 < k) (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : SimplicialMesh d),
      (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) →
      ∀ {ι : Type*} [Fintype ι] (S : ι → Set (Fin M.numCells)) (N : ℕ),
        (∀ i, {j | i ∈ S j}.ncard ≤ N) →
      ∀ (θ : ι → EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ≥0),
        M.IsNodalPartitionOfUnity k S θ L →
      ∀ u ∈ M.lagrangeSubmoduleW1p0 k M.domainOpens 2,
        ∃ w : ι → W1p0 volume M.domainOpens 2,
          (∀ j, w j ∈ M.localLagrangeSubmoduleW1p0 k 2 (S j)) ∧ ∑ j, w j = u ∧
          ∑ j, ‖W1p.gradient (w j : W1p volume M.domainOpens 2)‖ ^ 2 ≤
            C * N * (‖W1p.gradient (u : W1p volume M.domainOpens 2)‖ ^ 2 +
              L ^ 2 * ‖W1p.value (u : W1p volume M.domainOpens 2)‖ ^ 2) := by
  classical
  obtain ⟨C, _, hcell⟩ :=
    exists_norm_gradient_nodalMul_le_of_forall_abs_sub_le (d := d) (p := 2) hk σ
  refine ⟨2 * (1 + C ^ 2), by positivity, fun M hM ι _ S N hN θ L hθ u hu ↦ ?_⟩
  obtain ⟨v, hv⟩ := (M.lagrangeEquivW1p k 2).surjective
    ⟨u, M.mem_lagrangeSubmoduleW1p0_iff.1 hu⟩
  have hvu : (M.lagrangeEquivW1p k 2 v : W1p volume M.domainOpens 2) = u := congrArg Subtype.val hv
  obtain ⟨w, hw, hwθ, hsum⟩ := M.exists_mem_localLagrangeSubmoduleW1p0_eq_nodalMul (by simp) hk
    (fun a ha _ ↦ hθ.sum_eq_one a ha) (fun j i hi a ha _ ↦ hθ.eq_zero j i hi a ha) hvu
  have hv₀ : EqOn v.val 0 (frontier M.domain) :=
    M.eqOn_zero_frontier_of_mem_w1p0Submodule (p := 2) v (hvu ▸ u.property)
  refine ⟨w, hw, hsum, ?_⟩
  -- The gradient and value norms of `u` on a cell.
  set G : Fin M.numCells → ℝ := fun i ↦
    ‖W1p.gradient (W1p.restrictL (M.cellOpen_le_domainOpens i) (u : W1p volume _ 2))‖
  set V : Fin M.numCells → ℝ := fun i ↦
    ‖W1p.value (W1p.restrictL (M.cellOpen_le_domainOpens i) (u : W1p volume _ 2))‖
  have hterm (i : Fin M.numCells) (j : ι) :
      ‖W1p.gradient (W1p.restrictL (M.cellOpen_le_domainOpens i) (w j : W1p volume _ 2))‖ ^ 2 ≤
        if i ∈ S j then 2 * (1 + C ^ 2) * (G i ^ 2 + L ^ 2 * V i ^ 2) else 0 := by
    split_ifs with hi
    · obtain ⟨c, hc, hθc⟩ := M.exists_abs_le_one_and_forall_abs_sub_le (hθ.lipschitzOnWith j i hi)
        (hθ.abs_le_one j i hi)
      have h := (hcell M i (hM i) (θ j) c L v fun a ha h ↦ hθc a ⟨⟨ha.1,
        M.mem_domainOpens_of_apply_ne_zero hv₀ (M.closedInterior_subset_domain i ha.2) h⟩,
          ha.2⟩).trans (add_le_add_left (mul_le_of_le_one_left (norm_nonneg _) hc) _)
      rw [← hwθ, hvu] at h
      refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
      nlinarith [sq_nonneg (G i - C * L * V i), sq_nonneg (C * G i), sq_nonneg (L * V i)]
    · rw [(M.mem_localLagrangeSubmoduleW1p0_iff.1 (hw j)).2 i hi, map_zero, norm_zero]
      norm_num
  have hcard (i : Fin M.numCells) : ((Finset.univ.filter fun j ↦ i ∈ S j).card : ℝ) ≤ N := by
    exact_mod_cast (ncard_coe_finset _).symm.trans_le (by simpa using hN i)
  simp only [M.norm_gradient_sq_eq_sum, M.norm_value_sq_eq_sum]
  rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ (Finset.sum_le_sum fun j _ ↦ hterm i j).trans ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  calc _ ≤ (N : ℝ) * (2 * (1 + C ^ 2) * (G i ^ 2 + L ^ 2 * V i ^ 2)) :=
        mul_le_mul_of_nonneg_right (hcard i) (by positivity)
    _ = _ := by ring

end SimplicialMesh

end TauCeti

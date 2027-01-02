/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Thickening
public import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.NodalProduct
import TauCeti.Algebra.Order.BigOperators.Field
import TauCeti.NumericalAnalysis.FiniteElement.CellwiseEnergy
import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.BoundaryValues
import TauCeti.Topology.MetricSpace.ThickenedIndicator

/-!
# Overlapping decompositions of Lagrange finite element spaces

Overlapping domain decomposition methods for `H¹₀(Ω)`-conforming finite elements split the finite
element space `V_h` on a mesh of `Ω` into the subspaces `V_j` of the functions supported in
overlapping subdomains `Ω_j`, each a union of cells of the mesh. Here a subdomain is given by its
set `S j` of cells, and `V_j` is
`TauCeti.SimplicialMesh.localLagrangeSubmoduleW1p0`, the Lagrange functions in `W^{1,p}_0(Ω)` that
vanish on every cell outside `S j`.

This file proves the properties of this splitting that involve no coarse finite element space.

* For `p < ∞` and positive degree, the local spaces span `V_h` as soon as every node inside `Ω` has
  all cells around it in one of the subdomains
  (`TauCeti.SimplicialMesh.iSup_localLagrangeSubmoduleW1p0`).
* Let `p = 2`, and let the dimension and the degree be positive. Let `θ_j` be a partition of unity
  on `Ω` with `|θ_j| ≤ 1`, with `θ_j` zero on the cells outside `S j` and `L_K`-Lipschitz on each
  cell `K` of `S j` (`TauCeti.SimplicialMesh.IsNodalPartitionOfUnity`), and let every cell belong to
  at most `N` subdomains. On a mesh with `h_K ≤ σ ρ_K`, every `u ∈ V_h` is a sum of functions
  `u_j ∈ V_j` with `∑_j ‖∇u_j‖² ≤ C N (‖∇u‖² + ∑_K L_K² ‖u‖²_{L²(K)})`
  (`TauCeti.SimplicialMesh.exists_sum_eq_and_sum_norm_gradient_sq_le`). The functions `u_j` are the
  nodal interpolants of `θ_j u`, so that only the values of `θ_j` at the nodes inside `Ω` matter,
  and `C` depends only on the dimension, the degree and `σ`. When neighbouring subdomains overlap by
  a width `δ`, one can take `L_K` proportional to `1/δ` on the cells where they overlap and zero on
  the cells that belong to one subdomain only.
* Such partitions of unity exist for subdomains built from the cells of a second, coarser mesh. If
  the coarse cells are distributed among the subdomains, the `j`-th of which contains every fine
  cell closer than `δ` to one of its coarse cells, and if `δ` is at least the diameter of every
  fine cell, then `L_K ≤ (N + 1) / δ`, and `L_K = 0` unless `K` lies in a boundary layer of width
  `2δ` of every coarse cell containing it
  (`TauCeti.SimplicialMesh.exists_isNodalPartitionOfUnity_of_thickening_subset`).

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

open Set Metric MeasureTheory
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
that sum to `1` at the global nodes inside the mesh domain. If `θ_j` vanishes at those of these
nodes that lie in a closed cell outside `S j`, then the nodal interpolants of `θ_j v` represent
functions in the local spaces of the `S j` with sum `u`. -/
theorem exists_mem_localLagrangeSubmoduleW1p0_eq_nodalMul {ι : Type*} [Fintype ι] (hp : p ≠ ∞)
    (hk : 0 < k) {S : ι → Set (Fin M.numCells)} {θ : ι → EuclideanSpace ℝ (Fin d) → ℝ}
    (hθ : ∀ a ∈ M.globalNodes k ∩ M.domainOpens, ∑ j, θ j a = 1)
    (hS : ∀ j, ∀ i ∉ S j, ∀ a ∈ M.globalNodes k ∩ M.domainOpens ∩ (M.cell i).closedInterior,
      θ j a = 0)
    {v : M.lagrangeSpace k} {u : W1p0 volume M.domainOpens p}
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
    · rw [hS j i hi a ⟨⟨ha.1, hint ha.1 h⟩, ha.2⟩, zero_mul]
  · -- The interpolants sum to `v`, whose values at the nodes on the frontier are zero.
    have hsum : ∑ j, M.nodalMul hk (θ j) v = v := by
      rw [← LinearMap.sum_apply, ← map_sum, nodalMul_eq_iff]
      intro a ha
      by_cases h : v.val a = 0
      · rw [h, mul_zero]
      · rw [Finset.sum_apply, hθ a ⟨ha, hint ha h⟩, one_mul]
    rw [← hu]
    conv_rhs => rw [← hsum]
    simp [map_sum]

/-- **The local spaces span the finite element space** (Brenner–Scott, Lemma 7.4.12). If every
global node inside the mesh domain has all the cells containing it in one of the subdomains `S j`,
then the local spaces of the `S j` span the Lagrange functions of positive degree in `W^{1,p}_0`,
for `p < ∞`. Subdomains that carry a partition of unity vanishing on the cells outside `S j` have
this property, because some `θ_j` is not zero at the node. -/
theorem iSup_localLagrangeSubmoduleW1p0 {ι : Type*} (hp : p ≠ ∞) (hk : 0 < k)
    {S : ι → Set (Fin M.numCells)}
    (hS : ∀ a ∈ M.globalNodes k ∩ M.domainOpens,
      ∃ j, ∀ i, a ∈ (M.cell i).closedInterior → i ∈ S j) :
    ⨆ j, M.localLagrangeSubmoduleW1p0 k p (S j) = M.lagrangeSubmoduleW1p0 k M.domainOpens p := by
  classical
  refine le_antisymm (iSup_le fun j ↦ M.localLagrangeSubmoduleW1p0_le (S j)) fun u hu ↦ ?_
  obtain ⟨v, hv⟩ := (M.lagrangeEquivW1p k p).surjective
    ⟨u, M.mem_lagrangeSubmoduleW1p0_iff.1 hu⟩
  -- Split the nodal values into single nodes, each assigned to a subdomain around it.
  have := ((M.finite_globalNodes k).inter_of_left M.domainOpens).fintype
  choose c hc using hS
  let θ (b : ↥(M.globalNodes k ∩ M.domainOpens)) (a : EuclideanSpace ℝ (Fin d)) : ℝ :=
    if a = b then 1 else 0
  obtain ⟨w, hw, -, hsum⟩ := M.exists_mem_localLagrangeSubmoduleW1p0_eq_nodalMul (θ := θ)
    (S := fun b : ↥(M.globalNodes k ∩ M.domainOpens) ↦ S (c b b.property)) hp hk
    (fun a ha ↦ (Fintype.sum_eq_single ⟨a, ha⟩ fun b hb ↦
      ite_eq_right fun h ↦ hb (Subtype.ext h.symm)).trans (ite_eq_left rfl))
    (fun b i hi a ha ↦ ite_eq_right fun h : a = b ↦ hi (hc b b.property i (h ▸ ha.2)))
    (congrArg Subtype.val hv)
  rw [← hsum]
  exact Submodule.sum_mem _ fun b _ ↦ Submodule.mem_iSup_of_mem _ (hw b)

/-! ### Nodal partitions of unity -/

/-- Functions `θ_j` that form a partition of unity at the global nodes inside the mesh domain,
subordinate to the subdomains with cells `S j`. The `θ_j` sum to `1` at these nodes, `θ_j` vanishes
at those in a closed cell outside `S j`, and on those in each closed cell `i` of `S j` it is
`L i`-Lipschitz and at most `1` in absolute value. When neighbouring subdomains overlap by a width
`δ`, there are such functions with `L i` proportional to `1/δ`, and `L i = 0` on the cells that
belong to one subdomain only. -/
structure IsNodalPartitionOfUnity (k : ℕ) {ι : Type*} [Fintype ι] (S : ι → Set (Fin M.numCells))
    (θ : ι → EuclideanSpace ℝ (Fin d) → ℝ) (L : Fin M.numCells → ℝ≥0) : Prop where
  /-- The functions sum to `1` at the global nodes inside the mesh domain. -/
  sum_eq_one : ∀ a ∈ M.globalNodes k ∩ M.domainOpens, ∑ j, θ j a = 1
  /-- `θ_j` vanishes at the nodes inside the mesh domain in a closed cell outside `S j`. -/
  eq_zero : ∀ j, ∀ i ∉ S j, ∀ a ∈ M.globalNodes k ∩ M.domainOpens ∩ (M.cell i).closedInterior,
    θ j a = 0
  /-- `θ_j` is `L i`-Lipschitz on the nodes inside the mesh domain in each closed cell `i` of
  `S j`. -/
  lipschitzOnWith : ∀ j, ∀ i ∈ S j, LipschitzOnWith (L i) (θ j)
    (M.globalNodes k ∩ M.domainOpens ∩ (M.cell i).closedInterior)
  /-- `|θ_j| ≤ 1` at the nodes inside the mesh domain in each closed cell of `S j`. -/
  abs_le_one : ∀ j, ∀ i ∈ S j,
    ∀ a ∈ M.globalNodes k ∩ M.domainOpens ∩ (M.cell i).closedInterior, |θ j a| ≤ 1

/-- A nonnegative partition of unity on the mesh domain by functions that are `L i`-Lipschitz on
the part of each closed cell `i` in it, with `θ_j` zero in the mesh domain on every closed cell
outside `S j`, is a nodal partition of unity (the setting of Brenner–Scott, (7.4.1)–(7.4.10)). -/
theorem isNodalPartitionOfUnity_of_nonneg {ι : Type*} [Fintype ι]
    {S : ι → Set (Fin M.numCells)} {θ : ι → EuclideanSpace ℝ (Fin d) → ℝ}
    {L : Fin M.numCells → ℝ≥0}
    (h₀ : ∀ j, ∀ x ∈ M.domainOpens, 0 ≤ θ j x) (h₁ : ∀ x ∈ M.domainOpens, ∑ j, θ j x = 1)
    (hS : ∀ j, ∀ i ∉ S j, ∀ x ∈ M.domainOpens, x ∈ (M.cell i).closedInterior → θ j x = 0)
    (hL : ∀ j, ∀ i ∈ S j,
      LipschitzOnWith (L i) (θ j) (M.domainOpens ∩ (M.cell i).closedInterior)) :
    M.IsNodalPartitionOfUnity k S θ L where
  sum_eq_one a ha := h₁ a ha.2
  eq_zero j i hi a ha := hS j i hi a ha.1.2 ha.2
  lipschitzOnWith j i hi := (hL j i hi).mono fun _ ha ↦ ⟨ha.1.2, ha.2⟩
  abs_le_one j _ _ a ha := by
    rw [abs_of_nonneg (h₀ j a ha.1.2), ← h₁ a ha.1.2]
    exact Finset.single_le_sum (fun i _ ↦ h₀ i a ha.1.2) (Finset.mem_univ j)

/-! ### Partitions of unity for subdomains built from coarse cells -/

section CoarseCells

variable {ι : Type*} [Fintype ι]

/-- The cutoff function of width `δ` around the union of the coarse cells assigned to the
subdomain `j`. -/
private def coarseCutoff (M₀ : SimplicialMesh d) (J : Fin M₀.numCells → ι) {δ : ℝ} (hδ : 0 < δ)
    (j : ι) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  thickenedIndicator hδ (⋃ m ∈ J ⁻¹' {j}, (M₀.cell m).closedInterior) x

section Cutoff

variable {M₀ : SimplicialMesh d} {J : Fin M₀.numCells → ι} {δ : ℝ} (hδ : 0 < δ)

omit [Fintype ι] in
/-- The cutoff function of a subdomain is `1` on the coarse cells assigned to it. -/
private theorem coarseCutoff_eq_one {m : Fin M₀.numCells} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ (M₀.cell m).closedInterior) : coarseCutoff M₀ J hδ (J m) x = 1 := by
  have hxD : x ∈ ⋃ m' ∈ J ⁻¹' {J m}, (M₀.cell m').closedInterior := mem_iUnion₂.2 ⟨m, rfl, hx⟩
  exact coe_thickenedIndicator_eq_one hδ _ hxD

omit [Fintype ι] in
/-- Where the cutoff function of a subdomain is not zero, some coarse cell assigned to the
subdomain is closer than `δ`. -/
private theorem exists_mem_thickening_of_coarseCutoff_ne_zero {j : ι}
    {x : EuclideanSpace ℝ (Fin d)} (hx : coarseCutoff M₀ J hδ j x ≠ 0) :
    ∃ m, J m = j ∧ x ∈ thickening δ (M₀.cell m).closedInterior := by
  have hxD : x ∈ thickening δ (⋃ m ∈ J ⁻¹' {j}, (M₀.cell m).closedInterior) :=
    by_contra fun h ↦ hx (coe_thickenedIndicator_eq_zero hδ _ h)
  obtain ⟨z, hz, hxz⟩ := mem_thickening_iff.1 hxD
  obtain ⟨m, hm, hz⟩ := mem_iUnion₂.1 hz
  exact ⟨m, hm, mem_thickening_iff.2 ⟨z, hz, hxz⟩⟩

/-- The cutoff functions of the subdomains add up to at least `1` on the domain. -/
private theorem one_le_sum_coarseCutoff {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ M₀.domainOpens) :
    1 ≤ ∑ j, coarseCutoff M₀ J hδ j x := by
  obtain ⟨m, hm⟩ := M₀.mem_domain.1 (M₀.domainOpens_subset_domain hx)
  exact (coarseCutoff_eq_one hδ hm).ge.trans (Finset.single_le_sum
    (f := fun j ↦ coarseCutoff M₀ J hδ j x) (fun _ _ ↦ NNReal.coe_nonneg _) (Finset.mem_univ _))

omit [Fintype ι] in
/-- The cutoff function of a subdomain is zero on the fine cells outside the subdomain. -/
private theorem coarseCutoff_eq_zero_of_notMem {M : SimplicialMesh d}
    {S : ι → Set (Fin M.numCells)}
    (hS : ∀ m i, ((M.cell i).closedInterior ∩
      thickening δ (M₀.cell m).closedInterior).Nonempty → i ∈ S (J m))
    {j : ι} {i : Fin M.numCells} (hi : i ∉ S j) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ (M.cell i).closedInterior) : coarseCutoff M₀ J hδ j x = 0 := by
  by_contra h
  obtain ⟨m, rfl, hxm⟩ := exists_mem_thickening_of_coarseCutoff_ne_zero hδ h
  exact hi (hS m i ⟨x, hx, hxm⟩)

/-- On a fine cell that belongs to at most `N` subdomains, the cutoff functions divided by their sum
are Lipschitz with constant `(N + 1) / δ`. -/
private theorem abs_coarseCutoff_div_sum_sub_le {M : SimplicialMesh d}
    {S : ι → Set (Fin M.numCells)}
    (hS : ∀ m i, ((M.cell i).closedInterior ∩
      thickening δ (M₀.cell m).closedInterior).Nonempty → i ∈ S (J m))
    {i : Fin M.numCells} {N : ℕ} (hN : {j | i ∈ S j}.ncard ≤ N) {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ (M.cell i).closedInterior) (hy : y ∈ (M.cell i).closedInterior)
    (hsum : 1 ≤ ∑ j, coarseCutoff M₀ J hδ j x) (j : ι) :
    |coarseCutoff M₀ J hδ j x / ∑ i, coarseCutoff M₀ J hδ i x -
      coarseCutoff M₀ J hδ j y / ∑ i, coarseCutoff M₀ J hδ i y| ≤ (N + 1) * (dist x y / δ) := by
  classical
  have hcard : ((Finset.univ.filter fun j ↦ i ∈ S j).card : ℝ) ≤ N := by
    exact_mod_cast (ncard_coe_finset _).symm.trans_le (by simpa using hN)
  refine (Finset.abs_div_sum_sub_div_sum_le (t := Finset.univ.filter fun j ↦ i ∈ S j)
    (fun _ _ ↦ NNReal.coe_nonneg _) hsum
    (fun j _ hj ↦ (coarseCutoff_eq_zero_of_notMem hδ hS (by simpa using hj) hx).trans
      (coarseCutoff_eq_zero_of_notMem hδ hS (by simpa using hj) hy).symm)
    (fun j _ ↦ dist_coe_thickenedIndicator_le hδ _ x y) (Finset.mem_univ j)).trans ?_
  gcongr

omit [Fintype ι] in
open scoped Classical in
/-- On a set of diameter at most `δ` in a coarse cell `K_m` with a subset that does not lie in the
boundary layer of width `2δ` of `K_m`, the cutoff function of the subdomain of `K_m` is `1` and
the others are zero. -/
private theorem coarseCutoff_eq_ite [NeZero d] {m : Fin M₀.numCells}
    {s : Set (EuclideanSpace ℝ (Fin d))} (hs : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ δ)
    (hsm : s ⊆ (M₀.cell m).closedInterior) {t : Set (EuclideanSpace ℝ (Fin d))} (hts : t ⊆ s)
    (ht : ¬ t ⊆ thickening (2 * δ) ((M₀.cell m).cellOpen : Set (EuclideanSpace ℝ (Fin d)))ᶜ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ s) (j : ι) :
    coarseCutoff M₀ J hδ j x = if j = J m then 1 else 0 := by
  split_ifs with hj
  · rw [hj, coarseCutoff_eq_one hδ (hsm hx)]
  · by_contra h
    obtain ⟨y, hy, hy'⟩ := not_subset.1 ht
    obtain ⟨m', rfl, hxm⟩ := exists_mem_thickening_of_coarseCutoff_ne_zero hδ h
    obtain ⟨z, hz, hxz⟩ := mem_thickening_iff.1 hxm
    have hne : m ≠ m' := fun h ↦ hj (h ▸ rfl)
    refine hy' (mem_thickening_iff.2 ⟨z, fun hz' ↦ ?_, ?_⟩)
    · rw [(M₀.cell m).coe_cellOpen_eq_interior (M₀.affineSpan_cell_eq_top m)] at hz'
      exact hne (eq_of_mem_interior_of_mem_closedInterior hz' hz)
    · linarith [dist_triangle y x z, hs y (hts hy) x hx]

end Cutoff

/-- On a mesh without cells, every family of functions is a nodal partition of unity. -/
private theorem isNodalPartitionOfUnity_of_isEmpty {M : SimplicialMesh d}
    [hM : IsEmpty (Fin M.numCells)] (S : ι → Set (Fin M.numCells))
    (θ : ι → EuclideanSpace ℝ (Fin d) → ℝ) (L : Fin M.numCells → ℝ≥0) :
    M.IsNodalPartitionOfUnity k S θ L :=
  ⟨fun _ ha ↦ hM.elim (M.mem_domain.1 (M.domainOpens_subset_domain ha.2)).choose,
    fun _ i ↦ hM.elim i, fun _ i ↦ hM.elim i, fun _ i ↦ hM.elim i⟩

/-- **Partitions of unity for subdomains built from coarse cells.** Let `M₀` and `M` be meshes of
the same open domain, the cells of `M` with diameter at most `δ`. Assign every cell `m` of `M₀` to
a subdomain `J m`, and let the set `S j` contain every cell of `M` that comes closer than `δ` to a
cell of `M₀` assigned to `j`. If every cell of `M` belongs to at most `N` of the `S j`, then these
sets carry a nodal partition of unity of the following kind. Its Lipschitz constant `L i` on every
cell `i` is at most `(N + 1) / δ`, and if `L i` is not zero, then the cell `i` lies in the boundary
layer of width `2δ` of every cell of `M₀` that contains it. -/
theorem exists_isNodalPartitionOfUnity_of_thickening_subset [NeZero d] {M₀ M : SimplicialMesh d}
    (hdom : M₀.domainOpens = M.domainOpens) (J : Fin M₀.numCells → ι)
    {S : ι → Set (Fin M.numCells)} {N : ℕ} (hN : ∀ i, {j | i ∈ S j}.ncard ≤ N) {δ : ℝ}
    (hfine : ∀ i, (M.cell i).cellDiam ≤ δ)
    (hS : ∀ m i, ((M.cell i).closedInterior ∩
      thickening δ (M₀.cell m).closedInterior).Nonempty → i ∈ S (J m)) :
    ∃ (θ : ι → EuclideanSpace ℝ (Fin d) → ℝ) (L : Fin M.numCells → ℝ≥0),
      M.IsNodalPartitionOfUnity k S θ L ∧ (∀ i, L i * δ ≤ N + 1) ∧
      ∀ i m, (M.cell i).closedInterior ⊆ (M₀.cell m).closedInterior → L i ≠ 0 →
        ((M.cell i).cellOpen : Set (EuclideanSpace ℝ (Fin d))) ⊆
          thickening (2 * δ) ((M₀.cell m).cellOpen : Set (EuclideanSpace ℝ (Fin d)))ᶜ := by
  classical
  rcases isEmpty_or_nonempty (Fin M.numCells) with hM | ⟨⟨i₀⟩⟩
  · exact ⟨0, 0, isNodalPartitionOfUnity_of_isEmpty S 0 0, fun i ↦ hM.elim i,
      fun i ↦ hM.elim i⟩
  have hδ : 0 < δ := (M.cell i₀).cellDiam_pos.trans_le (hfine i₀)
  -- The functions are the cutoffs of width `δ` around the unions of the coarse cells of the
  -- subdomains, divided by their sum.
  set g := coarseCutoff M₀ J hδ
  have hg₀ (j x) : 0 ≤ g j x := NNReal.coe_nonneg _
  have hsum {x} (hx : x ∈ M.domainOpens) : 1 ≤ ∑ j, g j x :=
    one_le_sum_coarseCutoff hδ (hdom ▸ hx)
  -- A fine cell is steep if it lies in the boundary layer of every coarse cell containing it.
  set steep : Fin M.numCells → Prop := fun i ↦ ∀ m,
    (M.cell i).closedInterior ⊆ (M₀.cell m).closedInterior →
      ((M.cell i).cellOpen : Set (EuclideanSpace ℝ (Fin d))) ⊆
        thickening (2 * δ) ((M₀.cell m).cellOpen : Set (EuclideanSpace ℝ (Fin d)))ᶜ
  refine ⟨fun j x ↦ g j x / ∑ i, g i x, fun i ↦ if steep i then (N + 1) * δ.toNNReal⁻¹ else 0,
    M.isNodalPartitionOfUnity_of_nonneg
      (fun j x _ ↦ div_nonneg (hg₀ j x) (Finset.sum_nonneg fun i _ ↦ hg₀ i x))
      (fun x hx ↦ ?_) (fun j i hi x _ hxi ↦
        div_eq_zero_iff.2 (.inl (coarseCutoff_eq_zero_of_notMem hδ hS hi hxi))) fun j i _ ↦ ?_,
    fun i ↦ ?_, fun i m him hi ↦ ?_⟩
  · rw [← Finset.sum_div, div_self (by linarith [hsum hx])]
  · refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    split_ifs with hi
    · rw [Real.dist_eq]
      refine (abs_coarseCutoff_div_sum_sub_le hδ hS (hN i) hx.2 hy.2 (hsum hx.1) j).trans_eq ?_
      push_cast [Real.coe_toNNReal _ hδ.le]
      ring
    · -- On the other cells only one cutoff function is not zero, and it is `1`.
      simp only [steep, not_forall] at hi
      obtain ⟨m, hm, hz⟩ := hi
      have hflat {x} (hx : x ∈ (M.cell i).closedInterior) := coarseCutoff_eq_ite (J := J) hδ
        (fun x hx y hy ↦ ((M.cell i).dist_le_cellDiam hx hy).trans (hfine i)) hm
        (M.cell i).cellOpen_subset_closedInterior hz hx
      simp only [g, hflat hx.2, hflat hy.2, dist_self]
      positivity
  · dsimp only
    split_ifs
    · push_cast [Real.coe_toNNReal _ hδ.le]
      rw [inv_mul_cancel_right₀ hδ.ne']
    · simpa using by positivity
  · exact (by_contra fun h ↦ hi (ite_eq_right h) : steep i) m him

end CoarseCells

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
of unity `θ_j` subordinate to them with Lipschitz constant `L i` on the cell `i`. Then every
Lagrange function `u` of degree `k` in `W^{1,2}_0` is the sum of functions `u_j` in the local spaces
of the `S j` with `∑_j ‖∇u_j‖² ≤ C N (‖∇u‖² + ∑_i L_i² ‖u‖²_{L²(K_i)})`. -/
theorem exists_sum_eq_and_sum_norm_gradient_sq_le [NeZero d] (hk : 0 < k) (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : SimplicialMesh d),
      (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) →
      ∀ {ι : Type*} [Fintype ι] (S : ι → Set (Fin M.numCells)) (N : ℕ),
        (∀ i, {j | i ∈ S j}.ncard ≤ N) →
      ∀ (θ : ι → EuclideanSpace ℝ (Fin d) → ℝ) (L : Fin M.numCells → ℝ≥0),
        M.IsNodalPartitionOfUnity k S θ L →
      ∀ u ∈ M.lagrangeSubmoduleW1p0 k M.domainOpens 2,
        ∃ w : ι → W1p0 volume M.domainOpens 2,
          (∀ j, w j ∈ M.localLagrangeSubmoduleW1p0 k 2 (S j)) ∧ ∑ j, w j = u ∧
          ∑ j, ‖W1p.gradient (w j : W1p volume M.domainOpens 2)‖ ^ 2 ≤
            C * N * (‖W1p.gradient (u : W1p volume M.domainOpens 2)‖ ^ 2 +
              ∑ i, L i ^ 2 * ‖W1p.value (W1p.restrictL (M.cellOpen_le_domainOpens i)
                (u : W1p volume M.domainOpens 2))‖ ^ 2) := by
  classical
  obtain ⟨C, _, hcell⟩ :=
    exists_norm_gradient_nodalMul_le_of_forall_abs_sub_le (d := d) (p := 2) hk σ
  refine ⟨2 * (1 + C ^ 2), by positivity, fun M hM ι _ S N hN θ L hθ u hu ↦ ?_⟩
  obtain ⟨v, hv⟩ := (M.lagrangeEquivW1p k 2).surjective
    ⟨u, M.mem_lagrangeSubmoduleW1p0_iff.1 hu⟩
  have hvu : (M.lagrangeEquivW1p k 2 v : W1p volume M.domainOpens 2) = u := congrArg Subtype.val hv
  obtain ⟨w, hw, hwθ, hsum⟩ := M.exists_mem_localLagrangeSubmoduleW1p0_eq_nodalMul (by simp) hk
    hθ.sum_eq_one hθ.eq_zero hvu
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
        if i ∈ S j then 2 * (1 + C ^ 2) * (G i ^ 2 + L i ^ 2 * V i ^ 2) else 0 := by
    split_ifs with hi
    · obtain ⟨c, hc, hθc⟩ := M.exists_abs_le_one_and_forall_abs_sub_le (hθ.lipschitzOnWith j i hi)
        (hθ.abs_le_one j i hi)
      have h := (hcell M i (hM i) (θ j) c (L i) v fun a ha h ↦ hθc a ⟨⟨ha.1,
        M.mem_domainOpens_of_apply_ne_zero hv₀ (M.closedInterior_subset_domain i ha.2) h⟩,
          ha.2⟩).trans (add_le_add_left (mul_le_of_le_one_left (norm_nonneg _) hc) _)
      rw [← hwθ, hvu] at h
      refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
      nlinarith [sq_nonneg (G i - C * L i * V i), sq_nonneg (C * G i), sq_nonneg (L i * V i)]
    · rw [(M.mem_localLagrangeSubmoduleW1p0_iff.1 (hw j)).2 i hi, map_zero, norm_zero]
      norm_num
  have hcard (i : Fin M.numCells) : ((Finset.univ.filter fun j ↦ i ∈ S j).card : ℝ) ≤ N := by
    exact_mod_cast (ncard_coe_finset _).symm.trans_le (by simpa using hN i)
  simp only [M.norm_gradient_sq_eq_sum]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ (Finset.sum_le_sum fun j _ ↦ hterm i j).trans ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  calc _ ≤ (N : ℝ) * (2 * (1 + C ^ 2) * (G i ^ 2 + L i ^ 2 * V i ^ 2)) :=
        mul_le_mul_of_nonneg_right (hcard i) (by positivity)
    _ = _ := by ring

end SimplicialMesh

end TauCeti

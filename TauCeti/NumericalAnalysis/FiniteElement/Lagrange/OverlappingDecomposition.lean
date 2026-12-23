/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.NodalProduct
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import TauCeti.Analysis.Convex.Combination
import TauCeti.Analysis.Convex.Measure
import TauCeti.MeasureTheory.Function.Lp.Norm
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

* The local spaces span `V_h` as soon as every node inside `Ω` has all cells around it in one of
  the subdomains (`TauCeti.SimplicialMesh.iSup_localLagrangeSubmoduleW1p0`).
* Let `θ_j` be a partition of unity on `Ω` with `|θ_j| ≤ 1`, with `θ_j` zero on the cells outside
  `S j` and `L`-Lipschitz on the others, and let every cell belong to at most `N` subdomains. On a
  mesh with `h_K ≤ σ ρ_K`, every `u ∈ V_h` is a sum of functions `u_j ∈ V_j` with
  `∑_j ‖∇u_j‖² ≤ C N (‖∇u‖² + L² ‖u‖²)`
  (`TauCeti.SimplicialMesh.exists_sum_eq_and_sum_norm_gradient_sq_le`). The functions `u_j` are the
  nodal interpolants of `θ_j u`, and `C` depends only on the dimension, the degree and `σ`. When
  neighbouring subdomains overlap by a width `δ`, one can take `L` proportional to `1/δ`.
* Conversely `‖∇ ∑_j u_j‖² ≤ N ∑_j ‖∇u_j‖²` for all `u_j ∈ V_j`
  (`TauCeti.SimplicialMesh.norm_gradient_sum_sq_le`).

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

/-- The Sobolev version of a Lagrange function lies in the local space of `S` if and only if the
function vanishes on the closed cells outside `S`. -/
theorem mk_lagrangeEquivW1p_mem_localLagrangeSubmoduleW1p0_iff {S : Set (Fin M.numCells)}
    {v : M.lagrangeSpace k} (hv : (M.lagrangeEquivW1p k p v : W1p volume M.domainOpens p) ∈
      w1p0Submodule volume M.domainOpens p) :
    (⟨M.lagrangeEquivW1p k p v, hv⟩ : W1p0 volume M.domainOpens p) ∈
        M.localLagrangeSubmoduleW1p0 k p S ↔
      ∀ i ∉ S, EqOn v.val 0 (M.cell i).closedInterior := by
  simp

/-! ### Splitting by nodal cutoffs -/

/-- **Splitting a finite element function by nodal cutoffs.** Let `v` be a Lagrange function of
positive degree representing `u ∈ W^{1,p}_0`, `p < ∞`, and let `θ_j` be finitely many functions
that sum to `1` at the global nodes inside the mesh domain. If `θ_j` vanishes at the global nodes
of the cells outside `S j`, then the nodal interpolants of `θ_j v` represent functions in the
local spaces of the `S j` with sum `u`. -/
theorem exists_mem_localLagrangeSubmoduleW1p0_eq_nodalMul {ι : Type*} [Fintype ι] (hp : p ≠ ∞)
    (hk : 0 < k) {S : ι → Set (Fin M.numCells)} {θ : ι → EuclideanSpace ℝ (Fin d) → ℝ}
    (hθ : ∀ a ∈ M.globalNodes k ∩ M.domainOpens, ∑ j, θ j a = 1)
    (hS : ∀ j, ∀ i ∉ S j, ∀ a ∈ M.globalNodes k ∩ (M.cell i).closedInterior, θ j a = 0)
    {v : M.lagrangeSpace k} {u : W1p0 volume M.domainOpens p}
    (hu : (M.lagrangeEquivW1p k p v : W1p volume M.domainOpens p) = u) :
    ∃ w : ι → W1p0 volume M.domainOpens p, (∀ j, w j ∈ M.localLagrangeSubmoduleW1p0 k p (S j)) ∧
      (∀ j, (w j : W1p volume M.domainOpens p) =
        M.lagrangeEquivW1p k p (M.nodalMul hk (θ j) v)) ∧ ∑ j, w j = u := by
  have hv : EqOn v.val 0 (frontier M.domain) :=
    M.eqOn_zero_frontier_of_mem_w1p0Submodule (p := p) v (hu ▸ u.property)
  have hmem (j : ι) := M.coe_lagrangeEquivW1p_mem_w1p0Submodule hp (M.nodalMul hk (θ j) v)
    (M.eqOn_nodalMul_zero_frontier hk (θ j) hv)
  refine ⟨fun j ↦ ⟨_, hmem j⟩, fun j ↦ ?_, fun j ↦ rfl, Subtype.ext ?_⟩
  · refine (M.mk_lagrangeEquivW1p_mem_localLagrangeSubmoduleW1p0_iff (hmem j)).2 fun i hi ↦ ?_
    exact M.eqOn_nodalMul_zero_closedInterior hk fun a ha ↦ by rw [hS j i hi a ha, zero_mul]
  · -- The interpolants sum to `v`, whose values at the nodes on the frontier are zero.
    have hsum : ∑ j, M.nodalMul hk (θ j) v = v := by
      rw [← M.nodalMul_sum hk, nodalMul_eq_iff]
      intro a ha
      by_cases hint : a ∈ M.domainOpens
      · rw [Finset.sum_apply, hθ a ⟨ha, hint⟩, one_mul]
      · have hfr : a ∈ frontier M.domain := by
          rw [M.isClosed_domain.frontier_eq]
          exact ⟨M.globalNodes_subset_domain k hk ha, by rwa [← M.coe_domainOpens]⟩
        rw [hv hfr, Pi.zero_apply, mul_zero]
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

/-! ### Energy estimates -/

section CellSums

variable [NeZero d]

/-- The squared `L²` norm of a function on the mesh domain is the sum of those of its restrictions
to the open cells. -/
private theorem norm_sq_eq_sum_of_ae_eq {F : Type*} [NormedAddCommGroup F]
    (f : Lp F 2 (volume.restrict (M.domainOpens : Set (EuclideanSpace ℝ (Fin d)))))
    (g : ∀ i, Lp F 2 (volume.restrict ((M.cell i).cellOpen : Set (EuclideanSpace ℝ (Fin d)))))
    (hg : ∀ i, g i =ᵐ[volume.restrict ((M.cell i).cellOpen : Set _)] f) :
    ‖f‖ ^ 2 = ∑ i, ‖g i‖ ^ 2 := by
  have hμ := M.restrict_domainOpens.trans M.restrict_domain
  have hi := (Lp.memLp f).integrable_norm_pow two_ne_zero
  rw [← Lp.integral_norm_sq_eq_norm_sq]
  simp only [hμ] at hi ⊢
  rw [integral_sum_measure hi, tsum_fintype]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [(M.cell i).convex_closedInterior.restrict_eq_restrict_interior volume,
    ← (M.cell i).coe_cellOpen, ← Lp.integral_norm_sq_eq_norm_sq]
  exact integral_congr_ae ((hg i).symm.fun_comp fun y ↦ ‖y‖ ^ 2)

private theorem norm_gradient_sq_eq_sum (u : W1p volume M.domainOpens 2) :
    ‖W1p.gradient u‖ ^ 2 =
      ∑ i, ‖W1p.gradient (W1p.restrictL (M.cellOpen_le_domainOpens i) u)‖ ^ 2 :=
  M.norm_sq_eq_sum_of_ae_eq _ _ fun i ↦ W1p.gradient_restrictL_ae (M.cellOpen_le_domainOpens i) u

private theorem norm_value_sq_eq_sum (u : W1p volume M.domainOpens 2) :
    ‖W1p.value u‖ ^ 2 = ∑ i, ‖W1p.value (W1p.restrictL (M.cellOpen_le_domainOpens i) u)‖ ^ 2 :=
  M.norm_sq_eq_sum_of_ae_eq _ _ fun i ↦ W1p.value_restrictL_ae (M.cellOpen_le_domainOpens i) u

end CellSums

/-- **Energy of a sum of locally supported functions.** Let `u_j ∈ W^{1,2}` of the open mesh
domain vanish on the cells outside `S j`, where every cell belongs to at most `N` of the sets
`S j`. Then `‖∇ ∑_j u_j‖² ≤ N ∑_j ‖∇u_j‖²`. -/
theorem norm_gradient_sum_sq_le {ι : Type*} [Fintype ι] {S : ι → Set (Fin M.numCells)} {N : ℕ}
    (hN : ∀ i, {j | i ∈ S j}.ncard ≤ N) {u : ι → W1p volume M.domainOpens 2}
    (hu : ∀ j, ∀ i ∉ S j, W1p.restrictL (M.cellOpen_le_domainOpens i) (u j) = 0) :
    ‖W1p.gradient (∑ j, u j)‖ ^ 2 ≤ N * ∑ j, ‖W1p.gradient (u j)‖ ^ 2 := by
  classical
  rcases eq_zero_or_neZero d with rfl | _
  · -- In dimension zero every gradient is zero.
    have h0 : W1p.gradient (∑ j, u j) = 0 := Lp.ext (ae_of_all _ fun _ ↦ Subsingleton.elim _ _)
    rw [h0, norm_zero, zero_pow two_ne_zero]
    positivity
  simp only [M.norm_gradient_sq_eq_sum]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  set g : ι → _ := fun j ↦ W1p.gradient (W1p.restrictL (M.cellOpen_le_domainOpens i) (u j)) with hg
  have h0 (j : ι) (hj : j ∉ Finset.univ.filter fun j ↦ i ∈ S j) : g j = 0 := by
    rw [hg]
    simp only [hu j i (by simpa using hj), map_zero]
  have hcard : ((Finset.univ.filter fun j ↦ i ∈ S j).card : ℝ) ≤ N := by
    exact_mod_cast (ncard_coe_finset _).symm.trans_le (by simpa using hN i)
  calc ‖W1p.gradient (W1p.restrictL (M.cellOpen_le_domainOpens i) (∑ j, u j))‖ ^ 2
      = ‖∑ j with i ∈ S j, g j‖ ^ 2 := by
        rw [map_sum, map_sum, Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ h0 j hj]
    _ ≤ (∑ j with i ∈ S j, ‖g j‖) ^ 2 := by gcongr; exact norm_sum_le _ _
    _ ≤ (Finset.univ.filter fun j ↦ i ∈ S j).card * ∑ j with i ∈ S j, ‖g j‖ ^ 2 :=
        sq_sum_le_card_mul_sum_sq
    _ ≤ N * ∑ j, ‖g j‖ ^ 2 := by
        gcongr
        exact Finset.subset_univ _

/-- **Stability of the overlapping decomposition.** For `0 < k` and every real `σ` there is `C ≥ 0`
with the following property. Consider a mesh of `ℝᵈ` with `h_K ≤ σ ρ_K` for every cell, finitely
many sets `S j` of cells such that every cell belongs to at most `N` of them, and functions `θ_j`
with sum `1` on the open mesh domain, such that `θ_j` vanishes on the closed cells outside `S j`,
and is `L`-Lipschitz and bounded by `1` in absolute value on each closed cell in `S j`. Then every
Lagrange function `u` of degree `k` in `W^{1,2}_0` is the sum of functions `u_j` in the local
spaces of the `S j` with `∑_j ‖∇u_j‖² ≤ C N (‖∇u‖² + L² ‖u‖²)`. -/
theorem exists_sum_eq_and_sum_norm_gradient_sq_le [NeZero d] (hk : 0 < k) (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : SimplicialMesh d),
      (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) →
      ∀ {ι : Type*} [Fintype ι] (S : ι → Set (Fin M.numCells)) (N : ℕ),
        (∀ i, {j | i ∈ S j}.ncard ≤ N) →
      ∀ (θ : ι → EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ≥0),
        (∀ x ∈ M.domainOpens, ∑ j, θ j x = 1) →
        (∀ j, ∀ i ∉ S j, ∀ x ∈ (M.cell i).closedInterior, θ j x = 0) →
        (∀ j, ∀ i ∈ S j, LipschitzOnWith L (θ j) (M.cell i).closedInterior) →
        (∀ j, ∀ i ∈ S j, ∀ x ∈ (M.cell i).closedInterior, |θ j x| ≤ 1) →
      ∀ u ∈ M.lagrangeSubmoduleW1p0 k M.domainOpens 2,
        ∃ w : ι → W1p0 volume M.domainOpens 2,
          (∀ j, w j ∈ M.localLagrangeSubmoduleW1p0 k 2 (S j)) ∧ ∑ j, w j = u ∧
          ∑ j, ‖W1p.gradient (w j : W1p volume M.domainOpens 2)‖ ^ 2 ≤
            C * N * (‖W1p.gradient (u : W1p volume M.domainOpens 2)‖ ^ 2 +
              L ^ 2 * ‖W1p.value (u : W1p volume M.domainOpens 2)‖ ^ 2) := by
  classical
  obtain ⟨C, _, hcell⟩ := exists_norm_gradient_nodalMul_le (d := d) (p := 2) hk σ
  refine ⟨2 * (1 + C ^ 2), by positivity, fun M hM ι _ S N hN θ L hθ hS hL hθ₁ u hu ↦ ?_⟩
  obtain ⟨v, hv⟩ := (M.lagrangeEquivW1p k 2).surjective
    ⟨u, M.mem_lagrangeSubmoduleW1p0_iff.1 hu⟩
  have hvu : (M.lagrangeEquivW1p k 2 v : W1p volume M.domainOpens 2) = u := congrArg Subtype.val hv
  obtain ⟨w, hw, hwθ, hsum⟩ := M.exists_mem_localLagrangeSubmoduleW1p0_eq_nodalMul (by simp) hk
    (fun a ha ↦ hθ a ha.2) (fun j i hi a ha ↦ hS j i hi a ha.2) hvu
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
    · obtain ⟨x, hx⟩ := (M.cell i).nonempty_closedInterior
      have h := (hcell M i (hM i) (θ j) L (hL j i hi) x hx v).trans (add_le_add_left
        (mul_le_of_le_one_left (norm_nonneg _) (hθ₁ j i hi x hx)) _)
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

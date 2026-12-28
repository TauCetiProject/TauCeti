/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.Conformity
import TauCeti.NumericalAnalysis.FiniteElement.BoundaryFacet
import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.ScottZhang.Basic

/-!
# Zero boundary values of Lagrange functions

For `1 ≤ p < ∞`, the Sobolev version of a Lagrange function `v` of a simplicial mesh lies in
`W^{1,p}_0` of the open mesh domain exactly when `v` vanishes on the frontier of the mesh region.
One direction is `TauCeti.SimplicialMesh.coe_lagrangeEquivW1p_mem_w1p0Submodule`. The converse
also holds for `p = ∞`. Since the domain has finite measure, we can lower the exponent to `1`
by `TauCeti.W1p.ofExponentLE_mem_w1p0Submodule` and use the averaged Lagrange projection
`TauCeti.SimplicialMesh.exists_scottZhangProjection`. This projection is
the identity on Lagrange functions, and it sends zero-boundary Sobolev functions to Lagrange
functions vanishing on the frontier. Degree `0` reduces to degree `1`, and in dimension `0` the
frontier is empty.

## Main results

* `TauCeti.SimplicialMesh.eqOn_zero_frontier_of_mem_w1p0Submodule`: a Lagrange function whose
  Sobolev version lies in `W^{1,p}_0` vanishes on the frontier of the mesh region.
* `TauCeti.SimplicialMesh.coe_lagrangeEquivW1p_mem_w1p0Submodule_iff`: the Sobolev version lies
  in `W^{1,p}_0` if and only if the Lagrange function vanishes on the frontier.
* `TauCeti.SimplicialMesh.mem_lagrangeSubmoduleW1p_and_mem_w1p0Submodule_iff`: the zero-boundary
  Lagrange finite element functions in `W^{1,p}` are those whose value is almost everywhere a
  Lagrange function vanishing on the frontier.
* `TauCeti.SimplicialMesh.finrank_lagrangeSubmoduleW1p0`: the dimension of the zero-boundary
  space is the number of nodes off the frontier.

## References

* A. Ern and J.-L. Guermond, *Finite Elements I: Approximation and Interpolation*, Springer,
  2021, Chapter 18.
* S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed.,
  Springer, 2008, §4.8.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti.SimplicialMesh

variable {d k : ℕ} (M : SimplicialMesh d) {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Zero boundary values, converse.** For `1 ≤ p`, a Lagrange function whose Sobolev version
lies in `W^{1,p}_0` of the open mesh domain vanishes on the frontier of the mesh region. -/
theorem eqOn_zero_frontier_of_mem_w1p0Submodule (v : M.lagrangeSpace k)
    (hv : (M.lagrangeEquivW1p k p v : W1p volume M.domainOpens p) ∈
      w1p0Submodule volume M.domainOpens p) :
    EqOn (v : EuclideanSpace ℝ (Fin d) → ℝ) 0 (frontier M.domain) := by
  cases d with
  | zero =>
    -- in dimension `0` the ambient space is a point, so every set is clopen
    rw [(isClopen_discrete M.domain).frontier_eq]
    exact eqOn_empty _ _
  | succ n =>
    have h₁ := W1p.ofExponentLE_mem_w1p0Submodule (Fact.out : 1 ≤ p) hv
    rw [← W1p.ofExponentLEL_apply, M.ofExponentLEL_lagrangeEquivW1p] at h₁
    obtain ⟨I, -, -, -, hI, -, h0⟩ :=
      M.exists_scottZhangProjection (k := k + 1) (p := 1) k.succ_pos ENNReal.one_ne_top
    have h := (h0 _ ((M.coe_lagrangeEquivW1p_of_le (p := 1) k.le_succ v).symm ▸ h₁)).1
    rwa [hI, LinearEquiv.symm_apply_apply] at h

/-- For `1 ≤ p < ∞`, the Sobolev version of a Lagrange function lies in `W^{1,p}_0` of the open
mesh domain if and only if the function vanishes on the frontier of the mesh region. -/
@[simp]
theorem coe_lagrangeEquivW1p_mem_w1p0Submodule_iff (hp : p ≠ ∞) (v : M.lagrangeSpace k) :
    (M.lagrangeEquivW1p k p v : W1p volume M.domainOpens p) ∈
        w1p0Submodule volume M.domainOpens p ↔
      EqOn (v : EuclideanSpace ℝ (Fin d) → ℝ) 0 (frontier M.domain) :=
  ⟨M.eqOn_zero_frontier_of_mem_w1p0Submodule v,
    M.coe_lagrangeEquivW1p_mem_w1p0Submodule hp v⟩

/-- For `1 ≤ p < ∞`, an element of `W^{1,p}` of the open mesh domain is a zero-boundary Lagrange
finite element function if and only if its value is almost everywhere a Lagrange function that
vanishes on the frontier of the mesh region. -/
theorem mem_lagrangeSubmoduleW1p_and_mem_w1p0Submodule_iff (hp : p ≠ ∞)
    {u : W1p volume M.domainOpens p} :
    u ∈ M.lagrangeSubmoduleW1p k M.domainOpens p ∧ u ∈ w1p0Submodule volume M.domainOpens p ↔
      ∃ v ∈ M.lagrangeSpace k, EqOn v 0 (frontier M.domain) ∧
        W1p.value u =ᵐ[volume.restrict M.domainOpens] v := by
  constructor
  · rintro ⟨hL, h0⟩
    obtain ⟨v, hv, hu⟩ := (M.mem_lagrangeSubmoduleW1p_iff).1 hL
    rw [← (M.coe_lagrangeEquivW1p_eq_iff ⟨v, hv⟩ u).2 hu] at h0
    exact ⟨v, hv, M.eqOn_zero_frontier_of_mem_w1p0Submodule ⟨v, hv⟩ h0, hu⟩
  · rintro ⟨v, hv, h0, hu⟩
    rw [← (M.coe_lagrangeEquivW1p_eq_iff ⟨v, hv⟩ u).2 hu]
    exact ⟨Submodule.coe_mem _, M.coe_lagrangeEquivW1p_mem_w1p0Submodule hp ⟨v, hv⟩ h0⟩

/-- At positive degree and finite exponent, the dimension of the zero-boundary Lagrange
space is the number of global nodes off the frontier of the mesh region. -/
theorem finrank_lagrangeSubmoduleW1p0 (hk : 0 < k) (hp : p ≠ ∞) :
    Module.finrank ℝ (M.lagrangeSubmoduleW1p0 k M.domainOpens p) =
      Nat.card ↥(M.globalNodes k \ frontier M.domain) := by
  classical
  let N := M.globalNodes k \ frontier M.domain
  let e := M.lagrangeEquivW1p k p
  let j := (W1p0 volume M.domainOpens p).subtype.restrict
    (fun u (hu : u ∈ M.lagrangeSubmoduleW1p0 k M.domainOpens p) ↦
      M.mem_lagrangeSubmoduleW1p0_iff.mp hu)
  let F := e.symm.toLinearMap.comp j
  let r : N → M.globalNodes k := fun a ↦ ⟨a.val, a.property.1⟩
  let T := (LinearMap.funLeft ℝ ℝ r).comp ((M.lagrangeNodesEquiv k hk).toLinearMap.comp F)
  have heval (u) (a : N) : T u a = (F u).val a.val := by simp [T, r]
  have hinj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    have hzero : EqOn (F u).val 0 (frontier M.domain) := by
      apply M.eqOn_zero_frontier_of_mem_w1p0Submodule (p := p)
      have he : e (F u) = j u := e.apply_symm_apply _
      rw [he]
      exact u.val.property
    have hf : F u = 0 := by
      apply (M.lagrangeNodesEquiv k hk).map_eq_zero_iff.mp
      ext a
      rw [lagrangeNodesEquiv_apply]
      by_cases ha : a.val ∈ frontier M.domain
      · exact hzero ha
      · rw [← heval u ⟨a.val, a.property, ha⟩, hu]
        rfl
    have hj : j u = 0 := e.symm.map_eq_zero_iff.mp hf
    exact Subtype.ext (Subtype.ext (Subtype.ext_iff.mp hj :))
  have hsurj : Function.Surjective T := by
    intro g
    let c : M.globalNodes k → ℝ := fun a ↦
      if h : a.val ∈ frontier M.domain then 0 else g ⟨a.val, a.property, h⟩
    let v := (M.lagrangeNodesEquiv k hk).symm c
    have hv : EqOn v.val 0 (frontier M.domain) := by
      refine (M.eqOn_frontier_iff_eqOn_globalNodes hk v.property (zero_mem _)).mpr ?_
      intro x hx
      rw [M.lagrangeNodesEquiv_symm_apply k hk c ⟨x, hx.1⟩]
      simp [c, hx.2]
    let u : M.lagrangeSubmoduleW1p0 k M.domainOpens p :=
      ⟨⟨(e v).val, M.coe_lagrangeEquivW1p_mem_w1p0Submodule hp v hv⟩,
        M.mem_lagrangeSubmoduleW1p0_iff.mpr (e v).property⟩
    have hju : j u = e v := Subtype.ext rfl
    refine ⟨u, funext fun a ↦ ?_⟩
    simp [T, F, hju, v, c, r, a.property.2]
  let : Fintype N := ((M.finite_globalNodes k).sdiff : N.Finite).fintype
  exact (LinearEquiv.ofBijective T ⟨hinj, hsurj⟩).finrank_eq.trans
    ((Module.finrank_pi ℝ).trans Nat.card_eq_fintype_card.symm)

/-- On a mesh with at most one cell, all nodes of degrees one through the dimension
lie on the boundary. An interior node needs a positive weight at every vertex. -/
theorem globalNodes_subset_frontier_of_subsingleton [Subsingleton (Fin M.numCells)]
    (hk : 0 < k) (hkd : k ≤ d) : M.globalNodes k ⊆ frontier M.domain := by
  have : NeZero d := ⟨by omega⟩
  intro x hx
  obtain ⟨i, α, rfl⟩ := (M.mem_globalNodes k).mp hx
  have hz : ∃ j, α.val j = 0 := by
    by_contra! h
    have hle := Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ Nat.one_le_iff_ne_zero.mpr (h j)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
      LatticeIndex.sum_eq] at hle
    omega
  obtain ⟨j, hj⟩ := hz
  have hb : M.IsBoundaryFacet i j :=
    M.isBoundaryFacet_iff.mpr fun i' hne ↦ (hne (Subsingleton.elim i' i)).elim
  exact hb.closedInterior_subset_frontier
    (((M.cell i).node_mem_closedInterior_faceOpposite_iff hk α j).mpr hj)

end TauCeti.SimplicialMesh

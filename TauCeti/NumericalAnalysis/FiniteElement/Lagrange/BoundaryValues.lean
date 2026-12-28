/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.Conformity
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

/-- For finite exponent the nodal lift has zero trace exactly when every free boundary
node carries zero data. -/
@[simp]
theorem lagrangeNodalLift_mem_w1p0Submodule_iff {ι : Type*} (hp : p ≠ ∞) (hk : 0 < k)
    (e : ι ↪ M.globalNodes k) (x : ι → ℝ) :
    (M.lagrangeNodalLift p hk e x).val ∈ w1p0Submodule volume M.domainOpens p ↔
      ∀ i, (e i).val ∈ frontier M.domain → x i = 0 := by
  rw [lagrangeNodalLift_apply, M.coe_lagrangeEquivW1p_mem_w1p0Submodule_iff hp,
    M.eqOn_frontier_iff_eqOn_globalNodes hk (Submodule.coe_mem _) (M.lagrangeSpace k).zero_mem]
  let s := {a : M.globalNodes k | a.val ∈ frontier M.domain}
  trans EqOn (Function.extend e x 0) 0 s
  · constructor
    · intro h a ha
      rw [← M.lagrangeNodesEquiv_symm_apply k hk (Function.extend e x 0) a]
      exact h ⟨a.property, ha⟩
    · rintro h a ⟨ha, ha'⟩
      exact (M.lagrangeNodesEquiv_symm_apply k hk _ ⟨a, ha⟩).trans (h ha')
  · rw [← Function.support_disjoint_iff, Function.support_extend_zero e.injective,
      disjoint_image_left, Function.support_disjoint_iff]
    exact ⟨fun h i hi ↦ h hi, fun h i hi ↦ h i hi⟩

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

end TauCeti.SimplicialMesh

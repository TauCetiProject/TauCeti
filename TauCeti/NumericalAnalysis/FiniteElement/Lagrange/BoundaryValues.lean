/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.Conformity
import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.ScottZhang

/-!
# Zero boundary values of Lagrange functions

For `1 ≤ p < ∞`, the Sobolev version of a Lagrange function `v` of a simplicial mesh lies in
`W^{1,p}_0` of the open mesh domain exactly when `v` vanishes on the frontier of the mesh region.
One direction is `TauCeti.SimplicialMesh.coe_lagrangeEquivW1p_mem_w1p0Submodule`. The converse
uses the averaged Lagrange projection `TauCeti.SimplicialMesh.exists_scottZhangProjection`: it is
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

/-- The Lagrange spaces increase with the degree. -/
private theorem lagrangeSpace_mono : Monotone M.lagrangeSpace := fun _ _ h _ hf ↦
  (M.mem_lagrangeSpace_iff).2 ⟨((M.mem_lagrangeSpace_iff).1 hf).1, fun i ↦
    (((M.mem_lagrangeSpace_iff).1 hf).2 i).imp fun _ hq ↦ ⟨polynomialsDegLE_mono _ h hq.1, hq.2⟩⟩

/-- The Sobolev version of a Lagrange function does not depend on the degree at which it is
taken. -/
private theorem coe_lagrangeEquivW1p_of_le {l : ℕ} (hkl : k ≤ l) (v : M.lagrangeSpace k) :
    (M.lagrangeEquivW1p l p ⟨v, M.lagrangeSpace_mono hkl v.property⟩ :
        W1p volume M.domainOpens p) = M.lagrangeEquivW1p k p v :=
  (M.coe_lagrangeEquivW1p_eq_iff _ _).2 (M.value_lagrangeEquivW1p_ae v)

/-- **Zero boundary values, converse.** For `1 ≤ p < ∞`, a Lagrange function whose Sobolev version
lies in `W^{1,p}_0` of the open mesh domain vanishes on the frontier of the mesh region. -/
theorem eqOn_zero_frontier_of_mem_w1p0Submodule (hp : p ≠ ∞) (v : M.lagrangeSpace k)
    (hv : (M.lagrangeEquivW1p k p v : W1p volume M.domainOpens p) ∈
      w1p0Submodule volume M.domainOpens p) :
    EqOn (v : EuclideanSpace ℝ (Fin d) → ℝ) 0 (frontier M.domain) := by
  cases d with
  | zero =>
    -- in dimension `0` the ambient space is a point, so every set is clopen
    rw [(isClopen_discrete M.domain).frontier_eq]
    exact eqOn_empty _ _
  | succ n =>
    obtain ⟨I, -, -, -, hI, -, h0⟩ :=
      M.exists_scottZhangProjection (k := k + 1) (p := p) k.succ_pos hp
    have h := (h0 _ ((M.coe_lagrangeEquivW1p_of_le (p := p) k.le_succ v).symm ▸ hv)).1
    rwa [hI, LinearEquiv.symm_apply_apply] at h

/-- For `1 ≤ p < ∞`, the Sobolev version of a Lagrange function lies in `W^{1,p}_0` of the open
mesh domain if and only if the function vanishes on the frontier of the mesh region. -/
theorem coe_lagrangeEquivW1p_mem_w1p0Submodule_iff (hp : p ≠ ∞) (v : M.lagrangeSpace k) :
    (M.lagrangeEquivW1p k p v : W1p volume M.domainOpens p) ∈
        w1p0Submodule volume M.domainOpens p ↔
      EqOn (v : EuclideanSpace ℝ (Fin d) → ℝ) 0 (frontier M.domain) :=
  ⟨M.eqOn_zero_frontier_of_mem_w1p0Submodule hp v,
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
    exact ⟨v, hv, M.eqOn_zero_frontier_of_mem_w1p0Submodule hp ⟨v, hv⟩ h0, hu⟩
  · rintro ⟨v, hv, h0, hu⟩
    rw [← (M.coe_lagrangeEquivW1p_eq_iff ⟨v, hv⟩ u).2 hu]
    exact ⟨Submodule.coe_mem _, M.coe_lagrangeEquivW1p_mem_w1p0Submodule hp ⟨v, hv⟩ h0⟩

end TauCeti.SimplicialMesh

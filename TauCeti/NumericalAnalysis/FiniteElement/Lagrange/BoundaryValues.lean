/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.Conformity
import TauCeti.Analysis.Sobolev.W1p.ConnectedComponents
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
* `TauCeti.SimplicialMesh.lagrangeSubmoduleW1p0_zero`: in positive dimension, only the zero
  function of degree `0` has zero boundary values.
* `TauCeti.SimplicialMesh.finrank_lagrangeSubmoduleW1p0`: at positive degree and finite exponent,
  the dimension of the zero-boundary space is the number of nodes off the frontier.

## References

* A. Ern and J.-L. Guermond, *Finite Elements I: Approximation and Interpolation*, Springer,
  2021, Chapter 18.
* S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed.,
  Springer, 2008, §4.8.
-/

public section

open MeasureTheory Set TopologicalSpace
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

/-- In positive dimension the only Lagrange function of degree `0` with zero boundary values is `0`,
for every `1 ≤ p ≤ ∞`, because its gradient vanishes. In dimension `0` the frontier of the mesh
region is empty, and the constants remain. -/
@[simp]
theorem lagrangeSubmoduleW1p0_zero [NeZero d] {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hM : M.domainOpens = Ω) : M.lagrangeSubmoduleW1p0 0 Ω p = ⊥ := by
  subst hM
  refine (Submodule.eq_bot_iff _).2 fun u hu ↦ ?_
  have hgrad : W1p.gradient (u : W1p volume M.domainOpens p) =ᵐ[volume.restrict M.domainOpens]
      0 := M.ae_restrict_domainOpens_iff.2 fun i ↦ by
    obtain ⟨q, hq, -, hq'⟩ :=
      M.exists_cellPolynomial_ae_eq_value_gradient (M.mem_lagrangeSubmoduleW1p0_iff.1 hu) i
    obtain ⟨c, rfl⟩ := (mem_polynomialsDegLE_zero_iff _).1 hq
    exact hq'.trans (.of_forall fun x ↦ by simp)
  -- In `W^{1,1}_0` a function with vanishing gradient is `0`.
  have h₁ : W1p0.ofExponentLEL (Fact.out : 1 ≤ p) u = 0 := by
    refine W1p0.eq_zero_of_gradient_eq_zero ENNReal.one_ne_top (Lp.ext ?_)
    rw [W1p0.coe_ofExponentLEL, W1p.coeFn_gradient_ofExponentLE]
    exact hgrad.trans (Lp.coeFn_zero _ _ _).symm
  refine Subtype.ext (W1p.ofExponentLEL_injective (Fact.out : 1 ≤ p) ?_)
  rw [W1p.ofExponentLEL_apply, ← W1p0.coe_ofExponentLEL, h₁]
  simp

/-- At positive degree and finite exponent, the dimension of the zero-boundary Lagrange
space is the number of global nodes off the frontier of the mesh region. -/
theorem finrank_lagrangeSubmoduleW1p0 (hk : 0 < k) (hp : p ≠ ∞) :
    Module.finrank ℝ (M.lagrangeSubmoduleW1p0 k M.domainOpens p) =
      Nat.card ↥(M.globalNodes k \ frontier M.domain) := by
  let L := M.lagrangeSubmoduleW1p k M.domainOpens p
  let Z := W1p0 volume M.domainOpens p
  let e := (M.lagrangeEquivW1p k p).symm.trans (M.lagrangeNodesEquiv k hk)
  let N := {a : M.globalNodes k | a.val ∈ (frontier M.domain)ᶜ}
  have hmap : (Z.submoduleOf L).map e.toLinearMap = Pi.spanSubset ℝ N := by
    ext c
    simp only [Submodule.mem_map_equiv, Submodule.mem_submoduleOf, e,
      LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm, Z, W1p0,
      ClosedSubmodule.mem_toSubmodule_iff, M.coe_lagrangeEquivW1p_mem_w1p0Submodule_iff hp]
    rw [M.eqOn_frontier_iff_eqOn_globalNodes hk (Submodule.coe_mem _) (zero_mem _)]
    simp only [Pi.mem_spanSubset_iff, N, mem_ofPred_eq, mem_compl_iff, not_not]
    constructor
    · intro h a ha
      rw [← M.lagrangeNodesEquiv_symm_apply k hk c a]
      exact h ⟨a.property, ha⟩
    · intro h x hx
      rw [M.lagrangeNodesEquiv_symm_apply k hk c ⟨x, hx.1⟩]
      exact h ⟨x, hx.1⟩ hx.2
  have hZ : M.lagrangeSubmoduleW1p0 k M.domainOpens p = L.submoduleOf Z := by
    ext u
    rw [M.mem_lagrangeSubmoduleW1p0_iff, Submodule.mem_submoduleOf]
  calc
    _ = Module.finrank ℝ (Z.submoduleOf L) := by
      rw [hZ, (L.submoduleOfEquivInf Z).finrank_eq, (Z.submoduleOfEquivInf L).finrank_eq, inf_comm]
    _ = Module.finrank ℝ (Pi.spanSubset ℝ N) := by rw [← hmap, e.finrank_map_eq]
    _ = N.ncard := Pi.dim_spanSubset
    _ = _ := by
      rw [Set.ncard_subtype, ofPred_mem_eq]
      simp only [Nat.card_coe_set_eq, sdiff_eq, inter_comm]

variable [NeZero d] in
/-- With at most one simplex, all Lagrange functions of degree at most `d` with
zero boundary values vanish. Every node of degree `d` lies on a boundary facet. -/
theorem lagrangeSubmoduleW1p0_eq_bot_of_numCells_le_one (hM : M.numCells ≤ 1)
    {k : ℕ} (hk : k ≤ d) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    M.lagrangeSubmoduleW1p0 k M.domainOpens p = ⊥ := by
  refine eq_bot_iff.mpr fun u hu ↦ ?_
  have hu' := M.lagrangeSubmoduleW1p0_le_of_lagrangeSpace_le (M.lagrangeSpace_mono hk) hu
  obtain ⟨f, hf, he⟩ := M.mem_lagrangeSubmoduleW1p_iff.mp
    (M.mem_lagrangeSubmoduleW1p0_iff.mp hu')
  have hb := M.eqOn_zero_frontier_of_mem_w1p0Submodule (p := p) ⟨f, hf⟩
    (by rw [(M.coe_lagrangeEquivW1p_eq_iff _ _).mpr he]; exact u.property)
  have hd := NeZero.pos d
  have hf0 : (⟨f, hf⟩ : M.lagrangeSpace d) = 0 := by
    apply (M.lagrangeNodesEquiv d hd).injective
    ext x
    rw [map_zero, M.lagrangeNodesEquiv_apply]
    have : Subsingleton (Fin M.numCells) := Fin.subsingleton_iff_le_one.mpr hM
    exact hb (M.globalNodes_subset_frontier_of_subsingleton hd le_rfl x.property)
  have hf' : f = 0 := congrArg Subtype.val hf0
  rw [hf'] at he
  rw [Submodule.mem_bot]
  exact Subtype.ext (W1p.ext_value_ae (he.trans W1p.value_zero_ae.symm))

end TauCeti.SimplicialMesh

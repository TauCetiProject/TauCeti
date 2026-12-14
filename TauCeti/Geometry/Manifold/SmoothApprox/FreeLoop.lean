/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.AlgebraicTopology.Homotopy.LoopSpace.FreeLoop
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.FreeLoop
public import TauCeti.Geometry.Manifold.SmoothApprox.HomotopyGroup

/-!
# Regular free loops and their homotopy groups

Let the manifold be compact, Hausdorff, boundaryless and finite-dimensional, with a given
smooth embedding into a finite-dimensional real vector space. At a constant loop the regular
contractible loops in the weak Whitney topology have the homotopy groups of the continuous
contractible loops. In positive degree, the free-loop evaluation sequence identifies their
homotopy group with the next homotopy group of the manifold when its homotopy group in the
original degree is trivial at the given base point.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Claim 18.16.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public section

noncomputable section

open Set Topology
open scoped ContDiff Manifold Topology.Homotopy TauCeti.ManifoldWeakWhitney

namespace TauCeti

attribute [local instance] finrank_real_complex_fact'

variable {E H M V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [CompactSpace M]

/-- At a constant loop the regular contractible loop space has the homotopy groups of the
continuous contractible loop space. -/
def contractibleRegularLoopsHomotopyGroupMulEquiv {ι : Type*}
    [Finite ι] [DecidableEq ι] [Nonempty ι]
    (e : SmoothEmbedding I 𝓘(ℝ, V) ∞ M V) (n : ℕ∞) (x : M) :
    HomotopyGroup ι (contractibleRegularLoops (I := I) (M := M) n)
      (constContractibleRegularLoop (I := I) n x) ≃*
      HomotopyGroup ι (contractibleLoops M) (constContractibleLoop x) :=
  ((HomotopyGroup.subtypeValMulEquivOfPathComponentSubset
    (by
      rw [coe_constContractibleRegularLoop]
      exact pathComponent_const_subset_contractibleRegularLoops (I := I) n x)
    (coe_constContractibleRegularLoop n x)).trans
      (homotopyGroupMulEquivForgetManifoldWeakWhitney e n x)).trans
      (contractibleLoopsHomotopyGroupMulEquiv x).symm

/-- The comparison of contractible loop spaces is induced by forgetting regularity. -/
@[simp]
theorem contractibleRegularLoopsHomotopyGroupMulEquiv_apply {ι : Type*}
    [Finite ι] [DecidableEq ι] [Nonempty ι]
    (e : SmoothEmbedding I 𝓘(ℝ, V) ∞ M V) (n : ℕ∞) (x : M)
    (a : HomotopyGroup ι (contractibleRegularLoops (I := I) (M := M) n)
      (constContractibleRegularLoop (I := I) n x)) :
    contractibleRegularLoopsHomotopyGroupMulEquiv e n x a =
      HomotopyGroup.map (x := constContractibleRegularLoop (I := I) n x)
        (y := constContractibleLoop x)
        (forgetContractibleRegularLoop n)
        (forgetContractibleRegularLoop_constContractibleRegularLoop n x) a := by
  apply (contractibleLoopsHomotopyGroupMulEquiv x).injective
  simp only [contractibleRegularLoopsHomotopyGroupMulEquiv, MulEquiv.trans_apply,
    MulEquiv.apply_symm_apply,
    homotopyGroupMulEquivForgetManifoldWeakWhitney_apply,
    HomotopyGroup.subtypeValMulEquivOfPathComponentSubset_apply,
    contractibleLoopsHomotopyGroupMulEquiv_apply, HomotopyGroup.map_comp_apply]
  exact HomotopyGroup.map_congr
    (ContinuousMap.ext fun f ↦ (coe_forgetContractibleRegularLoop_apply n f).symm) _ _ a

/-- When the manifold's homotopy group in degree `m + 1` is trivial, the homotopy group
of its regular contractible loop space in that degree is isomorphic to the manifold's
homotopy group in degree `m + 2`. -/
def contractibleRegularLoopsHomotopyGroupMulEquivSucc
    (e : SmoothEmbedding I 𝓘(ℝ, V) ∞ M V) (n : ℕ∞) (x : M) (m : ℕ)
    [Subsingleton (π_ (m + 1) M x)] :
    π_ (m + 1) (contractibleRegularLoops (I := I) (M := M) n)
      (constContractibleRegularLoop (I := I) n x) ≃*
      π_ (m + 2) M x := by
  have hsurj : Function.Surjective (contractibleLoopHomotopyGroupHom x m) := by
    intro a
    have h : a ∈ (contractibleLoopHomotopyGroupHom x m).range := by
      rw [range_contractibleLoopHomotopyGroupHom, MonoidHom.mem_ker]
      exact Subsingleton.elim _ _
    exact MonoidHom.mem_range.mp h
  exact (contractibleRegularLoopsHomotopyGroupMulEquiv e n x).trans
    (MulEquiv.ofBijective (contractibleLoopHomotopyGroupHom x m)
      ⟨injective_contractibleLoopHomotopyGroupHom x m, hsurj⟩).symm

/-- The free-loop map sends the higher homotopy class back to the corresponding continuous
contractible loop class. -/
@[simp]
theorem contractibleLoopHomotopyGroupHom_contractibleRegularLoopsHomotopyGroupMulEquivSucc
    (e : SmoothEmbedding I 𝓘(ℝ, V) ∞ M V) (n : ℕ∞) (x : M) (m : ℕ)
    [Subsingleton (π_ (m + 1) M x)]
    (a : π_ (m + 1) (contractibleRegularLoops (I := I) (M := M) n)
      (constContractibleRegularLoop (I := I) n x)) :
    contractibleLoopHomotopyGroupHom x m
      (contractibleRegularLoopsHomotopyGroupMulEquivSucc e n x m a) =
        contractibleRegularLoopsHomotopyGroupMulEquiv e n x a := by
  simp only [contractibleRegularLoopsHomotopyGroupMulEquivSucc, MulEquiv.trans_apply]
  exact MulEquiv.ofBijective_apply_symm_apply (contractibleLoopHomotopyGroupHom x m) _

end TauCeti

end

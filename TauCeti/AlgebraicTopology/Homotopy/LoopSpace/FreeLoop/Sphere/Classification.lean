/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.AlgebraicTopology.Homotopy.LoopSpace.FreeLoop.Sphere.Components

/-!
# Classification of free sphere families of contractible loops

For a path-connected target, the shifted homotopy group in degree `m + 2` classifies
free `(m + 1)`-sphere families when the evaluated group in degree `m + 1` vanishes and the
fundamental group of the contractible loops acts trivially in that degree. In the simply connected
case with vanishing second homotopy group, the trivial action follows from
`TauCeti.simplyConnectedSpace_contractibleLoops` in `FreeLoop.Basic` and
`TauCeti.fundamentalGroup_smul_eq_self`.

## Main declarations

* `TauCeti.homotopyGroupEquivContractibleLoopSphereComponents`: the shifted classification,
  with forward and inverse computation rules.

## References

* Morgan and Tian, *Ricci Flow and the Poincaré Conjecture*, Section 18.3.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public noncomputable section

open Metric

namespace TauCeti

variable {M : Type*} [TopologicalSpace M] (m : ℕ)
  (s₀ : sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1) (x : M)

variable [PathConnectedSpace M] (h : Subsingleton (HomotopyGroup (Fin (m + 1)) M x))
  (hact : ∀ (γ : FundamentalGroup (contractibleLoops M) (constContractibleLoop x))
    (a : HomotopyGroup (Fin (m + 1)) (contractibleLoops M) (constContractibleLoop x)), γ • a = a)

/-- In a path-connected target, the shifted homotopy group classifies free sphere families
when the evaluated group vanishes and the fundamental group action on the loop group is trivial. -/
def homotopyGroupEquivContractibleLoopSphereComponents :
    HomotopyGroup (Fin (m + 2)) M x ≃
      ZerothHomotopy C(sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1, contractibleLoops M) :=
  (homotopyGroupSuccMulEquivContractibleLoops x m h).toEquiv.trans
    (homotopyGroupEquivSphereMapComponentsOfTrivialAction (m + 1) s₀ _ hact)

/-- The classification sends a class to its free component. -/
@[simp]
theorem homotopyGroupEquivContractibleLoopSphereComponents_apply
    (a : HomotopyGroup (Fin (m + 2)) M x) :
    homotopyGroupEquivContractibleLoopSphereComponents m s₀ x h hact a =
      contractibleLoopSphereComponent m s₀ x a := by
  simp only [homotopyGroupEquivContractibleLoopSphereComponents, Equiv.trans_apply,
    homotopyGroupEquivSphereMapComponentsOfTrivialAction_apply, MulEquiv.toEquiv_eq_coe,
    MulEquiv.coe_toEquiv, homotopyGroupSuccMulEquivContractibleLoops_apply,
    contractibleLoopSphereComponent_apply]

/-- The shifted component map undoes the inverse classification. -/
@[simp]
theorem contractibleLoopSphereComponent_homotopyGroupEquivContractibleLoopSphereComponents_symm
    (c : ZerothHomotopy C(sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1, contractibleLoops M)) :
    contractibleLoopSphereComponent m s₀ x
      ((homotopyGroupEquivContractibleLoopSphereComponents m s₀ x h hact).symm c) = c := by
  rw [← homotopyGroupEquivContractibleLoopSphereComponents_apply m s₀ x h hact,
    Equiv.apply_symm_apply]

/-- The inverse classification recovers the class of a shifted free component. -/
@[simp]
theorem homotopyGroupEquivContractibleLoopSphereComponents_symm_contractibleLoopSphereComponent
    (a : HomotopyGroup (Fin (m + 2)) M x) :
    (homotopyGroupEquivContractibleLoopSphereComponents m s₀ x h hact).symm
      (contractibleLoopSphereComponent m s₀ x a) = a := by
  rw [← homotopyGroupEquivContractibleLoopSphereComponents_apply m s₀ x h hact,
    Equiv.symm_apply_apply]

/-- The class of a based sphere family is read by the inverse shifted equivalence. -/
@[simp]
theorem homotopyGroupEquivContractibleLoopSphereComponents_symm_mk_val
    (F : BasedMap (sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1)
      (contractibleLoops M) s₀ (constContractibleLoop x)) :
    (homotopyGroupEquivContractibleLoopSphereComponents m s₀ x h hact).symm (.mk F.val) =
      (homotopyGroupSuccMulEquivContractibleLoops x m h).symm
        (zerothHomotopyBasedMapSphereEquiv (m + 1) (constContractibleLoop x) s₀ (.mk F)) := by
  simp only [homotopyGroupEquivContractibleLoopSphereComponents, Equiv.symm_trans_apply,
    homotopyGroupEquivSphereMapComponentsOfTrivialAction_symm_mk_val, MulEquiv.toEquiv_eq_coe,
    MulEquiv.coe_toEquiv_symm]

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.AlgebraicTopology.Homotopy.LoopSpace.FreeLoop.Basic
public import TauCeti.Topology.MappingSpace.Sphere.Unbased

/-!
# Free homotopy classes of sphere families of contractible free loops

The shifted injection from the target homotopy group in degree `m + 2`, followed by forgetting
the basepoint, gives a free component of `(m + 1)`-sphere families of contractible loops.
It commutes with postcomposition of families and is unchanged by transport along a path in
the target.

## Main declarations

* `TauCeti.contractibleLoopSphereComponent`: the shifted free component in every positive degree.
* `TauCeti.contractibleLoopSphereComponent_mk`: the free component of the concrete sphere family.
* `ContinuousMap.contractibleLoopSphereComponent_map`: postcomposition maps free components.
* `Path.contractibleLoopSphereComponent_homotopyGroupTransport`: basepoint transport preserves
  the component.

## References

* Morgan and Tian, *Ricci Flow and the Poincaré Conjecture*, Section 18.3.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public noncomputable section

open Metric Topology
open scoped unitInterval Topology.Homotopy

namespace TauCeti

variable {M : Type*} [TopologicalSpace M] (m : ℕ)
  (s₀ : sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1) (x : M)

/-- The free component of a sphere family given by the shifted loop class. -/
def contractibleLoopSphereComponent : HomotopyGroup (Fin (m + 2)) M x →
    ZerothHomotopy C(sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1, contractibleLoops M) :=
  sphereMapComponent (m + 1) s₀ (constContractibleLoop x) ∘ contractibleLoopHomotopyGroupHom x m

/-- Forgetting the basepoint of the native shifted class computes its free component. -/
theorem contractibleLoopSphereComponent_apply (a : HomotopyGroup (Fin (m + 2)) M x) :
    contractibleLoopSphereComponent m s₀ x a = sphereMapComponent (m + 1) s₀
      (constContractibleLoop x) (contractibleLoopHomotopyGroupHom x m a) := by
  rw [contractibleLoopSphereComponent, Function.comp_apply]

/-- The component of a cube class is represented by the sphere map of its shifted loop family. -/
theorem contractibleLoopSphereComponent_mk (q : Ω^ (Fin (m + 2)) M x) :
    contractibleLoopSphereComponent m s₀ x ⟦q⟧ =
      .mk ((basedMapSphereHomeomorph (m + 1) (constContractibleLoop x) s₀).symm
        (shiftedContractibleLoopFamily m q)).val := by
  exact (contractibleLoopSphereComponent_apply m s₀ x ⟦q⟧).trans <|
    (congrArg (sphereMapComponent (m + 1) s₀ (constContractibleLoop x))
      (contractibleLoopHomotopyGroupHom_mk m q)).trans
        (sphereMapComponent_mk (m + 1) s₀ (constContractibleLoop x)
          (shiftedContractibleLoopFamily m q))

/-- The identity class gives the free component of the constant family of constant loops. -/
@[simp]
theorem contractibleLoopSphereComponent_one :
    contractibleLoopSphereComponent m s₀ x 1 =
      .mk (ContinuousMap.const _ (constContractibleLoop x)) := by
  rw [contractibleLoopSphereComponent_apply, map_one, sphereMapComponent_one]

variable {m s₀ x} in
/-- The shifted free component commutes with postcomposition of contractible loops. -/
theorem _root_.ContinuousMap.contractibleLoopSphereComponent_map {Y : Type*} [TopologicalSpace Y]
    {y : Y} (f : C(M, Y)) (hf : f x = y) (a : HomotopyGroup (Fin (m + 2)) M x) :
    contractibleLoopSphereComponent m s₀ y (HomotopyGroup.map f hf a) =
      ZerothHomotopy.map ⟨f.postcompContractibleLoops.comp,
        ContinuousMap.continuous_postcomp _⟩ (contractibleLoopSphereComponent m s₀ x a) := by
  rw [contractibleLoopSphereComponent_apply, contractibleLoopSphereComponent_apply,
    contractibleLoopHomotopyGroupHom_map, ContinuousMap.sphereMapComponent_map]

variable {m s₀ x} in
/-- Changing the basepoint along a path does not change the free component of the shifted
sphere family. -/
@[simp]
theorem _root_.Path.contractibleLoopSphereComponent_homotopyGroupTransport {y : M} (γ : Path x y)
    (a : HomotopyGroup (Fin (m + 2)) M x) :
    contractibleLoopSphereComponent m s₀ y (homotopyGroupTransport γ a) =
      contractibleLoopSphereComponent m s₀ x a := by
  simp only [contractibleLoopSphereComponent_apply,
    contractibleLoopHomotopyGroupHom_homotopyGroupTransport,
    Path.sphereMapComponent_homotopyGroupTransport]

end TauCeti

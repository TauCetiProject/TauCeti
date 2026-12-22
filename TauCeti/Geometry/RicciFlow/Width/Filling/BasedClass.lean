/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.Width.Filling.Basic
public import TauCeti.AlgebraicTopology.Homotopy.LoopSpace.FreeLoop.Sphere.Components
import TauCeti.Topology.Sphere.Suspension

/-!
# Filling width of a third homotopy class

In a simply connected target with trivial second homotopy group, continuous two-sphere
families of contractible free loops are classified up to free homotopy by the third homotopy
group of the target. For any target, the shifted injection followed by the forgetful map defines
a free component. The width of a based class is the original free-family infimum over all
continuous representatives of that component, even when they do not preserve the basepoint.

`ModelWithCorners.homotopyClassFillingWidth` is the component width of the shifted class.
The component-width API applies at any sphere pole by
`TauCeti.homotopyClassFillingWidth_eq_componentFillingWidth`.

## References

* Morgan and Tian, *Ricci Flow and the Poincaré Conjecture*, Definition 18.17.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public noncomputable section

open Bundle Manifold Metric Topology
open scoped ENNReal Manifold

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [PseudoEMetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {x : M}

variable (I) in
/-- The filling width of a third homotopy class, transported from the free class of two-sphere
families of contractible loops. The north pole is used to form the free component. -/
def _root_.ModelWithCorners.homotopyClassFillingWidth (a : HomotopyGroup (Fin 3) M x) : ℝ≥0∞ :=
  I.componentFillingWidth (contractibleLoopSphereComponent 1 Sphere2.north x a)

/-- The based class width is the width of the associated free component at any sphere pole. -/
theorem homotopyClassFillingWidth_eq_componentFillingWidth
    (s₀ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (a : HomotopyGroup (Fin 3) M x) :
    I.homotopyClassFillingWidth a =
      I.componentFillingWidth (contractibleLoopSphereComponent 1 s₀ x a) := by
  rw [ModelWithCorners.homotopyClassFillingWidth]
  simp only [contractibleLoopSphereComponent_apply]
  rw [← map_compRightContinuousMap_onePointHomeomorphSphere_sphereMapComponent 2 Sphere2.north
    (constContractibleLoop x) s₀]
  exact Homeomorph.componentFillingWidth_map_compRightContinuousMap _ _

/-- Transport along a path of basepoints leaves the filling width unchanged. -/
@[simp]
theorem _root_.Path.homotopyClassFillingWidth_homotopyGroupTransport {y : M} (γ : Path x y)
    (a : HomotopyGroup (Fin 3) M x) :
    I.homotopyClassFillingWidth (homotopyGroupTransport γ a) =
      I.homotopyClassFillingWidth a := by
  simp only [homotopyClassFillingWidth_eq_componentFillingWidth Sphere2.north,
    Path.contractibleLoopSphereComponent_homotopyGroupTransport]

/-- The filling width of a based class equals the free class filling width of any representative
of its associated free component. -/
theorem homotopyClassFillingWidth_eq_classFillingWidth
    {s₀ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    {a : HomotopyGroup (Fin 3) M x}
    {F : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, contractibleLoops M)}
    (hF : contractibleLoopSphereComponent 1 s₀ x a = .mk F) :
    I.homotopyClassFillingWidth a = classFillingWidth I F := by
  rw [homotopyClassFillingWidth_eq_componentFillingWidth s₀, hF,
    ContinuousMap.componentFillingWidth_mk]

/-- The trivial third homotopy class has zero width. -/
@[simp]
theorem homotopyClassFillingWidth_one (x : M) :
    I.homotopyClassFillingWidth (1 : HomotopyGroup (Fin 3) M x) = 0 := by
  rw [homotopyClassFillingWidth_eq_classFillingWidth
    (contractibleLoopSphereComponent_one 1 Sphere2.north x)]
  simpa only [ContinuousMap.comp_const] using
    (classFillingWidth_constContractibleLoop (I := I)
      (ContinuousMap.const (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) x))

end TauCeti

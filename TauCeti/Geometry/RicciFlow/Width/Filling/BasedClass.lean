/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.Width.Filling.Basic
public import TauCeti.Topology.MappingSpace.FreeLoop.HomotopyGroup
public import TauCeti.Topology.MappingSpace.Sphere.Unbased
import TauCeti.Topology.Homotopy.Homotopic.With
import TauCeti.Topology.PathComponent

/-!
# Filling width of a third homotopy class

In a simply connected target with trivial second homotopy group, continuous two-sphere
families of contractible free loops are classified up to free homotopy by the third homotopy
group of the target. Under this identification, the width of a based class is the original
free-family infimum: the competitors are all continuous representatives of the class, even
when they do not preserve the basepoint.

## References

* Morgan and Tian, *Ricci Flow and the Poincaré Conjecture*, Definition 18.17.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public noncomputable section

open Bundle Manifold Metric Topology
open scoped ENNReal Manifold

namespace TauCeti

section Topology

variable {M : Type*} [TopologicalSpace M] [SimplyConnectedSpace M]
  (s₀ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (x : M)
  (h₂ : Subsingleton (HomotopyGroup (Fin 2) M x))

/-- The free homotopy classes of two-sphere families of contractible loops, classified by
the third homotopy group of a simply connected target with vanishing second group. -/
def homotopyGroupEquivContractibleLoopSphereComponents :
    HomotopyGroup (Fin 3) M x ≃
      ZerothHomotopy C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, contractibleLoops M) := by
  letI := simplyConnectedSpace_contractibleLoops x h₂
  exact (homotopyGroupMulEquivContractibleLoops 1 x h₂).toEquiv.trans
    (homotopyGroupEquivSphereMapComponents 2 s₀ (constContractibleLoop x))

/-- The trivial homotopy class corresponds to the constant family of constant loops. -/
@[simp]
theorem homotopyGroupEquivContractibleLoopSphereComponents_one :
    homotopyGroupEquivContractibleLoopSphereComponents s₀ x h₂ 1 =
      .mk (ContinuousMap.const _ (constContractibleLoop x)) := by
  let := simplyConnectedSpace_contractibleLoops x h₂
  have h₁ : (homotopyGroupMulEquivContractibleLoops 1 x h₂).toEquiv 1 = 1 :=
    map_one (homotopyGroupMulEquivContractibleLoops 1 x h₂)
  rw [homotopyGroupEquivContractibleLoopSphereComponents, Equiv.trans_apply, h₁,
    homotopyGroupEquivSphereMapComponents_apply, HomotopyGroup.one_def, sphereMapComponent_mk]
  congr 1
  exact congrArg Subtype.val <|
    (Homeomorph.symm_apply_eq _).2 (basedMapSphereHomeomorph_const ..).symm

end Topology

section Width

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [PseudoEMetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [SimplyConnectedSpace M] (s₀ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (x : M)
  (h₂ : Subsingleton (HomotopyGroup (Fin 2) M x))

/-- The filling width of a third homotopy class, transported from the free class of two-sphere
families of contractible loops. -/
def homotopyClassFillingWidth (a : HomotopyGroup (Fin 3) M x) : ℝ≥0∞ :=
  ZerothHomotopy.lift (classFillingWidth I)
    (fun {_ _} p ↦
      classFillingWidth_eq_of_homotopic (ContinuousMap.homotopic_iff_joined.mpr ⟨p⟩))
    (homotopyGroupEquivContractibleLoopSphereComponents s₀ x h₂ a)

/-- The filling width of a class can be computed using any free representative. -/
theorem homotopyClassFillingWidth_eq {a : HomotopyGroup (Fin 3) M x}
    {F : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, contractibleLoops M)}
    (hF : homotopyGroupEquivContractibleLoopSphereComponents s₀ x h₂ a = .mk F) :
    homotopyClassFillingWidth I s₀ x h₂ a = classFillingWidth I F := by
  unfold homotopyClassFillingWidth
  rw [hF, ZerothHomotopy.lift_mk]

/-- Forgetting the basepoint imposes no constraint on the competitors in the width infimum. -/
theorem homotopyClassFillingWidth_eq_iInf (a : HomotopyGroup (Fin 3) M x) :
    homotopyClassFillingWidth I s₀ x h₂ a =
      ⨅ (F : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, contractibleLoops M))
        (_ : homotopyGroupEquivContractibleLoopSphereComponents s₀ x h₂ a = .mk F),
        familyFillingWidth I F := by
  obtain ⟨F, hF⟩ := ZerothHomotopy.mk_surjective
    (homotopyGroupEquivContractibleLoopSphereComponents s₀ x h₂ a)
  rw [homotopyClassFillingWidth_eq I s₀ x h₂ hF.symm, classFillingWidth_eq_iInf, ← hF]
  simp only [ZerothHomotopy.mk_eq_mk_iff, ContinuousMap.homotopic_iff_joined]

/-- The trivial third homotopy class has zero width. -/
@[simp]
theorem homotopyClassFillingWidth_one : homotopyClassFillingWidth I s₀ x h₂ 1 = 0 := by
  rw [homotopyClassFillingWidth_eq I s₀ x h₂
    (homotopyGroupEquivContractibleLoopSphereComponents_one s₀ x h₂)]
  simpa only [ContinuousMap.comp_const] using
    (classFillingWidth_constContractibleLoop (I := I)
      (ContinuousMap.const (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) x))

end Width

end TauCeti

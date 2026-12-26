/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Geometry.Manifold.Instances.Sphere
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Evaluation
public import TauCeti.Topology.MappingSpace.FreeLoop.Basic
import TauCeti.Geometry.Manifold.ContMDiffMap.Basic
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.ManifoldFamily

/-!
# Regular free loops in the weak Whitney topology

The regular free-loop space has continuous base-point evaluation and a continuous
constant-loop section. These maps restrict to the regular loops whose underlying
continuous loops are contractible. The evaluation maps are `basepointRegularLoop`
and `basepointContractibleRegularLoop`.
-/

public section

noncomputable section

open Set Topology
open scoped ContDiff Manifold TauCeti.ManifoldWeakWhitney

namespace TauCeti

attribute [local instance] finrank_real_complex_fact'

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The constant regular loop depends continuously on its value. -/
def constRegularLoop (n : ℕ∞) : C(M, C^n⟮𝓡 1, Circle; I, M⟯) :=
  ⟨ContMDiffMap.const,
    (contMDiff_fst (I := I) (J := 𝓡 1) (N := Circle) (n := n)).continuous_manifoldWeakWhitney⟩

/-- Evaluation at the base point of the regular free-loop space. -/
def basepointRegularLoop (n : ℕ∞) : C(C^n⟮𝓡 1, Circle; I, M⟯, M) :=
  ⟨fun f ↦ f 1, ContMDiffMap.continuous_eval_const_manifoldWeakWhitney 1⟩

/-- The constant-loop section gives the constant regular map. -/
@[simp]
theorem constRegularLoop_apply (n : ℕ∞) (x : M) :
    constRegularLoop (I := I) n x = ContMDiffMap.const x :=
  (rfl)

/-- The constant regular loop has the same value at every point of the circle. -/
@[simp↓]
theorem constRegularLoop_apply_apply (n : ℕ∞) (x : M) (z : Circle) :
    constRegularLoop (I := I) n x z = x := by
  rw [constRegularLoop_apply, ContMDiffMap.const_apply]

/-- Evaluation of a regular loop is its value at the circle base point. -/
@[simp]
theorem basepointRegularLoop_apply (n : ℕ∞) (f : C^n⟮𝓡 1, Circle; I, M⟯) :
    basepointRegularLoop n f = f 1 :=
  (rfl)

/-- Evaluating the constant regular loop recovers its value. -/
@[simp↓]
theorem basepointRegularLoop_constRegularLoop (n : ℕ∞) (x : M) :
    basepointRegularLoop (I := I) n (constRegularLoop (I := I) n x) = x := by
  rw [basepointRegularLoop_apply, constRegularLoop_apply_apply]

/-- The constant regular loops form a section of evaluation. -/
@[simp]
theorem basepointRegularLoop_comp_constRegularLoop (n : ℕ∞) :
    (basepointRegularLoop (I := I) (M := M) n).comp (constRegularLoop n) = ContinuousMap.id M :=
  ContinuousMap.ext (basepointRegularLoop_constRegularLoop (I := I) n)

/-- The regular loops whose underlying continuous loops are contractible. -/
def contractibleRegularLoops (n : ℕ∞) : Set C^n⟮𝓡 1, Circle; I, M⟯ :=
  ContMDiffMap.forgetManifoldWeakWhitney ⁻¹' contractibleLoops M

/-- A regular loop is contractible exactly when its underlying continuous loop is. -/
@[simp]
theorem mem_contractibleRegularLoops_iff (n : ℕ∞) (f : C^n⟮𝓡 1, Circle; I, M⟯) :
    f ∈ contractibleRegularLoops n ↔
      ContMDiffMap.forgetManifoldWeakWhitney f ∈ contractibleLoops M :=
  Iff.rfl

/-- A constant regular loop is contractible. -/
theorem const_mem_contractibleRegularLoops (n : ℕ∞) (x : M) :
    (ContMDiffMap.const x : C^n⟮𝓡 1, Circle; I, M⟯) ∈ contractibleRegularLoops n := by
  simpa only [mem_contractibleRegularLoops_iff, ContMDiffMap.forgetManifoldWeakWhitney_const]
    using const_mem_contractibleLoops x

/-- The constant loops give a continuous map into the contractible regular loop space. -/
def constContractibleRegularLoop (n : ℕ∞) :
    C(M, contractibleRegularLoops (I := I) (M := M) n) := by
  have h (x : M) : constRegularLoop (I := I) n x ∈ contractibleRegularLoops (I := I) n := by
    rw [constRegularLoop_apply]
    exact const_mem_contractibleRegularLoops n x
  exact ⟨fun x ↦ ⟨constRegularLoop n x, h x⟩,
    (constRegularLoop (I := I) n).continuous.subtype_mk h⟩

/-- The underlying regular loop of the constant contractible loop is the constant map. -/
@[simp]
theorem coe_constContractibleRegularLoop (n : ℕ∞) (x : M) :
    (constContractibleRegularLoop (I := I) n x : C^n⟮𝓡 1, Circle; I, M⟯) =
      ContMDiffMap.const x :=
  (rfl)

/-- Forgetting regularity preserves contractibility and is continuous. -/
def forgetContractibleRegularLoop (n : ℕ∞) :
    C(contractibleRegularLoops (I := I) (M := M) n, contractibleLoops M) := by
  have h (f : contractibleRegularLoops (I := I) (M := M) n) :
      ContMDiffMap.forgetManifoldWeakWhitney f.val ∈ contractibleLoops M :=
    (mem_contractibleRegularLoops_iff n f.val).mp f.property
  exact ⟨fun f ↦ ⟨ContMDiffMap.forgetManifoldWeakWhitney f.val, h f⟩,
    (ContMDiffMap.forgetManifoldWeakWhitney.continuous.comp continuous_subtypeVal).subtype_mk h⟩

/-- Forgetting regularity preserves the underlying continuous loop. -/
@[simp]
theorem coe_forgetContractibleRegularLoop_apply (n : ℕ∞)
    (f : contractibleRegularLoops (I := I) (M := M) n) :
    (forgetContractibleRegularLoop n f : C(Circle, M)) =
      ContMDiffMap.forgetManifoldWeakWhitney f.val :=
  (rfl)

/-- Forgetting regularity sends a constant contractible loop to the continuous constant loop. -/
@[simp]
theorem forgetContractibleRegularLoop_constContractibleRegularLoop (n : ℕ∞) (x : M) :
    forgetContractibleRegularLoop n (constContractibleRegularLoop (I := I) n x) =
      constContractibleLoop x := by
  apply Subtype.ext
  simp

/-- Evaluation at the base point of the contractible regular free-loop space. -/
def basepointContractibleRegularLoop (n : ℕ∞) :
    C(contractibleRegularLoops (I := I) (M := M) n, M) :=
  (basepointRegularLoop n).comp (ContinuousMap.subtypeVal _)

/-- Evaluation of a contractible regular loop is its value at the circle base point. -/
@[simp]
theorem basepointContractibleRegularLoop_apply (n : ℕ∞)
    (f : contractibleRegularLoops (I := I) (M := M) n) :
    basepointContractibleRegularLoop n f = f.val 1 :=
  (rfl)

/-- Forgetting regularity commutes with base-point evaluation of contractible loops. -/
@[simp]
theorem basepointContractibleLoop_comp_forgetContractibleRegularLoop (n : ℕ∞) :
    (basepointContractibleLoop (Q := M)).comp (forgetContractibleRegularLoop (I := I) n) =
      basepointContractibleRegularLoop n :=
  ContinuousMap.ext fun f ↦ by
    simp only [ContinuousMap.comp_apply, basepointContractibleLoop_apply,
      coe_forgetContractibleRegularLoop_apply, ContMDiffMap.forgetManifoldWeakWhitney_apply,
      basepointContractibleRegularLoop_apply]

/-- Evaluation of a constant contractible regular loop recovers its value. -/
@[simp↓]
theorem basepointContractibleRegularLoop_constContractibleRegularLoop (n : ℕ∞) (x : M) :
    basepointContractibleRegularLoop (I := I) n (constContractibleRegularLoop n x) = x := by
  rw [basepointContractibleRegularLoop_apply, coe_constContractibleRegularLoop,
    ContMDiffMap.const_apply]

/-- Constant contractible regular loops form a section of evaluation. -/
@[simp]
theorem basepointContractibleRegularLoop_comp_constContractibleRegularLoop (n : ℕ∞) :
    (basepointContractibleRegularLoop (I := I) (M := M) n).comp (constContractibleRegularLoop n) =
      ContinuousMap.id M :=
  ContinuousMap.ext (basepointContractibleRegularLoop_constContractibleRegularLoop (I := I) n)

/-- The path component of a constant regular loop consists of contractible loops. -/
theorem pathComponent_const_subset_contractibleRegularLoops (n : ℕ∞) (x : M) :
    pathComponent (ContMDiffMap.const x : C^n⟮𝓡 1, Circle; I, M⟯) ⊆
      contractibleRegularLoops (I := I) n := by
  intro y hy
  rw [mem_contractibleRegularLoops_iff]
  have h := hy.map ContMDiffMap.forgetManifoldWeakWhitney.continuous
  rw [ContMDiffMap.forgetManifoldWeakWhitney_const] at h
  exact pathComponent_const_subset_contractibleLoops x h

end TauCeti

end

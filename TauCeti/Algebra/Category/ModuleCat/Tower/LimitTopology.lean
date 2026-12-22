/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
public import TauCeti.Algebra.Category.ModuleCat.Tower.Basic
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict

/-!
# The limit of a tower with topological stages

The compatible families inherit the subspace topology of the product of the given stages.
`ModuleTower.limWithTopology` presents the same algebraic submodule as `ModuleTower.lim`
on a carrier that uses the given stage topologies. Evaluation is continuous, and continuity
into the limit is coordinatewise. A compatible family of continuous linear maps lifts
uniquely to the limit. Continuous transitions between Hausdorff stages make the limit
closed in the product, and compact stages then make the limit compact.
-/

public section

noncomputable section

namespace TauCeti.ModuleTower

open CategoryTheory Opposite

universe v u

variable {R : Type u} [Ring R] (F : ModuleTower.{v} R)

/-- The compatible families, used with the product-subspace topology when stages have
topologies. The distinct submodule name lets this topology coexist with the discrete-stage
limit topology on `F.lim`. -/
def limWithTopology : Submodule R F.Product := F.lim

/-- The product-subspace limit uses the same algebraic submodule as the algebraic limit. -/
theorem limWithTopology_def : F.limWithTopology = F.lim :=
  (rfl)

/-- Membership in the product-subspace limit is compatibility with each transition. -/
@[simp]
theorem mem_limWithTopology {x : F.Product} :
    x ∈ F.limWithTopology ↔ ∀ n, F.transition n (x (n + 1)) = x n := by
  rw [limWithTopology_def, mem_lim]

/-- The coordinates of a point in the product-subspace limit satisfy the transition equations. -/
@[simp]
theorem transition_val_limWithTopology_succ (x : F.limWithTopology) (n : ℕ) :
    F.transition n (x.val (n + 1)) = x.val n :=
  F.mem_limWithTopology.mp x.property n

/-- A compatible family gives a point of the product-subspace limit. -/
def limWithTopologyOfFamily (x : F.Product)
    (hx : ∀ n, F.transition n (x (n + 1)) = x n) : F.limWithTopology :=
  ⟨x, F.mem_limWithTopology.mpr hx⟩

/-- The underlying family of a point constructed from a compatible family. -/
@[simp]
theorem val_limWithTopologyOfFamily (x : F.Product)
    (hx : ∀ n, F.transition n (x (n + 1)) = x n) :
    (F.limWithTopologyOfFamily x hx).val = x :=
  (rfl)

variable [∀ n, TopologicalSpace (F.obj (op n))]

/-- The level projection from the product-subspace limit as a continuous linear map. -/
def limWithTopologyπ (n : ℕ) : F.limWithTopology →L[R] F.obj (op n) :=
  (ContinuousLinearMap.proj n).comp F.limWithTopology.subtypeL

/-- The continuous linear projection evaluates the corresponding coordinate. -/
@[simp]
theorem limWithTopologyπ_apply (n : ℕ) (x : F.limWithTopology) :
    F.limWithTopologyπ n x = x.val n := by
  simp [limWithTopologyπ]

/-- The transition sends the projection at level `n + 1` to the projection at level `n`. -/
-- Apply compatibility before a constructor or lift simplifies the successor projection.
@[simp↓]
theorem transition_limWithTopologyπ_succ (x : F.limWithTopology) (n : ℕ) :
    F.transition n (F.limWithTopologyπ (n + 1) x) = F.limWithTopologyπ n x := by
  simpa only [limWithTopologyπ_apply] using F.transition_val_limWithTopology_succ x n

/-- The underlying linear maps of the projections commute with the transitions. -/
@[simp]
theorem transition_comp_limWithTopologyπ (n : ℕ) :
    F.transition n ∘ₗ (F.limWithTopologyπ (n + 1)).toLinearMap =
      (F.limWithTopologyπ n).toLinearMap :=
  LinearMap.ext fun x ↦ F.transition_limWithTopologyπ_succ x n

/-- The family constructor has the prescribed coordinates. -/
theorem limWithTopologyπ_limWithTopologyOfFamily (x : F.Product)
    (hx : ∀ n, F.transition n (x (n + 1)) = x n) (n : ℕ) :
    F.limWithTopologyπ n (F.limWithTopologyOfFamily x hx) = x n := by
  simp only [limWithTopologyπ_apply, val_limWithTopologyOfFamily]

/-- A map into the product-subspace limit is continuous exactly when its coordinates are. -/
theorem continuous_limWithTopology_iff {X : Type*} [TopologicalSpace X]
    {f : X → F.limWithTopology} :
    Continuous f ↔ ∀ n, Continuous (fun x ↦ F.limWithTopologyπ n (f x)) := by
  rw [continuous_induced_rng, continuous_pi_iff]
  simp only [Function.comp_apply, limWithTopologyπ_apply]

/-- Two points in the product-subspace limit agree when their projections agree. -/
@[ext]
theorem limWithTopology_ext {x y : F.limWithTopology}
    (h : ∀ n, F.limWithTopologyπ n x = F.limWithTopologyπ n y) : x = y :=
  Subtype.ext (funext fun n ↦ by simpa only [limWithTopologyπ_apply] using h n)

section Lift

variable {E : Type*} [AddCommMonoid E] [Module R E] [TopologicalSpace E]

/-- Two continuous linear maps into the limit agree when their composites with every
level projection agree. -/
@[ext]
theorem limWithTopology_hom_ext {f g : E →L[R] F.limWithTopology}
    (h : ∀ n, (F.limWithTopologyπ n).comp f = (F.limWithTopologyπ n).comp g) : f = g :=
  ContinuousLinearMap.ext fun x ↦ F.limWithTopology_ext fun n ↦ DFunLike.congr_fun (h n) x

/-- A compatible family of continuous linear maps factors through the product-subspace limit. -/
def limWithTopologyLift (f : ∀ n, E →L[R] F.obj (op n))
    (hf : ∀ n, F.transition n ∘ₗ (f (n + 1)).toLinearMap = (f n).toLinearMap) :
    E →L[R] F.limWithTopology :=
  (ContinuousLinearMap.pi f).codRestrict F.limWithTopology fun x ↦
    F.mem_limWithTopology.mpr fun n ↦ LinearMap.congr_fun (hf n) x

/-- Each coordinate of a lifted value is the corresponding component map evaluated there. -/
@[simp]
theorem val_limWithTopologyLift_apply (f : ∀ n, E →L[R] F.obj (op n))
    (hf : ∀ n, F.transition n ∘ₗ (f (n + 1)).toLinearMap = (f n).toLinearMap)
    (n : ℕ) (x : E) :
    (F.limWithTopologyLift f hf x).val n = f n x := by
  simp [limWithTopologyLift]

/-- Evaluating a level projection after lifting recovers the corresponding component. -/
theorem limWithTopologyπ_limWithTopologyLift_apply (f : ∀ n, E →L[R] F.obj (op n))
    (hf : ∀ n, F.transition n ∘ₗ (f (n + 1)).toLinearMap = (f n).toLinearMap)
    (n : ℕ) (x : E) :
    F.limWithTopologyπ n (F.limWithTopologyLift f hf x) = f n x := by
  simp only [limWithTopologyπ_apply, val_limWithTopologyLift_apply]

/-- Composing a lift with a level projection recovers the corresponding component map. -/
@[simp]
theorem limWithTopologyπ_comp_limWithTopologyLift (f : ∀ n, E →L[R] F.obj (op n))
    (hf : ∀ n, F.transition n ∘ₗ (f (n + 1)).toLinearMap = (f n).toLinearMap)
    (n : ℕ) :
    (F.limWithTopologyπ n).comp (F.limWithTopologyLift f hf) = f n :=
  ContinuousLinearMap.ext fun x ↦ F.limWithTopologyπ_limWithTopologyLift_apply f hf n x

/-- A continuous linear map with the prescribed projections is the lift of those maps. -/
theorem limWithTopologyLift_unique (f : ∀ n, E →L[R] F.obj (op n))
    (hf : ∀ n, F.transition n ∘ₗ (f (n + 1)).toLinearMap = (f n).toLinearMap)
    {g : E →L[R] F.limWithTopology} (hg : ∀ n, (F.limWithTopologyπ n).comp g = f n) :
    g = F.limWithTopologyLift f hf :=
  F.limWithTopology_hom_ext fun n ↦
    (hg n).trans (F.limWithTopologyπ_comp_limWithTopologyLift f hf n).symm

end Lift

variable [∀ n, T2Space (F.obj (op n))]

/-- For Hausdorff stages and continuous transitions, the compatible families form a closed subset
of the product. -/
theorem isClosed_limWithTopology (hF : ∀ n, Continuous (F.transition n)) :
    IsClosed (F.limWithTopology : Set F.Product) := by
  convert isClosed_iInter (fun n ↦ isClosed_eq ((hF n).comp (continuous_apply (n + 1)))
    (continuous_apply n)) using 1
  ext x
  simp only [SetLike.mem_coe, mem_limWithTopology, Set.mem_iInter, Set.mem_ofPred_eq,
    Function.comp_apply]

/-- For compact Hausdorff stages and continuous transitions, the product-subspace limit is
compact. -/
theorem compactSpace_limWithTopology [∀ n, CompactSpace (F.obj (op n))]
    (hF : ∀ n, Continuous (F.transition n)) : CompactSpace F.limWithTopology := by
  apply (isCompact_iff_compactSpace (s := (F.limWithTopology : Set F.Product))).mp
  exact (F.isClosed_limWithTopology hF).isCompact

end TauCeti.ModuleTower

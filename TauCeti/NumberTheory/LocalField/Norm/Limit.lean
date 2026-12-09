/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Tower.LimitTopology
public import TauCeti.NumberTheory.LocalField.Norm.PrincipalUnits

/-!
# Norm-compatible families of principal units

For a sequence of local fields of residue characteristic `p` with compatible valuations
along the successive inclusions, the principal-unit norms give a tower of `ℤ_[p]`-modules.
Its inverse limit is the compact Hausdorff module of norm-compatible families, with the
subspace topology from the product of the principal-unit groups. The projections and the
construction of families use the actual field norms at every step.

This module is the integral input to coefficient extension and to the construction of
Coleman power series for norm-compatible principal units.

## References

* A. A. Burungale, S. Kobayashi and K. Ota, *Rubin's conjecture on local units in the
  anticyclotomic tower at inert primes*, Annals of Mathematics 194 (2021), §2.
-/

public section

noncomputable section

open CategoryTheory Opposite ValuativeRel IsLocalRing IsNonarchimedeanLocalField

namespace TauCeti

variable (K : ℕ → Type*) [∀ n, Field (K n)] [∀ n, ValuativeRel (K n)]
  [∀ n, TopologicalSpace (K n)] [∀ n, IsNonarchimedeanLocalField (K n)]
  [∀ n, Algebra (K n) (K (n + 1))] [∀ n, ValuativeExtension (K n) (K (n + 1))]
  (p : ℕ) [Fact p.Prime] [∀ n, CharP 𝓀[K n] p]

/-- The `ℤ_[p]`-module tower of principal units with the underlying linear maps of the field
norms as transitions. -/
abbrev principalUnitNormTower : ModuleTower ℤ_[p] :=
  Functor.ofOpSequence (X := fun n ↦ ModuleCat.of ℤ_[p] (Additive (unitFiltration (K n) 1)))
    fun n ↦ ModuleCat.ofHom (principalUnitNormLinear (K n) (K (n + 1)) p).toLinearMap

/-- The consecutive maps of the tower are the field norms on principal units. -/
@[simp]
theorem principalUnitNormTower_transition (n : ℕ) :
    (principalUnitNormTower K p).transition n =
      (principalUnitNormLinear (K n) (K (n + 1)) p).toLinearMap := by
  rw [ModuleTower.transition_def, Functor.ofOpSequence_map_homOfLE_succ]
  exact ModuleCat.hom_ofHom _

/-- Each bundled stage carries the topology of its principal-unit subgroup. This is the stage
topology from which `principalUnitNormLimit` gets its topology; it is not a global instance, so
install it as a local instance to apply the `ModuleTower.limWithTopology` API to the norm
tower. -/
@[expose, instance_reducible]
def principalUnitNormTowerStageTopology :
    ∀ n, TopologicalSpace ((principalUnitNormTower K p).obj (op n)) :=
  fun n ↦ inferInstanceAs (TopologicalSpace (Additive (unitFiltration (K n) 1)))

attribute [local instance] principalUnitNormTowerStageTopology

local instance : ∀ n, T2Space ((principalUnitNormTower K p).obj (op n)) :=
  fun n ↦ inferInstanceAs (T2Space (Additive (unitFiltration (K n) 1)))

local instance : ∀ n, CompactSpace ((principalUnitNormTower K p).obj (op n)) :=
  fun n ↦ inferInstanceAs (CompactSpace (Additive (unitFiltration (K n) 1)))

local instance : ∀ n, IsTopologicalAddGroup ((principalUnitNormTower K p).obj (op n)) :=
  fun n ↦ inferInstanceAs (IsTopologicalAddGroup (Additive (unitFiltration (K n) 1)))

local instance : ∀ n, ContinuousSMul ℤ_[p] ((principalUnitNormTower K p).obj (op n)) :=
  fun n ↦ inferInstanceAs (ContinuousSMul ℤ_[p] (Additive (unitFiltration (K n) 1)))

private theorem continuous_principalUnitNormTower_transition (n : ℕ) :
    Continuous ((principalUnitNormTower K p).transition n) := by
  rw [principalUnitNormTower_transition]
  exact (principalUnitNormLinear (K n) (K (n + 1)) p).continuous

/-- The submodule of norm-compatible principal-unit families in the product of the levels.
Its topology is induced from the product of the native topologies at each level. -/
abbrev principalUnitNormLimit : Submodule ℤ_[p] (∀ n, Additive (unitFiltration (K n) 1)) :=
  (principalUnitNormTower K p).limWithTopology

/-- The arithmetic limit uses the same algebraic submodule as the underlying module tower. -/
theorem principalUnitNormLimit_def :
    principalUnitNormLimit K p = (principalUnitNormTower K p).lim :=
  (principalUnitNormTower K p).limWithTopology_def

/-- A family belongs to the norm limit exactly when each consecutive field norm gives the
preceding coordinate. -/
@[simp]
theorem mem_principalUnitNormLimit {u : ∀ n, Additive (unitFiltration (K n) 1)} :
    u ∈ principalUnitNormLimit K p ↔
      ∀ n, principalUnitNormLinear (K n) (K (n + 1)) p (u (n + 1)) = u n := by
  -- The product uses bundled `ModuleCat` stages. In the final type match, `using!`
  -- lets `Functor.ofOpSequence` unfold to the native principal-unit modules.
  simpa only [principalUnitNormTower_transition, ContinuousLinearMap.coe_coe] using!
    (principalUnitNormTower K p).mem_limWithTopology (x := u)

/-- The compatible families form a closed subset of the product of principal-unit groups. -/
theorem isClosed_principalUnitNormLimit :
    IsClosed (principalUnitNormLimit K p : Set (∀ n, Additive (unitFiltration (K n) 1))) :=
  (principalUnitNormTower K p).isClosed_limWithTopology
    (continuous_principalUnitNormTower_transition K p)

/-- The principal-unit norm limit is compact in its product-subspace topology. -/
instance instCompactSpacePrincipalUnitNormLimit : CompactSpace (principalUnitNormLimit K p) :=
  (principalUnitNormTower K p).compactSpace_limWithTopology
    (continuous_principalUnitNormTower_transition K p)

/-- The principal-unit norm limit is a topological group. -/
instance instIsTopologicalAddGroupPrincipalUnitNormLimit :
    IsTopologicalAddGroup (principalUnitNormLimit K p) :=
  inferInstance

/-- Addition on the principal-unit norm limit is continuous. Instance search does not reach this
from `instIsTopologicalAddGroupPrincipalUnitNormLimit` through the submodule's additive monoid
structure, so it is recorded separately. -/
instance instContinuousAddPrincipalUnitNormLimit : ContinuousAdd (principalUnitNormLimit K p) :=
  (instIsTopologicalAddGroupPrincipalUnitNormLimit K p).toContinuousAdd

/-- The `ℤ_[p]`-action on the principal-unit norm limit is continuous. -/
instance instContinuousSMulPrincipalUnitNormLimit :
    ContinuousSMul ℤ_[p] (principalUnitNormLimit K p) :=
  inferInstance

namespace PrincipalUnitNormLimit

/-- Evaluation at level `n` as a continuous linear map. -/
def proj (n : ℕ) : principalUnitNormLimit K p →L[ℤ_[p]] Additive (unitFiltration (K n) 1) :=
  (principalUnitNormTower K p).limWithTopologyπ n

/-- The level projection returns the corresponding coordinate. -/
@[simp]
theorem proj_apply (n : ℕ) (u : principalUnitNormLimit K p) :
    proj K p n u = u.val n :=
  (principalUnitNormTower K p).limWithTopologyπ_apply n u

/-- The level projection is the projection of the underlying limit of the norm tower. -/
theorem proj_eq_limWithTopologyπ (n : ℕ) :
    proj K p n = (principalUnitNormTower K p).limWithTopologyπ n :=
  (rfl)

/-- A map into the norm limit is continuous exactly when each of its level projections is
continuous. -/
theorem continuous_iff {X : Type*} [TopologicalSpace X] {f : X → principalUnitNormLimit K p} :
    Continuous f ↔ ∀ n, Continuous (fun x ↦ proj K p n (f x)) :=
  (principalUnitNormTower K p).continuous_limWithTopology_iff

/-- The norm of the coordinate at level `n + 1` is the coordinate at level `n`. -/
-- Allow the rule after projection simplification and before self-norm simplification.
@[simp, simp↓]
theorem principalUnitNormLinear_val_succ (n : ℕ) (u : principalUnitNormLimit K p) :
    principalUnitNormLinear (K n) (K (n + 1)) p (u.val (n + 1)) = u.val n := by
  -- As in `mem_principalUnitNormLimit`, the final type match identifies the bundled
  -- stage with the native principal-unit module at that level.
  simpa only [principalUnitNormTower_transition, ContinuousLinearMap.coe_coe] using!
    (principalUnitNormTower K p).transition_val_limWithTopology_succ u n

/-- The norm of the projection to level `n + 1` is the projection to level `n`. -/
-- Apply compatibility before the self norm becomes the identity or a projection is evaluated.
@[simp↓]
theorem principalUnitNormLinear_proj_succ (n : ℕ) (u : principalUnitNormLimit K p) :
    principalUnitNormLinear (K n) (K (n + 1)) p (proj K p (n + 1) u) = proj K p n u := by
  simpa only [proj_apply] using principalUnitNormLinear_val_succ K p n u

/-- Two norm-compatible families are equal when all their coordinates agree. -/
@[ext]
theorem ext {u v : principalUnitNormLimit K p} (h : ∀ n, proj K p n u = proj K p n v) :
    u = v :=
  (principalUnitNormTower K p).limWithTopology_ext h

/-- A family satisfying the norm equations gives a point of the inverse limit. -/
def ofFamily (u : ∀ n, Additive (unitFiltration (K n) 1))
    (hu : ∀ n, principalUnitNormLinear (K n) (K (n + 1)) p (u (n + 1)) = u n) :
    principalUnitNormLimit K p :=
  ⟨u, (mem_principalUnitNormLimit K p).mpr hu⟩

/-- The underlying family of a point constructed from norm-compatible coordinates. -/
@[simp]
theorem val_ofFamily (u : ∀ n, Additive (unitFiltration (K n) 1))
    (hu : ∀ n, principalUnitNormLinear (K n) (K (n + 1)) p (u (n + 1)) = u n) :
    (ofFamily K p u hu).val = u :=
  (rfl)

/-- Forming a point from its coordinates preserves each coordinate. -/
theorem proj_ofFamily (u : ∀ n, Additive (unitFiltration (K n) 1))
    (hu : ∀ n, principalUnitNormLinear (K n) (K (n + 1)) p (u (n + 1)) = u n) (n : ℕ) :
    proj K p n (ofFamily K p u hu) = u n := by
  simp only [proj_apply, val_ofFamily]

variable {E : Type*} [AddCommMonoid E] [Module ℤ_[p] E] [TopologicalSpace E]

/-- Two continuous linear maps into the norm limit agree when their composites with all
the projections agree. -/
@[ext]
theorem hom_ext {g h : E →L[ℤ_[p]] principalUnitNormLimit K p}
    (H : ∀ n, (proj K p n).comp g = (proj K p n).comp h) : g = h :=
  (principalUnitNormTower K p).limWithTopology_hom_ext H

/-- A compatible family of continuous linear maps to the levels lifts to a continuous
linear map to the norm limit. -/
def lift (f : ∀ n, E →L[ℤ_[p]] Additive (unitFiltration (K n) 1))
    (hf : ∀ n, (principalUnitNormLinear (K n) (K (n + 1)) p).comp (f (n + 1)) = f n) :
    E →L[ℤ_[p]] principalUnitNormLimit K p :=
  (principalUnitNormTower K p).limWithTopologyLift f fun n ↦ by
    rw [principalUnitNormTower_transition]
    -- The generic lift asks for compatibility of the underlying linear maps. The final type
    -- match unfolds the bundled stages to the principal-unit modules used in `hf`.
    simpa only [ContinuousLinearMap.toLinearMap_comp] using!
      congrArg ContinuousLinearMap.toLinearMap (hf n)

/-- Each coordinate of a lifted value is the corresponding component map evaluated there. -/
@[simp]
theorem val_lift_apply (f : ∀ n, E →L[ℤ_[p]] Additive (unitFiltration (K n) 1))
    (hf : ∀ n, (principalUnitNormLinear (K n) (K (n + 1)) p).comp (f (n + 1)) = f n)
    (n : ℕ) (x : E) :
    (lift K p f hf x).val n = f n x :=
  (principalUnitNormTower K p).val_limWithTopologyLift_apply f _ n x

/-- Evaluating a level projection after lifting recovers the corresponding component. -/
theorem proj_lift_apply (f : ∀ n, E →L[ℤ_[p]] Additive (unitFiltration (K n) 1))
    (hf : ∀ n, (principalUnitNormLinear (K n) (K (n + 1)) p).comp (f (n + 1)) = f n)
    (n : ℕ) (x : E) :
    proj K p n (lift K p f hf x) = f n x := by
  simp only [proj_apply, val_lift_apply]

/-- Projecting the lifted map recovers the prescribed map to that level. -/
@[simp]
theorem proj_lift (f : ∀ n, E →L[ℤ_[p]] Additive (unitFiltration (K n) 1))
    (hf : ∀ n, (principalUnitNormLinear (K n) (K (n + 1)) p).comp (f (n + 1)) = f n)
    (n : ℕ) :
    (proj K p n).comp (lift K p f hf) = f n :=
  (principalUnitNormTower K p).limWithTopologyπ_comp_limWithTopologyLift f _ n

/-- A continuous linear map with the prescribed projections is the norm-limit lift. -/
theorem lift_unique (f : ∀ n, E →L[ℤ_[p]] Additive (unitFiltration (K n) 1))
    (hf : ∀ n, (principalUnitNormLinear (K n) (K (n + 1)) p).comp (f (n + 1)) = f n)
    {g : E →L[ℤ_[p]] principalUnitNormLimit K p} (hg : ∀ n, (proj K p n).comp g = f n) :
    g = lift K p f hf :=
  (principalUnitNormTower K p).limWithTopologyLift_unique f _ hg

end PrincipalUnitNormLimit
end TauCeti

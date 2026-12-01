/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Tower.Basic
public import TauCeti.NumberTheory.LocalField.Norm.PrincipalUnits
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict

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

open CategoryTheory ValuativeRel IsLocalRing IsNonarchimedeanLocalField

namespace TauCeti

variable (K : ℕ → Type*) [∀ n, Field (K n)] [∀ n, ValuativeRel (K n)]
  [∀ n, TopologicalSpace (K n)] [∀ n, IsNonarchimedeanLocalField (K n)]
  [∀ n, Algebra (K n) (K (n + 1))] [∀ n, ValuativeExtension (K n) (K (n + 1))]
  (p : ℕ) [Fact p.Prime] [∀ n, CharP 𝓀[K n] p]

/-- The tower of principal units with its continuous linear norms as transitions. -/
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

/-- The submodule of norm-compatible principal-unit families in the product of the levels.
Its topology is induced from the product of the native topologies at each level. -/
def principalUnitNormLimit : Submodule ℤ_[p] (∀ n, Additive (unitFiltration (K n) 1)) :=
  (principalUnitNormTower K p).lim

/-- The arithmetic limit uses the same algebraic submodule as the underlying module tower. -/
theorem principalUnitNormLimit_eq_lim :
    principalUnitNormLimit K p = (principalUnitNormTower K p).lim :=
  (rfl)

/-- A family belongs to the norm limit exactly when each consecutive field norm gives the
preceding coordinate. -/
@[simp]
theorem mem_principalUnitNormLimit {u : ∀ n, Additive (unitFiltration (K n) 1)} :
    u ∈ principalUnitNormLimit K p ↔
      ∀ n, principalUnitNormLinear (K n) (K (n + 1)) p (u (n + 1)) = u n := by
  rw [principalUnitNormLimit_eq_lim]
  refine ((principalUnitNormTower K p).mem_lim (x := u)).trans ?_
  simp only [principalUnitNormTower_transition]
  rfl

/-- The compatible families form a closed subset of the product of principal-unit groups. -/
theorem isClosed_principalUnitNormLimit :
    IsClosed (principalUnitNormLimit K p : Set (∀ n, Additive (unitFiltration (K n) 1))) := by
  convert isClosed_iInter (fun n ↦ isClosed_eq
    ((principalUnitNormLinear (K n) (K (n + 1)) p).continuous.comp (continuous_apply (n + 1)))
    (continuous_apply n)) using 1
  ext u
  simp only [SetLike.mem_coe, mem_principalUnitNormLimit, Set.mem_iInter, Set.mem_ofPred_eq,
    Function.comp_apply]

/-- The principal-unit norm limit is compact in its product-subspace topology. -/
instance instCompactSpacePrincipalUnitNormLimit : CompactSpace (principalUnitNormLimit K p) :=
  isCompact_iff_compactSpace.mp (isClosed_principalUnitNormLimit K p).isCompact

namespace PrincipalUnitNormLimit

/-- Evaluation at level `n` as a continuous linear map. -/
def proj (n : ℕ) : principalUnitNormLimit K p →L[ℤ_[p]] Additive (unitFiltration (K n) 1) :=
  (ContinuousLinearMap.proj n).comp (principalUnitNormLimit K p).subtypeL

/-- The level projection returns the corresponding coordinate. -/
-- Keep the bundled projection visible to the norm, scalar and family simp lemmas.
theorem proj_apply (n : ℕ) (u : principalUnitNormLimit K p) :
    proj K p n u = u.val n := by
  simp [proj]

/-- A map into the norm limit is continuous exactly when each of its level projections is
continuous. -/
theorem continuous_iff {X : Type*} [TopologicalSpace X] {f : X → principalUnitNormLimit K p} :
    Continuous f ↔ ∀ n, Continuous (fun x ↦ proj K p n (f x)) := by
  rw [continuous_induced_rng, continuous_pi_iff]
  simp only [Function.comp_apply, proj_apply]

/-- The norm of the projection to level `n+1` is the projection to level `n`. -/
@[simp]
theorem norm_proj_succ (n : ℕ) (u : principalUnitNormLimit K p) :
    principalUnitNormLinear (K n) (K (n + 1)) p (proj K p (n + 1) u) = proj K p n u := by
  simpa only [proj_apply] using (mem_principalUnitNormLimit K p).mp u.property n

/-- Two norm-compatible families are equal when all their coordinates agree. -/
@[ext]
theorem ext {u v : principalUnitNormLimit K p} (h : ∀ n, proj K p n u = proj K p n v) :
    u = v :=
  Subtype.ext (funext fun n ↦ by simpa only [proj_apply] using h n)

/-- A family satisfying the norm equations gives a point of the inverse limit. -/
def ofFamily (u : ∀ n, Additive (unitFiltration (K n) 1))
    (hu : ∀ n, principalUnitNormLinear (K n) (K (n + 1)) p (u (n + 1)) = u n) :
    principalUnitNormLimit K p :=
  ⟨u, (mem_principalUnitNormLimit K p).mpr hu⟩

/-- Forming a point from its coordinates preserves each coordinate. -/
@[simp]
theorem proj_ofFamily (u : ∀ n, Additive (unitFiltration (K n) 1))
    (hu : ∀ n, principalUnitNormLinear (K n) (K (n + 1)) p (u (n + 1)) = u n) (n : ℕ) :
    proj K p n (ofFamily K p u hu) = u n := by
  simp [proj_apply, ofFamily]

/-- A compatible family of continuous linear maps to the levels lifts to a continuous
linear map to the norm limit. -/
def lift {E : Type*} [AddCommMonoid E] [Module ℤ_[p] E] [TopologicalSpace E]
    (f : ∀ n, E →L[ℤ_[p]] Additive (unitFiltration (K n) 1))
    (hf : ∀ n, (principalUnitNormLinear (K n) (K (n + 1)) p).comp (f (n + 1)) = f n) :
    E →L[ℤ_[p]] principalUnitNormLimit K p :=
  (ContinuousLinearMap.pi f).codRestrict (principalUnitNormLimit K p) fun x ↦
    (mem_principalUnitNormLimit K p).mpr fun n ↦ by
      simpa only [ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply] using
        DFunLike.congr_fun (hf n) x

/-- Projecting the lifted map recovers the prescribed map to that level. -/
@[simp]
theorem proj_lift {E : Type*} [AddCommMonoid E] [Module ℤ_[p] E] [TopologicalSpace E]
    (f : ∀ n, E →L[ℤ_[p]] Additive (unitFiltration (K n) 1))
    (hf : ∀ n, (principalUnitNormLinear (K n) (K (n + 1)) p).comp (f (n + 1)) = f n)
    (n : ℕ) :
    (proj K p n).comp (lift K p f hf) = f n := by
  apply ContinuousLinearMap.ext
  intro x
  simp [proj_apply, lift]

end PrincipalUnitNormLimit
end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.PowerRayTower.Limit
import TauCeti.Topology.Algebra.ContinuousMulEquiv

/-!
# Towers over a trivial base ray class group

For nonzero `p` prime to the base, `rayTowerUnitQuotientEquiv` identifies the Galois group
with the local units modulo the closure of the diagonal congruence units when the base ray
class group is trivial. If the diagonal image is trivial too, `rayTowerUnitEquiv` identifies
the Galois group with the local units themselves.
-/

public noncomputable section

open NumberField TauCeti.GlobalNumberFields

namespace TauCeti.ClassFieldTheory

variable {K : Type} [Field K] [NumberField K] (p : ℕ) [NeZero p] {𝔣 : Modulus K}
variable (hc : IsCoprime 𝔣.finitePart (Ideal.span {(p : 𝓞 K)}))

/-- Every tower automorphism lifts to local units when the base ray group is trivial. -/
theorem rayTowerUnitArtin_surjective (h : Subsingleton (RayClassGroup 𝔣)) :
    Function.Surjective (rayTowerUnitArtin p hc) := by
  have := (rayClassArtinEquiv 𝔣).surjective.subsingleton
  intro σ
  obtain ⟨x, rfl⟩ :=
    (mulExact_rayTowerUnitInclusion_restrictNormalHom p hc σ).mp (Subsingleton.elim _ _)
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective x
  exact ⟨u, (rayTowerUnitInclusion_mk p hc u).symm⟩

/-- Trivial diagonal image of the congruence units implies injectivity. -/
theorem rayTowerUnitArtin_injective
    (hu : (unitsCongruenceSubgroup 𝔣).map (LocalUnitsAt.diagonal K p) = ⊥) :
    Function.Injective (rayTowerUnitArtin p hc) := by
  rw [← MonoidHom.ker_eq_bot_iff, ker_rayTowerUnitArtin, hu]
  exact IsClosed.subgroup_topologicalClosure_eq (by simp)

variable (h : Subsingleton (RayClassGroup 𝔣))
  (hu : (unitsCongruenceSubgroup 𝔣).map (LocalUnitsAt.diagonal K p) = ⊥)

/-- Over a trivial base ray class group the unit inclusion is a topological isomorphism. -/
def rayTowerUnitQuotientEquiv :
    LocalUnitsAt K p ⧸
      ((unitsCongruenceSubgroup 𝔣).map (LocalUnitsAt.diagonal K p)).topologicalClosure ≃ₜ*
      Gal(rayTowerField p 𝔣/K) :=
  have : T2Space Gal(rayTowerField p 𝔣/K) := krullTopology_t2
  ContinuousMulEquiv.ofBijectiveOfCompact (rayTowerUnitInclusion p hc)
    (continuous_rayTowerUnitInclusion p hc) ⟨rayTowerUnitInclusion_injective p hc, by
      apply Function.Surjective.of_comp (g := QuotientGroup.mk)
      simpa only [Function.comp_def, rayTowerUnitInclusion_mk] using
        rayTowerUnitArtin_surjective p hc h⟩

@[simp] theorem rayTowerUnitQuotientEquiv_apply
    (x : LocalUnitsAt K p ⧸
      ((unitsCongruenceSubgroup 𝔣).map (LocalUnitsAt.diagonal K p)).topologicalClosure) :
    rayTowerUnitQuotientEquiv p hc h x = rayTowerUnitInclusion p hc x := by
  have : T2Space Gal(rayTowerField p 𝔣/K) := krullTopology_t2
  unfold rayTowerUnitQuotientEquiv
  exact congrFun (ContinuousMulEquiv.coe_ofBijectiveOfCompact (rayTowerUnitInclusion p hc)
    (continuous_rayTowerUnitInclusion p hc) _) x

@[simp] theorem rayTowerUnitQuotientEquiv_symm_rayTowerUnitInclusion
    (x : LocalUnitsAt K p ⧸
      ((unitsCongruenceSubgroup 𝔣).map (LocalUnitsAt.diagonal K p)).topologicalClosure) :
    (rayTowerUnitQuotientEquiv p hc h).symm (rayTowerUnitInclusion p hc x) = x := by
  rw [ContinuousMulEquiv.symm_apply_eq, rayTowerUnitQuotientEquiv_apply]

@[simp] theorem rayTowerUnitQuotientEquiv_symm_rayTowerUnitArtin (u : LocalUnitsAt K p) :
    (rayTowerUnitQuotientEquiv p hc h).symm (rayTowerUnitArtin p hc u) = ↑u := by
  rw [← rayTowerUnitInclusion_mk, rayTowerUnitQuotientEquiv_symm_rayTowerUnitInclusion]

@[simp] theorem rayTowerUnitInclusion_rayTowerUnitQuotientEquiv_symm
    (σ : Gal(rayTowerField p 𝔣/K)) :
    rayTowerUnitInclusion p hc ((rayTowerUnitQuotientEquiv p hc h).symm σ) = σ := by
  rw [← rayTowerUnitQuotientEquiv_apply p hc h, ContinuousMulEquiv.apply_symm_apply]

/-- With trivial base classes and diagonal image, the local units give the Galois group. -/
def rayTowerUnitEquiv : LocalUnitsAt K p ≃ₜ* Gal(rayTowerField p 𝔣/K) :=
  have : T2Space Gal(rayTowerField p 𝔣/K) := krullTopology_t2
  ContinuousMulEquiv.ofBijectiveOfCompact (rayTowerUnitArtin p hc)
    (continuous_rayTowerUnitArtin p hc)
    ⟨rayTowerUnitArtin_injective p hc hu, rayTowerUnitArtin_surjective p hc h⟩

@[simp] theorem rayTowerUnitEquiv_apply (u : LocalUnitsAt K p) :
    rayTowerUnitEquiv p hc h hu u = rayTowerUnitArtin p hc u := by
  have : T2Space Gal(rayTowerField p 𝔣/K) := krullTopology_t2
  unfold rayTowerUnitEquiv
  exact congrFun (ContinuousMulEquiv.coe_ofBijectiveOfCompact (rayTowerUnitArtin p hc)
    (continuous_rayTowerUnitArtin p hc) _) u

@[simp] theorem rayTowerUnitEquiv_symm_rayTowerUnitArtin (u : LocalUnitsAt K p) :
    (rayTowerUnitEquiv p hc h hu).symm (rayTowerUnitArtin p hc u) = u := by
  rw [ContinuousMulEquiv.symm_apply_eq, rayTowerUnitEquiv_apply]

@[simp] theorem rayTowerUnitArtin_rayTowerUnitEquiv_symm (σ : Gal(rayTowerField p 𝔣/K)) :
    rayTowerUnitArtin p hc ((rayTowerUnitEquiv p hc h hu).symm σ) = σ := by
  rw [← rayTowerUnitEquiv_apply p hc h hu, ContinuousMulEquiv.apply_symm_apply]

end TauCeti.ClassFieldTheory

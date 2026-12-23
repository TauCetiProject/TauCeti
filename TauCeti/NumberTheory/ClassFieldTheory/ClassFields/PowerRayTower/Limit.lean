/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.PowerRayTower.UnitKernel
public import TauCeti.NumberTheory.NumberField.Global.Ideles.LocalUnits.Reduction.Basic

/-!
# The unit sequence at infinite level

For nonzero `p` and a base modulus prime to `p`, the limit of the unit injections identifies
the Galois group over the base ray class field with the local units above `p`
modulo the closure of the diagonal congruence units. The finite projections
determine both this closure and the image of the map in the Krull topology.

See Milne, *Class Field Theory*, I, Appendix A, Proposition A.8, on exactness
of inverse limits of finite abelian groups.
-/

public noncomputable section

open IntermediateField NumberField TauCeti.GlobalNumberFields
open TauCeti.GlobalNumberFields.LocalUnitsAt
open scoped Topology

namespace TauCeti.ClassFieldTheory

section

variable {K : Type*} [Field K] [NumberField K] (p : ℕ) [NeZero p] (𝔣 : Modulus K)

/-- Reduce local units into the relative quotient at level `n`. -/
def rayTowerUnitReduction (n : ℕ) : LocalUnitsAt K p →* RayTowerUnitQuotient p 𝔣 n :=
  (QuotientGroup.mk' _).comp (reduction K p n)

@[simp] theorem rayTowerUnitReduction_apply (n : ℕ) (u : LocalUnitsAt K p) :
    rayTowerUnitReduction p 𝔣 n u = ↑(reduction K p n u) := by
  rw [rayTowerUnitReduction, MonoidHom.comp_apply, QuotientGroup.mk'_apply]

end

variable {K : Type} [Field K] [NumberField K] (p : ℕ) [NeZero p] {𝔣 : Modulus K}
  (hc : IsCoprime 𝔣.finitePart (Ideal.span {(p : 𝓞 K)}))

/-- The Artin image of the compatible principal classes of a local unit. -/
def rayTowerUnitArtin :
    LocalUnitsAt K p →* Gal(rayTowerField p 𝔣/K) :=
  (rayTowerArtinEquiv p 𝔣).toMonoidHom.comp <| (rayTowerUnitTowerHom p hc).limMap.comp <|
    (rayTowerUnitTower p 𝔣).lift (rayTowerUnitReduction p 𝔣) (fun n u ↦ by simp)

/-- The finite restrictions of the unit map are the Artin symbols of the reduced units. -/
@[simp] theorem restrictNormalHom_rayTowerUnitArtin (u : LocalUnitsAt K p) (n : ℕ) :
    (inclusion (rayClassField_le_rayTowerField p 𝔣 n)).restrictNormalHom
        (rayTowerUnitArtin p hc u) =
      rayClassArtinEquiv _ (rayTowerUnitMap p hc n (reduction K p n u)) := by
  simp [rayTowerUnitArtin, restrictNormalHom_rayTowerArtinEquiv]

/-- The map on local units is continuous in the Krull topology. -/
@[fun_prop] theorem continuous_rayTowerUnitArtin : Continuous (rayTowerUnitArtin p hc) := by
  apply continuous_of_tendsto_nhds_one
  rw [(hasBasis_nhds_one_ker_reduction K p).tendsto_iff
    (hasBasis_nhds_one_ker_restrictNormalHom_rayTowerField p 𝔣)]
  exact fun n _ ↦ ⟨n, trivial, fun u hu ↦ by simp [MonoidHom.mem_ker.mp hu]⟩

/-- The kernel of the unit construction is the closure of the diagonal congruence units. -/
theorem ker_rayTowerUnitArtin :
    (rayTowerUnitArtin p hc).ker =
      ((unitsCongruenceSubgroup 𝔣).map (diagonal K p)).topologicalClosure := by
  ext u
  rw [MonoidHom.mem_ker, mem_topologicalClosure_map_diagonal_iff]
  constructor
  · intro h n
    simpa only [h, map_one, MulEquiv.map_eq_one_iff, rayTowerUnitMap_eq_one_iff,
      QuotientGroup.eq_one_iff] using (restrictNormalHom_rayTowerUnitArtin p hc u n).symm
  · intro h
    apply algEquiv_ext_rayTowerField p 𝔣
    intro n
    simp [(QuotientGroup.eq_one_iff _).mpr (h n)]

/-- The left map of the infinite ray class sequence, on the quotient by the closure. -/
def rayTowerUnitInclusion :
    LocalUnitsAt K p ⧸ ((unitsCongruenceSubgroup 𝔣).map (diagonal K p)).topologicalClosure →*
      Gal(rayTowerField p 𝔣/K) :=
  QuotientGroup.lift _ (rayTowerUnitArtin p hc) (ker_rayTowerUnitArtin p hc).ge

@[simp] theorem rayTowerUnitInclusion_mk (u : LocalUnitsAt K p) :
    rayTowerUnitInclusion p hc u = rayTowerUnitArtin p hc u :=
  QuotientGroup.lift_mk _ _ _

/-- Quotienting by the closure of the congruence units makes the unit map injective. -/
theorem rayTowerUnitInclusion_injective : Function.Injective (rayTowerUnitInclusion p hc) := by
  rw [rayTowerUnitInclusion, QuotientGroup.injective_lift_iff, ker_rayTowerUnitArtin]

/-- The induced map from the quotient is continuous for the Krull topology. -/
@[fun_prop] theorem continuous_rayTowerUnitInclusion : Continuous (rayTowerUnitInclusion p hc) := by
  apply (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr
  simpa only [Function.comp_def, rayTowerUnitInclusion_mk] using
    continuous_rayTowerUnitArtin p hc

private theorem exists_restrictNormalHom_rayTowerUnitInclusion_eq_restrictNormalHom
    {σ : Gal(rayTowerField p 𝔣/K)}
    (h : (inclusion (rayClassField_le_rayTowerField_self p 𝔣)).restrictNormalHom σ = 1)
    (n : ℕ) :
    ∃ u, (inclusion (rayClassField_le_rayTowerField p 𝔣 n)).restrictNormalHom
      (rayTowerUnitInclusion p hc u) =
      (inclusion (rayClassField_le_rayTowerField p 𝔣 n)).restrictNormalHom σ := by
  obtain ⟨c, hc'⟩ := (rayClassArtinEquiv (rayTowerModulus p 𝔣 n)).surjective
    ((inclusion (rayClassField_le_rayTowerField p 𝔣 n)).restrictNormalHom σ)
  have hker : classMap (dvd_rayTowerModulus p 𝔣 n) c = 1 := by
    rw [← (rayClassArtinEquiv 𝔣).map_eq_one_iff,
      ← restrictNormalHom_eq_rayClassArtinEquiv_of_dvd (dvd_rayTowerModulus p 𝔣 n)
        (rayClassField_le_rayTowerField p 𝔣 n) hc'.symm]
    exact h
  obtain ⟨x, rfl⟩ := (mulExact_rayTowerUnitMap_classMap p hc n c).mp hker
  obtain ⟨v, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨u, rfl⟩ := reduction_surjective K p n v
  exact ⟨u, by rw [rayTowerUnitInclusion_mk, restrictNormalHom_rayTowerUnitArtin]; exact hc'⟩

/-- Exactness at the Galois group of the tower. Surjectivity of restriction to the
base ray class field follows separately from `AlgHom.restrictNormalHom_surjective`. -/
theorem mulExact_rayTowerUnitInclusion_restrictNormalHom :
    Function.MulExact (rayTowerUnitInclusion p hc)
      (inclusion (rayClassField_le_rayTowerField_self p 𝔣)).restrictNormalHom := by
  have : T2Space Gal(rayTowerField p 𝔣/K) := krullTopology_t2
  intro σ
  refine ⟨fun h ↦ ?_, ?_⟩
  · rw [← (isCompact_range (continuous_rayTowerUnitInclusion p hc)).isClosed.closure_eq,
      ← MonoidHom.coe_range, ← Subgroup.topologicalClosure_coe, SetLike.mem_coe,
      Subgroup.mem_topologicalClosure_iff_forall_mem_map_of_hasBasis_ker _
        (hasBasis_nhds_one_ker_restrictNormalHom_rayTowerField p 𝔣)]
    simp only [forall_const, MonoidHom.map_range, MonoidHom.mem_range, MonoidHom.comp_apply]
    exact exists_restrictNormalHom_rayTowerUnitInclusion_eq_restrictNormalHom p hc h
  · rintro ⟨x, rfl⟩
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective x
    rw [rayTowerUnitInclusion_mk, restrictNormalHom_eq_rayClassArtinEquiv_of_dvd
      (dvd_rayTowerModulus p 𝔣 0) (rayClassField_le_rayTowerField p 𝔣 0)
      (restrictNormalHom_rayTowerUnitArtin p hc u 0), MulEquiv.map_eq_one_iff]
    exact classMap_rayTowerUnitMap_eq_one p hc 0 _

@[simp] theorem restrictNormalHom_rayTowerUnitInclusion_eq_one
    (x : LocalUnitsAt K p ⧸ ((unitsCongruenceSubgroup 𝔣).map (diagonal K p)).topologicalClosure) :
    (inclusion (rayClassField_le_rayTowerField_self p 𝔣)).restrictNormalHom
      (rayTowerUnitInclusion p hc x) = 1 :=
  (mulExact_rayTowerUnitInclusion_restrictNormalHom p hc).apply_apply_eq_one x

@[simp] theorem restrictNormalHom_rayTowerUnitArtin_eq_one (u : LocalUnitsAt K p) :
    (inclusion (rayClassField_le_rayTowerField_self p 𝔣)).restrictNormalHom
      (rayTowerUnitArtin p hc u) = 1 := by
  rw [← rayTowerUnitInclusion_mk, restrictNormalHom_rayTowerUnitInclusion_eq_one]

end TauCeti.ClassFieldTheory

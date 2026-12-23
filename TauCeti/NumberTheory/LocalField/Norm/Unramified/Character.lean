/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.NumberTheory.LocalField.Norm.Character
public import TauCeti.NumberTheory.LocalField.Unramified.Restriction
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Determinant
/-! # Norm indices and character kernels for unramified local extensions

In degree two, valuation parity restricts to the norm sign, also after determinant pullback. -/
public section
namespace TauCeti
variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
  (L : Type*) [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
/-- For an unramified extension `L/K`, the norm group is the kernel of
`unramifiedCharacter K a` if `orderOf a = Module.finrank K L`. -/
theorem normGroup_eq_ker_unramifiedCharacter_of_orderOf_eq_finrank [IsUnramified K L]
    {G : Type*} [Group G] [TopologicalSpace G] (a : G) (ha : orderOf a = Module.finrank K L) :
    normGroup K L = (unramifiedCharacter K a : Kˣ →* G).ker := by
  have := finite_of_valuativeExtension K L
  ext x
  rw [mem_normGroup_iff_dvd_normalizedValuation, IsUnramified.inertiaDegree_eq_finrank,
    MonoidHom.mem_ker, MonoidHom.coe_ofClass, unramifiedCharacter_apply,
    ← orderOf_dvd_iff_zpow_eq_one, ha]
variable [IsUnramified K L]
/-- The norm index of an unramified extension equals its degree. -/
theorem index_normGroup_of_isUnramified : (normGroup K L).index = Module.finrank K L := by
  have := finite_of_valuativeExtension K L
  have h : normGroup K L =
      (AddSubgroup.zmultiples (inertiaDegree K L : ℤ)).toSubgroup.comap
        (normalizedValuation K) := by
    ext
    rw [mem_normGroup_iff_dvd_normalizedValuation, Subgroup.mem_comap,
      Multiplicative.mem_toSubgroup, Int.mem_zmultiples_iff]
  rw [h, Subgroup.index_comap_of_surjective _ normalizedValuation_surjective,
    AddSubgroup.index_toSubgroup, Int.index_zmultiples, Int.natAbs_natCast,
    IsUnramified.inertiaDegree_eq_finrank]
variable [Algebra.IsQuadraticExtension K L]
/-- The norm group of an unramified quadratic extension is the kernel of valuation parity. -/
theorem normGroup_eq_ker_unramifiedCharacter_neg_one_of_isUnramified_of_isQuadraticExtension :
    normGroup K L = (unramifiedCharacter K (-1 : ℤˣ) : Kˣ →* ℤˣ).ker :=
  normGroup_eq_ker_unramifiedCharacter_of_orderOf_eq_finrank K L _ (by
    simp [Algebra.IsQuadraticExtension.finrank_eq_two, ringChar.eq_zero])
open Matrix
/-- For an unramified quadratic extension of nonarchimedean local fields, valuation parity
upstairs restricts to the norm character downstairs. -/
theorem unramifiedCharacter_neg_one_algebraMap_eq_normCharacter_of_isUnramified
    (a : Kˣ) :
    unramifiedCharacter L (-1 : ℤˣ) (Units.map (algebraMap K L : K →* L) a) =
      normCharacter K L a := by
  rw [unramifiedCharacter_algebraMap, IsUnramified.ramificationIndex_eq_one, pow_one,
    unramifiedCharacter_apply, normCharacter_eq_neg_one_zpow_normalizedValuation]
variable (n : Type*) [Fintype n] [DecidableEq n] in
/-- For an unramified quadratic extension, restriction commutes with determinant pullback. -/
theorem unramifiedCharacter_neg_one_compDet_map_eq_normCharacter_det_of_isUnramified
    (g : GL n K) :
    (unramifiedCharacter L (-1 : ℤˣ)).compDet n (GeneralLinearGroup.map (algebraMap K L) g) =
      normCharacter K L (GeneralLinearGroup.det g) := by
  rw [ContinuousMonoidHom.compDet_apply, GeneralLinearGroup.map_det,
    unramifiedCharacter_neg_one_algebraMap_eq_normCharacter_of_isUnramified K L]
end TauCeti

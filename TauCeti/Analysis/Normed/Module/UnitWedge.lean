/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.ExteriorPower.Incidence
public import Mathlib.Analysis.Normed.Module.Normalize

/-!
# Unit representatives of the top exterior line

A norm on a realization of the exterior power fixes the length of the
representative. Either orientation gives the same incidence equations.
An endomorphism fixes an oriented representative exactly when it preserves
the subspace and has determinant one there. If both orientations are
allowed, the condition becomes absolute determinant one.

## References

* N. A. Shah, *Unipotent flows on homogeneous spaces*, Notations 1.13 and 2.17,
  and Theorem 2.23.
-/

public section

open Module

namespace Submodule

variable {V E : Type*} [AddCommGroup V] [Module ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {D : Submodule ℝ V} [FiniteDimensional ℝ D]
  {L : (⋀[ℝ]^(finrank ℝ D) V) →ₗ[ℝ] E}
  {p q : ⋀[ℝ]^(finrank ℝ D) V}

/-- A choice of orientation of the top exterior line, with length measured by `L`. -/
def IsUnitTopWedge (D : Submodule ℝ V) [FiniteDimensional ℝ D]
    (L : (⋀[ℝ]^(finrank ℝ D) V) →ₗ[ℝ] E) (p : ⋀[ℝ]^(finrank ℝ D) V) : Prop :=
  p ∈ span ℝ {D.finBasisWedge} ∧ ‖L p‖ = 1

/-- A unit representative exists if the realization does not kill the exterior line. -/
theorem exists_isUnitTopWedge (h : L D.finBasisWedge ≠ 0) : ∃ p, D.IsUnitTopWedge L p := by
  refine ⟨‖L D.finBasisWedge‖⁻¹ • D.finBasisWedge,
    smul_mem _ _ (subset_span (Set.mem_singleton _)), ?_⟩
  rw [map_smul]
  exact NormedSpace.norm_normalize_eq_one_iff.mpr h

namespace IsUnitTopWedge

/-- Reversing orientation gives a second unit representative. -/
theorem neg (hp : D.IsUnitTopWedge L p) : D.IsUnitTopWedge L (-p) :=
  ⟨neg_mem hp.1, by rw [map_neg, norm_neg, hp.2]⟩

/-- A unit representative differs from the basis wedge by a nonzero factor. -/
theorem exists_eq_smul (hp : D.IsUnitTopWedge L p) :
    ∃ a : ℝ, a ≠ 0 ∧ p = a • D.finBasisWedge := by
  obtain ⟨a, ha⟩ := mem_span_singleton.mp hp.1
  refine ⟨a, fun h ↦ ?_, ha.symm⟩
  have h1 := hp.2
  rw [← ha, h, zero_smul, map_zero, norm_zero] at h1
  exact zero_ne_one h1

/-- The two orientations exhaust the unit representatives. -/
theorem eq_or_eq_neg (hp : D.IsUnitTopWedge L p) (hq : D.IsUnitTopWedge L q) :
    q = p ∨ q = -p := by
  obtain ⟨a, ha, he⟩ := hp.exists_eq_smul
  have hs : q ∈ span ℝ {p} := by
    rw [he, span_singleton_smul_eq (isUnit_iff_ne_zero.mpr ha)]
    exact hq.1
  obtain ⟨c, rfl⟩ := mem_span_singleton.mp hs
  have hc := hq.2
  rw [map_smul, norm_smul, Real.norm_eq_abs, hp.2, mul_one] at hc
  rcases (abs_eq (zero_le_one : (0 : ℝ) ≤ 1)).mp hc with h | h
  · exact Or.inl (by rw [h, one_smul])
  · exact Or.inr (by rw [h, neg_smul, one_smul])

/-- The unit normalization preserves the linear incidence test. -/
theorem map_mem_wedgeIncidence_iff (hp : D.IsUnitTopWedge L p)
    {W : Type*} [AddCommGroup W] [Module ℝ W] {F : V →ₗ[ℝ] W}
    (hf : exteriorPower.map _ F p ≠ 0) (U : Submodule ℝ W) :
    exteriorPower.map _ F p ∈ U.wedgeIncidence (finrank ℝ D) ↔ U ≤ D.map F := by
  obtain ⟨a, ha, rfl⟩ := hp.exists_eq_smul
  rw [map_smul] at hf ⊢
  rw [smul_mem_iff _ ha]
  exact map_finBasisWedge_mem_wedgeIncidence_iff
    (fun h ↦ hf (by rw [h, smul_zero])) U

/-- The stabilizer of an oriented unit wedge has restricted determinant one. -/
theorem map_eq_self_iff (hp : D.IsUnitTopWedge L p) (F : Module.End ℝ V) :
    exteriorPower.map _ F p = p ↔
      ∃ h : ∀ x ∈ D, F x ∈ D, LinearMap.det (F.restrict h) = 1 := by
  obtain ⟨a, ha, rfl⟩ := hp.exists_eq_smul
  rw [map_smul, (smul_right_injective _ ha).eq_iff,
    ← map_finBasisWedge_eq_smul_iff one_ne_zero, one_smul]

/-- Identifying the two orientations permits a restricted determinant of either sign. -/
theorem map_eq_or_eq_neg_iff (hp : D.IsUnitTopWedge L p) (F : Module.End ℝ V) :
    exteriorPower.map _ F p = p ∨ exteriorPower.map _ F p = -p ↔
      ∃ h : ∀ x ∈ D, F x ∈ D, |LinearMap.det (F.restrict h)| = 1 := by
  have hneg : exteriorPower.map _ F p = -p ↔
      ∃ h : ∀ x ∈ D, F x ∈ D, LinearMap.det (F.restrict h) = -1 := by
    obtain ⟨a, ha, rfl⟩ := hp.exists_eq_smul
    rw [map_smul, ← _root_.smul_neg a D.finBasisWedge, (smul_right_injective _ ha).eq_iff,
      ← map_finBasisWedge_eq_smul_iff (neg_ne_zero.mpr one_ne_zero),
      _root_.neg_one_smul ℝ D.finBasisWedge]
  rw [hp.map_eq_self_iff, hneg, ← exists_or]
  simp only [abs_eq (zero_le_one : (0 : ℝ) ≤ 1)]

end IsUnitTopWedge
end Submodule

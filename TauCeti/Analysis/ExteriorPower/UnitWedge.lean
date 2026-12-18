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

* N. A. Shah, *Unipotent flows on homogeneous spaces*, Ph.D. thesis,
  Tata Institute of Fundamental Research, 1994, Notations 1.13 and 2.17,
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
structure IsUnitTopWedge (D : Submodule ℝ V) [FiniteDimensional ℝ D]
    (L : (⋀[ℝ]^(finrank ℝ D) V) →ₗ[ℝ] E) (p : ⋀[ℝ]^(finrank ℝ D) V) : Prop where
  /-- The vector lies on the top exterior line. -/
  mem_span : p ∈ span ℝ {D.finBasisWedge}
  /-- The realization has unit norm. -/
  norm_eq_one : ‖L p‖ = 1

/-- A unit representative exists if the realization does not kill the exterior line. -/
theorem exists_isUnitTopWedge (h : L D.finBasisWedge ≠ 0) : ∃ p, D.IsUnitTopWedge L p := by
  refine ⟨‖L D.finBasisWedge‖⁻¹ • D.finBasisWedge,
    smul_mem _ _ (subset_span (Set.mem_singleton _)), ?_⟩
  rw [map_smul]
  exact NormedSpace.norm_normalize_eq_one_iff.mpr h

namespace IsUnitTopWedge

/-- Reversing orientation gives a second unit representative. -/
theorem neg (hp : D.IsUnitTopWedge L p) : D.IsUnitTopWedge L (-p) :=
  ⟨neg_mem hp.mem_span, by rw [map_neg, norm_neg, hp.norm_eq_one]⟩

/-- A unit representative differs from the basis wedge by a nonzero factor. -/
theorem exists_eq_smul (hp : D.IsUnitTopWedge L p) :
    ∃ a : ℝ, a ≠ 0 ∧ p = a • D.finBasisWedge := by
  obtain ⟨a, ha⟩ := mem_span_singleton.mp hp.mem_span
  refine ⟨a, fun h ↦ ?_, ha.symm⟩
  have h1 := hp.norm_eq_one
  rw [← ha, h, zero_smul, map_zero, norm_zero] at h1
  exact zero_ne_one h1

/-- The two orientations exhaust the unit representatives. -/
theorem eq_or_eq_neg (hp : D.IsUnitTopWedge L p) (hq : D.IsUnitTopWedge L q) :
    q = p ∨ q = -p := by
  obtain ⟨a, ha, he⟩ := hp.exists_eq_smul
  have hs : q ∈ span ℝ {p} := by
    rw [he, span_singleton_smul_eq (isUnit_iff_ne_zero.mpr ha)]
    exact hq.mem_span
  obtain ⟨c, rfl⟩ := mem_span_singleton.mp hs
  have hc := hq.norm_eq_one
  rw [map_smul, norm_smul, Real.norm_eq_abs, hp.norm_eq_one, mul_one] at hc
  rcases (abs_eq (zero_le_one : (0 : ℝ) ≤ 1)).mp hc with h | h
  · exact Or.inl (by rw [h, one_smul])
  · exact Or.inr (by rw [h, neg_smul, one_smul])

/-- The unit normalization preserves the linear incidence test. -/
theorem exteriorPower_map_mem_wedgeIncidence_iff (hp : D.IsUnitTopWedge L p)
    {W : Type*} [AddCommGroup W] [Module ℝ W] {F : V →ₗ[ℝ] W}
    (hf : exteriorPower.map _ F p ≠ 0) (U : Submodule ℝ W) :
    exteriorPower.map _ F p ∈ U.wedgeIncidence (finrank ℝ D) ↔ U ≤ D.map F :=
  exteriorPower_map_mem_wedgeIncidence_iff_of_mem_span hp.mem_span hf U

/-- A unit top wedge is nonzero. -/
theorem ne_zero (hp : D.IsUnitTopWedge L p) : p ≠ 0 := by
  intro h
  simpa [h] using hp.norm_eq_one

/-- A nonzero eigenvalue on a unit top wedge is the determinant of the restriction. -/
theorem exteriorPower_map_eq_smul_iff (hp : D.IsUnitTopWedge L p)
    (F : Module.End ℝ V) {c : ℝ} (hc : c ≠ 0) :
    exteriorPower.map _ F p = c • p ↔
      ∃ h : ∀ x ∈ D, F x ∈ D, LinearMap.det (F.restrict h) = c :=
  exteriorPower_map_eq_smul_iff_of_mem_span hp.mem_span hp.ne_zero F hc

/-- The stabilizer of an oriented unit wedge has restricted determinant one. -/
theorem exteriorPower_map_eq_self_iff (hp : D.IsUnitTopWedge L p) (F : Module.End ℝ V) :
    exteriorPower.map _ F p = p ↔
      ∃ h : ∀ x ∈ D, F x ∈ D, LinearMap.det (F.restrict h) = 1 := by
  simpa only [one_smul] using hp.exteriorPower_map_eq_smul_iff F one_ne_zero

/-- Identifying the two orientations permits a restricted determinant of either sign. -/
theorem exteriorPower_map_eq_or_eq_neg_iff (hp : D.IsUnitTopWedge L p) (F : Module.End ℝ V) :
    exteriorPower.map _ F p = p ∨ exteriorPower.map _ F p = -p ↔
      ∃ h : ∀ x ∈ D, F x ∈ D, |LinearMap.det (F.restrict h)| = 1 := by
  have hneg : exteriorPower.map _ F p = -p ↔
      ∃ h : ∀ x ∈ D, F x ∈ D, LinearMap.det (F.restrict h) = -1 := by
    rw [← hp.exteriorPower_map_eq_smul_iff F (neg_ne_zero.mpr one_ne_zero),
      _root_.neg_one_smul ℝ p]
  rw [hp.exteriorPower_map_eq_self_iff, hneg, ← exists_or]
  simp only [abs_eq (zero_le_one : (0 : ℝ) ≤ 1)]

end IsUnitTopWedge
end Submodule

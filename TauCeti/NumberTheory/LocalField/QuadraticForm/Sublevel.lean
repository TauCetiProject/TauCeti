/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import TauCeti.NumberTheory.LocalField.Uniformizer
import TauCeti.Analysis.Normed.Module.QuadraticMap
import TauCeti.LinearAlgebra.QuadraticForm.Matrix
import TauCeti.NumberTheory.LocalField.Haar.Module
import TauCeti.NumberTheory.LocalField.NormedField
import TauCeti.NumberTheory.LocalField.QuadraticForm.AnisotropicQuaternary
import TauCeti.Topology.Algebra.QuadraticForm.Continuity

/-!
# Sublevel sets of quadratic forms over a nonarchimedean local field

Let `K` be a nonarchimedean local field, `Q` a quadratic form on a finite-dimensional `K`-space `V`
with the module topology, and `D_j = {x | Q x ∈ P ^ j}`, where
`P ^ j = {a | valuation K a ≤ uniformizer K ^ j}`. The sets `D_j` are open, and they are compact
when `Q` is anisotropic. For an anisotropic form in four variables, with `2 ≠ 0`, a similitude of
factor a uniformizer shows that `vol D_{j-1} = q² vol D_j` for any Haar measure, where `q` is the
residue cardinality.

## Main results

* `QuadraticMap.isOpen_setOf_valuation_apply_le`: the sublevel sets are open.
* `QuadraticMap.Anisotropic.isCompact_setOf_valuation_apply_le`: the sublevel sets of an
  anisotropic form are compact.
* `QuadraticMap.Anisotropic.measureReal_setOf_valuation_apply_le_sub_one`: the volume recurrence
  `vol D_{j-1} = q² vol D_j` for an anisotropic quaternary form.
-/

public section

open MeasureTheory Measure ValuativeRel TauCeti
open scoped ENNReal NNReal

namespace QuadraticMap

variable {K V : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [TopologicalSpace V] [IsModuleTopology K V]

/-- The sublevel sets `{x | Q x ∈ P ^ j}` of a quadratic form are open. -/
theorem isOpen_setOf_valuation_apply_le (Q : QuadraticForm K V) (j : ℤ) :
    IsOpen {x | valuation K (Q x) ≤ uniformizer K ^ j} := by
  have hset : {x | valuation K (Q x) ≤ uniformizer K ^ j} =
      Q ⁻¹' ((valuation K).leAddSubgroup (uniformizer K ^ j) : Set K) := by
    ext x
    simp
  rw [hset]
  exact (AddSubgroup.isOpen_of_mem_nhds _ (by
    simpa [Valuation.coe_leAddSubgroup] using
      (hasBasis_nhds_zero_valuation_le_uniformizer_zpow K).mem_of_mem (i := j) trivial)).preimage
    (QuadraticMap.continuous Q)

namespace Anisotropic

variable {Q : QuadraticForm K V}

/-- The sublevel sets `{x | Q x ∈ P ^ j}` of an anisotropic form are compact. -/
theorem isCompact_setOf_valuation_apply_le (hQ : Q.Anisotropic) (j : ℤ) :
    IsCompact {x | valuation K (Q x) ≤ uniformizer K ^ j} := by
  obtain ⟨a, ha⟩ := valuation_surjective (uniformizer K ^ j)
  have hset : {x | valuation K (Q x) ≤ uniformizer K ^ j} =
      {x | (normalizedAbsoluteValue K (Q x) : ℝ) ≤ normalizedAbsoluteValue K a} := by
    ext x
    simp [← ha]
  -- Use the norm of `K`, whose topology is the given one only propositionally.
  have hK : @WeaklyLocallyCompactSpace K (normalizedNormedFieldTopology K) := by
    rw [normalizedNormedField_topology_eq]
    infer_instance
  have hV : @IsModuleTopology K (normalizedNormedFieldTopology K) V _ _ _ := by
    rw [normalizedNormedField_topology_eq]
    infer_instance
  rw [hset]
  exact @QuadraticMap.Anisotropic.isCompact_setOf_norm_apply_le K V
    (normalizedNontriviallyNormedField K) hK _ _ _ _ hV Q hQ _

/-- For an anisotropic quaternary form, passing from `{x | Q x ∈ P ^ j}` to
`{x | Q x ∈ P ^ (j - 1)}` multiplies the volume by `q²`: `Q` is isometric to `ϖ Q` for a
uniformizer `ϖ`, and the isometry has determinant of absolute value `q²`. -/
theorem measureReal_setOf_valuation_apply_le_sub_one [Invertible (2 : K)] [MeasurableSpace V]
    [BorelSpace V] (hV : Module.finrank K V = 4) (hQ : Q.Anisotropic) (μ : Measure V)
    [μ.IsAddHaarMeasure] (j : ℤ) :
    μ.real {x | valuation K (Q x) ≤ uniformizer K ^ (j - 1)} =
      (Nat.card 𝓀[K] : ℝ) ^ 2 * μ.real {x | valuation K (Q x) ≤ uniformizer K ^ j} := by
  have hq : (Nat.card 𝓀[K] : ℝ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  obtain ⟨π, hπ⟩ := exists_isUniformizer K
  obtain ⟨e⟩ := QuadraticForm.equivalent_smul_of_finrank_eq_four_of_anisotropic hV hQ π.ne_zero
  have he (x : V) : (π : K) * Q (e x) = Q x := by
    simpa only [smul_apply, smul_eq_mul] using e.map_app x
  -- The isometry `Q ≃ ϖ Q` pulls the larger sublevel set back to the smaller one.
  have hpre : e.toLinearEquiv ⁻¹' {x | valuation K (Q x) ≤ uniformizer K ^ (j - 1)} =
      {x | valuation K (Q x) ≤ uniformizer K ^ j} := by
    ext x
    have h := valuation_mul_le_uniformizer_zpow_iff π (Q (e x)) (j - 1)
    rw [he, (isUniformizer_def π).mp hπ, toAdd_ofAdd, sub_add_cancel] at h
    exact h.symm
  have hdet := pow_finrank_mul_det_sq_eq_one_of_isometryEquiv_smul
    (QuadraticMap.nondegenerate_polar_iff.mpr hQ.nondegenerate) e
  rw [hV] at hdet
  have habs : (normalizedAbsoluteValue K
      (LinearMap.det (e.toLinearEquiv : V →ₗ[K] V)) : ℝ) = (Nat.card 𝓀[K] : ℝ) ^ 2 := by
    have h := congrArg (fun x ↦ (normalizedAbsoluteValue K x : ℝ)) hdet
    simp only [map_mul, map_pow, NNRat.cast_mul, NNRat.cast_pow, map_one, NNRat.cast_one,
      coe_normalizedAbsoluteValue_eq_zpow, (isUniformizer_def π).mp hπ, toAdd_ofAdd, zpow_neg_one]
      at h
    refine (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).mp ?_
    field_simp at h
    linear_combination h
  have hvol := congrArg ENNReal.toReal
    (addHaar_preimage_linearEquiv_of_isNonarchimedeanLocalField μ e.toLinearEquiv
      {x | valuation K (Q x) ≤ uniformizer K ^ (j - 1)})
  have hcast : (((normalizedAbsoluteValue K
      (LinearMap.det (e.toLinearEquiv : V →ₗ[K] V)) : ℝ≥0)) : ℝ) = (Nat.card 𝓀[K] : ℝ) ^ 2 := by
    rw [← habs]
    norm_cast
  rw [hpre] at hvol
  simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.coe_toReal, hcast] at hvol
  rw [measureReal_def, measureReal_def, hvol]
  field_simp

end Anisotropic

end QuadraticMap

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.Units
public import TauCeti.Analysis.Normed.Algebra.NilpotentExponential
import TauCeti.Analysis.Normed.Algebra.Logarithm.Inverse
import TauCeti.Geometry.Lie.Subgroup.CartanChart

/-!
# Exponential coordinates for a unipotent subgroup

Near the identity, a closed subgroup of the units of a finite-dimensional
algebra consists of exponentials of its Lie algebra. If the subgroup is
unipotent, these generators are nilpotent. The finite logarithm therefore
recovers each generator.
-/

public section

open Filter Set Topology
open scoped ContDiff Manifold

attribute [local instance] TauCeti.normedAlgebraRatOfReal

namespace Subgroup

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] {K : Subgroup Rˣ}

local instance [FiniteDimensional ℝ R] : CompleteSpace R :=
  FiniteDimensional.completeSpace ℝ R

/-- Every element of a closed subgroup near the identity is the
exponential of a member of its linear Lie algebra. -/
theorem eventually_exists_expUnit_of_isClosed [FiniteDimensional ℝ R]
    (hK : IsClosed (K : Set Rˣ)) :
    ∀ᶠ u : K in 𝓝 1, ∃ X ∈ K.linearLieAlgebra, TauCeti.expUnit X = u.val := by
  obtain ⟨s, hs, h⟩ :=
    TauCeti.Lie.exists_mem_nhds_one_iff_exists_mem_lieSubalgebraOfSubgroup_and_lieExp_eq_of_isClosed
      (I := 𝓘(ℝ, R)) hK
  have ht : Tendsto (Subtype.val : K → Rˣ) (𝓝 1) (𝓝 1) := continuous_subtypeVal.continuousAt
  filter_upwards [ht hs] with u hu
  obtain ⟨X, hx, he⟩ := (h u.val hu).mp u.property
  refine ⟨unitsLieAlgebraEquiv X, ?_, ?_⟩
  · rw [← Subgroup.mem_linearLieSubalgebra_iff hK, Subgroup.mem_linearLieSubalgebra,
      TauCeti.Lie.unitsLieAlgebraLieEquiv_symm_apply, LinearEquiv.symm_apply_apply]
    exact hx
  · rwa [← lieExp_eq_expUnit]

/-- Every element of the linear Lie algebra of a unipotent subgroup is
nilpotent. Evaluate the local logarithm on a small nonzero scalar multiple. -/
theorem isNilpotent_of_mem_linearLieAlgebra [CompleteSpace R]
    (hn : ∀ u ∈ K, IsNilpotent (u.val - 1)) {X : R} (hX : X ∈ K.linearLieAlgebra) :
    IsNilpotent X := by
  have ht : Tendsto (fun t : ℝ ↦ t • X) (𝓝[≠] 0) (𝓝 0) := by
    simpa only [ContinuousWithinAt, zero_smul] using
      (show Continuous (fun t : ℝ ↦ t • X) by fun_prop).continuousWithinAt
        (s := ({0}ᶜ : Set ℝ)) (x := 0)
  obtain ⟨t, ht, ht'⟩ := ((ht.eventually (NormedSpace.eventually_log_exp R)).and
    (show ∀ᶠ t : ℝ in 𝓝[≠] 0, t ≠ 0 from self_mem_nhdsWithin)).exists
  have h := hn _ (Subgroup.mem_linearLieAlgebra_iff.mp hX t)
  rw [TauCeti.expUnit_coe] at h
  rw [h.normedSpace_log_eq_log] at ht
  have h' := h.isNilpotent_log.smul t⁻¹
  rwa [ht, inv_smul_smul₀ ht'] at h'

/-- On a closed unipotent subgroup the finite logarithm takes values
in the linear Lie algebra near the identity. -/
theorem eventually_log_mem_linearLieAlgebra [FiniteDimensional ℝ R]
    (hK : IsClosed (K : Set Rˣ))
    (hn : ∀ u ∈ K, IsNilpotent (u.val - 1)) :
    ∀ᶠ u : K in 𝓝 1, IsNilpotent.log u.val.val ∈ K.linearLieAlgebra := by
  filter_upwards [eventually_exists_expUnit_of_isClosed hK] with u hu
  obtain ⟨X, hx, he⟩ := hu
  have h := isNilpotent_of_mem_linearLieAlgebra hn hx
  rwa [← he, TauCeti.expUnit_coe, h.normedSpace_exp_eq_exp, h.log_exp]

/-- A unipotent element whose finite logarithm lies in the linear Lie
algebra belongs to the subgroup. -/
theorem mem_of_log_mem_linearLieAlgebra [CompleteSpace R]
    {u : Rˣ} (hu : IsNilpotent (u.val - 1))
    (h : IsNilpotent.log u.val ∈ K.linearLieAlgebra) : u ∈ K := by
  have he : TauCeti.expUnit (IsNilpotent.log u.val) = u := by
    apply Units.ext
    rw [TauCeti.expUnit_coe, hu.isNilpotent_log.normedSpace_exp_eq_exp, hu.exp_log]
  have hm := Subgroup.mem_linearLieAlgebra_iff.mp h 1
  rwa [one_smul, he] at hm

end Subgroup

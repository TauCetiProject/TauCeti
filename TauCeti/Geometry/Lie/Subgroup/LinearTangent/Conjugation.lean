/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.LinearTangent
public import TauCeti.Algebra.Algebra.Unipotent

/-!
# Tangent spaces of conjugate subgroups

Transport the intrinsic adjoint action to algebra coordinates. The representation
need not be injective and the subgroups need not be closed.
-/

public section

open Module TauCeti.Lie
open scoped Manifold

attribute [local instance] TauCeti.normedAlgebraRatOfReal
attribute [local instance 100] LieRing.ofAssociativeRing

namespace Subgroup

variable {G R : Type*} [Group G] [NormedRing R] [NormedAlgebra ℝ R] [FiniteDimensional ℝ R]
  {ρ : G →* Rˣ} {H K : Subgroup G} {z : R}

/-- Conjugation transports the tangent space by the linear conjugation map. -/
theorem linearTangent_map_conj (H : Subgroup G) (ρ : G →* Rˣ) (g : G) :
    linearTangent ρ (H.map (MulAut.conj g).toMonoidHom) =
      (linearTangent ρ H).map (Units.conjLinear ℝ (ρ g)) := by
  have hm : ρ.comp (MulAut.conj g).toMonoidHom =
      (MulAut.conj (ρ g)).toMonoidHom.comp ρ := by
    ext a
    simp [MulAut.conj_apply]
  rw [linearTangent_def, map_map, hm, ← map_map, linearTangent_def,
    linearLieSubalgebra_eq_map, lieSubalgebraOfSubgroup_map_conj,
    linearLieSubalgebra_eq_map]
  let e := (unitsLieAlgebraLieEquiv (R := R)).toLieHom.toLinearMap
  let a := (Ad (I := 𝓘(ℝ, R)) (ρ g)).toLieHom.toLinearMap
  let V := (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, R)) (H.map ρ)).toSubmodule
  have he : e.comp a = (Units.conjLinear ℝ (ρ g)).comp e := by
    apply LinearMap.ext
    intro z
    rw [LinearMap.comp_apply, LinearMap.comp_apply, Units.conjLinear_apply, Units.inv_eq_val_inv]
    change unitsLieAlgebraLieEquiv (Ad (I := 𝓘(ℝ, R)) (ρ g) z) =
      (ρ g).val * unitsLieAlgebraLieEquiv z * ↑(ρ g)⁻¹
    rw [unitsLieAlgebraLieEquiv_apply, unitsLieAlgebraLieEquiv_apply, unitsLieAlgebraEquiv_Ad]
  change (V.map a).map e = (V.map e).map (Units.conjLinear ℝ (ρ g))
  rw [← Submodule.map_comp, ← Submodule.map_comp, he]

/-- A conjugation into another subgroup takes tangent vectors into its tangent space. -/
theorem conjLinear_mem_linearTangent (H : Subgroup G) (g : G)
    (h : ∀ a ∈ H, g * a * g⁻¹ ∈ K) (hz : z ∈ linearTangent ρ H) :
    Units.conjLinear ℝ (ρ g) z ∈ linearTangent ρ K := by
  have hle : H.map (MulAut.conj g).toMonoidHom ≤ K := by
    rintro _ ⟨x, hx, rfl⟩
    exact h x hx
  have ht := linearTangent_mono ρ hle
  rw [linearTangent_map_conj] at ht
  exact ht (Submodule.mem_map_of_mem hz)

/-- Conjugation preserves the dimension of the tangent space. -/
theorem finrank_linearTangent_map_conj (H : Subgroup G) (ρ : G →* Rˣ) (g : G) :
    finrank ℝ (linearTangent ρ (H.map (MulAut.conj g).toMonoidHom)) =
      finrank ℝ (linearTangent ρ H) := by
  rw [linearTangent_map_conj]
  have hi : Function.Injective (Units.conjLinear ℝ (ρ g)) := by
    rw [Units.coe_conjLinear_eq_smul]
    exact MulAction.injective _
  exact (Submodule.equivMapOfInjective _ hi _).finrank_eq.symm

end Subgroup

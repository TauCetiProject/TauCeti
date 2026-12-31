/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Subring.Units
public import TauCeti.Geometry.Lie.RealReductive.Matrix
public import TauCeti.Geometry.Lie.RealReductive.OpenSubgroup
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Unique

/-!
# The Cartan involution of `ℝˣ` and its restriction to the positive units

The Cartan involution `g ↦ (gᵀ)⁻¹` of `GL(1, ℝ)` is transported along the isomorphism
`GL(1, ℝ) ≃ ℝˣ`. The result is `u ↦ u⁻¹`, with fixed subgroup `{±1}`: the group `ℝˣ` is
disconnected, and so is its maximal compact subgroup. The restriction to the open subgroup of
positive units is again inversion, and its fixed subgroup is trivial. This agrees with
`K⁰ = G⁰ ∩ K`, which gives that the identity component of `{±1}` is trivial.
-/

public section

noncomputable section

open Matrix.GeneralLinearGroup TauCeti.Lie

open scoped ContDiff Manifold Matrix.Norms.L2Operator

attribute [local instance] Matrix.l2OpNormedAlgebraReal

namespace TauCeti.Examples.RealUnits

/-- The Cartan involution datum of `ℝˣ`, transported from `GL(1, ℝ)`. -/
def cartan : CartanInvolution 𝓘(ℝ, ℝ) ℝˣ :=
  (CartanInvolution.generalLinear 1).congr 𝓘(ℝ, ℝ) (uniqueContinuousMulEquiv (Fin 1) ℝ)

/-- The Cartan involution of `ℝˣ` is inversion. -/
theorem cartan_θ_apply (u : ℝˣ) : cartan.θ u = u⁻¹ := by
  rw [cartan, CartanInvolution.congr_θ_apply, CartanInvolution.generalLinear_θ_apply, map_inv,
    inv_inj]
  ext
  simp

/-- The fixed subgroup of the Cartan involution of `ℝˣ` is `{±1}`. -/
theorem mem_fixedSubgroup_cartan {u : ℝˣ} : u ∈ cartan.fixedSubgroup ↔ u = 1 ∨ u = -1 := by
  rw [CartanInvolution.mem_fixedSubgroup, cartan_θ_apply, Units.inv_eq_self_iff]

/-- The subgroup of positive units is open in `ℝˣ`. -/
theorem isOpen_posSubgroup : IsOpen (Units.posSubgroup ℝ : Set ℝˣ) :=
  isOpen_lt continuous_const Units.continuous_val

/-- **The identity component of `{±1}` is trivial**, from `K⁰ = G⁰ ∩ K`: the identity component of
`ℝˣ` consists of positive units. -/
theorem ambientConnectedComponentOfOne_fixedSubgroup_cartan :
    cartan.fixedSubgroup.ambientConnectedComponentOfOne = ⊥ := by
  rw [← cartan.connectedComponentOfOne_inf_fixedSubgroup, eq_bot_iff]
  rintro u ⟨hu, hK⟩
  have hpos : (0 : ℝ) < u := Subgroup.connectedComponentOfOne_le_of_isOpen isOpen_posSubgroup hu
  obtain rfl | rfl := mem_fixedSubgroup_cartan.1 hK
  · exact one_mem _
  · norm_num at hpos

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H (Units.posSubgroup ℝ)]
  [LieGroup I ∞ (Units.posSubgroup ℝ)]

/-- The restricted Cartan involution of the positive units is inversion. -/
theorem restrict_cartan_θ_apply (u : Units.posSubgroup ℝ) :
    (cartan.restrict I isOpen_posSubgroup).θ u = u⁻¹ :=
  Subtype.ext <| by
    rw [CartanInvolution.coe_restrict_θ_apply, cartan_θ_apply, Subgroup.coe_inv]

/-- The fixed subgroup of the restricted Cartan involution of the positive units is trivial. -/
theorem fixedSubgroup_restrict_cartan :
    (cartan.restrict I isOpen_posSubgroup).fixedSubgroup = ⊥ := by
  rw [CartanInvolution.restrict_fixedSubgroup, eq_bot_iff]
  rintro ⟨u, hu⟩ hK
  obtain rfl | rfl := mem_fixedSubgroup_cartan.1 hK
  · exact one_mem _
  · norm_num at hu

/-- The positive units form a real reductive group. -/
example : IsRealReductive I (Units.posSubgroup ℝ) :=
  .of_isOpen I isOpen_posSubgroup
    (isRealReductive_iff_nonempty_cartanInvolution.2 ⟨cartan⟩)

end TauCeti.Examples.RealUnits

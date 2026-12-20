/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.LinearTangent

/-!
# Exponential coordinates for a tangent frame

A frame for a subgroup consists of a linear map onto its tangent space
and a left inverse. The exponential sends small balls in these coordinates
to neighborhoods of the identity in the subgroup.

## References

* G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent groups
  over local fields on homogeneous spaces*, Invent. Math. 116 (1994), §3 and §10, pp. 386–387.
-/

public section

open Set Filter Topology NormedSpace Metric
open scoped NNReal

attribute [local instance] TauCeti.normedAlgebraRatOfReal
attribute [local instance 100] LieRing.ofAssociativeRing

open Subgroup
open TauCeti

namespace Subgroup

variable {k : ℕ} {G R : Type*} [Group G] [NormedRing R] [NormedAlgebra ℝ R]
  [FiniteDimensional ℝ R] [TopologicalSpace G] {ρ : G →* Rˣ} {H : Subgroup G}
  {v : R} (hρ : IsClosedEmbedding ρ)

/-- A tangent frame for a closed subgroup `H` consists of an injective map `B`
with range `linearTangent ρ H` and a left inverse `P`. -/
structure IsTangentFrame (ρ : G →* Rˣ) (H : Subgroup G)
    (B : (Fin k → ℝ) →L[ℝ] R) (P : R →L[ℝ] (Fin k → ℝ)) : Prop where
  closed : IsClosed (H : Set G)
  range_eq : LinearMap.range B.toLinearMap = linearTangent ρ H
  left_inv : Function.LeftInverse P B

namespace IsTangentFrame

variable {B : (Fin k → ℝ) →L[ℝ] R} {P : R →L[ℝ] (Fin k → ℝ)}
  (h : IsTangentFrame ρ H B P)

include h

theorem mem (z : Fin k → ℝ) : B z ∈ linearTangent ρ H := by
  rw [← h.range_eq]
  exact ⟨z, rfl⟩

theorem right_inv (hv : v ∈ linearTangent ρ H) : B (P v) = v := by
  rw [← h.range_eq] at hv
  obtain ⟨z, rfl⟩ := hv
  exact congrArg B (h.left_inv z)

theorem finrank : Module.finrank ℝ (linearTangent ρ H) = k := by
  rw [← h.range_eq, LinearMap.finrank_range_of_inj h.left_inv.injective,
    Module.finrank_pi, Fintype.card_fin]

include hρ

theorem linearExp_mem (z : Fin k → ℝ) : linearExp ρ (B z) ∈ H :=
  TauCeti.linearExp_mem hρ h.closed (h.mem z)

theorem map_linearExp (z : Fin k → ℝ) : ρ (linearExp ρ (B z)) = TauCeti.expUnit (B z) :=
  TauCeti.map_linearExp hρ h.closed (h.mem z)

theorem continuous_linearExp : Continuous (fun z ↦ linearExp ρ (B z)) := by
  rw [hρ.isEmbedding.continuous_iff]
  simp only [Function.comp_def, h.map_linearExp hρ]
  exact TauCeti.continuous_expUnit.comp B.continuous

theorem linearExp_neg (z : Fin k → ℝ) :
    linearExp ρ (B (-z)) = (linearExp ρ (B z))⁻¹ := by
  apply hρ.injective
  rw [map_inv, h.map_linearExp hρ, h.map_linearExp hρ, map_neg, TauCeti.expUnit_neg]

/-- Every exponential chart at the identity contains a neighborhood
in the subgroup. -/
theorem image_mem_nhds_one {r : ℝ} (hr : 0 < r) :
    (fun z ↦ (⟨linearExp ρ (B z), h.linearExp_mem hρ z⟩ : H)) '' closedBall 0 r ∈ 𝓝 (1 : H) := by
  have ht : Tendsto (fun u : H ↦ (ρ u.val).val) (𝓝 1) (𝓝 1) := by
    have hc : Continuous (fun u : H ↦ (ρ u.val).val) := by
      exact Units.continuous_val.comp (hρ.continuous.comp continuous_subtypeVal)
    simpa using hc.tendsto 1
  have hp : Tendsto (fun u : H ↦ P (log (ρ u.val).val)) (𝓝 1) (𝓝 0) := by
    have hh := (P.continuous.tendsto _).comp ((analyticAt_log_one ℝ R).continuousAt.tendsto.comp ht)
    simpa only [Function.comp_def, log_one, map_zero] using hh
  filter_upwards [eventually_log_mem_linearTangent hρ h.closed, ht.eventually
    (eventually_exp_log R), hp.eventually (closedBall_mem_nhds _ hr)] with u hu he hn
  refine ⟨_, hn, Subtype.ext ?_⟩
  dsimp only
  rw [h.right_inv hu]
  apply linearExp_eq_of_map_eq_expUnit hρ.injective
  apply Units.ext
  rw [TauCeti.expUnit_coe]
  exact he.symm

end IsTangentFrame
end Subgroup

namespace TauCeti

variable {G R : Type*} [Group G] [NormedRing R] [NormedAlgebra ℝ R]
  [FiniteDimensional ℝ R] [TopologicalSpace G] {ρ : G →* Rˣ} (hρ : IsClosedEmbedding ρ)

variable {N : Subgroup G} (hN : IsClosed (N : Set G))
  (π : R →ₗ[ℝ] linearTangent ρ N)
  (hπ : π.comp (linearTangent ρ N).subtype = LinearMap.id)

include hN hπ in
/-- Choose a finite coordinate frame for the given tangent projection. -/
theorem exists_isTangentFrame_of_projection :
    ∃ (k : ℕ) (B : (Fin k → ℝ) →L[ℝ] R) (P : R →L[ℝ] (Fin k → ℝ)),
      IsTangentFrame ρ N B P ∧ ∀ z, P z = 0 ↔ π z = 0 := by
  let T := linearTangent ρ N
  let k := Module.finrank ℝ T
  let e := LinearEquiv.ofFinrankEq (R := ℝ) (Fin k → ℝ) T
    (by rw [Module.finrank_pi, Fintype.card_fin])
  let B := T.subtype ∘ₗ e.toLinearMap
  let P := e.symm.toLinearMap ∘ₗ π
  refine ⟨k, B.toContinuousLinearMap, P.toContinuousLinearMap, ⟨hN, ?_, ?_⟩, ?_⟩
  · simp only [LinearMap.coe_toContinuousLinearMap, B]
    rw [LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr e.surjective),
      Submodule.range_subtype]
  · intro z
    simp only [LinearMap.coe_toContinuousLinearMap', P, B, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap]
    rw [← LinearMap.comp_apply π (linearTangent ρ N).subtype]
    rw [hπ, LinearMap.id_apply, LinearEquiv.symm_apply_apply]
  intro z
  exact e.symm.map_eq_zero_iff (x := π z)

end TauCeti

namespace Subgroup

variable {k : ℕ} {G R : Type*} [Group G] [NormedRing R] [NormedAlgebra ℝ R]
  [FiniteDimensional ℝ R] {ρ : G →* Rˣ} {H : Subgroup G}
  [TopologicalSpace G]

/-- Every closed subgroup has a tangent frame in its own dimension. -/
theorem exists_tangentFrame (hH : IsClosed (H : Set G))
    (hk : Module.finrank ℝ (linearTangent ρ H) = k) :
    ∃ B : (Fin k → ℝ) →L[ℝ] R, ∃ P, IsTangentFrame ρ H B P := by
  let T := linearTangent ρ H
  obtain ⟨π, hπ⟩ := T.subtype.exists_leftInverse_of_injective T.ker_subtype
  obtain ⟨j, B, P, h, _⟩ := TauCeti.exists_isTangentFrame_of_projection hH π hπ
  obtain rfl : j = k := h.finrank.symm.trans hk
  exact ⟨B, P, h⟩

end Subgroup

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Analysis.Normed.Algebra.Ultra
public import TauCeti.Topology.MetricSpace.Ultra.Completion
public import TauCeti.Analysis.Normed.Field.Completion
public import TauCeti.NumberTheory.Cyclotomic.PadicTower.Norm
public import TauCeti.NumberTheory.Padics.ResidueField
import TauCeti.Analysis.Normed.Group.Ultra
import TauCeti.Topology.Algebra.Valued.ResidueField

/-!
# Residues in the completed cyclotomic tower

The completion of the full extension of the p-adic numbers by p-power roots of unity
still has residue field `ZMod p`. In particular this completion is not algebraically closed.
The digit approximation below makes the identification explicit without choosing compatible
embeddings of the residue fields. It uses the finite-level map
`TauCeti.padicCyclotomicField.reduction` and the fact that distance less than one
is preserved on passage to the completion.
-/

public section

open UniformSpace
open scoped NormedField Valued

namespace TauCeti

variable (p : ℕ) [Fact p.Prime] (Ω : Type*) [NormedField Ω] [NormedAlgebra ℚ_[p] Ω]
  [IsAlgClosed Ω]

local notation "F" => cyclotomicTower p ℚ_[p] Ω
local notation "K" => Completion F

/-- Every integer in the algebraic cyclotomic tower agrees modulo the open unit ball
with a digit in the range from zero to `p - 1`. -/
theorem exists_natCast_norm_sub_lt_one_cyclotomicTower (x : F) (hx : ‖x‖ ≤ 1) :
    ∃ a : ℕ, a < p ∧ ‖x - a‖ < 1 := by
  let : Algebra ℤ_[p] Ω := ((algebraMap ℚ_[p] Ω).comp (algebraMap ℤ_[p] ℚ_[p])).toAlgebra
  let : IsScalarTower ℤ_[p] ℚ_[p] Ω := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  obtain ⟨n, hn⟩ := (padicCyclotomicField.mem_cyclotomicTower_iff_exists_mem p Ω).mp x.property
  obtain ⟨z, hz⟩ : ∃ z : integralClosure ℤ_[p] (padicCyclotomicField p Ω n),
      ((z : padicCyclotomicField p Ω n) : Ω) = x :=
    ⟨⟨⟨x, hn⟩, (padicCyclotomicField.isIntegral_iff_norm_le_one p Ω).mpr hx⟩, rfl⟩
  have hnorm (a : ℕ) : ‖z - a‖ = ‖x - a‖ := by
    simp [AddSubgroupClass.coe_norm, hz]
  set r := padicCyclotomicField.reduction p Ω n z with hr
  refine ⟨r.val, r.val_lt, ?_⟩
  rw [← hnorm, ← padicCyclotomicField.reduction_eq_zero_iff_norm_lt_one p Ω, map_sub,
    map_natCast, ZMod.natCast_zmod_val, hr, sub_self]

/-- Digit representatives for all integers of the completed cyclotomic field. -/
theorem exists_natCast_norm_sub_lt_one_cyclotomicCompletion (x : K) (hx : ‖x‖ ≤ 1) :
    ∃ a : ℕ, a < p ∧ ‖x - a‖ < 1 := by
  have : IsUltrametricDist Ω := IsUltrametricDist.of_normedAlgebra ℚ_[p]
  obtain ⟨y, hy⟩ := Metric.denseRange_iff.mp Completion.denseRange_coe x 1 one_pos
  rw [dist_eq_norm] at hy
  have hy' : ‖y‖ ≤ 1 := by
    rw [← Completion.norm_coe, ← sub_sub_cancel x (y : K)]
    exact (IsUltrametricDist.norm_sub_le_max _ _).trans (max_le hx hy.le)
  obtain ⟨a, ha, h⟩ := exists_natCast_norm_sub_lt_one_cyclotomicTower p Ω y hy'
  have hcast : ((a : F) : K) = a := map_natCast Completion.coeRingHom a
  rw [← Completion.norm_coe, Completion.coe_sub, hcast] at h
  refine ⟨a, ha, ?_⟩
  rw [← sub_add_sub_cancel x (y : K) (a : K)]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hy h)

variable [IsUltrametricDist Ω]

-- Use the norm valuation on the completion throughout.
attribute [local instance high] NormedField.toValued

/-- The canonical ring isomorphism from `ZMod p` to the residue field of the completed
cyclotomic tower for the norm valuation. -/
noncomputable def cyclotomicCompletionResidueFieldEquiv : ZMod p ≃+* 𝓀[K] :=
  haveI := charP_residueField_of_normedAlgebra_padic p K
  residueFieldEquivOfNatCast p K fun x hx ↦ by
    obtain ⟨a, -, ha⟩ := exists_natCast_norm_sub_lt_one_cyclotomicCompletion p Ω x hx
    exact ⟨a, ha⟩

/-- The completed cyclotomic field cannot be algebraically closed, since its residue
field is finite. -/
theorem not_isAlgClosed_cyclotomicCompletion : ¬ IsAlgClosed K := by
  intro h
  have hf := Finite.of_surjective _ (cyclotomicCompletionResidueFieldEquiv p Ω).surjective
  exact @not_finite _ _ hf

end TauCeti

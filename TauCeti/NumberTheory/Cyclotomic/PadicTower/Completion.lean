/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Analysis.Normed.Algebra.Ultra
public import Mathlib.Analysis.Normed.Field.Instances
public import TauCeti.Topology.MetricSpace.Ultra.Completion
public import TauCeti.Analysis.Normed.Field.Completion
public import TauCeti.NumberTheory.Cyclotomic.PadicTower.Norm
public import TauCeti.NumberTheory.Padics.ResidueField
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
  -- Build the scalar tower for finite-level reduction locally so callers need no
  -- choice of an algebra structure over the p-adic integers.
  let : Algebra ℤ_[p] Ω := ((algebraMap ℚ_[p] Ω).comp (algebraMap ℤ_[p] ℚ_[p])).toAlgebra
  let : IsScalarTower ℤ_[p] ℚ_[p] Ω := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  obtain ⟨n, hn⟩ := (padicCyclotomicField.mem_cyclotomicTower_iff_exists_mem p Ω).mp x.property
  have hlevel : ‖(⟨x, hn⟩ : padicCyclotomicField p Ω n)‖ ≤ 1 := by
    simpa only [AddSubgroupClass.coe_norm] using hx
  obtain ⟨z, hz⟩ : ∃ z : integralClosure ℤ_[p] (padicCyclotomicField p Ω n),
      ((z : padicCyclotomicField p Ω n) : Ω) = x :=
    ⟨⟨⟨x, hn⟩, (padicCyclotomicField.isIntegral_iff_norm_le_one p Ω).mpr hlevel⟩, rfl⟩
  have hnorm (a : ℕ) : ‖z - a‖ = ‖x - a‖ := by
    simp [AddSubgroupClass.coe_norm, hz]
  set r := padicCyclotomicField.reduction p Ω n z with hr
  refine ⟨r.val, r.val_lt, ?_⟩
  rw [← hnorm, ← padicCyclotomicField.reduction_eq_zero_iff_norm_lt_one p Ω]
  simp [hr]

section

variable [IsUltrametricDist Ω]

-- Use the norm valuation on the completion throughout.
attribute [local instance high] NormedField.toValued

/-- The canonical ring isomorphism from `ZMod p` to the residue field of the completed
cyclotomic tower for the norm valuation. -/
noncomputable def cyclotomicCompletionResidueFieldEquiv : ZMod p ≃+* 𝓀[K] :=
  haveI := charP_residueField_of_normedAlgebra_padic p K
  residueFieldEquivOfNatCast p K fun x hx ↦ by
    obtain ⟨a, -, ha⟩ := exists_natCast_norm_sub_lt_one_completion
      (exists_natCast_norm_sub_lt_one_cyclotomicTower p Ω) x hx
    exact ⟨a, ha⟩

@[simp]
theorem cyclotomicCompletionResidueFieldEquiv_apply (a : ZMod p) :
    cyclotomicCompletionResidueFieldEquiv p Ω a = ZMod.cast a := by
  have := charP_residueField_of_normedAlgebra_padic p K
  simp only [cyclotomicCompletionResidueFieldEquiv, residueFieldEquivOfNatCast_apply]

/-- The inverse recovers the digit of an integer in the completed cyclotomic tower. -/
theorem cyclotomicCompletionResidueFieldEquiv_symm_residue (x : 𝒪[K]) (a : ℕ)
    (ha : ‖(x : K) - a‖ < 1) :
    (cyclotomicCompletionResidueFieldEquiv p Ω).symm (IsLocalRing.residue 𝒪[K] x) = a := by
  have := charP_residueField_of_normedAlgebra_padic p K
  unfold cyclotomicCompletionResidueFieldEquiv
  exact residueFieldEquivOfNatCast_symm_residue p K _ x a ha

end

/-- The completed cyclotomic field cannot be algebraically closed, since its residue
field is finite. -/
theorem not_isAlgClosed_cyclotomicCompletion : ¬ IsAlgClosed K := by
  have : IsUltrametricDist Ω := IsUltrametricDist.of_normedAlgebra ℚ_[p]
  intro h
  have hf := Finite.of_surjective _ (cyclotomicCompletionResidueFieldEquiv p Ω).surjective
  exact @not_finite _ _ hf

end TauCeti

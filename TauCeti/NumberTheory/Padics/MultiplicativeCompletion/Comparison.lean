/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Completion
public import TauCeti.NumberTheory.Padics.MultiplicativeCompletion.AdicCompletion

/-!
# Topological comparison of the two unit completions

The tower `TauCeti.padicCompletionUnits p L` has the subspace topology from the product
of the power-class groups `Lˣ ⧸ (Lˣ)^(p^n)`. Each group has the quotient topology from
`Lˣ`, whose topology is induced by `Units.embedProduct L`, the embedding
`u ↦ (↑u, MulOpposite.op ↑u⁻¹)` into `L × Lᵐᵒᵖ`. The target of the comparison carries
the inverse-limit topology from the scope `TauCeti.PadicCompletion`.

The inverse of `TauCeti.padicCompletionUnitsAdicEquiv` is continuous for any topology on
the monoid. In the forward direction we need the power-class quotients to be discrete,
as happens for a discrete monoid or for the multiplicative group of a mixed-characteristic
local field. In this case the comparison is an isomorphism of topological p-adic modules.
-/

public section

noncomputable section

namespace TauCeti

open scoped PadicCompletion

variable (p : ℕ) (L : Type*) [CommMonoid L] [TopologicalSpace L]

/-- The inverse comparison is continuous from the adic topology to the subspace topology
on the tower of power classes for any topology on `L`. -/
@[fun_prop]
theorem continuous_padicCompletionUnitsAdicEquiv_symm :
    Continuous (padicCompletionUnitsAdicEquiv p L).symm := by
  refine continuous_ofMul.comp (Continuous.subtype_mk (continuous_pi fun n ↦ ?_) _)
  have h := (PadicCompletion.continuous_iff p (Additive Lˣ) id).mp continuous_id n
  exact (h.comp fun x ↦
    (quotIdealPowSMulTopPowerClassEquiv (G := Lˣ) p n x).toMul).continuous.congr
      fun x ↦ (padicCompletionUnitsAdicEquiv_symm_apply p L x n).symm

variable [∀ n : ℕ, DiscreteTopology (Lˣ ⧸ (powMonoidHom (p ^ n) : Lˣ →* Lˣ).range)]

/-- When power classes are discrete, the comparison to the adic topology is continuous. -/
@[fun_prop]
theorem continuous_padicCompletionUnitsAdicEquiv :
    Continuous (padicCompletionUnitsAdicEquiv p L) := by
  refine (PadicCompletion.continuous_iff p (Additive Lˣ) _).mpr fun n ↦ ?_
  simp only [padicCompletionUnitsAdicEquiv_apply]
  exact (IsLocallyConstant.of_discrete _).comp_continuous
    (continuous_ofMul.comp ((continuous_apply n).comp
      (continuous_subtypeVal.comp continuous_toMul)))

variable [Fact p.Prime]

/-- The power-class tower and adic completion agree as topological p-adic modules. -/
def padicCompletionUnitsContinuousLinearEquiv :
    Additive (padicCompletionUnits p L) ≃L[ℤ_[p]] PadicCompletion p (Additive Lˣ) where
  toAddEquiv := (padicCompletionUnitsAdicEquiv p L).toAddEquiv
  map_smul' a x := padicCompletionUnitsAdicEquiv_smul p L a x
  continuous_toFun := continuous_padicCompletionUnitsAdicEquiv p L
  continuous_invFun := continuous_padicCompletionUnitsAdicEquiv_symm p L

@[simp]
theorem padicCompletionUnitsContinuousLinearEquiv_apply (x : Additive (padicCompletionUnits p L)) :
    padicCompletionUnitsContinuousLinearEquiv p L x = padicCompletionUnitsAdicEquiv p L x :=
  (rfl)

@[simp]
theorem padicCompletionUnitsContinuousLinearEquiv_symm_apply
    (x : PadicCompletion p (Additive Lˣ)) :
    (padicCompletionUnitsContinuousLinearEquiv p L).symm x =
      (padicCompletionUnitsAdicEquiv p L).symm x :=
  (rfl)

end TauCeti

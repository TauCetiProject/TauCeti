/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.FreeLevel
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.ResidueLevel
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Auxiliary.ReductionOrder

/-!
# Dimensions of definite principal-level forms at the auxiliary places

The chosen auxiliary places of the cyclotomic host are distinct and mutually nonconjugate.
On the definite unitary group their principal level is free. The dimension of its algebraic
modular forms therefore factors into the order of the finite reduction group, the mass at
integral level, and the dimension of the archimedean coefficient space.

The arithmetic application is the calculation of `New.Data.finrank_principalForms_spaceW`
in [lsernau/grh-lean][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/SecondMoment/SpanningTheorem.lean
-/

public section

open IsLocalRing Matrix Module

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {C : NNReal} {x : ℕ} (D : AdmissibleData P C x)

local notation "E" => P.hostField (22 * D.e)

-- Use the number-field instance to find integrality before searching through field towers.
attribute [local instance 1100] Algebra.IsIntegral.of_finite in
/-- The principal forms on a definite framed space have dimension equal to the order of the
chosen-place reduction group times the integral-level mass times the coefficient dimension. -/
theorem finrank_algebraicModularFormsOfLevel_auxiliaryPlaces
    {ι : Type*} [Fintype ι] [DecidableEq ι] (V : FramedHermitianSpace E (1 : ι → ℤˣ))
    {W : Type*} [AddCommMonoid W] [Module ℂ W]
    (ρ : Representation ℂ (infiniteAdelicUnitaryGroup E (1 : ι → ℤˣ)) W) :
    (finrank ℂ (V.algebraicModularFormsOfLevel ρ
      (residueLevel E ι (fun w : D.auxiliaryPrimePlaces ↦ w.val) ⊥) 1) : ℚ) =
      Nat.card ((w : D.auxiliaryPrimePlaces) →
        GL ι (ResidueField (w.val.adicCompletionIntegers E))) *
        orbitMass (integralAdelicUnitaryGroup E ι)
          (finiteAdelicUnitaryGroup E ι ⧸ V.finiteRationalPoints) * finrank ℂ W := by
  let : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℂ
  obtain ⟨w, hw⟩ := D.auxiliaryPrimePlaces_nonempty
  refine V.finrank_algebraicModularFormsOfLevel_residueLevel_bot ρ
    (fun v : D.auxiliaryPrimePlaces ↦ v.val) Subtype.val_injective ?_ ?_
  · intro j k hjk
    exact D.conjPlace_notMem_auxiliaryPrimePlaces j.property (hjk.symm ▸ k.property)
  · intro g
    refine D.mackeySubgroup_eq_bot_of_le_residueLevel_of_mem_auxiliaryPrimePlaces
      V (fun v : D.auxiliaryPrimePlaces ↦ v.val) ⟨w, hw⟩ hw ?_ le_rfl g
    intro a ha
    rw [Subgroup.mem_bot.mp ha]
    rfl

end TauCeti.OneSidedBound.AdmissibleData

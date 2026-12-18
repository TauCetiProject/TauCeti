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

The chosen auxiliary places of the cyclotomic host are distinct, split, and pairwise
nonconjugate. Trivial reduction at any one of these places makes a residue level free on the
definite unitary group. The dimension of its algebraic modular forms then factors into the
index of the residue subgroup, the mass at integral level, and the dimension of the
archimedean coefficient space. At principal level the index is the order of the finite
reduction group.

The arithmetic application is the calculation of `New.Data.finrank_principalForms_spaceW`
in [lsernau/grh-lean][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/SecondMoment/SpanningTheorem.lean
-/

public section

open IsLocalRing Matrix Module

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {C : NNReal} {x : ℕ} (D : AdmissibleData P C x)

local notation "E" => P.hostField (22 * D.e)

/-- The action of the integral subgroup `K₀` on a quotient of `G_f`, the left multiplication
action of a subgroup, stated for a general CM field. Instance search does not find it in time
for the cyclotomic host field, so it is a local instance here. It is public, since it appears in
the statements below. -/
noncomputable abbrev mulActionIntegralAdelicUnitaryGroupQuotient {F : Type*} [Field F]
    [NumberField F] [NumberField.IsCMField F] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Subgroup (finiteAdelicUnitaryGroup F ι)) :
    MulAction (integralAdelicUnitaryGroup F ι) (finiteAdelicUnitaryGroup F ι ⧸ H) :=
  inferInstance

attribute [local instance] mulActionIntegralAdelicUnitaryGroupQuotient

-- Use the number-field instance to find integrality before searching through field towers.
attribute [local instance 1100] Algebra.IsIntegral.of_finite in
/-- For a residue subgroup trivial at one chosen auxiliary place, the dimension of the forms
is the index of the residue subgroup times the integral-level mass times the coefficient
dimension. -/
theorem finrank_algebraicModularFormsOfLevel_residueLevel_auxiliaryPrimePlaces
    {ι : Type*} [Fintype ι] [DecidableEq ι] (V : FramedHermitianSpace E (1 : ι → ℤˣ))
    {W : Type*} [AddCommMonoid W] [Module ℂ W]
    (ρ : Representation ℂ (infiniteAdelicUnitaryGroup E (1 : ι → ℤˣ)) W)
    (H : Subgroup (∀ w : D.auxiliaryPrimePlaces,
      GL ι (ResidueField (w.val.adicCompletionIntegers E))))
    (i : D.auxiliaryPrimePlaces) (hH : ∀ a ∈ H, a i = 1) :
    (finrank ℂ (V.algebraicModularFormsOfLevel ρ
      (residueLevel E ι (fun w : D.auxiliaryPrimePlaces ↦ w.val) H) 1) : ℚ) =
      H.index * orbitMass (integralAdelicUnitaryGroup E ι)
        (finiteAdelicUnitaryGroup E ι ⧸ V.finiteRationalPoints) * finrank ℂ W := by
  -- The additive group supplies the division-ring instance of Module.Free and
  -- has the given AddCommMonoid as its underlying monoid by construction.
  let : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℂ
  refine V.finrank_algebraicModularFormsOfLevel_residueLevel ρ
    (fun v : D.auxiliaryPrimePlaces ↦ v.val) H Subtype.val_injective ?_ ?_
  · intro j k hjk
    exact D.conjPlace_notMem_auxiliaryPrimePlaces j.property (hjk.symm ▸ k.property)
  · exact D.mackeySubgroup_eq_bot_of_le_residueLevel_of_mem_auxiliaryPrimePlaces
      V (fun v : D.auxiliaryPrimePlaces ↦ v.val) i i.property hH le_rfl

attribute [local instance 1100] Algebra.IsIntegral.of_finite in
/-- The principal forms on a definite framed space have dimension equal to the order of the
chosen-place reduction group times the integral-level mass times the coefficient dimension. -/
theorem finrank_algebraicModularFormsOfLevel_residueLevel_auxiliaryPrimePlaces_bot
    {ι : Type*} [Fintype ι] [DecidableEq ι] (V : FramedHermitianSpace E (1 : ι → ℤˣ))
    {W : Type*} [AddCommMonoid W] [Module ℂ W]
    (ρ : Representation ℂ (infiniteAdelicUnitaryGroup E (1 : ι → ℤˣ)) W) :
    (finrank ℂ (V.algebraicModularFormsOfLevel ρ
      (residueLevel E ι (fun w : D.auxiliaryPrimePlaces ↦ w.val) ⊥) 1) : ℚ) =
      Nat.card ((w : D.auxiliaryPrimePlaces) →
        GL ι (ResidueField (w.val.adicCompletionIntegers E))) *
        orbitMass (integralAdelicUnitaryGroup E ι)
          (finiteAdelicUnitaryGroup E ι ⧸ V.finiteRationalPoints) * finrank ℂ W := by
  obtain ⟨w, hw⟩ := D.auxiliaryPrimePlaces_nonempty
  let i : D.auxiliaryPrimePlaces := ⟨w, hw⟩
  simpa only [Subgroup.index_bot] using
    D.finrank_algebraicModularFormsOfLevel_residueLevel_auxiliaryPrimePlaces V ρ ⊥
      i (fun a ha ↦ congrFun (Subgroup.mem_bot.mp ha) i)

end TauCeti.OneSidedBound.AdmissibleData

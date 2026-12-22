/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.SecondMoment.Filling
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.FreeLevel
import TauCeti.GroupTheory.DoubleCoset.Finite
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.StandardClassCount

/-!
# The forms of the level of filling data

Let `S` be filling data over the CM field `E`, with level `K_X` on the standard definite space
`X₀` of rank `k = #κ`. The rational classes `G(E) \ G_f / K_X` of the level are finite in number,
since every level of `G_f` has finite index in the stabiliser `K₀` of the standard lattice and the
classes of `K₀` are finite. The level is free, so for any coefficient representation `W` of the
infinite part, evaluation at representatives of the classes identifies the forms on `X₀` of level
`K_X` with coefficients in `W` with the families of vectors of `W` indexed by the classes. Their
dimension is the number of classes times `dim W`, which is positive when `W ≠ 0`.

## Main results

* `TauCeti.IsUnitaryLevel.finite_doubleCosetQuotient_standard`: a level of `G_f` has finitely many
  rational classes on the standard space.
* `TauCeti.SecondMoment.Filling.levelForms`: the forms on `X₀` of level `K_X`.
* `TauCeti.SecondMoment.Filling.levelFormsEvalEquiv`: evaluation at class representatives.
* `TauCeti.SecondMoment.Filling.finrank_levelForms`, `finrank_levelForms_pos`: the dimension is
  `#Classes · dim W`, and it is positive for `W ≠ 0`.

## Provenance

These statements follow the Lean project grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC) at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, file
`grh/src/New/Spanning/Unfolding/PoincareSeries.lean` (`New.Filling.Fits.sourceFormCoords` and
`New.Filling.Fits.finrank_levelSpace_eq_sourceDim`). There the coefficient space is the weight of
the Bessel systems; here it is any representation.
-/

public section

open Matrix Module NumberField

namespace TauCeti

namespace IsUnitaryLevel

variable {E ι : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι]
  {K : Subgroup (finiteAdelicUnitaryGroup E ι)}

open FramedHermitianSpace in
/-- **A level has finitely many rational classes** on the standard definite space: it has finite
index in the stabiliser `K₀` of the standard lattice, whose classes are finite in number because
the norm of the different lies in the different. -/
theorem finite_doubleCosetQuotient_standard (hK : IsUnitaryLevel K) :
    Finite (DoubleCoset.Quotient
      ((FramedHermitianSpace.standard E ι).finiteRationalPoints :
        Set (finiteAdelicUnitaryGroup E ι)) K) := by
  have hN : Ideal.absNorm (differentIdeal ℤ (𝓞 E)) ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact differentIdeal_ne_bot
  have := (finite_and_natCard_doubleCosetQuotient_standard_le_of_mem_differentIdeal (ι := ι) hN
    (Ideal.absNorm_mem _)).1
  have : K.IsFiniteRelIndex (integralAdelicUnitaryGroup E ι) := ⟨hK.relIndex_ne_zero⟩
  exact finite_doubleCoset_of_le hK.le_integralAdelicUnitaryGroup

end IsUnitaryLevel

namespace SecondMoment.Filling

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ϱ : ℕ}
  {κ : Type*} [Fintype κ] [DecidableEq κ]
  [MeasurableSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))]
  {μ μq : MeasureTheory.Measure (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))}
  (S : Filling E ϱ κ μ μq)
  {W : Type*} [AddCommGroup W] [Module ℂ W]
  (ρ : Representation ℂ (infiniteAdelicUnitaryGroup E (1 : κ → ℤˣ)) W)

/-- The rational classes `G(E) \ G_f / K_X` of the level of the filling data. -/
abbrev Classes : Type _ :=
  DoubleCoset.Quotient
    ((FramedHermitianSpace.standard E κ).finiteRationalPoints :
      Set (finiteAdelicUnitaryGroup E κ)) S.level

instance finite_classes : Finite S.Classes :=
  S.isUnitaryLevel.finite_doubleCosetQuotient_standard

/-- The **forms of the level** `K_X`: the algebraic modular forms on the standard definite space
`X₀` with coefficients in `W` that are invariant under `K_X`. -/
noncomputable abbrev levelForms : Submodule ℂ (Representation.coindV
    (FramedHermitianSpace.standard E κ).finiteRationalEmbedding
    ((FramedHermitianSpace.standard E κ).coefficientRep ρ)) :=
  (FramedHermitianSpace.standard E κ).algebraicModularFormsOfLevel ρ S.level 1

/-- **Evaluation at class representatives** identifies the forms of the level with the families of
coefficient vectors indexed by the classes, the level being free. -/
noncomputable def levelFormsEvalEquiv (c : S.Classes → finiteAdelicUnitaryGroup E κ)
    (hc : ∀ q, DoubleCoset.mk _ _ (c q) = q) : S.levelForms ρ ≃ₗ[ℂ] (S.Classes → W) :=
  (FramedHermitianSpace.standard E κ).algebraicModularFormsOfLevelEvalEquiv ρ
    S.isUnitaryLevel.isOpen c hc fun q ↦ S.free (c q)

/-- The equivalence evaluates a form at the chosen representative. -/
@[simp]
theorem levelFormsEvalEquiv_apply (c : S.Classes → finiteAdelicUnitaryGroup E κ)
    (hc : ∀ q, DoubleCoset.mk _ _ (c q) = q) (φ : S.levelForms ρ) (q : S.Classes) :
    S.levelFormsEvalEquiv ρ c hc φ q = φ.val.val (c q) :=
  FramedHermitianSpace.algebraicModularFormsOfLevelEvalEquiv_apply _ ρ _ c hc _ φ q

/-- **The dimension of the forms of the level** is the number of classes times `dim W`. -/
theorem finrank_levelForms :
    finrank ℂ (S.levelForms ρ) = Nat.card S.Classes * finrank ℂ W :=
  (FramedHermitianSpace.standard E κ).finrank_algebraicModularFormsOfLevel_eq_natCard_mul ρ
    S.isUnitaryLevel.isOpen S.free

/-- **The forms of the level are nonzero** when `W` is a nonzero finite-dimensional space: there is
at least one class, and finitely many. -/
theorem finrank_levelForms_pos [FiniteDimensional ℂ W] [Nontrivial W] :
    0 < finrank ℂ (S.levelForms ρ) := by
  have : Nonempty S.Classes := ⟨DoubleCoset.mk _ _ 1⟩
  rw [S.finrank_levelForms ρ]
  exact Nat.mul_pos Nat.card_pos finrank_pos

end SecondMoment.Filling

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.SourceForms
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.IntegralForms.FreeLevel
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.IntegralForms.Lattice
import TauCeti.Algebra.Module.Lattice.ValuationRing
import TauCeti.Analysis.Normed.Ring.IntegralScalars

/-!
# The integral source forms of an admissible datum

Let `j : ℂ → F` be an embedding into an ultrametric normed field over `ℚ_[p]`, for instance
`ℂ → ℂ_[p]`, and let `𝒪 ⊆ ℂ` be the valuation ring `{z | ‖j z‖ ≤ 1}`. The integral source forms are
the source forms whose value at every finite adelic point `g` has Weyl gauge at most `1` at `g`.
The source level consists of integral points, so it is integral at every prime. The integral source
forms are therefore the source forms whose values at representatives of the classes that are
integral at the primes induced by `j` and the conjugates of the embeddings of the CM type have
coordinates in `𝒪`. They are a full lattice in the source forms, so they are a free `𝒪`-module whose
rank is the dimension of the source forms. As the source level is free, every family of coordinate
vectors over `𝒪` occurs.

## Main definitions

* `TauCeti.OneSidedBound.AdmissibleData.integralSourceForms`: the `𝒪`-module of the integral source
  forms.
* `TauCeti.OneSidedBound.AdmissibleData.integralSourceFormsAt`: the `𝒪`-module of the source forms
  integral at a base point `d`.
* `TauCeti.OneSidedBound.AdmissibleData.sourceFormOfIntegralValues`: the source form with given
  `𝒪`-valued coordinates at representatives of the classes.

## Main results

* `TauCeti.OneSidedBound.AdmissibleData.mem_integralSourceForms_iff_forall_rep`: integrality of a
  source form is tested on the coordinates of its values at integral representatives.
* `TauCeti.OneSidedBound.AdmissibleData.isFullLattice_integralSourceForms`: the integral source
  forms are a full lattice in the source forms.
* `TauCeti.OneSidedBound.AdmissibleData.finrank_integralSourceForms`: their rank is the dimension of
  the source forms.
* `TauCeti.OneSidedBound.AdmissibleData.range_sourceFormOfIntegralValues`: the forms
  `sourceFormOfIntegralValues` at integral representatives are exactly the integral source forms.

## Provenance

This follows `New.Data.integralSourceForms` of
`grh/src/New/UpperBound/Divisibility/MarkedPrimes.lean`, and `New.Columns.sourceFormOfValues` and
`New.Columns.range_sourceFormOfValues` of `grh/src/New/UpperBound/Divisibility/HeckeEdges.lean`, in
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) (Apache 2.0, Copyright 2026 Anthropic, PBC)
at revision `72fead102f663d5c7a407964a13dc0cf9d977207`.
-/

public section

open NumberField TauCeti.DualWeylModule
open scoped NNReal

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ} (D : AdmissibleData P vacuumBound x)
  [DecidableEq (InfinitePlace (P.hostField (22 * D.e)))]
  [∀ τ : InfinitePlace (P.hostField (22 * D.e)),
    DecidableEq (BoundedSSYT ((3 : ℕ) ^ D.e' + 1 - 2 ^ D.e) (D.sourceWeightDiagram τ))]
  {F : Type*} [NormedField F] [IsUltrametricDist F] (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] F]
  (j : ℂ →+* F)

local notation "𝒪" => RingHom.integralScalarSubring j
local notation "E" => P.hostField (22 * D.e)
local notation "n₀" => ((3 : ℕ) ^ D.e' + 1 - 2 ^ D.e)
local notation "Φ" => P.hostCMType (22 * D.e)
local notation "X₀" => FramedHermitianSpace.standard (P.hostField (22 * D.e)) (Fin n₀)

/-- The **integral source forms**: the `𝒪`-module of the source forms of gauge at most `1` at the
base point `1`. -/
noncomputable abbrev integralSourceForms : Submodule 𝒪 D.sourceForms :=
  (Φ).integralFormsOfLevel D.sourceWeightDiagram 0 p j D.sourceLevel 1

/-- The `𝒪`-module of **source forms integral at a base point `d`**: those whose value at every
finite adelic point `g` has Weyl gauge at most `1` at `g * d`. -/
noncomputable def integralSourceFormsAt (d : finiteAdelicUnitaryGroup E (Fin n₀)) :
    Submodule 𝒪 D.sourceForms :=
  (Φ).integralFormsOfLevelAt D.sourceWeightDiagram 0 p j D.sourceLevel 1 d

/-- The defining equation of `integralSourceFormsAt` as a `CMType.integralFormsOfLevelAt`. -/
theorem integralSourceFormsAt_def (d : finiteAdelicUnitaryGroup E (Fin n₀)) :
    D.integralSourceFormsAt p j d =
      (Φ).integralFormsOfLevelAt D.sourceWeightDiagram 0 p j D.sourceLevel 1 d :=
  (rfl)

/-- At the base point `1`, `integralSourceFormsAt` is `integralSourceForms`. -/
@[simp]
theorem integralSourceFormsAt_one :
    D.integralSourceFormsAt p j 1 = D.integralSourceForms p j :=
  (Φ).integralFormsOfLevelAt_one D.sourceWeightDiagram 0 p j D.sourceLevel 1

/-- Membership in `integralSourceFormsAt` is the Weyl gauge bound at `g * d` for all `g`. -/
@[simp]
theorem mem_integralSourceFormsAt {d : finiteAdelicUnitaryGroup E (Fin n₀)} {φ : D.sourceForms} :
    φ ∈ D.integralSourceFormsAt p j d ↔
      ∀ g, weylGauge (N := fun _ ↦ n₀) j D.sourceWeightDiagram 0
        (finiteAdelicUnitaryGroup.padicComponents p fun τ ↦
          j.comp (ComplexEmbedding.conjugate ((Φ).embedding τ)))
        (g * d) (φ.val.val g).coords ≤ 1 :=
  (Φ).mem_integralFormsOfLevelAt D.sourceWeightDiagram 0 p j

/-- A source form is integral exactly when its values at representatives `c q` of the classes have
coordinates in `𝒪`, if the representatives are integral at the primes induced by `j` and the
conjugates of the embeddings of the CM type. -/
theorem mem_integralSourceForms_iff_forall_rep
    {c : DoubleCoset.Quotient ((X₀).finiteRationalPoints :
      Set (finiteAdelicUnitaryGroup E (Fin n₀))) D.sourceLevel →
        finiteAdelicUnitaryGroup E (Fin n₀)}
    (hc : ∀ q, DoubleCoset.mk (X₀).finiteRationalPoints D.sourceLevel (c q) = q)
    (hcp : ∀ q, c q ∈ finiteAdelicUnitaryGroup.integralOn E (Fin n₀) (Set.range fun τ ↦
      (j.comp (ComplexEmbedding.conjugate ((Φ).embedding τ))).padicPrime p))
    {φ : D.sourceForms} :
    φ ∈ D.integralSourceForms p j ↔ ∀ q A, (φ.val.val (c q)).coords A ∈ 𝒪 :=
  (Φ).mem_integralFormsOfLevel_iff_forall_rep D.sourceWeightDiagram 0 p j
    (D.isUnitaryLevel_sourceLevel.le_integralAdelicUnitaryGroup.trans
      (finiteAdelicUnitaryGroup.integralAdelicUnitaryGroup_le_integralOn _)) hc hcp

/-- **The integral source forms are a full lattice** in the source forms. In particular, if `b` is
an `𝒪`-basis of them, then `b.extendOfIsFullLattice ℂ` is the same family as a complex basis of the
source forms. -/
instance isFullLattice_integralSourceForms :
    Submodule.IsFullLattice (V := D.sourceForms) ℂ (D.integralSourceForms p j) :=
  (Φ).isFullLattice_integralFormsOfLevel D.sourceWeightDiagram 0 p j
    D.isUnitaryLevel_sourceLevel.isOpen 1

/-- The integral source forms are a finitely generated `𝒪`-module. -/
instance finite_integralSourceForms : Module.Finite 𝒪 (D.integralSourceForms p j) :=
  Submodule.IsLattice.finite (V := D.sourceForms) ℂ _

/-- The integral source forms are a free `𝒪`-module. -/
instance free_integralSourceForms : Module.Free 𝒪 (D.integralSourceForms p j) :=
  Submodule.IsLattice.free_of_valuationRing (V := D.sourceForms) ℂ _

/-- The rank of the integral source forms over `𝒪` is the dimension of the source forms. -/
theorem finrank_integralSourceForms :
    Module.finrank 𝒪 (D.integralSourceForms p j) = Module.finrank ℂ D.sourceForms :=
  Submodule.IsFullLattice.finrank_eq (V := D.sourceForms) ℂ _

/-- The source form whose values at the representatives `c q` of the classes have the given
coordinates in `𝒪`, as an `𝒪`-linear map of these families. -/
noncomputable abbrev sourceFormOfIntegralValues
    {c : DoubleCoset.Quotient ((X₀).finiteRationalPoints :
      Set (finiteAdelicUnitaryGroup E (Fin n₀))) D.sourceLevel →
        finiteAdelicUnitaryGroup E (Fin n₀)}
    (hc : ∀ q, DoubleCoset.mk (X₀).finiteRationalPoints D.sourceLevel (c q) = q) :
    (DoubleCoset.Quotient ((X₀).finiteRationalPoints :
      Set (finiteAdelicUnitaryGroup E (Fin n₀))) D.sourceLevel →
        (∀ τ, BoundedSSYT n₀ (D.sourceWeightDiagram τ)) → 𝒪) →ₗ[𝒪] D.sourceForms :=
  (Φ).formOfIntegralValues D.sourceWeightDiagram 0 j D.isUnitaryLevel_sourceLevel.isOpen hc
    fun q ↦ D.mackeySubgroup_sourceLevel_eq_bot (c q)

/-- The source forms with prescribed values in `𝒪` at representatives of the classes that are
integral at the primes induced by `j` and the conjugates of the embeddings of the CM type are
exactly the integral source forms. -/
theorem range_sourceFormOfIntegralValues
    {c : DoubleCoset.Quotient ((X₀).finiteRationalPoints :
      Set (finiteAdelicUnitaryGroup E (Fin n₀))) D.sourceLevel →
        finiteAdelicUnitaryGroup E (Fin n₀)}
    (hc : ∀ q, DoubleCoset.mk (X₀).finiteRationalPoints D.sourceLevel (c q) = q)
    (hcp : ∀ q, c q ∈ finiteAdelicUnitaryGroup.integralOn E (Fin n₀) (Set.range fun τ ↦
      (j.comp (ComplexEmbedding.conjugate ((Φ).embedding τ))).padicPrime p)) :
    (D.sourceFormOfIntegralValues j hc).range = D.integralSourceForms p j :=
  (Φ).range_formOfIntegralValues D.sourceWeightDiagram 0 p j _ hc _
    (D.isUnitaryLevel_sourceLevel.le_integralAdelicUnitaryGroup.trans
      (finiteAdelicUnitaryGroup.integralAdelicUnitaryGroup_le_integralOn _)) hcp

end TauCeti.OneSidedBound.AdmissibleData

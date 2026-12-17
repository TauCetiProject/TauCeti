/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.SourceForms
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.IntegralForms

/-!
# The integral source forms of an admissible datum

Let `j : ℂ → F` be an embedding into an ultrametric normed field over `ℚ_[p]`, for instance
`ℂ → ℂ_[p]`, and let `𝒪 ⊆ ℂ` be the valuation ring `{z | ‖j z‖ ≤ 1}`. The integral source forms are
the source forms whose value at every finite adelic point `g` has Weyl gauge at most `1` at `g`.
The source level consists of integral points, so it is integral at every prime. The integral source
forms are therefore the source forms whose values at representatives of the classes that are
integral at the primes induced by `j` and the conjugates of the embeddings of the CM type have
coordinates in `𝒪`.

## Main definitions

* `TauCeti.OneSidedBound.AdmissibleData.integralSourceForms`: the `𝒪`-module of the integral source
  forms.

## Main results

* `TauCeti.OneSidedBound.AdmissibleData.mem_integralSourceForms_iff_forall_rep`: integrality of a
  source form is tested on the coordinates of its values at integral representatives.

## Provenance

This follows `New.Data.integralSourceForms` of
`grh/src/New/UpperBound/Divisibility/MarkedPrimes.lean` in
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
  (Φ).integralFormsOfLevel D.sourceWeightDiagram 0 p j D.sourceLevel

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

end TauCeti.OneSidedBound.AdmissibleData

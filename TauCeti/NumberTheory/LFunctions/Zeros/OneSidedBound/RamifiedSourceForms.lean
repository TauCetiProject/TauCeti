/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.SourceForms
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.LevelPrime.SourceFixedSpace
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.RowLevel.Scalar
import TauCeti.NumberTheory.ModularForms.ThetaLift.RamifiedCodimension

/-!
# The ramified source forms of an admissible datum

For each place `w` of the selected level factor `πN` of an admissible datum, fix a *scaling* at
`w`: an integral norm-one scalar that is `1` away from `w` and its conjugate and whose powers
return to the source level exactly at the multiples of `N - 1`. Right translation by it acts on
the source forms with order dividing `N - 1`. The *ramified source forms* are the source forms
whose `N - 1` translates by the powers of the scaling at `w` sum to `0`, for every such `w`.

They are the source space of the spanning setup of the datum, carried to the target forms by the
normalised Poincaré translates. A scaling translation has order dividing `N - 1`, so the source
forms split into its fixed forms and the kernel of the sum of its powers: the share `1 / (N - 1)`
of fixed forms at each `w` bounds the codimension of the ramified source forms.

## Main definitions

* `TauCeti.OneSidedBound.AdmissibleData.scalingGenerator`: the chosen scaling at a place of the
  selected level factor.
* `TauCeti.OneSidedBound.AdmissibleData.scalingAction`: right translation of the source forms by
  the chosen scaling.
* `TauCeti.OneSidedBound.AdmissibleData.ramifiedSourceForms`: the ramified source forms.

## Main results

* `TauCeti.OneSidedBound.AdmissibleData.integralScalar_scalingGenerator_mem_centralizer`: the
  scalar matrix of the chosen scaling centralizes the source level.
* `TauCeti.OneSidedBound.AdmissibleData.scalingGenerator_apply_of_ne`: the chosen scaling is `1`
  away from its place and the conjugate place.
* `TauCeti.OneSidedBound.AdmissibleData.integralScalar_scalingGenerator_pow_mem_sourceLevel_iff`:
  its powers return to the source level exactly at the multiples of `N - 1`.
* `TauCeti.OneSidedBound.AdmissibleData.scalingAction_pow_eq_one`: its translation has order
  dividing `N - 1`.
* `TauCeti.OneSidedBound.AdmissibleData.finrank_ker_one_sub_scalingAction`: the forms fixed by
  it are a share `1 / (N - 1)` of the source forms.
* `TauCeti.OneSidedBound.AdmissibleData.mem_ramifiedSourceForms_iff`: membership in the
  ramified source forms.
* `TauCeti.OneSidedBound.AdmissibleData.le_finrank_ramifiedSourceForms`: the ramified source forms
  keep at least the share `1 - f / (N - 1)` of the source forms, `f` the number of infinite
  places of the host.

## Provenance

This follows `New.Data.IsScalingAt`, `New.Data.scalingGenerator`, `New.Data.centralRep`,
`New.Data.centralRep_scalingGenerator_pow_eq_one`, `New.Data.ramifiedSourceForms` and
`New.Data.le_finrank_ramifiedSourceForms` of
`grh/src/New/UpperBound/Size/ShortColumns.lean` in
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) (Apache 2.0, Copyright 2026 Anthropic, PBC)
at revision `72fead102f663d5c7a407964a13dc0cf9d977207`.
-/

public section
noncomputable section

open Ideal IsDedekindDomain Module NumberField TauCeti.DualWeylModule
open scoped NNReal

namespace TauCeti.OneSidedBound.AdmissibleData

open finiteAdelicUnitaryGroup FiniteAdeleRing

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ} (D : AdmissibleData P vacuumBound x)

local notation "E" => P.hostField (22 * D.e)
local notation "n₀" => ((3 : ℕ) ^ D.e' + 1 - 2 ^ D.e)
local notation "X₀" => FramedHermitianSpace.standard (P.hostField (22 * D.e)) (Fin n₀)

variable [DecidableEq (InfinitePlace (P.hostField (22 * D.e)))]
  [∀ τ : InfinitePlace (P.hostField (22 * D.e)),
    DecidableEq (BoundedSSYT ((3 : ℕ) ^ D.e' + 1 - 2 ^ D.e) (D.sourceWeightDiagram τ))]

/-- The source forms are an additive group, as a submodule: the instance under which the period
theorem of the source level is stated. Without it, instance search for the subtraction in
`1 - D.scalingAction w` times out. -/
instance instAddCommGroupSourceForms : AddCommGroup D.sourceForms := Submodule.addCommGroup _

/-! ### The chosen scalings -/

/-- The **chosen scaling** at a place `w` of the selected level factor `πN`: an integral norm-one
scalar that is `1` away from `w` and its conjugate, whose powers return to the source level
exactly at the multiples of `N - 1`. -/
def scalingGenerator (w : D.levelPrimePlaces) : unitary (integralAdeles (𝓞 E) E) :=
  (D.exists_integralScalar_finrank_ker_one_sub_eq D.sourceRow X₀ D.sourceWeightRep
    w.property).choose

/-- The defining properties of the chosen scaling at `w`: its scalar matrix centralizes the
source level, it is `1` away from `w` and its conjugate, and its powers lie in the source level
exactly at the multiples of `N - 1`. -/
private theorem scalingGenerator_spec (w : D.levelPrimePlaces) :
    ∃ _ : integralScalar E (Fin n₀) (D.scalingGenerator w) ∈
        Subgroup.centralizer (D.sourceLevel : Set (finiteAdelicUnitaryGroup E (Fin n₀))),
      (∀ v, v ≠ w.val → v ≠ w.val.conjPlace →
        ((D.scalingGenerator w : integralAdeles (𝓞 E) E) : FiniteAdeleRing (𝓞 E) E) v = 1) ∧
      ∀ n : ℕ, (integralScalar E (Fin n₀) (D.scalingGenerator w)) ^ n ∈ D.sourceLevel ↔
        D.N - 1 ∣ n := by
  obtain ⟨hz, hsupp, hpow, -⟩ := (D.exists_integralScalar_finrank_ker_one_sub_eq D.sourceRow X₀
    D.sourceWeightRep w.property).choose_spec
  rw [D.sourceLevel_def]
  exact ⟨hz, hsupp, hpow⟩

/-- The scalar matrix of the chosen scaling at `w` centralizes the source level. -/
theorem integralScalar_scalingGenerator_mem_centralizer (w : D.levelPrimePlaces) :
    integralScalar E (Fin n₀) (D.scalingGenerator w) ∈
      Subgroup.centralizer (D.sourceLevel : Set (finiteAdelicUnitaryGroup E (Fin n₀))) :=
  (D.scalingGenerator_spec w).choose

/-- The chosen scaling at `w` is `1` away from `w` and its conjugate. -/
theorem scalingGenerator_apply_of_ne (w : D.levelPrimePlaces) {v : HeightOneSpectrum (𝓞 E)}
    (hv : v ≠ w.val) (hv' : v ≠ w.val.conjPlace) :
    ((D.scalingGenerator w : integralAdeles (𝓞 E) E) : FiniteAdeleRing (𝓞 E) E) v = 1 :=
  (D.scalingGenerator_spec w).choose_spec.1 v hv hv'

/-- The powers of the scalar matrix of the chosen scaling at `w` lie in the source level exactly
at the multiples of `N - 1`. -/
theorem integralScalar_scalingGenerator_pow_mem_sourceLevel_iff (w : D.levelPrimePlaces)
    (n : ℕ) : (integralScalar E (Fin n₀) (D.scalingGenerator w)) ^ n ∈ D.sourceLevel ↔
      D.N - 1 ∣ n :=
  (D.scalingGenerator_spec w).choose_spec.2 n

/-- The return period of the chosen scalar is independent of the rank and the marked row:
the scalar has to satisfy the same two principal congruences at every row level. -/
theorem integralScalar_scalingGenerator_pow_mem_rowUnitaryLevel_iff
    {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) (w : D.levelPrimePlaces) (n : ℕ) :
    (integralScalar E ι (D.scalingGenerator w)) ^ n ∈
      rowUnitaryLevel E (Ideal.span {D.auxiliaryLevelFactor}) (Ideal.span {D.πN}) i ↔
      D.N - 1 ∣ n := by
  let : Nonempty ι := ⟨i⟩
  let : Nonempty (Fin n₀) := ⟨D.sourceRow⟩
  rw [← D.integralScalar_scalingGenerator_pow_mem_sourceLevel_iff w n, D.sourceLevel_def]
  simp only [← map_pow, integralScalar_mem_rowUnitaryLevel_iff,
    integralScalar_mem_principalUnitaryLevel_iff]

/-- The scalar matrix of the chosen scaling at `w`, as an element of the centralizer of the
source level. -/
def sourceScaling (w : D.levelPrimePlaces) :
    Subgroup.centralizer (D.sourceLevel : Set (finiteAdelicUnitaryGroup E (Fin n₀))) :=
  ⟨integralScalar E (Fin n₀) (D.scalingGenerator w),
    D.integralScalar_scalingGenerator_mem_centralizer w⟩

@[simp]
theorem coe_sourceScaling (w : D.levelPrimePlaces) :
    (D.sourceScaling w : finiteAdelicUnitaryGroup E (Fin n₀)) =
      integralScalar E (Fin n₀) (D.scalingGenerator w) :=
  (rfl)

/-- **Right translation by the chosen scaling** at `w` on the source forms. -/
def scalingAction (w : D.levelPrimePlaces) : Module.End ℂ D.sourceForms :=
  (X₀).algebraicModularFormsOfLevelCentralizerAction D.sourceWeightRep 1 (D.sourceScaling w)

/-- The translation by the chosen scaling at `w` is the centralizer action of its scalar matrix
on the forms of the source level with trivial character. -/
theorem scalingAction_def (w : D.levelPrimePlaces) : D.scalingAction w =
    (X₀).algebraicModularFormsOfLevelCentralizerAction D.sourceWeightRep 1 (D.sourceScaling w) :=
  (rfl)

/-- On values, the chosen scaling acts by right translation by its scalar matrix. -/
theorem scalingAction_apply (w : D.levelPrimePlaces) (f : D.sourceForms)
    (g : finiteAdelicUnitaryGroup E (Fin n₀)) :
    (D.scalingAction w f).val.val g =
      f.val.val (g * integralScalar E (Fin n₀) (D.scalingGenerator w)) :=
  (X₀).algebraicModularFormsOfLevelCentralizerAction_apply D.sourceWeightRep 1 _ f g

/-- Translation by the chosen scaling has order dividing `N - 1`. -/
theorem scalingAction_pow_eq_one (w : D.levelPrimePlaces) :
    D.scalingAction w ^ (D.N - 1) = 1 := by
  have hz : (D.sourceScaling w : finiteAdelicUnitaryGroup E (Fin n₀)) ^ (D.N - 1) ∈
      D.sourceLevel := by
    rw [coe_sourceScaling, integralScalar_scalingGenerator_pow_mem_sourceLevel_iff]
  have h := (X₀).algebraicModularFormsOfLevelCentralizerAction_pow_eq_smul D.sourceWeightRep 1
    (D.sourceScaling w) hz
  rwa [MonoidHom.one_apply, one_smul] at h

/-- The chosen scaling translations commute on source forms. -/
theorem commute_scalingAction (v w : D.levelPrimePlaces) :
    Commute (D.scalingAction v) (D.scalingAction w) := by
  have h : Commute (D.sourceScaling v) (D.sourceScaling w) := by
    rw [← Submonoid.commute_coe_coe, coe_sourceScaling]
    exact commute_integralScalar _ _
  rw [scalingAction_def, scalingAction_def]
  exact h.map _

/-- The period theorem of a scaling, stated at a level equal to the source level, holds at the
source level. -/
private theorem finrank_ker_one_sub_of_eq (z : unitary (integralAdeles (𝓞 E) E))
    {K : Subgroup (finiteAdelicUnitaryGroup E (Fin n₀))} (hK : K = D.sourceLevel)
    (hz : integralScalar E (Fin n₀) z ∈ Subgroup.centralizer (K : Set _))
    (h : let F := (X₀).algebraicModularFormsOfLevel D.sourceWeightRep K 1
      let _ : AddCommGroup F := F.addCommGroup
      (D.N - 1) * finrank ℂ (LinearMap.ker ((1 : Module.End ℂ F) -
        (X₀).algebraicModularFormsOfLevelCentralizerAction D.sourceWeightRep 1 ⟨_, hz⟩)) =
        finrank ℂ F) :
    (D.N - 1) * finrank ℂ (LinearMap.ker ((1 : Module.End ℂ D.sourceForms) -
      (X₀).algebraicModularFormsOfLevelCentralizerAction D.sourceWeightRep 1 ⟨_, hK ▸ hz⟩)) =
      finrank ℂ D.sourceForms := by
  subst hK
  exact h

/-- **The forms fixed by the chosen scaling** at `w` are a share `1 / (N - 1)` of the source
forms, in multiplicative form. -/
theorem finrank_ker_one_sub_scalingAction (w : D.levelPrimePlaces) :
    (D.N - 1) * finrank ℂ (LinearMap.ker (1 - D.scalingAction w)) = finrank ℂ D.sourceForms := by
  obtain ⟨hz, -, -, h⟩ := (D.exists_integralScalar_finrank_ker_one_sub_eq D.sourceRow X₀
    D.sourceWeightRep w.property).choose_spec
  exact D.finrank_ker_one_sub_of_eq (D.scalingGenerator w) D.sourceLevel_def.symm hz h

/-! ### The ramified source forms -/

/-- The **ramified source forms**: the source forms whose `N - 1` translates by the powers of the
chosen scaling at `w` sum to `0`, for every place `w` of the selected level factor `πN`. -/
def ramifiedSourceForms : Submodule ℂ D.sourceForms :=
  ⨅ w : D.levelPrimePlaces,
    LinearMap.ker (∑ k ∈ Finset.range (D.N - 1), D.scalingAction w ^ k)

/-- The ramified source forms are the intersection over `w` of the kernels of the sums of the
first `N - 1` powers of the translation by the chosen scaling at `w`. -/
theorem ramifiedSourceForms_def :
    D.ramifiedSourceForms =
      ⨅ w : D.levelPrimePlaces,
        LinearMap.ker (∑ k ∈ Finset.range (D.N - 1), D.scalingAction w ^ k) :=
  (rfl)

/-- A source form is ramified exactly when, at every place `w` of the selected level factor, its
translates by the powers `z_w ^ k`, `0 ≤ k < N - 1`, of the chosen scaling sum to `0`. -/
theorem mem_ramifiedSourceForms_iff {f : D.sourceForms} :
    f ∈ D.ramifiedSourceForms ↔
      ∀ w : D.levelPrimePlaces, (∑ k ∈ Finset.range (D.N - 1), D.scalingAction w ^ k) f = 0 :=
  Submodule.mem_iInf _

/-! ### The codimension of the ramified source forms -/

/-- **The codimension of the ramified source forms**: they keep at least the share
`1 - f / (N - 1)` of the source forms, where `f` is the number of infinite places of the host,
one ramification condition for each place of the selected level factor. -/
theorem le_finrank_ramifiedSourceForms :
    (1 - (Fintype.card (InfinitePlace E) : ℝ) / (D.N - 1)) * finrank ℂ D.sourceForms ≤
      finrank ℂ D.ramifiedSourceForms := by
  rw [ramifiedSourceForms_def]
  refine TauCeti.OneSidedBound.le_finrank_ramifiedSourceForms D.scalingAction
    D.prime_N.one_lt.le ((Fintype.card_coe _).trans D.card_levelPrimePlaces).le
    D.scalingAction_pow_eq_one fun w ↦ ?_
  -- The fixed submodule of `z` is the kernel of `z - 1`, which is that of `1 - z`.
  rw [LinearMap.fixedSubmodule_eq_ker, ← LinearMap.ker_neg, neg_sub, ← Module.End.one_eq_id]
  exact (D.finrank_ker_one_sub_scalingAction w).le

end TauCeti.OneSidedBound.AdmissibleData

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Action.WithOne
public import TauCeti.Dynamics.Ergodic.Action.AEInvariants
public import TauCeti.Dynamics.Ergodic.Action.Factor

/-!
# Measure-theoretic objects of a semigroup action with an identity adjoined

An action of a semigroup `S` on `X` extends to a monoid action of `WithOne S`, the adjoined
identity acting trivially (`TauCeti.instMulActionWithOne`). The following measure-theoretic objects
are unchanged by this extension, since the identity imposes no condition, so results stated for
measure-preserving monoid actions apply to actions of a bare semigroup through `WithOne S`:

* `TauCeti.smulInvariantMeasure_withOne_iff`, `TauCeti.ergodicSMul_withOne_iff`: invariance and
  ergodicity of a measure;
* `TauCeti.aeSMulInvariants_withOne`: the invariant σ-algebra;
* `TauCeti.isFactorMapSMul_withOne_iff`: factor maps.
-/

public section

namespace TauCeti

open MeasureTheory Filter Set

variable {S X Y : Type*} [Semigroup S]

section Action

variable [SemigroupAction S X] [MeasurableSpace X] {μ : Measure X}

/-- The extended action is measurable when the semigroup action is. -/
instance instMeasurableConstSMulWithOne [MeasurableConstSMul S X] :
    MeasurableConstSMul (WithOne S) X :=
  ⟨(forall_withOne_smul_iff (P := Measurable) measurable_id).2
    MeasurableConstSMul.measurable_const_smul⟩

/-- A measure is invariant under the extended action exactly when it is invariant under the
semigroup action. -/
theorem smulInvariantMeasure_withOne_iff :
    SMulInvariantMeasure (WithOne S) X μ ↔ SMulInvariantMeasure S X μ := by
  simp only [smulInvariantMeasure_iff]
  exact forall_withOne_smul_iff (P := fun f ↦ ∀ ⦃s⦄, MeasurableSet s → μ (f ⁻¹' s) = μ s)
    fun _ _ ↦ rfl

/-- A measure invariant under the semigroup action is invariant under the extended action. -/
instance instSMulInvariantMeasureWithOne [SMulInvariantMeasure S X μ] :
    SMulInvariantMeasure (WithOne S) X μ :=
  smulInvariantMeasure_withOne_iff.2 inferInstance

/-- The invariant σ-algebra of the extended action is that of the semigroup action. -/
theorem aeSMulInvariants_withOne : aeSMulInvariants (WithOne S) μ = aeSMulInvariants S μ := by
  ext s
  simp only [measurableSet_aeSMulInvariants]
  exact and_congr_right fun _ ↦
    forall_withOne_smul_iff (P := fun f ↦ f ⁻¹' s =ᵐ[μ] s) (by rw [preimage_id])

/-- A measure is ergodic for the extended action exactly when it is ergodic for the semigroup
action. -/
theorem ergodicSMul_withOne_iff : ErgodicSMul (WithOne S) X μ ↔ ErgodicSMul S X μ := by
  simp only [ergodicSMul_iff, smulInvariantMeasure_withOne_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun s ↦ imp_congr_right fun _ ↦ ?_
  exact imp_congr_left
    (forall_withOne_smul_iff (P := fun f ↦ f ⁻¹' s =ᵐ[μ] s) (by rw [preimage_id]))

/-- A measure ergodic for the semigroup action is ergodic for the extended action. -/
instance instErgodicSMulWithOne [ErgodicSMul S X μ] : ErgodicSMul (WithOne S) X μ :=
  ergodicSMul_withOne_iff.2 inferInstance

/-- Each parameter of the extended action preserves `μ` when each semigroup parameter does. -/
theorem measurePreserving_withOne_smul (hμ : ∀ s : S, MeasurePreserving (s • ·) μ μ) :
    ∀ g : WithOne S, MeasurePreserving (g • · : X → X) μ μ :=
  (forall_withOne_smul_iff (P := fun f ↦ MeasurePreserving f μ μ) (.id μ)).2 hμ

end Action

/-- A map is a factor map of the extended actions exactly when it is a factor map of the
semigroup actions. -/
theorem isFactorMapSMul_withOne_iff [SemigroupAction S X] [SemigroupAction S Y]
    [MeasurableSpace X] [MeasurableSpace Y] {π : X → Y} {μ : Measure X} {ν : Measure Y} :
    IsFactorMapSMul (WithOne S) π μ ν ↔ IsFactorMapSMul S π μ ν := by
  refine ⟨fun h ↦ ⟨h.measurePreserving, fun s ↦ h.comp_smul_ae_eq s⟩,
    fun h ↦ ⟨h.measurePreserving, fun g ↦ ?_⟩⟩
  induction g using WithOne.cases_on with
  | one => simp only [one_smul]; exact EventuallyEq.rfl
  | coe s => exact h.comp_smul_ae_eq s

end TauCeti

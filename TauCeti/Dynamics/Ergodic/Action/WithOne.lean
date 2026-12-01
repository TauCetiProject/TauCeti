/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.WithOne.Defs
public import TauCeti.Dynamics.Ergodic.Action.AEInvariants
public import TauCeti.Dynamics.Ergodic.Action.Factor
public import TauCeti.RepresentationTheory.Continuous.LpKoopman.Pullback

/-!
# Adjoining an identity to a semigroup action

An action of a semigroup `S` on `X` extends to a monoid action of `WithOne S`, the adjoined
identity acting trivially (`TauCeti.instMulActionWithOne`). Every measure-theoretic object of the
monoid-action layer is unchanged by this extension, since the identity imposes no condition:

* `TauCeti.smulInvariantMeasure_withOne_iff`, `TauCeti.ergodicSMul_withOne_iff`: invariance and
  ergodicity of a measure;
* `TauCeti.aeSMulInvariants_withOne`: the invariant σ-algebra;
* `TauCeti.isFactorMapSMul_withOne_iff`: factor maps;
* `TauCeti.lpPullback_op_coe` and `TauCeti.mem_invariants_lpPullback_withOne_iff`: the `Lᵖ`
  pullback representation of `(WithOne S)ᵐᵒᵖ` acts by the pullbacks along the semigroup
  parameters, and its invariant vectors are the classes fixed by those pullbacks.
-/

public section

namespace TauCeti

open MeasureTheory Filter Set MulOpposite
open scoped ENNReal

variable {S X Y : Type*} [Semigroup S]

section Action

variable [SemigroupAction S X]

/-- The monoid action of `WithOne S` extending a semigroup action of `S`, the adjoined identity
acting trivially. -/
instance instMulActionWithOne : MulAction (WithOne S) X where
  smul g x := WithOne.recOneCoe x (fun s ↦ s • x) g
  one_smul _ := rfl
  mul_smul g h x := by
    induction g using WithOne.cases_on with
    | one => rw [one_mul]; rfl
    | coe s =>
      induction h using WithOne.cases_on with
      | one => rw [mul_one]; rfl
      | coe t => rw [← WithOne.coe_mul]; exact SemigroupAction.mul_smul s t x

/-- A semigroup element acts through `WithOne S` as it acts on `X`. -/
@[simp]
theorem withOne_coe_smul (s : S) (x : X) : (s : WithOne S) • x = s • x :=
  (rfl)

/-- A condition on the parameter maps holds for every element of `WithOne S` exactly when it
holds for every element of `S`, provided it holds for the identity map. -/
theorem forall_withOne_smul_iff {P : (X → X) → Prop} (h₁ : P id) :
    (∀ g : WithOne S, P (g • ·)) ↔ ∀ s : S, P (s • ·) := by
  refine ⟨fun h s ↦ h s, fun h g ↦ ?_⟩
  induction g using WithOne.cases_on with
  | one =>
    have h : (fun x : X ↦ (1 : WithOne S) • x) = id := funext fun x ↦ one_smul (WithOne S) x
    exact h ▸ h₁
  | coe s => exact h s

variable [MeasurableSpace X] {μ : Measure X}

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

/-- The extended action of an invariant measure is invariant. -/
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

/-- The extended action of an ergodic measure is ergodic. -/
instance instErgodicSMulWithOne [ErgodicSMul S X μ] : ErgodicSMul (WithOne S) X μ :=
  ergodicSMul_withOne_iff.2 inferInstance

/-- Each parameter of the extended action preserves `μ` when each semigroup parameter does. -/
theorem measurePreserving_withOne_smul (hμ : ∀ s : S, MeasurePreserving (s • ·) μ μ) :
    ∀ g : WithOne S, MeasurePreserving (g • · : X → X) μ μ :=
  (forall_withOne_smul_iff (P := fun f ↦ MeasurePreserving f μ μ) (.id μ)).2 hμ

section Koopman

variable {𝕜 E : Type*} [NormedRing 𝕜] [NormedAddCommGroup E] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] (hμ : ∀ s : S, MeasurePreserving (s • ·) μ μ)

/-- The pullback representation of the extended action sends a semigroup parameter `s` to the
pullback along `s • ·`. -/
theorem lpPullback_op_coe (s : S) (f : Lp E p μ) :
    lpPullback 𝕜 E p μ (measurePreserving_withOne_smul hμ) (op (s : WithOne S)) f =
      Lp.compMeasurePreserving (s • ·) (hμ s) f :=
  lpPullback_apply _ f

/-- The invariant vectors of the pullback representation of the extended action are the classes
fixed by the pullback along every semigroup parameter. -/
theorem mem_invariants_lpPullback_withOne_iff {f : Lp E p μ} :
    f ∈ (lpPullback 𝕜 E p μ (measurePreserving_withOne_smul hμ)).invariants ↔
      ∀ s : S, (fun x ↦ f (s • x)) =ᵐ[μ] f := by
  rw [mem_invariants_lpPullback_iff]
  exact forall_withOne_smul_iff (P := fun g ↦ (fun x ↦ f (g x)) =ᵐ[μ] f) (EventuallyEq.refl _ _)

end Koopman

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

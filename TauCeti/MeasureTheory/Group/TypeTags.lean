/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.Dynamics.Ergodic.Action.Basic
public import TauCeti.MeasureTheory.MeasurableSpace.TypeTags

/-!
# Measure theory on the multiplicative type tag

`Multiplicative α` is the type `α` with its addition renamed to multiplication. Mathlib transports
the algebraic and topological structure of `α` along that renaming. It also puts a σ-algebra on
`Multiplicative α`, the image of that of `α`, with its Borel property, but it does not transport the
measurability of the multiplication, the invariance of measures or the Haar property, so an additive
group carrying a Haar measure is not usable as a *multiplicative* group with a Haar measure. This
file supplies the missing transport: measurability of multiplication, measure-theoretic size
conditions, and left invariance, which give the `IsHaarMeasure` instance. A measure on `α` is by
definition a measure on `Multiplicative α` for the σ-algebra of `α` itself, which is a different
instance from Mathlib's. The file therefore declares that σ-algebra as an instance, and restates
the Borel property for it.

Up to the last section everything is definitional — `Multiplicative α` and `α` are the same type,
with the same topology and the same σ-algebra — so each instance is the corresponding instance on
`α`, and `Measure.IsMulLeftInvariant` is `Measure.IsAddLeftInvariant` read through
`Multiplicative.toAdd`. What the instances add is that typeclass search can find them: a class
whose argument is the *type* `Multiplicative α` (`MeasurableSpace`, `BorelSpace`,
`IsMulLeftInvariant`) is keyed on that head symbol and no instance for `α` will match, and even a
class whose only argument is the measure (`IsProbabilityMeasure`,
`IsFiniteMeasureOnCompacts`, `IsOpenPosMeasure`) is stated with the ambient type fixed by the
measure's spelling, so it must be restated once the measure is read as a measure on
`Multiplicative α`.

Only the `Multiplicative` direction is built, because that is the direction a consumer needs: the
representation theory of a group is stated for a multiplicative group, while Mathlib's circle,
`AddCircle T`, is additive. The `Additive` analogues are the same one-line transports and are
omitted until something asks for them.

Mathlib's own σ-algebra on `Multiplicative α`, the image of that of `α` under
`Multiplicative.ofAdd`, has the same measurable sets but is not recognised as the same instance by
typeclass search. Results stated for `μ.map Multiplicative.ofAdd`, such as
`MeasureTheory.mconvolution_map_ofAdd_apply`, use it. The last section gives measurability of the
group operations, the values of the image measure and its invariance for Mathlib's σ-algebra; these
are proved through the map `Multiplicative.ofAdd` and not by unfolding.

## Main definitions

* `TauCeti.instMeasurableSpaceMultiplicative`: the σ-algebra of `Multiplicative α` is that of `α`.
* `TauCeti.instIsMulLeftInvariantMultiplicative`: a left-invariant measure for the addition of `α`
  is left invariant for the multiplication of `Multiplicative α`.
* `TauCeti.instIsHaarMeasureMultiplicative`: an additive Haar measure on `α` is a Haar measure on
  `Multiplicative α`.
* `TauCeti.instMeasurableSMul₂Multiplicative`: a jointly measurable additive action of `α` is a
  jointly measurable action of `Multiplicative α`.
* `TauCeti.instMeasurableConstSMulMultiplicative`: an additive action of `α` by measurable maps is
  an action of `Multiplicative α` by measurable maps.
* `TauCeti.measurePreserving_multiplicative_smul`: `Multiplicative α`, acting on `β` through the
  additive action of `α`, preserves every measure invariant under that additive action; for
  instance translations of `ℝ`, as the action of `Multiplicative ℝ`, preserve Lebesgue measure.
* `TauCeti.vaddInvariantMeasure_iff_smulInvariantMeasure_multiplicative`,
  `TauCeti.ergodicVAdd_iff_ergodicSMul_multiplicative`: a measure is invariant, respectively
  ergodic, under the additive action of `α` exactly when it is under the action of
  `Multiplicative α`.
* `TauCeti.isMulLeftInvariant_map_ofAdd`, `TauCeti.isInvInvariant_map_ofAdd`: for Mathlib's
  σ-algebra, the image under `Multiplicative.ofAdd` of a measure invariant under left addition,
  respectively negation, is invariant under left multiplication, respectively inversion.
* `TauCeti.map_ofAdd_preimage_toAdd`: the image under `Multiplicative.ofAdd` of a measure `μ` gives
  the subset of `Multiplicative α` corresponding to `S` the measure `μ S`.

## Tags

multiplicative, type tag, Haar measure, measurable space, ergodic
-/

public section

open MeasureTheory

namespace TauCeti

variable {α : Type*}

/-- `Multiplicative α` carries the σ-algebra of `α`. -/
instance instMeasurableSpaceMultiplicative [m : MeasurableSpace α] :
    MeasurableSpace (Multiplicative α) := m

/-- `Multiplicative α` inherits the Borel property, since it has both the topology and the
σ-algebra of `α`. -/
instance instBorelSpaceMultiplicative [TopologicalSpace α] [MeasurableSpace α] [h : BorelSpace α] :
    BorelSpace (Multiplicative α) := h

/-- Measurable additive translations on `α` give measurable multiplicative translations on
`Multiplicative α`. -/
instance [Add α] [MeasurableSpace α] [MeasurableAdd α] : MeasurableMul (Multiplicative α) :=
  ⟨measurable_const_add (M := α), measurable_add_const (M := α)⟩

/-- Jointly measurable addition on `α` gives jointly measurable multiplication on
`Multiplicative α`. -/
instance [Add α] [MeasurableSpace α] [MeasurableAdd₂ α] : MeasurableMul₂ (Multiplicative α) :=
  ⟨measurable_add (M := α)⟩

/-- An s-finite measure on `α` remains s-finite on `Multiplicative α`. -/
instance [MeasurableSpace α] (μ : Measure α) [h : SFinite μ] :
    SFinite (α := Multiplicative α) μ := h

/-- A probability measure on `α` is a probability measure on `Multiplicative α`. -/
instance instIsProbabilityMeasureMultiplicative [MeasurableSpace α] (μ : Measure α)
    [h : IsProbabilityMeasure μ] : IsProbabilityMeasure (α := Multiplicative α) μ := h

/-- A measure finite on the compact sets of `α` is finite on the compact sets of
`Multiplicative α`. -/
instance instIsFiniteMeasureOnCompactsMultiplicative [TopologicalSpace α] [MeasurableSpace α]
    (μ : Measure α) [h : IsFiniteMeasureOnCompacts μ] :
    IsFiniteMeasureOnCompacts (α := Multiplicative α) μ := h

/-- A measure positive on the nonempty open sets of `α` is positive on the nonempty open sets of
`Multiplicative α`. -/
instance instIsOpenPosMeasureMultiplicative [TopologicalSpace α] [MeasurableSpace α]
    (μ : Measure α) [h : μ.IsOpenPosMeasure] :
    Measure.IsOpenPosMeasure (X := Multiplicative α) μ := h

/-- Left invariance for the addition of `α` **is** left invariance for the multiplication of
`Multiplicative α`: the two translations are the same map. -/
instance instIsMulLeftInvariantMultiplicative [Add α] [MeasurableSpace α] (μ : Measure α)
    [h : μ.IsAddLeftInvariant] : Measure.IsMulLeftInvariant (G := Multiplicative α) μ :=
  ⟨h.map_add_left_eq_self⟩

/-- **An additive Haar measure is a Haar measure on the multiplicative type tag.** The three
constituents — finiteness on compacts, left invariance, positivity on nonempty opens — are the
instances above; only the assembly into `IsHaarMeasure` is new, because a structure class is not
found from its fields by typeclass search. -/
instance instIsHaarMeasureMultiplicative [TopologicalSpace α] [AddGroup α] [MeasurableSpace α]
    (μ : Measure α) [μ.IsAddHaarMeasure] : Measure.IsHaarMeasure (G := Multiplicative α) μ where

/-- A jointly measurable additive action of `α` on `β` is a jointly measurable action of
`Multiplicative α`: `ofAdd a • x = a +ᵥ x`. -/
instance instMeasurableSMul₂Multiplicative {β : Type*} [VAdd α β] [MeasurableSpace α]
    [MeasurableSpace β] [h : MeasurableVAdd₂ α β] : MeasurableSMul₂ (Multiplicative α) β :=
  ⟨h.measurable_vadd⟩

/-- An additive action of `α` on `β` by measurable maps is an action of `Multiplicative α` by
measurable maps: `ofAdd a • x = a +ᵥ x`. -/
instance instMeasurableConstSMulMultiplicative {β : Type*} [VAdd α β] [MeasurableSpace β]
    [h : MeasurableConstVAdd α β] : MeasurableConstSMul (Multiplicative α) β :=
  ⟨fun g => h.measurable_const_vadd g.toAdd⟩

/-- The action of `Multiplicative α` on `β`, `ofAdd a • x = a +ᵥ x`, preserves every measure
invariant under the additive action of `α`. With `β = α` this says that translations of an
additive group, read as the action of `Multiplicative α`, preserve a left-invariant measure. -/
theorem measurePreserving_multiplicative_smul {β : Type*} [VAdd α β] [MeasurableSpace β]
    [MeasurableConstVAdd α β] (μ : Measure β) [VAddInvariantMeasure α β μ]
    (g : Multiplicative α) : MeasurePreserving (g • · : β → β) μ μ :=
  measurePreserving_vadd g.toAdd μ

/-- A measure is invariant under the additive action of `α` exactly when it is invariant under the
action of `Multiplicative α`, `ofAdd a • x = a +ᵥ x`. -/
theorem vaddInvariantMeasure_iff_smulInvariantMeasure_multiplicative {β : Type*} [VAdd α β]
    [MeasurableSpace β] {μ : Measure β} :
    VAddInvariantMeasure α β μ ↔ SMulInvariantMeasure (Multiplicative α) β μ :=
  ⟨fun h => ⟨fun c _ hs => h.measure_preimage_vadd c.toAdd hs⟩,
    fun h => ⟨fun c _ hs => h.measure_preimage_smul (.ofAdd c) hs⟩⟩

/-- A measure invariant under the additive action of `α` is invariant under the action of
`Multiplicative α`, `ofAdd a • x = a +ᵥ x`. -/
instance instSMulInvariantMeasureMultiplicative {β : Type*} [VAdd α β] [MeasurableSpace β]
    {μ : Measure β} [h : VAddInvariantMeasure α β μ] :
    SMulInvariantMeasure (Multiplicative α) β μ :=
  vaddInvariantMeasure_iff_smulInvariantMeasure_multiplicative.1 h

/-- A measure is ergodic under the additive action of `α` exactly when it is ergodic under the
action of `Multiplicative α`, `ofAdd a • x = a +ᵥ x`. -/
theorem ergodicVAdd_iff_ergodicSMul_multiplicative {β : Type*} [VAdd α β] [MeasurableSpace β]
    {μ : Measure β} : ErgodicVAdd α β μ ↔ ErgodicSMul (Multiplicative α) β μ := by
  rw [ergodicVAdd_iff, ergodicSMul_iff,
    vaddInvariantMeasure_iff_smulInvariantMeasure_multiplicative]
  exact and_congr_right fun _ => ⟨fun h _ hs hinv => h hs fun c => hinv (.ofAdd c),
    fun h _ hs hinv => h hs fun c => hinv c.toAdd⟩

/-! ### Mathlib's σ-algebra and the image measure -/

section MapOfAdd

-- Use Mathlib's σ-algebra on `Multiplicative α`, the one of `measurable_ofAdd`.
attribute [-instance] instMeasurableSpaceMultiplicative

variable [MeasurableSpace α]

/-- The image of `μ` under `Multiplicative.ofAdd` gives the subset of `Multiplicative α`
corresponding to `S` the measure of `S`. -/
@[simp]
theorem map_ofAdd_preimage_toAdd (μ : Measure α) (S : Set α) :
    μ.map Multiplicative.ofAdd (Multiplicative.toAdd ⁻¹' S) = μ S := by
  rw [measurableEmbedding_ofAdd.map_apply, Set.preimage_preimage]
  simp

/-- The real-valued form of `TauCeti.map_ofAdd_preimage_toAdd`. -/
@[simp]
theorem measureReal_map_ofAdd_preimage_toAdd (μ : Measure α) (S : Set α) :
    (μ.map Multiplicative.ofAdd).real (Multiplicative.toAdd ⁻¹' S) = μ.real S := by
  rw [measureReal_def, map_ofAdd_preimage_toAdd, measureReal_def]

/-- Measurable additive translations on `α` give measurable multiplicative translations on
`Multiplicative α`, for Mathlib's σ-algebra. -/
instance measurableMul_multiplicative [Add α] [MeasurableAdd α] :
    MeasurableMul (Multiplicative α) :=
  ⟨fun c ↦ by simpa only [Function.comp_def, ofAdd_add, ofAdd_toAdd] using
      measurable_ofAdd.comp ((measurable_const_add c.toAdd).comp measurable_toAdd),
    fun c ↦ by simpa only [Function.comp_def, ofAdd_add, ofAdd_toAdd] using
      measurable_ofAdd.comp ((measurable_add_const c.toAdd).comp measurable_toAdd)⟩

/-- Jointly measurable addition on `α` gives jointly measurable multiplication on
`Multiplicative α`, for Mathlib's σ-algebra. -/
instance measurableMul₂_multiplicative [Add α] [MeasurableAdd₂ α] :
    MeasurableMul₂ (Multiplicative α) :=
  ⟨by simpa only [Function.comp_def, Pi.add_apply, ofAdd_add, ofAdd_toAdd] using
    measurable_ofAdd.comp ((measurable_toAdd.comp measurable_fst).add
      (measurable_toAdd.comp measurable_snd))⟩

/-- Measurable negation on `α` gives measurable inversion on `Multiplicative α`, for Mathlib's
σ-algebra. -/
instance measurableInv_multiplicative [Neg α] [MeasurableNeg α] :
    MeasurableInv (Multiplicative α) :=
  ⟨by simpa only [Function.comp_def, Pi.neg_apply, ofAdd_neg, ofAdd_toAdd] using
    measurable_ofAdd.comp measurable_toAdd.neg⟩

/-- The image of a measure under `Multiplicative.ofAdd` is left invariant for multiplication when
the measure is left invariant for addition. -/
instance isMulLeftInvariant_map_ofAdd [Add α] [MeasurableAdd α] (μ : Measure α)
    [μ.IsAddLeftInvariant] : (μ.map Multiplicative.ofAdd).IsMulLeftInvariant := ⟨fun g ↦ by
  rw [Measure.map_map (measurable_const_mul g) measurable_ofAdd,
    show (g * ·) ∘ Multiplicative.ofAdd = Multiplicative.ofAdd ∘ (g.toAdd + ·) from
      funext fun x ↦ by simp,
    ← Measure.map_map measurable_ofAdd (measurable_const_add _), map_add_left_eq_self]⟩

/-- The image of a measure under `Multiplicative.ofAdd` is invariant under inversion when the
measure is invariant under negation. -/
instance isInvInvariant_map_ofAdd [Neg α] [MeasurableNeg α] (μ : Measure α)
    [μ.IsNegInvariant] : (μ.map Multiplicative.ofAdd).IsInvInvariant := ⟨by
  rw [Measure.inv, Measure.map_map measurable_inv measurable_ofAdd,
    show Inv.inv ∘ Multiplicative.ofAdd = Multiplicative.ofAdd ∘ (Neg.neg : α → α) from
      funext fun x ↦ by simp,
    ← Measure.map_map measurable_ofAdd measurable_neg, Measure.map_neg_eq_self]⟩

end MapOfAdd

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import TauCeti.Analysis.Normed.Lp.PiLp.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# The `ℓ^p` product distance as a measurable function

For a positive finite exponent `p` the extended distance on `WithLp p (X × Y)` is the
`ℓ^p` combination `(d₁ ^ p + d₂ ^ p) ^ (1 / p)` of the two factor distances. This file records
the two facts that make that distance usable as the ground distance of a measure-theoretic
construction on the product: raising it to the power `p` makes it additive in the two factors,
and it is jointly measurable for every exponent, including `0` and `∞`, as soon as the two factor
distances are.

The measurable structure of `WithLp p (X × Y)` is the one pulled back from `X × Y`, so
measurability is a statement about the product measurable space and only the distance changes
along the type synonym.

We also record measurability facts about the coordinates of `PiLp`: a coordinate box with
measurable sides is measurable, parameterized open rectangles are jointly measurable, the
inclusion `PiLp.single` of one coordinate is measurable, and
coordinatewise masking of a `PiLp` vector onto a measurable set is measurable.

## Main statements

* `TauCeti.edist_toLp_rpow` — the `p`-th power of the `ℓ^p` product distance is the sum of the
  `p`-th powers of the two factor distances;
* `TauCeti.measurable_edist_withLp_prod` — joint measurability of the `ℓ^p` product distance;
* `PiLp.measurableSet_setOf_forall_mem` — a coordinate box with measurable sides is measurable;
* `PiLp.measurableSet_parameter_rectangle` — parameterized open rectangles are jointly measurable;
* `PiLp.measurable_single` — the inclusion of one coordinate is measurable;
* `PiLp.measurable_coordIndicator` — measurability of coordinatewise masking.
-/

public section

noncomputable section

open scoped ENNReal

namespace TauCeti

universe u v

variable {p : ℝ≥0∞} {X : Type u} {Y : Type v} [EDist X] [EDist Y]

/-- Raising the `ℓ^p` product distance to the power `p` makes it additive in the two factors. -/
theorem edist_toLp_rpow (hp : 0 < p.toReal) (z w : X × Y) :
    edist (WithLp.toLp p z) (WithLp.toLp p w) ^ p.toReal
      = edist z.1 w.1 ^ p.toReal + edist z.2 w.2 ^ p.toReal := by
  simp [WithLp.prod_edist_eq_add hp, one_div, hp.ne']

variable [MeasurableSpace X] [MeasurableSpace Y]

/-- The `ℓ^p` product distance is jointly measurable for every exponent, including `0` and `∞`,
as soon as the two factor distances are. -/
theorem measurable_edist_withLp_prod
    (hdX : Measurable fun z : X × X ↦ edist z.1 z.2)
    (hdY : Measurable fun z : Y × Y ↦ edist z.1 z.2) :
    Measurable fun w : WithLp p (X × Y) × WithLp p (X × Y) ↦ edist w.1 w.2 := by
  have h₁ : Measurable fun w : WithLp p (X × Y) × WithLp p (X × Y) ↦ edist w.1.fst w.2.fst := by
    simp only [← WithLp.ofLp_fst]
    fun_prop
  have h₂ : Measurable fun w : WithLp p (X × Y) × WithLp p (X × Y) ↦ edist w.1.snd w.2.snd := by
    simp only [← WithLp.ofLp_snd]
    fun_prop
  rcases p.trichotomy with rfl | rfl | hp
  · simp only [WithLp.prod_edist_eq_card]
    exact (Measurable.ite (h₁ (measurableSet_singleton 0)) measurable_const measurable_const).add
      (Measurable.ite (h₂ (measurableSet_singleton 0)) measurable_const measurable_const)
  · simp only [WithLp.prod_edist_eq_sup]
    fun_prop
  · simp only [WithLp.prod_edist_eq_add hp]
    fun_prop

end TauCeti

namespace PiLp

section Coordinates

variable {p : ℝ≥0∞} {ι : Type*} {β : ι → Type*} [∀ i, MeasurableSpace (β i)]

/-- A coordinate box `{x | ∀ i, x i ∈ s i}` with measurable sides `s i` is measurable. -/
theorem measurableSet_setOf_forall_mem [Countable ι] {s : ∀ i, Set (β i)}
    (hs : ∀ i, MeasurableSet (s i)) : MeasurableSet {x : PiLp p β | ∀ i, x i ∈ s i} := by
  rw [Set.ofPred_forall]
  exact .iInter fun i ↦ (hs i).preimage ((measurable_pi_apply i).comp (WithLp.measurable_ofLp p _))

/-- Open coordinate rectangles with measurable endpoints are jointly measurable in the
parameter and the `PiLp` vector over a second-countable linearly ordered space,
for every exponent and countably many coordinates. -/
theorem measurableSet_parameter_rectangle {d α γ : Type*} [Countable d] [MeasurableSpace α]
    [LinearOrder γ] [TopologicalSpace γ] [MeasurableSpace γ] [OpensMeasurableSpace γ]
    [SecondCountableTopology γ] [OrderClosedTopology γ]
    (a b : α → d → γ) (ha : ∀ j, Measurable (fun t ↦ a t j))
    (hb : ∀ j, Measurable (fun t ↦ b t j)) :
    MeasurableSet {z : α × PiLp p (fun _ : d ↦ γ) |
      ∀ j, a z.1 j < z.2 j ∧ z.2 j < b z.1 j} := by
  rw [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro j
  have hj : Measurable (fun z : α × PiLp p (fun _ : d ↦ γ) ↦ z.2 j) :=
    ((measurable_pi_apply j).comp (WithLp.measurable_ofLp p (d → γ))).comp measurable_snd
  exact (measurableSet_lt ((ha j).comp measurable_fst) hj).inter
    (measurableSet_lt hj ((hb j).comp measurable_fst))

/-- The inclusion `PiLp.single p i` of the `i`-th coordinate is measurable. -/
@[fun_prop]
theorem measurable_single [DecidableEq ι] [∀ i, Zero (β i)] (i : ι) :
    Measurable (single p (β := β) i) := by
  rw [show single p (β := β) i = WithLp.toLp p ∘ Pi.single i from
    funext fun a ↦ (toLp_single p i a).symm]
  -- `Pi.single i` is defined as `Function.update 0 i`.
  exact (WithLp.measurable_toLp p _).comp (measurable_update 0)

end Coordinates

/-- Coordinatewise masking onto a measurable set is measurable. -/
theorem measurable_coordIndicator {p : ℝ≥0∞} {ι' α : Type*} [Zero α] [MeasurableSpace α]
    {s : Set α} (hs : MeasurableSet s) :
    Measurable (coordIndicator (p := p) (ι' := ι') s) := by
  have hfun : coordIndicator (p := p) (ι' := ι') s =
      WithLp.toLp p ∘ fun g : PiLp p (fun _ : ι' ↦ α) ↦ fun i ↦ s.indicator id (g i) := by
    ext g i
    exact coordIndicator_apply s g i
  rw [hfun]
  refine (WithLp.measurable_toLp p (ι' → α)).comp (Measurable.of_eval fun i ↦ ?_)
  exact (measurable_id.indicator hs).comp
    ((measurable_pi_apply i).comp (WithLp.measurable_ofLp p (ι' → α)))

end PiLp

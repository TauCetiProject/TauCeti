/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Constructions.Setoid
public import TauCeti.ModelTheory.RelationalConfiguration.OrderClass
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import TauCeti.Topology.MetricSpace.Polish.Pi

/-!
# Equivalence relations as relational configurations

An equivalence relation is coded by a relational configuration of a language with one binary
symbol. We use Mathlib's `Language.order`, in which `TauCeti.RelationalConfiguration.ofRel` codes an
arbitrary relation; the symbol `leSymb` carries no order here. The codes of the equivalence
relations on `α` are the configurations whose relation is an equivalence relation, and pulling an
equivalence relation back along a map of labels corresponds to restricting its code.

On a countable type the coding is a measurable embedding. So laws of random partitions are laws of
random configurations concentrated on the codes of equivalence relations.

## Main definitions

* `Setoid.toRelationalConfiguration`: the code of an equivalence relation.

## Main results

* `Setoid.range_toRelationalConfiguration`: the codes are the configurations whose relation is an
  equivalence relation.
* `Setoid.toRelationalConfiguration_comap`: coding commutes with restriction.
* `Setoid.measurableEmbedding_toRelationalConfiguration`: on a countable type, coding is a
  measurable embedding.
* `Setoid.map_toRelationalConfiguration_singleton`: the coded law gives the code of `p` the mass of
  `p`.
* `Setoid.ae_equivalence_codeRel_map_toRelationalConfiguration`: the coded law of a random
  equivalence relation is concentrated on codes of equivalence relations.

The development parallels that for simple graphs in
`TauCeti.Combinatorics.SimpleGraph.RelationalConfiguration`.
-/

public section

noncomputable section

open MeasureTheory TauCeti TauCeti.RelationalConfiguration

open _root_.FirstOrder (Language)
open _root_.FirstOrder.Language (leSymb)

namespace Setoid

variable {α β : Type*}

/-- The code of an equivalence relation: the configuration with one binary symbol whose relation is
the given one. -/
def toRelationalConfiguration (p : Setoid α) : RelationalConfiguration Language.order α :=
  ofRel p

/-- The code of an equivalence relation is the code `ofRel` of its underlying relation. -/
theorem toRelationalConfiguration_def (p : Setoid α) : p.toRelationalConfiguration = ofRel p :=
  (rfl)

/-- The relation of the code of `p` is `p`. -/
@[simp]
theorem codeRel_toRelationalConfiguration (p : Setoid α) :
    codeRel leSymb p.toRelationalConfiguration = p :=
  codeRel_ofRel p

/-- Distinct equivalence relations have distinct codes. -/
theorem toRelationalConfiguration_injective :
    Function.Injective
      (toRelationalConfiguration : Setoid α → RelationalConfiguration Language.order α) :=
  fun _ _ h => eq_iff_rel_eq.2 (ofRel_injective h)

/-- Two equivalence relations have the same code exactly when they are equal. -/
@[simp]
theorem toRelationalConfiguration_inj {p q : Setoid α} :
    p.toRelationalConfiguration = q.toRelationalConfiguration ↔ p = q :=
  toRelationalConfiguration_injective.eq_iff

/-- The codes of equivalence relations are the configurations whose relation is an equivalence
relation. -/
@[simp]
theorem range_toRelationalConfiguration :
    Set.range (toRelationalConfiguration : Setoid α → RelationalConfiguration Language.order α) =
      {c | Equivalence (codeRel leSymb c)} := by
  ext c
  constructor
  · rintro ⟨p, rfl⟩
    simpa using p.iseqv
  · exact fun hc => ⟨⟨codeRel leSymb c, hc⟩, ofRel_codeRel c⟩

/-- **Coding commutes with restriction**: the code of a pulled-back equivalence relation is the
restriction of the code. -/
theorem toRelationalConfiguration_comap (f : β → α) (p : Setoid α) :
    (comap f p).toRelationalConfiguration = p.toRelationalConfiguration.restrict f :=
  (restrict_ofRel f p).symm

/-- Coding an equivalence relation is measurable. -/
@[fun_prop]
theorem measurable_toRelationalConfiguration :
    Measurable
      (toRelationalConfiguration : Setoid α → RelationalConfiguration Language.order α) :=
  measurable_ofRel.comp measurable_coe

/-- Coding commutes with restriction, for measures. -/
theorem map_restrict_map_toRelationalConfiguration (μ : Measure (Setoid α)) (f : β → α) :
    (μ.map toRelationalConfiguration).map (restrict f) =
      (μ.map (comap f)).map toRelationalConfiguration := by
  rw [Measure.map_map (measurable_restrict f) measurable_toRelationalConfiguration,
    Measure.map_map measurable_toRelationalConfiguration (measurable_comap f)]
  exact congrArg μ.map (funext fun p => (toRelationalConfiguration_comap f p).symm)

/-- On a countable type, coding equivalence relations is a measurable embedding, so the laws of
random equivalence relations are the laws of random configurations concentrated on their codes. -/
theorem measurableEmbedding_toRelationalConfiguration [Countable α] :
    MeasurableEmbedding
      (toRelationalConfiguration : Setoid α → RelationalConfiguration Language.order α) :=
  -- The relation matrices embed `Setoid α` as a closed subset of a Polish space.
  have : PolishSpace (Setoid α) := isClosedEmbedding_relMatrix.polishSpace
  measurable_toRelationalConfiguration.measurableEmbedding toRelationalConfiguration_injective

/-- The coded law gives the code of `p` the mass of `p`. -/
@[simp]
theorem map_toRelationalConfiguration_singleton [Countable α] (μ : Measure (Setoid α))
    (p : Setoid α) : μ.map toRelationalConfiguration {p.toRelationalConfiguration} = μ {p} := by
  rw [measurableEmbedding_toRelationalConfiguration.map_apply, ← Set.image_singleton,
    toRelationalConfiguration_injective.preimage_image]

/-- The coded law of a random equivalence relation is concentrated on the codes of equivalence
relations. -/
theorem ae_equivalence_codeRel_map_toRelationalConfiguration [Countable α]
    (μ : Measure (Setoid α)) :
    ∀ᵐ c ∂μ.map toRelationalConfiguration, Equivalence (codeRel leSymb c) :=
  measurableEmbedding_toRelationalConfiguration.ae_map_iff.2
    (ae_of_all _ fun p => by simpa using p.iseqv)

end Setoid

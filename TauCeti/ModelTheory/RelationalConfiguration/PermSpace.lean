/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.RelationalConfiguration.BorelComplete
public import TauCeti.ModelTheory.RelationalConfiguration.Universal
import TauCeti.Topology.Algebra.MulAction.ULift
import TauCeti.Topology.MetricSpace.Polish.ULift

/-!
# Borel completeness and orbit relations of `S∞`-spaces

A Borel complete class of configurations on `ℕ` receives the orbit relation of every `S∞`-space
that the universal language codes: a second countable T₃ space `X`, with all open sets
measurable, on which `S∞ = Equiv.Perm ℕ` acts jointly continuously, and more generally a Borel
`S∞`-space, a standard Borel space with a jointly measurable action. The equivariant coding
`universalCode` reduces the orbit relation of `X` to isomorphism of codes of the universal
language, a countable relational language in universe `0`, and a Borel complete class receives
that isomorphism relation.

Conversely the logic action of `S∞` on the coding space of a countable relational language is a
Polish `S∞`-space, with orbit relation isomorphism (`isoSetoid_eq_orbitRel`). So a class that
receives the orbit relation of every Polish `S∞`-space, or of every Borel `S∞`-space, in one
fixed universe, is Borel complete; the coding spaces of universe `0` reach the fixed universe
through `ULift`.

Together, a class is Borel complete exactly when it receives the orbit relation of every Polish
`S∞`-space of a fixed universe (`borelComplete_iff_forall_continuousSMul`), and exactly when it
receives the orbit relation of every Borel `S∞`-space of a fixed universe
(`borelComplete_iff_forall_measurableSMul₂`).

## Main results

* `TauCeti.RelationalConfiguration.BorelComplete.borelReducible_orbitRel_of_continuousSMul`: a
  Borel complete class receives the orbit relation of every second countable T₃ space with a
  jointly continuous action of `S∞`.
* `TauCeti.RelationalConfiguration.BorelComplete.borelReducible_orbitRel_of_measurableSMul₂`: a
  Borel complete class receives the orbit relation of every Borel `S∞`-space.
* `TauCeti.RelationalConfiguration.borelComplete_iff_forall_continuousSMul`: a class is Borel
  complete exactly when it receives the orbit relation of every Polish `S∞`-space in a fixed
  universe.
* `TauCeti.RelationalConfiguration.borelComplete_iff_forall_measurableSMul₂`: a class is Borel
  complete exactly when it receives the orbit relation of every Borel `S∞`-space in a fixed
  universe.

## References

* H. Becker and A. S. Kechris, *Borel actions of Polish groups*, arXiv:math/9304208; Bull. Amer.
  Math. Soc. 28 (1993), Theorem 2.1 and Corollary 2.2.
* H. Becker and A. S. Kechris, *The Descriptive Set Theory of Polish Group Actions*, London Math.
  Soc. Lecture Note Ser. 232, Cambridge Univ. Press, 1996, §2.7.
* R. Camerlo and S. Gao, *The completeness of the isomorphism relation for countable Boolean
  algebras*, Trans. Amer. Math. Soc. 353 (2001), §1.
-/

public section

universe u v w

open FirstOrder FirstOrder.Language Topology

namespace TauCeti.RelationalConfiguration

variable {L : Language.{u, v}} [L.IsRelational] {K : Set (RelationalConfiguration L ℕ)}

/-- A Borel complete class receives the orbit relation of every second countable T₃ space, with
every open set measurable, on which `S∞` acts jointly continuously. -/
theorem BorelComplete.borelReducible_orbitRel_of_continuousSMul (hK : BorelComplete K)
    {X : Type*} [TopologicalSpace X] [SecondCountableTopology X] [T3Space X]
    [MulAction (Equiv.Perm ℕ) X] [ContinuousSMul (Equiv.Perm ℕ) X] [MeasurableSpace X]
    [OpensMeasurableSpace X] :
    (MulAction.orbitRel (Equiv.Perm ℕ) X).BorelReducible (classIso K) :=
  borelReducible_orbitRel_isoSetoid_universalLanguage.trans
    (borelComplete_iff_forall_isoSetoid.1 hK universalLanguage)

/-- **Borel completeness through Polish `S∞`-spaces.** A class is Borel complete exactly when it
receives the orbit relation of every Polish space, in a fixed universe, with its Borel σ-algebra
and a jointly continuous action of `S∞`. -/
theorem borelComplete_iff_forall_continuousSMul :
    BorelComplete K ↔ ∀ (X : Type w) [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X]
      [BorelSpace X] [MulAction (Equiv.Perm ℕ) X] [ContinuousSMul (Equiv.Perm ℕ) X],
        (MulAction.orbitRel (Equiv.Perm ℕ) X).BorelReducible (classIso K) := by
  refine ⟨fun hK X _ _ _ _ _ _ => hK.borelReducible_orbitRel_of_continuousSMul,
    fun h => borelComplete_iff_forall_isoSetoid.2 fun L' _ _ => ?_⟩
  let Y := RelationalConfiguration L' ℕ
  -- `ULift.up` is an equivariant measurable injection into the lifted coding space.
  let up : Y →[Equiv.Perm ℕ] ULift.{w} Y := ⟨ULift.up, fun _ _ => ULift.ext (by simp)⟩
  rw [isoSetoid_eq_orbitRel]
  exact (borelReducible_orbitRel (f := up) measurable_up ULift.up_injective).trans (h _)

/-- A Borel complete class receives the orbit relation of every standard Borel space with a jointly
measurable action of `S∞`. -/
theorem BorelComplete.borelReducible_orbitRel_of_measurableSMul₂ (hK : BorelComplete K)
    {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] [MulAction (Equiv.Perm ℕ) X]
    [MeasurableSMul₂ (Equiv.Perm ℕ) X] :
    (MulAction.orbitRel (Equiv.Perm ℕ) X).BorelReducible (classIso K) :=
  borelReducible_orbitRel_isoSetoid_universalLanguage_of_measurableSMul₂.trans
    (borelComplete_iff_forall_isoSetoid.1 hK universalLanguage)

/-- **Borel completeness through Borel `S∞`-spaces.** A class is Borel complete exactly when it
receives the orbit relation of every standard Borel space, in a fixed universe, with a jointly
measurable action of `S∞`. -/
theorem borelComplete_iff_forall_measurableSMul₂ :
    BorelComplete K ↔ ∀ (X : Type w) [MeasurableSpace X] [StandardBorelSpace X]
      [MulAction (Equiv.Perm ℕ) X] [MeasurableSMul₂ (Equiv.Perm ℕ) X],
        (MulAction.orbitRel (Equiv.Perm ℕ) X).BorelReducible (classIso K) :=
  ⟨fun hK _ _ _ _ _ => hK.borelReducible_orbitRel_of_measurableSMul₂,
    fun h => borelComplete_iff_forall_continuousSMul.2 fun X _ _ _ _ _ _ =>
      have : MeasurableSMul₂ (Equiv.Perm ℕ) X := ContinuousSMul.measurableSMul₂
      h X⟩

end TauCeti.RelationalConfiguration

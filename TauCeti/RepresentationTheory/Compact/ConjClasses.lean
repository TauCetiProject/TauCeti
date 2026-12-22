/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import TauCeti.RepresentationTheory.CharacterTable.ClassFunction.Basic
public import TauCeti.RepresentationTheory.Compact.Haar
public import TauCeti.Topology.Algebra.Group.ConjClasses

import Mathlib.GroupTheory.Perm.Centralizer
import TauCeti.RepresentationTheory.Compact.Finite

/-!
# The distribution of conjugacy classes in a compact group

`TauCeti.conjLaw G` is the image of normalized Haar measure on the space of conjugacy classes,
with the Borel σ-algebra of the quotient topology. This is the target distribution in the
Sato–Tate conjecture (Fité–Kedlaya–Rotger–Sutherland, *Sato–Tate distributions and Galois
endomorphism modules in genus 2*, Conjecture 1.1). For a finite group the masses are proportional
to the class sizes, not in general uniform. Continuous class functions descend via
`TauCeti.ClassFunction.toConjClasses` without changing their integrals.
-/

public section

open MeasureTheory

namespace ConjClasses

variable {M : Type*} [Monoid M] [TopologicalSpace M]

/-- The Borel σ-algebra for the quotient topology on conjugacy classes. -/
instance instMeasurableSpace : MeasurableSpace (ConjClasses M) := borel _

instance instBorelSpace : BorelSpace (ConjClasses M) := ⟨rfl⟩

end ConjClasses

namespace TauCeti

/-- A class function descends continuously to conjugacy classes exactly when it is continuous. -/
@[simp]
theorem ClassFunction.continuous_toConjClasses_iff {G k : Type*} [Group G] [TopologicalSpace G]
    [Semiring k] [TopologicalSpace k] {f : ClassFunction k G} :
    Continuous (ClassFunction.toConjClasses f) ↔ Continuous f.val := by
  rw [ConjClasses.isQuotientMap_mk.continuous_iff]
  simp only [Function.comp_def, ClassFunction.toConjClasses_mk]

section Compact

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- The law of the conjugacy class of a Haar-distributed element of a compact group. -/
noncomputable def conjLaw : ProbabilityMeasure (ConjClasses G) :=
  (haarProb G).toProbabilityMeasure.map ConjClasses.mk

/-- The underlying measure of `conjLaw G` is the pushforward of Haar probability. -/
theorem toMeasure_conjLaw :
    (conjLaw G : Measure (ConjClasses G)) = (haarProb G).map ConjClasses.mk := by
  rw [conjLaw, ProbabilityMeasure.toMeasure_map, Measure.coe_toProbabilityMeasure]

variable {G}

/-- Averaging a continuous class function over the group agrees with averaging its descent
against the conjugacy-class law. -/
theorem ClassFunction.integral_toConjClasses {k : Type*} [NormedRing k] [NormedSpace ℝ k]
    (f : ClassFunction k G) (hf : Continuous f.val) :
    ∫ c, ClassFunction.toConjClasses f c ∂(conjLaw G : Measure (ConjClasses G)) =
      ∫ g, f.val g ∂haarProb G := by
  rw [toMeasure_conjLaw, integral_map ConjClasses.continuous_mk.measurable.aemeasurable
    (ClassFunction.continuous_toConjClasses_iff.mpr hf).aestronglyMeasurable_of_compactSpace]
  simp only [ClassFunction.toConjClasses_mk]

end Compact

/-- On a finite discrete group, each class has mass equal to its size divided by the group order. -/
@[simp]
theorem conjLaw_singleton {G : Type*} [Group G] [Finite G] [TopologicalSpace G]
    [DiscreteTopology G] [MeasurableSpace G] [BorelSpace G] (c : ConjClasses G) :
    (conjLaw G : Measure (ConjClasses G)) {c} = (c.carrier.ncard : ENNReal) / Nat.card G := by
  rw [toMeasure_conjLaw, Measure.map_apply ConjClasses.continuous_mk.measurable
    (measurableSet_singleton c), ← ConjClasses.carrier_eq_preimage_mk, haarProb_apply]

open Equiv

-- In S₃ the identity, transpositions and three-cycles have different masses.
example [TopologicalSpace (Perm (Fin 3))] [DiscreteTopology (Perm (Fin 3))]
    [MeasurableSpace (Perm (Fin 3))] [BorelSpace (Perm (Fin 3))]
    (σ τ : Perm (Fin 3)) (hs : σ.IsSwap) (ht : τ.IsThreeCycle) :
    let μ : Measure (ConjClasses (Perm (Fin 3))) := conjLaw (Perm (Fin 3))
    μ.real {ConjClasses.mk 1} = 1 / 6 ∧ μ.real {ConjClasses.mk σ} = 1 / 2 ∧
      μ.real {ConjClasses.mk τ} = 1 / 3 := by
  have hcard (π : Perm (Fin 3)) {n : ℕ} (h : π.cycleType = {n}) (hn : 2 ≤ n) (hn' : n ≤ 3) :
      (ConjClasses.mk π).carrier.ncard = (n - 1).factorial * Nat.choose 3 n := by
    rw [ConjClasses.ncard_carrier_mk_eq_card_filter]
    simp only [ConjClasses.mk_eq_mk_iff_isConj, Perm.isConj_iff_cycleType_eq, h]
    simpa only [Fintype.card_fin] using
      Perm.card_of_cycleType_singleton (α := Fin 3) hn (by simpa)
  simp only [measureReal_def, conjLaw_singleton, hcard σ (Perm.isSwap_iff_cycleType.mp hs)
    le_rfl (by decide), hcard τ ht.cycleType (by decide) le_rfl,
    ConjClasses.ncard_carrier_mk_of_mem_center (one_mem _), Nat.card_eq_fintype_card,
    Fintype.card_perm, Fintype.card_fin, ENNReal.toReal_div, ENNReal.toReal_natCast]
  norm_num [Nat.factorial, Nat.choose]

end TauCeti

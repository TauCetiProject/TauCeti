/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Constructions.KolmogorovExtension
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import TauCeti.MeasureTheory.Constructions.Projective

/-!
# Projective limits on products of standard Borel spaces

Mathlib's Kolmogorov extension theorem `MeasureTheory.isProjectiveLimit_projectiveLimit` is
stated for products of Polish spaces with their Borel σ-algebras. This file restates it for an
arbitrary family of standard Borel spaces, by endowing each coordinate with a compatible Polish
topology (`upgradeStandardBorel`).

## Main results

* `TauCeti.Measure.exists_isProjectiveLimit` realizes every projective family of probability
  laws on finite subsets of a family of standard Borel spaces.
* `Function.Embedding.exists_measurePreserving_finset_map` realizes the restriction of a
  projective family of probability laws to any embedded family of standard Borel spaces.
* `Set.exists_measurePreserving_finset` states the marginals directly on finite sets contained
  in a coordinate set.
-/

public section

noncomputable section

open MeasureTheory Function.Embedding

namespace TauCeti

namespace Measure

variable {ι : Type*} {X : ι → Type*} [∀ i, MeasurableSpace (X i)]

/-- **Kolmogorov extension theorem for standard Borel spaces.** Every projective family of
probability laws on the finite subproducts of a family of standard Borel spaces has a projective
limit, which is again a probability measure. It is unique by
`MeasureTheory.IsProjectiveLimit.unique`. -/
theorem exists_isProjectiveLimit [∀ i, StandardBorelSpace (X i)]
    (P : ∀ I : Finset ι, Measure (∀ i : I, X i)) [∀ I, IsProbabilityMeasure (P I)]
    (hP : IsProjectiveMeasureFamily P) :
    ∃ μ : Measure (∀ i, X i), IsProbabilityMeasure μ ∧ IsProjectiveLimit μ P := by
  let _ (i : ι) := upgradeStandardBorel (X i)
  exact ⟨projectiveLimit P hP, inferInstance, isProjectiveLimit_projectiveLimit hP⟩

end Measure

end TauCeti

namespace Function.Embedding

open TauCeti.Measure

variable {ι κ : Type*} {X : ι → Type*} [∀ i, MeasurableSpace (X i)]

/-- Realize a projective family of probability laws along an embedding `e : κ ↪ ι` with standard
Borel fibers `X (e j)`. The finite-dimensional marginals are transported by
`piFinsetMapMeasurableEquiv` to the original coordinate labels against `P (J.map e)`. -/
theorem exists_measurePreserving_finset_map (e : κ ↪ ι)
    [∀ j, StandardBorelSpace (X (e j))]
    (P : ∀ I : Finset ι, Measure (∀ i : I, X i)) [∀ I, IsProbabilityMeasure (P I)]
    (hP : IsProjectiveMeasureFamily P) :
    ∃ μ : Measure (∀ j, X (e j)), IsProbabilityMeasure μ ∧ ∀ J : Finset κ,
      MeasurePreserving (piFinsetMapMeasurableEquiv e J ∘ J.restrict) μ (P (J.map e)) := by
  obtain ⟨μ, hμprob, hμ⟩ := exists_isProjectiveLimit (X := fun j ↦ X (e j)) (reindexFamily e P)
    (isProjectiveMeasureFamily_reindexFamily e P hP)
  exact ⟨μ, hμprob, fun J ↦ ⟨by fun_prop, (e.isProjectiveLimit_reindexFamily_iff P μ).mp hμ J⟩⟩

end Function.Embedding

namespace Set

variable {ι : Type*} {X : ι → Type*} [∀ i, MeasurableSpace (X i)]

/-- Realize a projective family of probability laws on a set of standard Borel coordinates. Its
marginals are stated directly on finite sets contained in that set. -/
theorem exists_measurePreserving_finset (S : Set ι) [∀ i : S, StandardBorelSpace (X i)]
    (P : ∀ I : Finset ι, Measure (∀ i : I, X i)) [∀ I, IsProbabilityMeasure (P I)]
    (hP : IsProjectiveMeasureFamily P) :
    ∃ μ : Measure (∀ i : S, X i), IsProbabilityMeasure μ ∧
      ∀ (I : Finset ι) (hI : (I : Set ι) ⊆ S),
        MeasurePreserving (fun x (i : I) ↦ x ⟨i.val, hI i.property⟩) μ (P I) := by
  let e : S ↪ ι := ⟨Subtype.val, Subtype.val_injective⟩
  obtain ⟨μ, hprob, hμ⟩ := TauCeti.Measure.exists_isProjectiveLimit (X := fun i : S ↦ X i)
    (e.reindexFamily P) (e.isProjectiveMeasureFamily_reindexFamily P hP)
  exact ⟨μ, hprob, fun I hI ↦ ⟨by fun_prop, (S.isProjectiveLimit_reindexFamily_iff P μ).mp hμ I hI⟩⟩

end Set

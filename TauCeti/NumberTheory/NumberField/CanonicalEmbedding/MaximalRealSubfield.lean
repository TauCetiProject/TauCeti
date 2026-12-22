/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.CMField
public import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
import TauCeti.NumberTheory.NumberField.ComplexConjugation.MaximalRealSubfield

/-!
# The Minkowski space of the maximal real subfield

When `E` is a CM field, its maximal real subfield `E⁺` is totally real and its infinite places are
the restrictions of those of `E`, one for each; so the Minkowski space of `E⁺` is,
measure-preservingly, the space `ℝ^f` of real functions on the infinite places of `E`, with
`a ∈ E⁺` going to `v ↦ Re Φ_v(a)`; here `Φ_v(a)` is itself real
(`NumberField.InfinitePlace.im_embedding_maximalRealSubfield`).

## Main declarations

* `NumberField.IsCMField.exists_measurePreserving_mixedSpace_maximalRealSubfield`: the Minkowski
  space of `E⁺` is `ℝ^f`, measure-preservingly.

## Provenance

Ported from `New.exists_mixedEquiv_maximalRealSubfield` in
`src/Lib/General/NumberTheory/EmbeddingsAndDifferent.lean` of
https://github.com/leanprover-community/riemann-hypothesis at `bc0e48a9c6` (Apache 2.0, descended
from https://github.com/lsernau/grh-lean).
-/

public section
noncomputable section

open NumberField NumberField.InfinitePlace MeasureTheory

namespace NumberField.IsCMField

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

local notation3 "E⁺" => maximalRealSubfield E

open scoped Classical in
/-- The Minkowski space of the maximal real subfield `E⁺` of a CM field `E` is, measure
preservingly, the space of real functions on the infinite places of `E`, with the image of
`a ∈ E⁺` going to `v ↦ Re Φ_v(a)`. -/
theorem exists_measurePreserving_mixedSpace_maximalRealSubfield :
    ∃ e : mixedEmbedding.mixedSpace E⁺ ≃ₗ[ℝ] (InfinitePlace E → ℝ), MeasurePreserving e ∧
      ∀ a : E⁺, e (mixedEmbedding E⁺ a) = fun v ↦ (v.embedding (a : E)).re := by
  -- `E⁺` has no complex place, and its real places are those of `E` restricted to `E⁺`
  have : IsEmpty {w : InfinitePlace E⁺ // w.IsComplex} :=
    ⟨fun w ↦ not_isReal_iff_isComplex.mpr w.property (IsTotallyReal.isReal _)⟩
  let σ : InfinitePlace E ≃ {w : InfinitePlace E⁺ // w.IsReal} :=
    (equivInfinitePlace E).trans (Equiv.subtypeUnivEquiv IsTotallyReal.isReal).symm
  refine ⟨.prodUnique ≪≫ₗ .funCongrLeft ℝ ℝ σ, ?_, fun a ↦ funext fun v ↦ ?_⟩
  · have h_fst : MeasurePreserving (Prod.fst : mixedEmbedding.mixedSpace E⁺ →
        ({w : InfinitePlace E⁺ // w.IsReal} → ℝ)) := by
      rw [Measure.volume_eq_prod,
        Measure.volume_pi_eq_dirac (ι := {w : InfinitePlace E⁺ // w.IsComplex})]
      exact measurePreserving_fst
    exact ((volume_measurePreserving_piCongrLeft _ σ).symm _).comp h_fst
  · -- the real embedding of the restriction of `v` is `Φ_v` on `E⁺`, which is real there
    have h_emb := comap_embedding_of_isReal (algebraMap E⁺ E) (w := v) (IsTotallyReal.isReal _)
    have h_re : v.embedding (algebraMap E⁺ E a) = (v.embedding (a : E)).re := by
      rw [Algebra.algebraMap_ofSubsemiring_apply]
      exact Complex.ext (Complex.ofReal_re _).symm (by
        rw [Complex.ofReal_im]; exact im_embedding_maximalRealSubfield v a)
    apply Complex.ofReal_injective
    simpa [σ, embedding_of_isReal_apply, equivInfinitePlace_apply, h_emb] using h_re

end NumberField.IsCMField

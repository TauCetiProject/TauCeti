/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.CMField
public import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic

/-!
# The Minkowski space of the maximal real subfield

The embedding `Φ_v` at an infinite place `v` of a field `E` is real on its maximal real subfield
`E⁺`. When `E` is a CM field, `E⁺` is totally real and its infinite places are the restrictions of
those of `E`, one for each; so the Minkowski space of `E⁺` is, measure-preservingly, the space
`ℝ^f` of real functions on the infinite places of `E`, with `a ∈ E⁺` going to `v ↦ Re Φ_v(a)`.

## Main declarations

* `NumberField.InfinitePlace.im_embedding_maximalRealSubfield`: `Φ_v` is real on `E⁺`.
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

/-- The embedding `Φ_v` at an infinite place `v` of a field `E` is real on the maximal real
subfield: `Φ_v(a)` has imaginary part `0` for `a ∈ E⁺`. -/
theorem NumberField.InfinitePlace.im_embedding_maximalRealSubfield {E : Type*} [Field E]
    (v : InfinitePlace E) (a : maximalRealSubfield E) : (v.embedding (a : E)).im = 0 :=
  Complex.conj_eq_iff_im.mp ((mem_maximalRealSubfield_iff _).mp a.property v.embedding)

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
        ({w : InfinitePlace E⁺ // w.IsReal} → ℝ)) :=
      ⟨measurable_fst, by simp [volume]⟩
    exact ((volume_measurePreserving_piCongrLeft _ σ).symm _).comp h_fst
  · -- the real embedding of the restriction of `v` is `Φ_v` on `E⁺`, which is real there
    have h_emb := comap_embedding_of_isReal (algebraMap E⁺ E) (w := v) (IsTotallyReal.isReal _)
    have h_re : v.embedding (algebraMap E⁺ E a) = (v.embedding (a : E)).re := by
      rw [Subfield.algebraMap_ofSubfield, Subfield.subtype_apply]
      exact Complex.ext (Complex.ofReal_re _).symm (by
        rw [Complex.ofReal_im]; exact im_embedding_maximalRealSubfield v a)
    apply Complex.ofReal_injective
    simpa [σ, embedding_of_isReal_apply, equivInfinitePlace_apply, h_emb] using h_re

end NumberField.IsCMField

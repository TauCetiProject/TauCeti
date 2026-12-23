/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMType.Basic
public import TauCeti.NumberTheory.NumberField.InfinitePlace.ComplexExtension

/-!
# Infinite-place representatives in an induced CM type

Over a fixed base place, the representatives in the induced CM type are the extensions of
the chosen embedding at that place. When the base has just one infinite place, this identifies
all representatives in the induced CM type with the extensions of that embedding.
-/

public section

open NumberField

namespace TauCeti.CMType

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- At a place above the place of `σ`, the representative in the induced CM type is the
unique embedding at that place extending the selected base embedding `σ`. -/
theorem embedding_induced_of_mem_placesOver (Φ : CMType K) {σ : K →+* ℂ} (hσ : σ ∈ Φ)
    (w : InfinitePlace.placesOver L (InfinitePlace.mk σ)) :
    (Φ.induced (algebraMap K L)).embedding w.val =
      ((ComplexEmbedding.Extension.equivPlacesOver (Φ.ringHom_star_ne_self σ)).symm w).val := by
  refine (embedding_eq_iff _).mpr ⟨?_, ComplexEmbedding.Extension.mk_equivPlacesOver_symm_apply _ w⟩
  rwa [mem_induced, ComplexEmbedding.Extension.comp_eq]

variable [Subsingleton (InfinitePlace K)]

/-- For an induced CM type, the representative at `w` is the unique embedding at `w`
extending the selected base embedding, when the base has only one infinite place. -/
theorem embedding_induced (Φ : CMType K) {σ : K →+* ℂ} (hσ : σ ∈ Φ) (w : InfinitePlace L) :
    (Φ.induced (algebraMap K L)).embedding w =
      ((ComplexEmbedding.Extension.equivInfinitePlace (Φ.ringHom_star_ne_self σ)).symm w).val := by
  apply ((Φ.induced (algebraMap K L)).embedding_eq_iff).mpr
  constructor
  · rw [mem_induced, ComplexEmbedding.Extension.comp_eq]
    exact hσ
  · exact ComplexEmbedding.Extension.mk_equivInfinitePlace_symm_apply _ w

end TauCeti.CMType

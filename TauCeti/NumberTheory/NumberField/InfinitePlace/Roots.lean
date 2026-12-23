/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex

/-!
# Roots of rational polynomials at infinite places

Let `p` be a rational polynomial that splits in a characteristic-zero field `L`, such as a number
field. At every infinite place `w` of `L`, the embedding `w.embedding : L →+* ℂ` carries the roots
of `p` in `L` bijectively, with multiplicity, onto the complex roots of `p`. Consequently the
multiset of the absolute values `w r` of the roots `r` of `p` in `L` is the multiset of the norms
of the complex roots of `p`. Every symmetric function of these absolute values, such as the root
product `∏ max 1 ‖z‖` appearing in the Mahler measure of `p`, can therefore be computed in `L`.
If `L` is a splitting field of `p`, then `L` is totally real exactly when all complex roots of `p`
are real.

## Main results

* `NumberField.InfinitePlace.map_aroots_eq_map_norm_aroots`: the absolute values at `w` of the
  roots of `p` in `L` are the norms of the complex roots of `p`, with multiplicity.
* `NumberField.isTotallyReal_iff_forall_mem_rootSet_im_eq_zero`: a splitting field of `p` is
  totally real if and only if every complex root of `p` is real.
-/

public section

open Polynomial

namespace NumberField.InfinitePlace

variable {L : Type*} [Field L] [CharZero L]

/-- If `p` splits in the characteristic-zero field `L`, then at every infinite place `w` of `L` the
absolute values `w r` of the roots `r` of `p` in `L` are, with multiplicity, the norms of the
complex roots of `p`. -/
theorem map_aroots_eq_map_norm_aroots (w : InfinitePlace L) {p : ℚ[X]}
    (hs : (p.map (algebraMap ℚ L)).Splits) :
    (p.aroots L).map w = (p.aroots ℂ).map (‖·‖) := by
  have h : p.aroots ℂ = (p.aroots L).map w.embedding := by
    rw [aroots_def, aroots_def, ← hs.roots_map, Polynomial.map_map,
      Subsingleton.elim (w.embedding.comp (algebraMap ℚ L)) (algebraMap ℚ ℂ)]
  simp [h, norm_embedding_eq]

end NumberField.InfinitePlace

namespace NumberField

open ComplexEmbedding InfinitePlace

variable {L : Type*} [Field L] [CharZero L]

/-- A splitting field of a rational polynomial `p` is totally real if and only if every complex
root of `p` is real. -/
theorem isTotallyReal_iff_forall_mem_rootSet_im_eq_zero (p : ℚ[X]) [p.IsSplittingField ℚ L] :
    IsTotallyReal L ↔ ∀ z ∈ p.rootSet ℂ, z.im = 0 := by
  have := IsSplittingField.finiteDimensional L p
  have himage (φ : L →+* ℂ) : φ '' p.rootSet L = p.rootSet ℂ :=
    (IsSplittingField.splits L p).image_rootSet φ.toRatAlgHom
  constructor
  · intro _ z hz
    obtain ⟨φ⟩ : Nonempty (L →+* ℂ) := inferInstance
    rw [← himage φ] at hz
    obtain ⟨x, -, rfl⟩ := hz
    have hφ := IsTotallyReal.complexEmbedding_isReal φ
    apply Complex.conj_eq_iff_im.mp
    simpa [conjugate_coe_eq] using RingHom.congr_fun (isReal_iff.mp hφ) x
  · refine fun h ↦ ⟨fun v ↦ isReal_iff.mpr ?_⟩
    let φ := v.embedding
    have heq : (conjugate φ).toRatAlgHom = φ.toRatAlgHom :=
      AlgHom.ext_of_adjoin_eq_top (IsSplittingField.adjoin_rootSet L p) fun x hx ↦ by
        simpa [conjugate_coe_eq] using
          Complex.conj_eq_iff_im.mpr (h _ (himage φ ▸ Set.mem_image_of_mem φ hx))
    exact RingHom.ext fun x ↦ AlgHom.congr_fun heq x

end NumberField

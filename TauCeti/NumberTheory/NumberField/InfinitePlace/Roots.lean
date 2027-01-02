/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import TauCeti.FieldTheory.Perfect
import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic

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

Given a rational power basis of a number field `K`, real embeddings `K →+* ℝ` correspond via
`PowerBasis.liftEquiv'` to the real roots of the minimal polynomial of the generator, which are
simple because `ℚ` is perfect. Adapting Mathlib's `AlgHom.natCard_of_powerBasis` without assuming
splitting yields `PowerBasis.nrRealPlaces_eq_card_roots_minpoly`, and specializing to
`AdjoinRoot.powerBasis` yields `Polynomial.nrRealPlaces_adjoinRoot`.

## Main results

* `NumberField.InfinitePlace.map_aroots_eq_map_norm_aroots`: the absolute values at `w` of the
  roots of `p` in `L` are the norms of the complex roots of `p`, with multiplicity.
* `NumberField.isTotallyReal_iff_forall_mem_rootSet_im_eq_zero`: a splitting field of `p` is
  totally real if and only if every complex root of `p` is real.
* `PowerBasis.nrRealPlaces_eq_card_roots_minpoly`: the number of real places of a number field
  equals the number of real roots of the minimal polynomial of a rational power basis generator.
* `Polynomial.nrRealPlaces_adjoinRoot`: the number of real places of `AdjoinRoot f` for an
  irreducible rational polynomial `f` equals the number of real roots of `f`.

## References

* Mathlib's `AlgHom.natCard_of_powerBasis` is the proof model for
  `PowerBasis.nrRealPlaces_eq_card_roots_minpoly` (and hence `Polynomial.nrRealPlaces_adjoinRoot`),
  counting real roots without assuming splitting.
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

namespace PowerBasis

open NumberField NumberField.InfinitePlace

/-- For a rational power basis `pb` of a number field `K`, the number of real infinite places of
`K` equals the number of real roots of the minimal polynomial of `pb.gen` over `ℚ`. -/
theorem nrRealPlaces_eq_card_roots_minpoly {K : Type*} [Field K] [NumberField K]
    (pb : PowerBasis ℚ K) :
    nrRealPlaces K = ((minpoly ℚ pb.gen).map (algebraMap ℚ ℝ)).roots.card := by
  classical
  rw [← natCard_ringHom_real,
    Nat.card_congr (RingHom.equivRatAlgHom K ℝ),
    Nat.card_congr pb.liftEquiv',
    Nat.subtype_card _ (fun x ↦ Multiset.mem_toFinset),
    Multiset.toFinset_card_of_nodup ((minpoly.irreducible pb.isIntegral_gen).nodup_aroots ℝ),
    aroots_def]

end PowerBasis

namespace Polynomial

open NumberField NumberField.InfinitePlace

/-- For an irreducible rational polynomial `f`, the number of real infinite places of `AdjoinRoot f`
equals the number of real roots of `f`. -/
theorem nrRealPlaces_adjoinRoot (f : ℚ[X]) [Fact (Irreducible f)] :
    nrRealPlaces (AdjoinRoot f) = (f.map (algebraMap ℚ ℝ)).roots.card := by
  have hf : Irreducible f := Fact.out
  refine (AdjoinRoot.powerBasis hf.ne_zero).nrRealPlaces_eq_card_roots_minpoly.trans ?_
  have hmin : @minpoly ℚ (AdjoinRoot f) _ _ DivisionRing.toRatAlgebra
      (AdjoinRoot.powerBasis hf.ne_zero).gen = f * C f.leadingCoeff⁻¹ := by
    convert AdjoinRoot.minpoly_powerBasis_gen hf.ne_zero
    exact Subsingleton.elim _ _
  rw [hmin, ← aroots_def, mul_comm,
    aroots_C_mul f (inv_ne_zero (leadingCoeff_ne_zero.mpr hf.ne_zero)), aroots_def]

end Polynomial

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
  · exact fun h ↦ isTotallyReal_of_adjoin_eq_top
      (IntermediateField.adjoin_eq_top_of_algebra (hS := IsSplittingField.adjoin_rootSet L p))
      fun x hx φ ↦ h _ (himage φ ▸ Set.mem_image_of_mem φ hx)

end NumberField

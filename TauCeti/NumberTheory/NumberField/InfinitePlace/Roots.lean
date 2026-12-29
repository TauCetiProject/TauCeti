/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import Mathlib.RingTheory.AdjoinRoot
import Mathlib.FieldTheory.Separable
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

Real ring homomorphisms `K →+* ℝ` correspond bijectively to the real complex embeddings of `K`
(`NumberField.ComplexEmbedding.realRingHomEquiv`), so they count the real infinite places of a
number field (`NumberField.InfinitePlace.natCard_ringHom_real`). Given a rational power basis of
`K`, the real embeddings correspond via `PowerBasis.liftEquiv'` to the real roots of the minimal
polynomial of the generator, which are simple by separability in characteristic zero. In
particular, the number of real places of `AdjoinRoot f` for an irreducible rational polynomial `f`
is the number of real roots of `f` (`NumberField.InfinitePlace.nrRealPlaces_adjoinRoot`).

## Main results

* `NumberField.InfinitePlace.map_aroots_eq_map_norm_aroots`: the absolute values at `w` of the
  roots of `p` in `L` are the norms of the complex roots of `p`, with multiplicity.
* `NumberField.isTotallyReal_iff_forall_mem_rootSet_im_eq_zero`: a splitting field of `p` is
  totally real if and only if every complex root of `p` is real.
* `NumberField.ComplexEmbedding.realRingHomEquiv`: bijection between `K →+* ℝ` and the real
  complex embeddings of `K`.
* `NumberField.InfinitePlace.natCard_ringHom_real`: `Nat.card (K →+* ℝ) = nrRealPlaces K`.
* `NumberField.InfinitePlace.nrRealPlaces_eq_card_roots_minpoly`: the number of real places of a
  number field equals the number of real roots of the minimal polynomial of a rational power basis
  generator.
* `NumberField.InfinitePlace.nrRealPlaces_adjoinRoot`: the number of real places of `AdjoinRoot f`
  for an irreducible rational polynomial `f` equals the number of real roots of `f`.
-/

public section

open Polynomial

namespace NumberField.ComplexEmbedding

/-- Real ring homomorphisms `K →+* ℝ` correspond bijectively to the real complex embeddings of `K`,
by composing with the inclusion `ℝ →+* ℂ` and taking the real part as inverse. -/
def realRingHomEquiv (K : Type*) [Field K] :
    (K →+* ℝ) ≃ {φ : K →+* ℂ // IsReal φ} where
  toFun σ := ⟨Complex.ofRealHom.comp σ, isReal_iff.mpr (RingHom.ext fun x ↦ by simp)⟩
  invFun φ := φ.property.embedding
  left_inv σ := RingHom.ext fun x ↦ by simp [IsReal.embedding]
  right_inv φ := Subtype.ext (RingHom.ext fun x ↦ φ.property.coe_embedding_apply x)

@[simp]
theorem coe_realRingHomEquiv {K : Type*} [Field K] (σ : K →+* ℝ) :
    (realRingHomEquiv K σ : K →+* ℂ) = Complex.ofRealHom.comp σ :=
  (rfl)

@[simp]
theorem realRingHomEquiv_symm_apply {K : Type*} [Field K]
    (φ : {φ : K →+* ℂ // IsReal φ}) :
    (realRingHomEquiv K).symm φ = φ.property.embedding :=
  (rfl)

end NumberField.ComplexEmbedding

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

/-- The number of ring homomorphisms from a number field `K` to `ℝ` equals the number of real
infinite places of `K`. -/
theorem natCard_ringHom_real (K : Type*) [Field K] [NumberField K] :
    Nat.card (K →+* ℝ) = nrRealPlaces K := by
  classical
  rw [← card_real_embeddings, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (ComplexEmbedding.realRingHomEquiv K)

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
    aroots_def, Multiset.toFinset_card_of_nodup]
  exact nodup_roots ((separable_map (algebraMap ℚ ℝ)).mpr
    (Algebra.IsSeparable.isSeparable ℚ pb.gen))

/-- For an irreducible rational polynomial `f`, the number of real infinite places of `AdjoinRoot f`
equals the number of real roots of `f`. -/
theorem nrRealPlaces_adjoinRoot (f : ℚ[X]) [Fact (Irreducible f)] :
    nrRealPlaces (AdjoinRoot f) = (f.map (algebraMap ℚ ℝ)).roots.card := by
  classical
  have hf : Irreducible f := Fact.out
  rw [← natCard_ringHom_real,
    Nat.card_congr ((RingHom.equivRatAlgHom (AdjoinRoot f) ℝ).trans
      (AdjoinRoot.equiv ℝ ℚ f hf.ne_zero)),
    Nat.subtype_card _ (fun x ↦ Multiset.mem_toFinset),
    aroots_def, Multiset.toFinset_card_of_nodup]
  exact nodup_roots ((separable_map (algebraMap ℚ ℝ)).mpr hf.separable)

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
  · exact fun h ↦ isTotallyReal_of_adjoin_eq_top
      (IntermediateField.adjoin_eq_top_of_algebra (hS := IsSplittingField.adjoin_rootSet L p))
      fun x hx φ ↦ h _ (himage φ ▸ Set.mem_image_of_mem φ hx)

end NumberField

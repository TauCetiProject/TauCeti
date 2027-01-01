/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.TensorProduct.Points

import TauCeti.AlgebraicGeometry.AdicSpace.Spa.RationalSubset.DenseRange
import TauCeti.AlgebraicGeometry.AdicSpace.Spa.TensorProduct.Rational.Basic
import TauCeti.RingTheory.Huber.TensorProduct.Fraction

/-!
# Adic spectra of completed tensor products as subspaces

Let `(B, B⁺)` and `(C, C⁺)` be Huber pairs over `A`, along adic structure maps. Suppose that the
elements of `C` which are fractions `a / s` with `a s : A` and `s` a unit of `C` are dense in `C`.
Then the left projection embeds the adic spectrum of `(B, B⁺) ⊗̂_A (C, C⁺)` into
`Spa (B, B⁺)`. The example is the completed residue field of a point `x` of `Spa A`; over a Tate
ring, when `x` has rank at most one, the image is the fibre over `x`. The image of the projection
over a Tate ring is computed in
`TauCeti.AlgebraicGeometry.AdicSpace.Spa.TensorProduct.Points`.

## References

* R. Huber, *Étale cohomology of rigid analytic varieties and adic spaces*, (1.2.4).
-/

public section

namespace TauCeti.ValuationSpectrum

open Topology TauCeti.Huber TauCeti.Huber.CompletedTensor

variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
  [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
  [IsTopologicalRing A] [IsTopologicalRing B] [IsTopologicalRing C]
  [IsHuberRing B] [IsHuberRing C]
  [Algebra A B] [Algebra A C]
  [IsAdicHom (algebraMap A B)] [IsAdicHom (algebraMap A C)]

/-- **The projection from a completed tensor product is an embedding of adic spectra** when the
fractions of elements of `A` are dense in the second factor. -/
theorem isEmbedding_spaComap_completedTensor_inl (S : Pair B) (T : Pair C)
    (hC : Dense {c : C | ∃ a s : A, IsUnit (algebraMap A C s) ∧
      c * algebraMap A C s = algebraMap A C a}) :
    IsEmbedding (Pair.completedTensor.inl A S T).spaComap := by
  classical
  apply IsInducing.isEmbedding
  rw [Pair.Hom.spaComap_def]
  refine (Pair.completedTensor.inl A S T).continuous_toRingHom
    |>.isInducing_spaComap_of_rational_preimage _ _ _ fun U hU ↦ ?_
  obtain ⟨T', s', hT', rfl⟩ := mem_spaRationalFamily_iff.mp hU
  obtain ⟨-, G, p, -, heq⟩ := exists_pow_mem_rationalSubset_image_eq_of_denseRange
    (fractionHom A B C) (denseRange_fractionHom hC) (u := 0)
    (by simpa using IsTopologicallyNilpotent.zero) (S.completedTensor A T).plus T' hT' s'
  -- the open set given by `G` and `p` over the localization comes from an open set of `Spv B`
  obtain ⟨W, hW, hWG⟩ := (localization_comap_isInducing (denominators A B C)
    (Localization (denominators A B C))).isOpen_iff.mp (isOpen_basicOpenFinset G p)
  refine ⟨Subtype.val ⁻¹' W, hW.preimage continuous_subtypeVal, ?_⟩
  have hinl : (fractionHom A B C).comp (algebraMap B (Localization (denominators A B C))) =
      CompletedTensor.inl A B C := RingHom.ext fractionHom_algebraMap
  rw [← heq, val_preimage_rationalSubset, ← comap_preimage_basicOpenFinset, ← hWG]
  ext v
  simp only [Set.mem_preimage, spaComap_val, Pair.completedTensor.toRingHom_inl, comap_comap, hinl]

end TauCeti.ValuationSpectrum

end

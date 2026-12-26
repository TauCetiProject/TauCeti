/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.TensorProduct.Points

import TauCeti.AlgebraicGeometry.AdicSpace.Spa.RationalSubset.DenseRange
import TauCeti.AlgebraicGeometry.AdicSpace.Spa.TensorProduct.Rational.Basic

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

open TensorProduct Topology TauCeti.Huber

variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
  [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
  [IsTopologicalRing A] [IsTopologicalRing B] [IsTopologicalRing C]
  [IsHuberRing B] [IsHuberRing C]
  [Algebra A B] [Algebra A C]
  [IsAdicHom (algebraMap A B)] [IsAdicHom (algebraMap A C)]

attribute [local instance] CompletedTensor.rightAlgebra

variable (A B C) in
/-- The elements of `B` which come from elements of `A` that are units in `C`. -/
private abbrev denominators : Submonoid B :=
  Algebra.algebraMapSubmonoid B ((IsUnit.submonoid C).comap (algebraMap A C))

omit [IsHuberRing B] [IsHuberRing C] in
private theorem isUnit_inl (y : denominators A B C) :
    IsUnit (CompletedTensor.inl A B C y) := by
  obtain ⟨_, s, hs, rfl⟩ := y
  have hs' : IsUnit (algebraMap A C s) := hs
  rw [CompletedTensor.inl_algebraMap, ← CompletedTensor.inr_algebraMap]
  exact hs'.map _

variable (A B C) in
/-- The map from the localization of `B` at `denominators A B C` to the completed tensor ring. -/
private noncomputable def fractionHom :
    Localization (denominators A B C) →+* CompletedTensor A B C :=
  IsLocalization.lift (M := denominators A B C) (g := CompletedTensor.inl A B C) isUnit_inl

omit [IsHuberRing B] [IsHuberRing C] in
private theorem denseRange_fractionHom
    (hC : Dense {c : C | ∃ a s : A, IsUnit (algebraMap A C s) ∧
      c * algebraMap A C s = algebraMap A C a}) :
    DenseRange (fractionHom A B C) := by
  set R := (fractionHom A B C).range with hR
  have hinl (b : B) : CompletedTensor.inl A B C b ∈ R :=
    ⟨algebraMap B _ b, IsLocalization.lift_eq _ b⟩
  have hinr (c : C) : CompletedTensor.inr A B C c ∈ R.topologicalClosure := by
    refine map_mem_closure (CompletedTensor.continuous_inr A B C) (hC c) ?_
    rintro d ⟨a, s, hs, h⟩
    refine ⟨IsLocalization.mk' _ (algebraMap A B a)
      (⟨algebraMap A B s, s, hs, rfl⟩ : denominators A B C), ?_⟩
    rw [fractionHom, IsLocalization.lift_mk'_spec, CompletedTensor.inl_algebraMap,
      CompletedTensor.inl_algebraMap, ← CompletedTensor.inr_algebraMap,
      ← CompletedTensor.inr_algebraMap, ← map_mul, mul_comm, h]
  have key : Dense (R : Set (CompletedTensor A B C)) := by
    refine dense_closure.mp ((CompletedTensor.dense_adjoin_range_inl A B C).mono fun x hx ↦ ?_)
    rw [← Subring.coe_topologicalClosure, SetLike.mem_coe]
    refine Algebra.adjoin_induction (p := fun y _ ↦ y ∈ R.topologicalClosure)
      ?_ ?_ (fun _ _ _ _ ↦ add_mem) (fun _ _ _ _ ↦ mul_mem) hx
    · rintro _ ⟨b, rfl⟩
      exact R.le_topologicalClosure (hinl b)
    · intro c
      rw [CompletedTensor.algebraMap_rightAlgebra]
      exact hinr c
  rwa [hR, RingHom.coe_range] at key

omit [IsHuberRing B] [IsHuberRing C] in
/-- The elements of the completed tensor ring which are fractions of elements of `B` are dense
when the fractions of elements of `A` are dense in the second factor. -/
theorem dense_setOf_mul_completedTensor_inl_eq
    (hC : Dense {c : C | ∃ a s : A, IsUnit (algebraMap A C s) ∧
      c * algebraMap A C s = algebraMap A C a}) :
    Dense {c : CompletedTensor A B C | ∃ b s : B, IsUnit (CompletedTensor.inl A B C s) ∧
      c * CompletedTensor.inl A B C s = CompletedTensor.inl A B C b} := by
  refine (denseRange_fractionHom (B := B) hC).mono ?_
  rintro _ ⟨q, rfl⟩
  obtain ⟨b, y, rfl⟩ := IsLocalization.exists_mk'_eq (denominators A B C) q
  refine ⟨b, y, isUnit_inl y, ?_⟩
  rw [mul_comm]
  exact ((IsLocalization.lift_mk'_spec _ _ _ _).mp rfl).symm

/-- **The projection from a completed tensor product is an embedding of adic spectra** when the
fractions of elements of `A` are dense in the second factor. -/
theorem isEmbedding_spaComap_completedTensor_inl (S : Pair B) (T : Pair C)
    (hC : Dense {c : C | ∃ a s : A, IsUnit (algebraMap A C s) ∧
      c * algebraMap A C s = algebraMap A C a}) :
    IsEmbedding (Pair.completedTensor.inl A S T).spaComap := by
  classical
  refine IsInducing.isEmbedding
    ⟨le_antisymm (Pair.completedTensor.inl A S T).continuous_spaComap.le_induced ?_⟩
  rw [(isTopologicalBasis_spaRationalFamily (S.completedTensor A T).plus).eq_generateFrom]
  refine le_generateFrom fun U hU ↦ ?_
  obtain ⟨T', s', hT', rfl⟩ := mem_spaRationalFamily_iff.mp hU
  obtain ⟨-, G, p, -, heq⟩ := exists_pow_mem_rationalSubset_image_eq_of_denseRange
    (fractionHom A B C) (denseRange_fractionHom hC) (u := 0)
    (by simpa using IsTopologicallyNilpotent.zero) (S.completedTensor A T).plus T' hT' s'
  -- clear the denominators of the finitely many elements `p` and `g ∈ G`
  obtain ⟨m, hm⟩ := IsLocalization.exist_integer_multiples_of_finset
    (denominators A B C) (S := Localization (denominators A B C)) (insert p G)
  have hb : ∀ g ∈ insert p G, ∃ b : B, CompletedTensor.inl A B C b =
      CompletedTensor.inl A B C m * fractionHom A B C g := by
    intro g hg
    obtain ⟨b, hb⟩ := hm g hg
    refine ⟨b, ?_⟩
    have h := congrArg (fractionHom A B C) hb
    rwa [Algebra.smul_def, map_mul, fractionHom, IsLocalization.lift_eq,
      IsLocalization.lift_eq] at h
  choose! b hb using hb
  refine isOpen_induced_iff.mpr
    ⟨_, isOpen_val_preimage_rationalSubset S.plus (G.image b) (b p), ?_⟩
  have h (g) (hg : g ∈ insert p G) :
      CompletedTensor.inl A B C (b g) = fractionHom A B C g * CompletedTensor.inl A B C m :=
    (hb g hg).trans (mul_comm _ _)
  have hG : (G.image b).image (CompletedTensor.inl A B C) =
      (G.image (fractionHom A B C)).image (· * CompletedTensor.inl A B C m) := by
    rw [Finset.image_image, Finset.image_image]
    exact Finset.image_congr fun g hg ↦ h g (Finset.mem_insert_of_mem hg)
  rw [Pair.completedTensor.inl_spaComap_preimage_rationalSubset S T (G.image b) (b p), ← heq,
    ← rationalSubset_image_mul_right _ (G.image (fractionHom A B C)) (fractionHom A B C p)
      (CompletedTensor.inl A B C m) (isUnit_inl m), hG, h p (Finset.mem_insert_self _ _)]

end TauCeti.ValuationSpectrum

end

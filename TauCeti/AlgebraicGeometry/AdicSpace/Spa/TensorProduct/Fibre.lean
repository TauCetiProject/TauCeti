/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.TensorProduct.Points

import TauCeti.AlgebraicGeometry.AdicSpace.Spa.RationalSubset.DenseRange

/-!
# Adic spectra of completed tensor products as subspaces

Let `(B, B⁺)` and `(C, C⁺)` be Huber pairs over `A`, along adic structure maps. Suppose that the
elements of `C` which are fractions `a / s` with `a s : A` and `s` a unit of `C` are dense in `C`.
Then the left projection embeds the adic spectrum of `(B, B⁺) ⊗̂_A (C, C⁺)` into
`Spa (B, B⁺)`. The example is the completed residue field of a point of `Spa A`, where this gives
the fibre.

Over a Tate ring the image of the projection consists of the points of `Spa (B, B⁺)` whose
restriction to `A` is the restriction of a point of `Spa (C, C⁺)`.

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
/-- The elements of the completed tensor ring which lie in `B` after multiplication by an element
of `A` whose image in `C` is a unit. -/
private def fractionSubring : Subring (CompletedTensor A B C) where
  carrier := {x | ∃ (b : B) (s : A), IsUnit (algebraMap A C s) ∧
    x * CompletedTensor.inr A B C (algebraMap A C s) = CompletedTensor.inl A B C b}
  zero_mem' := ⟨0, 1, by simp, by simp⟩
  one_mem' := ⟨1, 1, by simp, by simp⟩
  neg_mem' := by
    rintro x ⟨b, s, hs, h⟩
    exact ⟨-b, s, hs, by rw [neg_mul, h, map_neg]⟩
  mul_mem' := by
    rintro x y ⟨b, s, hs, h⟩ ⟨b', s', hs', h'⟩
    refine ⟨b * b', s * s', by rw [map_mul]; exact hs.mul hs', ?_⟩
    rw [map_mul, map_mul, map_mul, ← h, ← h']
    ring
  add_mem' := by
    rintro x y ⟨b, s, hs, h⟩ ⟨b', s', hs', h'⟩
    refine ⟨b * algebraMap A B s' + b' * algebraMap A B s, s * s',
      by rw [map_mul]; exact hs.mul hs', ?_⟩
    rw [map_add, map_mul (CompletedTensor.inl A B C), map_mul (CompletedTensor.inl A B C),
      ← h, ← h', CompletedTensor.inl_algebraMap, CompletedTensor.inl_algebraMap,
      map_mul, map_mul, CompletedTensor.inr_algebraMap, CompletedTensor.inr_algebraMap]
    ring

omit [IsHuberRing B] [IsHuberRing C] in
private theorem dense_fractionSubring
    (hC : Dense {c : C | ∃ a s : A, IsUnit (algebraMap A C s) ∧
      c * algebraMap A C s = algebraMap A C a}) :
    Dense (fractionSubring A B C : Set (CompletedTensor A B C)) := by
  set R := fractionSubring A B C
  have hinl (b : B) : CompletedTensor.inl A B C b ∈ R := ⟨b, 1, by simp, by simp⟩
  have hinr (c : C) : CompletedTensor.inr A B C c ∈ R.topologicalClosure := by
    refine map_mem_closure (CompletedTensor.continuous_inr A B C) (hC c) ?_
    rintro d ⟨a, s, hs, h⟩
    exact ⟨algebraMap A B a, s, hs, by
      rw [← map_mul, h, CompletedTensor.inr_algebraMap, CompletedTensor.inl_algebraMap]⟩
  refine dense_closure.mp ((CompletedTensor.dense_adjoin_range_inl A B C).mono fun x hx ↦ ?_)
  change x ∈ R.topologicalClosure
  refine Algebra.adjoin_induction (p := fun y _ ↦ y ∈ R.topologicalClosure)
    ?_ ?_ (fun _ _ _ _ ↦ add_mem) (fun _ _ _ _ ↦ mul_mem) hx
  · rintro _ ⟨b, rfl⟩
    exact R.le_topologicalClosure (hinl b)
  · intro c
    rw [CompletedTensor.algebraMap_rightAlgebra]
    exact hinr c

omit [IsHuberRing B] [IsHuberRing C] in
/-- Finitely many elements of `fractionSubring A B C` have a common denominator. -/
private theorem exists_forall_mul_inr_eq_inl (H : Finset (fractionSubring A B C)) :
    ∃ m : A, IsUnit (algebraMap A C m) ∧ ∀ g ∈ H, ∃ b : B,
      (g : CompletedTensor A B C) * CompletedTensor.inr A B C (algebraMap A C m) =
        CompletedTensor.inl A B C b := by
  classical
  induction H using Finset.induction with
  | empty => exact ⟨1, by simp, by simp⟩
  | insert g H _ ih =>
    obtain ⟨m, hm, hH⟩ := ih
    obtain ⟨b, s, hs, h⟩ := g.property
    refine ⟨s * m, by rw [map_mul]; exact hs.mul hm, Finset.forall_mem_insert .. |>.mpr
      ⟨⟨b * algebraMap A B m, ?_⟩, fun g' hg' ↦ ?_⟩⟩
    · rw [map_mul, map_mul, ← mul_assoc, h, map_mul (CompletedTensor.inl A B C),
        CompletedTensor.inl_algebraMap, CompletedTensor.inr_algebraMap]
    · obtain ⟨b', h'⟩ := hH g' hg'
      refine ⟨b' * algebraMap A B s, ?_⟩
      rw [map_mul, map_mul, mul_comm (CompletedTensor.inr A B C (algebraMap A C s)),
        ← mul_assoc, h', map_mul (CompletedTensor.inl A B C),
        CompletedTensor.inl_algebraMap, CompletedTensor.inr_algebraMap]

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
  have hR := dense_fractionSubring (B := B) hC
  obtain ⟨-, G, p, -, heq⟩ := exists_pow_mem_rationalSubset_image_eq_of_denseRange
    (fractionSubring A B C).subtype hR.denseRange_subtypeVal (u := 0)
    (by simpa using IsTopologicallyNilpotent.zero) (S.completedTensor A T).plus T' hT' s'
  -- clear the denominators of the finitely many elements `p` and `g ∈ G`
  obtain ⟨m, hm, hb⟩ := exists_forall_mul_inr_eq_inl (insert p G)
  choose! b hb using hb
  refine isOpen_induced_iff.mpr
    ⟨_, isOpen_val_preimage_rationalSubset S.plus (G.image b) (b p), ?_⟩
  ext z
  have hu : z.val.valuation (CompletedTensor.inr A B C (algebraMap A C m)) ≠ 0 :=
    ((hm.map (CompletedTensor.inr A B C)).map z.val.valuation).ne_zero
  have hle (x y : fractionSubring A B C) (hx : x ∈ insert p G) (hy : y ∈ insert p G) :
      z.val.toValuativeRel.vle (CompletedTensor.inl A B C (b x))
          (CompletedTensor.inl A B C (b y)) ↔
        z.val.toValuativeRel.vle (x : CompletedTensor A B C) y := by
    rw [← hb x hx, ← hb y hy, ← valuation_le_iff, ← valuation_le_iff, map_mul, map_mul]
    exact mul_le_mul_iff_of_pos_right (pos_iff_ne_zero.mpr hu)
  have hne : z.val.toValuativeRel.vle (CompletedTensor.inl A B C (b p)) 0 ↔
      z.val.toValuativeRel.vle (p : CompletedTensor A B C) 0 := by
    rw [← hb p (Finset.mem_insert_self _ _), ← valuation_le_iff, ← valuation_le_iff, map_mul,
      map_zero, nonpos_iff_eq_zero, nonpos_iff_eq_zero, mul_eq_zero, or_iff_left hu]
  have hres (x y : B) : ((Pair.completedTensor.inl A S T).spaComap z).val.toValuativeRel.vle x y ↔
      z.val.toValuativeRel.vle (CompletedTensor.inl A B C x) (CompletedTensor.inl A B C y) := by
    rw [Pair.Hom.spaComap_val, Pair.completedTensor.toRingHom_inl, comap_vle]
  rw [Set.mem_preimage, Set.mem_preimage, Set.mem_preimage, ← heq, mem_rationalSubset_iff,
    mem_rationalSubset_iff]
  simp only [hres, map_zero, z.property, ((Pair.completedTensor.inl A S T).spaComap z).property,
    true_and, Finset.forall_mem_image, Subring.coe_subtype]
  exact and_congr (forall₂_congr fun g hg ↦
      hle g p (Finset.mem_insert_of_mem hg) (Finset.mem_insert_self _ _)) (not_congr hne)

/-- **The image of the adic spectrum of a completed tensor product over a Tate ring**: it is the
set of points of `Spa (B, B⁺)` whose restriction to `A` comes from a point of `Spa (C, C⁺)`. -/
theorem range_spaComap_completedTensor_inl [IsTateRing A] (S : Pair B) (T : Pair C) :
    Set.range (Pair.completedTensor.inl A S T).spaComap =
      {y | comap (algebraMap A B) y.val ∈
        Set.range fun x : spa T.plus ↦ comap (algebraMap A C) x.val} := by
  ext y
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨(Pair.completedTensor.inr A S T).spaComap z, ?_⟩
    change comap (algebraMap A C) ((Pair.completedTensor.inr A S T).spaComap z).val =
      comap (algebraMap A B) ((Pair.completedTensor.inl A S T).spaComap z).val
    rw [Pair.Hom.spaComap_val, Pair.Hom.spaComap_val, Pair.completedTensor.toRingHom_inl,
      Pair.completedTensor.toRingHom_inr,
      ← Function.comp_apply (f := comap (algebraMap A C)), ← comap_comp,
      ← CompletedTensor.inl_comp_algebraMap, comap_comp, Function.comp_apply]
  · rintro ⟨x, hx⟩
    obtain ⟨z, hz, -⟩ := exists_spaPoint_completedTensor A S T y x hx.symm
    refine ⟨z, Subtype.ext ?_⟩
    rw [Pair.Hom.spaComap_val, Pair.completedTensor.toRingHom_inl, hz]

end TauCeti.ValuationSpectrum

end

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
`Spa (B, B⁺)`. The example is the completed residue field of a point `x` of `Spa A`; over a Tate
ring, when `x` has rank at most one, the image is the fibre over `x`.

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
  ext z
  have hu : z.val.valuation (CompletedTensor.inl A B C m) ≠ 0 :=
    ((isUnit_inl m).map z.val.valuation).ne_zero
  have hle (x y : Localization (denominators A B C)) (hx : x ∈ insert p G)
      (hy : y ∈ insert p G) :
      z.val.toValuativeRel.vle (CompletedTensor.inl A B C (b x))
          (CompletedTensor.inl A B C (b y)) ↔
        z.val.toValuativeRel.vle (fractionHom A B C x) (fractionHom A B C y) := by
    rw [hb x hx, hb y hy, ← valuation_le_iff, ← valuation_le_iff, map_mul, map_mul]
    exact mul_le_mul_iff_of_pos_left (pos_iff_ne_zero.mpr hu)
  have hne : z.val.toValuativeRel.vle (CompletedTensor.inl A B C (b p)) 0 ↔
      z.val.toValuativeRel.vle (fractionHom A B C p) 0 := by
    rw [hb p (Finset.mem_insert_self _ _), ← valuation_le_iff, ← valuation_le_iff, map_mul,
      map_zero, nonpos_iff_eq_zero, nonpos_iff_eq_zero, mul_eq_zero, or_iff_right hu]
  have hres (x y : B) : ((Pair.completedTensor.inl A S T).spaComap z).val.toValuativeRel.vle x y ↔
      z.val.toValuativeRel.vle (CompletedTensor.inl A B C x) (CompletedTensor.inl A B C y) := by
    rw [Pair.Hom.spaComap_val, Pair.completedTensor.toRingHom_inl, comap_vle]
  rw [Set.mem_preimage, Set.mem_preimage, Set.mem_preimage, ← heq, mem_rationalSubset_iff,
    mem_rationalSubset_iff]
  simp only [hres, map_zero, z.property, ((Pair.completedTensor.inl A S T).spaComap z).property,
    true_and, Finset.forall_mem_image]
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
    simp only [Pair.Hom.spaComap_val, Pair.completedTensor.toRingHom_inl,
      Pair.completedTensor.toRingHom_inr, comap_comap, CompletedTensor.inl_comp_algebraMap]
  · rintro ⟨x, hx⟩
    obtain ⟨z, hz, -⟩ := exists_spaPoint_completedTensor A S T y x hx.symm
    refine ⟨z, Subtype.ext ?_⟩
    rw [Pair.Hom.spaComap_val, Pair.completedTensor.toRingHom_inl, hz]

end TauCeti.ValuationSpectrum

end

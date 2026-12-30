/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
import TauCeti.AlgebraicGeometry.Morphisms.QuasiCompact
import TauCeti.AlgebraicGeometry.Pullback.OpenImmersion

/-!
# Quasi-separatedness from a cover by nonvanishing loci

For a quasi-compact surjective `c : X ⟶ Q`, a morphism `q : Q ⟶ S` is quasi-separated if `Q` has a
cover by quasi-separated opens whose preimages in `X` are nonvanishing loci of sections of
invertible sheaves over preimages of opens of `S`. The scheme `X` need not be quasi-separated.
-/

public section

open CategoryTheory Limits TopologicalSpace TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry

/-- Let `c : X ⟶ Q` be quasi-compact and surjective, and let `q : Q ⟶ S` be a morphism of schemes.
Suppose that every point of `Q` has a quasi-separated open neighbourhood `D`, for instance an affine
one, for which there are an invertible sheaf `L` on `X`, an open `W` of `S` and a section `s` of `L`
over the preimage of `W` with nonvanishing locus `c⁻¹ D`. Then `q` is quasi-separated. -/
theorem QuasiSeparated.of_forall_exists_preimage_eq_nonvanishingLocus {X Q S : Scheme}
    (c : X ⟶ Q) (q : Q ⟶ S) [QuasiCompact c] [Surjective c]
    (h : ∀ y : Q, ∃ (L : InvertibleSheaf X) (W : S.Opens) (s : Γ(L.obj, (c ≫ q) ⁻¹ᵁ W))
      (D : Q.Opens), IsQuasiSeparated (D : Set Q) ∧ y ∈ D ∧ c ⁻¹ᵁ D = L.obj.nonvanishingLocus s) :
    QuasiSeparated q := by
  -- Around the projections of a point `z` of `Q ×_S Q` take affine opens `E` and `D₁ ⊆ D` over an
  -- affine open `W₁ ⊆ W`. The diagonal pulls `E ×_{W₁} D₁` back to `E ∩ D₁`, which is quasi-compact
  -- since `E ∩ D` is: that is the image of the nonvanishing locus of `s` on `c⁻¹ E`.
  have H := IsPullback.of_hasPullback q q
  refine ⟨IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict fun z ↦ ?_⟩
  obtain ⟨L, W, s, D, hD, hzD, hs⟩ := h (pullback.snd q q z)
  have hDW : D ≤ q ⁻¹ᵁ W := le_preimage_of_preimage_le_of_comp_eq (i := c) rfl
    (hs.trans_le (L.obj.nonvanishingLocus_le s))
  obtain ⟨W₁, hW₁, hzW₁, hW₁W⟩ := exists_isAffineOpen_mem_and_subset (q.mem_preimage.mp (hDW hzD))
  obtain ⟨D₁, hD₁, hzD₁, hle⟩ := exists_isAffineOpen_mem_and_subset (U := D ⊓ q ⁻¹ᵁ W₁) ⟨hzD, hzW₁⟩
  rw [Opens.carrier_eq_coe, SetLike.coe_subset_coe, le_inf_iff] at hle
  obtain ⟨E, hE, hzE, hEW₁⟩ := exists_isAffineOpen_mem_and_subset
    ((pullback.fst q q).mem_preimage.mp (H.toCommSq.preimage_le_preimage_of_le hle.2 hzD₁))
  let j : c ⁻¹ᵁ E ⟶ (c ≫ q) ⁻¹ᵁ W := homOfLE (c.preimage_mono (hEW₁.trans (q.preimage_mono hW₁W)))
  have hED := (Scheme.Modules.isCompact_nonvanishingLocus (c.isCompact_preimage hE.isCompact)
    (L.obj.presheaf.map j.op s)).image c.continuous
  rw [Scheme.Modules.nonvanishingLocus_map, ← hs, ← c.preimage_inf, Scheme.Hom.coe_preimage,
    Set.image_preimage_eq _ c.surjective] at hED
  have : IsAffine _ := H.isAffineOpen_preimage_inf_preimage hW₁ hE hD₁ hEW₁ hle.2
  refine ⟨pullback.fst q q ⁻¹ᵁ E ⊓ pullback.snd q q ⁻¹ᵁ D₁, ⟨hzE, hzD₁⟩,
    HasAffineProperty.iff_of_isAffine.mpr (isCompact_iff_compactSpace.mp ?_)⟩
  simpa only [Scheme.Hom.preimage_inf, ← Scheme.Hom.comp_preimage, pullback.diagonal_fst,
    pullback.diagonal_snd, Scheme.Hom.id_preimage, Opens.coe_inf, Set.inter_assoc,
    Set.inter_eq_self_of_subset_right hle.1] using
    hD _ _ Set.inter_subset_right (E ⊓ D).isOpen hED hle.1 D₁.isOpen hD₁.isCompact

end AlgebraicGeometry

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.NodalGluing.AffineContraction
import TauCeti.Algebra.Algebra.Hom
import TauCeti.AlgebraicGeometry.Gluing.AffinePushout.Basic

/-!
# Connected fibres of an affine branch contraction

The point fibres over the augmentation locus are images of the fibres of the contracted
branch over the base. Elsewhere each fibre consists of the retained point alone.

Adapted from the GromovWitten contributors' [BranchContractionFibres.lean](https://github.com/Paul-Lez/GromovWitten/blob/f27f369076556f42df6f09bb02cdd802fc0bfa2f/GromovWitten/AlgebraicGeometry/Curves/Clutching/BranchContractionFibres.lean)
(Apache 2.0). The base may have arbitrarily many points.
-/

public section

open AlgebraicGeometry CategoryTheory PrimeSpectrum

namespace AlgHom

universe u

variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra R B] (εA : A →ₐ[R] R) (εB : B →ₐ[R] R)

/-- The fibre above an augmented point is the image of the corresponding fibre of the second
branch. The retained point is already in this image, via the second augmentation. -/
theorem preimage_singleton_affineBranchContraction (r : PrimeSpectrum R) :
    (affineBranchContraction εA εB).base ⁻¹' {comap (εA : A →+* R) r} =
      comap (εA.pullbackSnd εB) '' (comap (algebraMap R B) ⁻¹' {r}) := by
  have hinj := comap_injective_of_surjective (εA : A →+* R) εA.augmentation_surjective
  have hs := (εA : A →+* R).surjective_sumElim_comap_pullback (εB : B →+* R)
    εA.augmentation_surjective
  have hfst (a : PrimeSpectrum A) :
      affineBranchContraction εA εB (comap (εA.pullbackFst εB) a) = a :=
    congrArg (fun f : Spec (.of A) ⟶ Spec (.of A) ↦ f a)
      (SpecMap_pullbackFst_comp_affineBranchContraction εA εB)
  have hsnd (b : PrimeSpectrum B) :
      affineBranchContraction εA εB (comap (εA.pullbackSnd εB) b) =
        comap (εA : A →+* R) (comap (algebraMap R B) b) :=
    congrArg (fun f : Spec (.of B) ⟶ Spec (.of A) ↦ f b)
      (SpecMap_pullbackSnd_comp_affineBranchContraction εA εB)
  ext x
  constructor
  · intro hx
    obtain ⟨a | b, rfl⟩ := hs x
    · change affineBranchContraction εA εB (comap (εA.pullbackFst εB) a) = _ at hx
      rw [hfst] at hx
      subst a
      refine ⟨comap (εB : B →+* R) r, ?_, ?_⟩
      · change comap (algebraMap R B) (comap (εB : B →+* R) r) = r
        rw [← comap_comp_apply, εB.comp_algebraMap, Algebra.algebraMap_self, comap_id]
      · exact congrArg (fun f : Spec (.of R) ⟶ Spec (.of (εA.pullback εB)) ↦ f r)
          ((εA : A →+* R).commSq_SpecMap_pullback (εB : B →+* R)).w.symm
    · exact ⟨b, hinj ((hsnd b).symm.trans hx), rfl⟩
  · rintro ⟨b, hb, rfl⟩
    exact (hsnd b).trans (congrArg (comap (εA : A →+* R)) hb)

/-- If the contracted branch has connected point fibres over the base, then the affine
contraction has connected point fibres. -/
theorem isConnected_preimage_singleton_affineBranchContraction
    (h : ∀ r : PrimeSpectrum R, _root_.IsConnected (comap (algebraMap R B) ⁻¹' {r}))
    (a : PrimeSpectrum A) :
    _root_.IsConnected ((affineBranchContraction εA εB).base ⁻¹' {a}) := by
  by_cases ha : a ∈ Set.range (comap (εA : A →+* R))
  · obtain ⟨r, rfl⟩ := ha
    rw [preimage_singleton_affineBranchContraction]
    exact (h r).image _ (continuous_comap _).continuousOn
  have hs := (εA : A →+* R).surjective_sumElim_comap_pullback (εB : B →+* R)
    εA.augmentation_surjective
  have he : (affineBranchContraction εA εB).base ⁻¹' {a} = {comap (εA.pullbackFst εB) a} := by
    refine Set.eq_singleton_iff_unique_mem.mpr ⟨?_, ?_⟩
    · exact congrArg (fun f : Spec (.of A) ⟶ Spec (.of A) ↦ f a)
        (SpecMap_pullbackFst_comp_affineBranchContraction εA εB)
    · intro x hx
      obtain ⟨b | b, rfl⟩ := hs x
      · have hb : affineBranchContraction εA εB (comap (εA.pullbackFst εB) b) = b :=
          congrArg (fun f : Spec (.of A) ⟶ Spec (.of A) ↦ f b)
            (SpecMap_pullbackFst_comp_affineBranchContraction εA εB)
        exact congrArg (comap (εA.pullbackFst εB : εA.pullback εB →+* A)) (hb.symm.trans hx)
      · have hb : affineBranchContraction εA εB (comap (εA.pullbackSnd εB) b) =
            comap (εA : A →+* R) (comap (algebraMap R B) b) :=
          congrArg (fun f : Spec (.of B) ⟶ Spec (.of A) ↦ f b)
            (SpecMap_pullbackSnd_comp_affineBranchContraction εA εB)
        exact (ha ⟨_, hb.symm.trans hx⟩).elim
  rw [he]
  exact isConnected_singleton

end AlgHom

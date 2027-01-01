/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.NodalGluing.AffineContraction.Basic
import Mathlib.AlgebraicGeometry.PullbackCarrier
import TauCeti.Algebra.Algebra.Hom
import TauCeti.AlgebraicGeometry.Gluing.AffinePushout.Basic
import TauCeti.Topology.Category.TopCat.Pushout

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

/-- The contraction sends a point on the retained branch back to that point. -/
@[simp]
theorem affineBranchContraction_pullbackFst_apply (a : PrimeSpectrum A) :
    affineBranchContraction εA εB (comap (εA.pullbackFst εB) a) = a := by
  have hmap : Spec.map (CommRingCat.ofHom (εA.pullbackFst εB : εA.pullback εB →+* A)) a =
      comap (εA.pullbackFst εB) a := by
    simpa only [CommRingCat.hom_ofHom] using
      Spec.map_apply (CommRingCat.ofHom (εA.pullbackFst εB : εA.pullback εB →+* A)) a
  have hsection : (Spec.map (CommRingCat.ofHom
      (εA.pullbackFst εB : εA.pullback εB →+* A)) ≫
      affineBranchContraction εA εB) a = (𝟙 (Spec (.of A))) a :=
    congrArg (fun f : Spec (.of A) ⟶ Spec (.of A) => f a)
      (SpecMap_pullbackFst_comp_affineBranchContraction εA εB)
  have hcomp : affineBranchContraction εA εB
      (Spec.map (CommRingCat.ofHom (εA.pullbackFst εB : εA.pullback εB →+* A)) a) =
        (Spec.map (CommRingCat.ofHom (εA.pullbackFst εB : εA.pullback εB →+* A)) ≫
          affineBranchContraction εA εB) a :=
    (Scheme.Hom.comp_apply
      (Spec.map (CommRingCat.ofHom (εA.pullbackFst εB : εA.pullback εB →+* A)))
      (affineBranchContraction εA εB) a).symm
  have hid : (𝟙 (Spec (.of A))) a = a := by
    rw [Scheme.Hom.id_base]
    exact TopCat.id_app (Spec (.of A)).toPresheafedSpace (a : Spec (.of A))
  simpa only [hmap, ← hcomp] using hsection.trans hid

/-- The contraction sends a point on the contracted branch through its augmentation. -/
@[simp]
theorem affineBranchContraction_pullbackSnd_apply (b : PrimeSpectrum B) :
    affineBranchContraction εA εB (comap (εA.pullbackSnd εB) b) =
      comap (εA : A →+* R) (comap (algebraMap R B) b) := by
  have hmapSnd : Spec.map (CommRingCat.ofHom
      (εA.pullbackSnd εB : εA.pullback εB →+* B)) b = comap (εA.pullbackSnd εB) b := by
    simpa only [CommRingCat.hom_ofHom] using
      Spec.map_apply (CommRingCat.ofHom
        (εA.pullbackSnd εB : εA.pullback εB →+* B)) b
  have hmapBase : Spec.map (CommRingCat.ofHom (algebraMap R B)) b =
      comap (algebraMap R B) b := by
    simpa only [CommRingCat.hom_ofHom] using
      Spec.map_apply (CommRingCat.ofHom (algebraMap R B)) b
  have hmapAug : Spec.map (CommRingCat.ofHom (εA : A →+* R))
      (Spec.map (CommRingCat.ofHom (algebraMap R B)) b) =
        comap (εA : A →+* R) (Spec.map (CommRingCat.ofHom (algebraMap R B)) b) := by
    simpa only [CommRingCat.hom_ofHom] using
      Spec.map_apply (CommRingCat.ofHom (εA : A →+* R))
        (Spec.map (CommRingCat.ofHom (algebraMap R B)) b)
  have hmapImage : Spec.map (CommRingCat.ofHom (εA : A →+* R))
      (Spec.map (CommRingCat.ofHom (algebraMap R B)) b) =
        comap (εA : A →+* R) (comap (algebraMap R B) b) :=
    hmapAug.trans (congrArg (comap (εA : A →+* R)) hmapBase)
  have hsection : (Spec.map (CommRingCat.ofHom (εA.pullbackSnd εB : εA.pullback εB →+* B)) ≫
      affineBranchContraction εA εB) b =
        (Spec.map (CommRingCat.ofHom (algebraMap R B)) ≫
          Spec.map (CommRingCat.ofHom (εA : A →+* R))) b :=
    congrArg (fun f : Spec (.of B) ⟶ Spec (.of A) => f b)
      (SpecMap_pullbackSnd_comp_affineBranchContraction εA εB)
  have hcomp : affineBranchContraction εA εB
      (Spec.map (CommRingCat.ofHom (εA.pullbackSnd εB : εA.pullback εB →+* B)) b) =
        (Spec.map (CommRingCat.ofHom
          (εA.pullbackSnd εB : εA.pullback εB →+* B)) ≫ affineBranchContraction εA εB) b :=
    (Scheme.Hom.comp_apply
      (Spec.map (CommRingCat.ofHom (εA.pullbackSnd εB : εA.pullback εB →+* B)))
      (affineBranchContraction εA εB) b).symm
  have hlast : (Spec.map (CommRingCat.ofHom (algebraMap R B)) ≫
      Spec.map (CommRingCat.ofHom (εA : A →+* R))) b =
        comap (εA : A →+* R) (comap (algebraMap R B) b) :=
    (Scheme.Hom.comp_apply (Spec.map (CommRingCat.ofHom (algebraMap R B)))
      (Spec.map (CommRingCat.ofHom (εA : A →+* R))) b).trans hmapImage
  exact (congrArg (affineBranchContraction εA εB) hmapSnd.symm).trans
    (hcomp.trans (hsection.trans hlast))

/-- The fibre over an augmented point is the image of the corresponding fibre of the second
branch. The retained point is already in this image, via the second augmentation. -/
theorem preimage_singleton_affineBranchContraction (r : Spec (.of R)) :
    (affineBranchContraction εA εB).base ⁻¹'
        {Spec.map (CommRingCat.ofHom (εA : A →+* R)) r} =
      Spec.map (CommRingCat.ofHom (εA.pullbackSnd εB : εA.pullback εB →+* B)) ''
        (Spec.map (CommRingCat.ofHom (algebraMap R B)) ⁻¹' {r}) := by
  simpa only [Set.image_singleton] using
    (Scheme.image_preimage_eq_of_isPullback
      (isPullback_affineBranchContraction εA εB).flip {r}).symm

/-- Away from the augmentation locus, the fibre of the affine contraction is the singleton
containing its point on the retained branch. -/
theorem preimage_singleton_affineBranchContraction_of_notMem_range
    (a : PrimeSpectrum A)
    (ha : a ∉ Set.range (Spec.map (CommRingCat.ofHom (εA : A →+* R)))) :
    (affineBranchContraction εA εB).base ⁻¹' {a} =
      {comap (εA.pullbackFst εB) a} := by
  -- The algebra pullback and its projections have the same underlying ring data.
  have hpush := (εA : A →+* R).isPushout_base_SpecMap_pullback
    (εB : B →+* R) εA.augmentation_surjective
  refine Set.eq_singleton_iff_unique_mem.mpr ⟨?_, ?_⟩
  · exact affineBranchContraction_pullbackFst_apply εA εB a
  · intro x hx
    have hcover : x ∈ Set.range (comap (εA.pullbackFst εB : εA.pullback εB →+* A)) ∪
        Set.range (comap (εA.pullbackSnd εB : εA.pullback εB →+* B)) :=
      (TauCeti.TopCat.range_union_range_of_isPushout hpush).ge (Set.mem_univ x)
    obtain ⟨b, rfl⟩ | ⟨b, rfl⟩ := hcover
    · exact congrArg (comap (εA.pullbackFst εB : εA.pullback εB →+* A))
        ((affineBranchContraction_pullbackFst_apply εA εB b).symm.trans hx)
    · have hmapBase : Spec.map (CommRingCat.ofHom (algebraMap R B)) b =
          comap (algebraMap R B) b := by
        simpa only [CommRingCat.hom_ofHom] using
          Spec.map_apply (CommRingCat.ofHom (algebraMap R B)) b
      have hmapAug : Spec.map (CommRingCat.ofHom (εA : A →+* R))
          (Spec.map (CommRingCat.ofHom (algebraMap R B)) b) =
            comap (εA : A →+* R) (Spec.map (CommRingCat.ofHom (algebraMap R B)) b) := by
        simpa only [CommRingCat.hom_ofHom] using
          Spec.map_apply (CommRingCat.ofHom (εA : A →+* R))
            (Spec.map (CommRingCat.ofHom (algebraMap R B)) b)
      have hmapImage : Spec.map (CommRingCat.ofHom (εA : A →+* R))
          (Spec.map (CommRingCat.ofHom (algebraMap R B)) b) =
            comap (εA : A →+* R) (comap (algebraMap R B) b) :=
        hmapAug.trans (congrArg (comap (εA : A →+* R)) hmapBase)
      have hpoint :
          Spec.map (CommRingCat.ofHom (εA : A →+* R))
              (Spec.map (CommRingCat.ofHom (algebraMap R B)) b) = a :=
        hmapImage.trans ((affineBranchContraction_pullbackSnd_apply εA εB b).symm.trans hx)
      exact (ha ⟨_, hpoint⟩).elim

/-- If the contracted branch has connected point fibres over the base, then the affine
contraction has connected point fibres. -/
theorem isConnected_preimage_singleton_affineBranchContraction
    (h : ∀ r : Spec (.of R),
      _root_.IsConnected (Spec.map (CommRingCat.ofHom (algebraMap R B)) ⁻¹' {r}))
    (a : PrimeSpectrum A) :
    _root_.IsConnected ((affineBranchContraction εA εB).base ⁻¹' {a}) := by
  by_cases ha : a ∈ Set.range (Spec.map (CommRingCat.ofHom (εA : A →+* R)))
  · obtain ⟨r, rfl⟩ := ha
    -- The range witness is a point of `Spec`; the carrier coercion prevents `rw` from
    -- matching the fibre formula, so expose its `Spec.map_apply` form explicitly.
    change _root_.IsConnected ((affineBranchContraction εA εB).base ⁻¹'
      {Spec.map (CommRingCat.ofHom (εA : A →+* R)) r})
    rw [preimage_singleton_affineBranchContraction (εA := εA) (εB := εB) r]
    exact (h r).image _ (Scheme.Hom.continuous
      (Spec.map (CommRingCat.ofHom (εA.pullbackSnd εB : εA.pullback εB →+* B)))).continuousOn
  · rw [preimage_singleton_affineBranchContraction_of_notMem_range εA εB a ha]
    exact isConnected_singleton

end AlgHom

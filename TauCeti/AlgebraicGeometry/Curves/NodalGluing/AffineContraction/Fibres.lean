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

/-- Point coverage of the algebra pullback, transported from the ring pullback along
pullbackRingEquiv. -/
private theorem surjective_sumElim_comap_algPullback :
    Function.Surjective
      (Sum.elim
        (comap (εA.pullbackFst εB : εA.pullback εB →+* A))
        (comap (εA.pullbackSnd εB : εA.pullback εB →+* B))) := by
  let e : (εA : A →+* R).pullback (εB : B →+* R) ≃+* εA.pullback εB :=
    AlgHom.pullbackRingEquiv εA εB
  have he : Function.Surjective
      (e : (εA : A →+* R).pullback (εB : B →+* R) →+* εA.pullback εB) := e.surjective
  have hcover := (εA : A →+* R).surjective_sumElim_comap_pullback
    (εB : B →+* R) εA.augmentation_surjective
  intro x
  obtain ⟨i, hi⟩ := hcover (comap e x)
  cases i with
  | inl a =>
      refine ⟨Sum.inl a, ?_⟩
      apply PrimeSpectrum.comap_injective_of_surjective
        (e : (εA : A →+* R).pullback (εB : B →+* R) →+* εA.pullback εB) he
      have hi' :
          comap ((εA : A →+* R).pullbackFst (εB : B →+* R)) a = comap e x := by
        simpa only [Sum.elim_inl] using hi
      change
        comap
            (e : (εA : A →+* R).pullback (εB : B →+* R) →+* εA.pullback εB)
            (comap ((εA.pullbackFst εB : εA.pullback εB →+* A)) a) =
          comap
            (e : (εA : A →+* R).pullback (εB : B →+* R) →+* εA.pullback εB) x
      rw [← PrimeSpectrum.comap_comp_apply, AlgHom.pullbackFst_comp_pullbackRingEquiv]
      exact hi'
  | inr b =>
      refine ⟨Sum.inr b, ?_⟩
      apply PrimeSpectrum.comap_injective_of_surjective
        (e : (εA : A →+* R).pullback (εB : B →+* R) →+* εA.pullback εB) he
      have hi' :
          comap ((εA : A →+* R).pullbackSnd (εB : B →+* R)) b = comap e x := by
        simpa only [Sum.elim_inr] using hi
      change
        comap
            (e : (εA : A →+* R).pullback (εB : B →+* R) →+* εA.pullback εB)
            (comap ((εA.pullbackSnd εB : εA.pullback εB →+* B)) b) =
          comap
            (e : (εA : A →+* R).pullback (εB : B →+* R) →+* εA.pullback εB) x
      rw [← PrimeSpectrum.comap_comp_apply, AlgHom.pullbackSnd_comp_pullbackRingEquiv]
      exact hi'

/-- The contraction sends a point on the retained branch back to that point. -/
@[simp]
theorem affineBranchContraction_pullbackFst_apply (a : PrimeSpectrum A) :
    affineBranchContraction εA εB (comap (εA.pullbackFst εB) a) = a :=
  congrArg (fun f : Spec (.of A) ⟶ Spec (.of A) => f a)
    (SpecMap_pullbackFst_comp_affineBranchContraction εA εB)

/-- The contraction sends a point on the contracted branch through its augmentation. -/
@[simp]
theorem affineBranchContraction_pullbackSnd_apply (b : PrimeSpectrum B) :
    affineBranchContraction εA εB (comap (εA.pullbackSnd εB) b) =
      comap (εA : A →+* R) (comap (algebraMap R B) b) :=
  congrArg (fun f : Spec (.of B) ⟶ Spec (.of A) => f b)
    (SpecMap_pullbackSnd_comp_affineBranchContraction εA εB)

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
    (a : PrimeSpectrum A) (ha : a ∉ Set.range (comap (εA : A →+* R))) :
    (affineBranchContraction εA εB).base ⁻¹' {a} =
      {comap (εA.pullbackFst εB) a} := by
  have hcover := surjective_sumElim_comap_algPullback εA εB
  refine Set.eq_singleton_iff_unique_mem.mpr ⟨?_, ?_⟩
  · exact affineBranchContraction_pullbackFst_apply εA εB a
  · intro x hx
    obtain ⟨b | b, rfl⟩ := hcover x
    · exact congrArg (comap (εA.pullbackFst εB : εA.pullback εB →+* A))
        ((affineBranchContraction_pullbackFst_apply εA εB b).symm.trans hx)
    · exact (ha ⟨_, (affineBranchContraction_pullbackSnd_apply εA εB b).symm.trans hx⟩).elim

/-- If the contracted branch has connected point fibres over the base, then the affine
contraction has connected point fibres. -/
theorem isConnected_preimage_singleton_affineBranchContraction
    (h : ∀ r : Spec (.of R),
      _root_.IsConnected (Spec.map (CommRingCat.ofHom (algebraMap R B)) ⁻¹' {r}))
    (a : PrimeSpectrum A) :
    _root_.IsConnected ((affineBranchContraction εA εB).base ⁻¹' {a}) := by
  by_cases ha : a ∈ Set.range (comap (εA : A →+* R))
  · obtain ⟨r, rfl⟩ := ha
    let r' : Spec (.of R) := r
    change _root_.IsConnected ((affineBranchContraction εA εB).base ⁻¹'
      {Spec.map (CommRingCat.ofHom (εA : A →+* R)) r'})
    rw [preimage_singleton_affineBranchContraction (εA := εA) (εB := εB) r']
    exact (h r').image _ (Scheme.Hom.continuous
      (Spec.map (CommRingCat.ofHom (εA.pullbackSnd εB : εA.pullback εB →+* B)))).continuousOn
  · rw [preimage_singleton_affineBranchContraction_of_notMem_range εA εB a ha]
    exact isConnected_singleton

end AlgHom

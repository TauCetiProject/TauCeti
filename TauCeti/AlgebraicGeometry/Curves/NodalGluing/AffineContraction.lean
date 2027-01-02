/-
Copyright (c) 2026 Paul Lezeau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paul Lezeau, OpenAI Codex
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop
public import TauCeti.RingTheory.Pullback.Branch
import TauCeti.Algebra.Algebra.Hom
import TauCeti.AlgebraicGeometry.Gluing.AffinePushout.Basic

/-!
# Affine contraction of a clutched branch

For two augmented algebras `A` and `B` over `R`, the affine pullback of the augmentations
models the clutching of the two branches. The map to `Spec A` is the identity on the first
branch and collapses the second through the augmentation. For commutative rings, the
scheme-theoretic inverse image of the augmentation locus is the second branch.

## References

* [GromovWitten, branch contraction](https://github.com/Paul-Lez/GromovWitten/blob/f27f369076556f42df6f09bb02cdd802fc0bfa2f/GromovWitten/AlgebraicGeometry/Curves/Clutching/BranchContraction.lean).
-/

public section

open CategoryTheory AlgebraicGeometry

universe u v w

namespace AlgHom

section Spectra

variable {R : Type u} {A : Type v} {B : Type w}
  [CommSemiring R] [CommSemiring A] [CommSemiring B] [Algebra R A] [Algebra R B]
  (εA : A →ₐ[R] R) (εB : B →ₐ[R] R)

/-- The inverse image of the augmentation ideal's zero locus is the zero locus of the second
projection's kernel. -/
theorem preimage_comap_branchContractionAlgHom_zeroLocus_ker :
    PrimeSpectrum.comap
        (AlgHom.branchContractionAlgHom εA εB : A →+* εA.pullback εB) ⁻¹'
      PrimeSpectrum.zeroLocus (RingHom.ker (εA : A →+* R) : Set A) =
    PrimeSpectrum.zeroLocus
      (RingHom.ker (εA.pullbackSnd εB : εA.pullback εB →+* B) : Set (εA.pullback εB)) := by
  rw [PrimeSpectrum.preimage_comap_zeroLocus, ← PrimeSpectrum.zeroLocus_span,
    ← Ideal.map_span, Ideal.span_eq, AlgHom.map_branchContractionAlgHom_ker]

end Spectra

section Schemes

variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra R B] (εA : A →ₐ[R] R) (εB : B →ₐ[R] R)

/-- The affine contraction of the second branch onto the first branch's augmentation locus. -/
noncomputable def affineBranchContraction : Spec (.of (εA.pullback εB)) ⟶ Spec (.of A) :=
  Spec.map
    (CommRingCat.ofHom (AlgHom.branchContractionAlgHom εA εB : A →+* εA.pullback εB))

/-- The affine contraction is induced by the coefficient algebra homomorphism. -/
theorem affineBranchContraction_def :
    affineBranchContraction εA εB =
      Spec.map
        (CommRingCat.ofHom (AlgHom.branchContractionAlgHom εA εB : A →+* εA.pullback εB)) := by
  rw [affineBranchContraction]

/-- The affine contraction restricts to the identity on the retained branch. -/
@[reassoc (attr := simp)]
theorem SpecMap_pullbackFst_comp_affineBranchContraction :
    Spec.map (CommRingCat.ofHom (εA.pullbackFst εB : εA.pullback εB →+* A)) ≫
      affineBranchContraction εA εB = 𝟙 _ := by
  rw [affineBranchContraction, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have h : (εA.pullbackFst εB : εA.pullback εB →+* A).comp
      (AlgHom.branchContractionAlgHom εA εB : A →+* εA.pullback εB) =
      RingHom.id A :=
    congrArg (fun f : A →ₐ[R] A => (f : A →+* A))
      (AlgHom.pullbackFst_comp_branchContractionAlgHom εA εB)
  rw [h, CommRingCat.ofHom_id, Spec.map_id]

/-- The contracted branch is the base change of the contraction along the augmentation locus. -/
theorem isPullback_affineBranchContraction :
    IsPullback
      (Spec.map (CommRingCat.ofHom (εA.pullbackSnd εB : εA.pullback εB →+* B)))
      (Spec.map (CommRingCat.ofHom (algebraMap R B)))
      (affineBranchContraction εA εB)
      (Spec.map (CommRingCat.ofHom (εA : A →+* R))) := by
  have hεA : Function.Surjective (εA : A →+* R) := εA.augmentation_surjective
  have hsq :
      CommRingCat.ofHom (AlgHom.branchContractionAlgHom εA εB : A →+* εA.pullback εB) ≫
          CommRingCat.ofHom (εA.pullbackSnd εB : εA.pullback εB →+* B) =
        CommRingCat.ofHom (εA : A →+* R) ≫ CommRingCat.ofHom (algebraMap R B) := by
    rw [← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun f : A →ₐ[R] B => CommRingCat.ofHom (f : A →+* B))
      (AlgHom.pullbackSnd_comp_branchContractionAlgHom εA εB)
  exact AlgebraicGeometry.isPullback_SpecMap_of_surjective_of_map_ker_eq
    (CommRingCat.ofHom (εA.pullbackSnd εB : εA.pullback εB →+* B))
    (CommRingCat.ofHom (algebraMap R B))
    (CommRingCat.ofHom (AlgHom.branchContractionAlgHom εA εB : A →+* εA.pullback εB))
    (CommRingCat.ofHom (εA : A →+* R))
    (AlgHom.surjective_pullbackSnd_of_surjective εA εB hεA)
    hεA hsq
    (AlgHom.map_branchContractionAlgHom_ker εA εB)

/-- The affine contraction restricted to the second branch factors through the augmentation. -/
@[reassoc (attr := simp)]
theorem SpecMap_pullbackSnd_comp_affineBranchContraction :
    Spec.map (CommRingCat.ofHom (εA.pullbackSnd εB : εA.pullback εB →+* B)) ≫
      affineBranchContraction εA εB =
      Spec.map (CommRingCat.ofHom (algebraMap R B)) ≫
        Spec.map (CommRingCat.ofHom (εA : A →+* R)) :=
  (isPullback_affineBranchContraction εA εB).w

/-- Away from the augmentation locus the affine branch contraction is an isomorphism.
The retained branch gives the inverse there. -/
theorem isIso_affineBranchContraction_morphismRestrict_compl_zeroLocus_ker :
    IsIso (affineBranchContraction εA εB ∣_
      (⟨(PrimeSpectrum.zeroLocus (RingHom.ker (εA : A →+* R))).compl,
        (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl⟩ : (Spec (.of A)).Opens)) := by
  let p := (εA : A →+* R)
  let q := (εB : B →+* R)
  let U : (Spec (.of A)).Opens := ⟨(PrimeSpectrum.zeroLocus (RingHom.ker p)).compl,
    (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl⟩
  let V : (Spec (.of (εA.pullback εB))).Opens :=
    ⟨(PrimeSpectrum.zeroLocus (RingHom.ker (εA.pullbackSnd εB : εA.pullback εB →+* B))).compl,
      (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl⟩
  let i := Spec.map (CommRingCat.ofHom (εA.pullbackFst εB : εA.pullback εB →+* A))
  have hrest : IsIso (i ∣_ V) :=
    p.isIso_SpecMap_morphismRestrict_pullbackFst_compl_zeroLocus_ker_pullbackSnd q
  have hV : V = affineBranchContraction εA εB ⁻¹ᵁ U := by
    rw [affineBranchContraction_def]
    apply TopologicalSpace.Opens.ext
    rw [Scheme.Hom.coe_preimage, funext (Spec.map_apply _)]
    rw [CommRingCat.hom_ofHom]
    exact (Set.preimage_compl.trans
      (congrArg Set.compl (preimage_comap_branchContractionAlgHom_zeroLocus_ker εA εB))).symm
  rw [hV] at hrest
  have hcomp : IsIso ((i ≫ affineBranchContraction εA εB) ∣_ U) := by
    rw [SpecMap_pullbackFst_comp_affineBranchContraction]
    infer_instance
  rw [morphismRestrict_comp] at hcomp
  exact (isIso_comp_left_iff (i ∣_ affineBranchContraction εA εB ⁻¹ᵁ U)
    (affineBranchContraction εA εB ∣_ U)).mp hcomp

end Schemes

end AlgHom

/-
Copyright (c) 2026 Paul Lezeau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paul Lezeau, OpenAI Codex
-/
module

public import TauCeti.RingTheory.Pullback
public import Mathlib.AlgebraicGeometry.Scheme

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

namespace TauCeti.AlgebraicGeometry

universe u v w

section Algebra

variable {R : Type u} {A : Type v} {B : Type w} [CommSemiring R] [Semiring A] [Semiring B]
  [Algebra R A] [Algebra R B] (εA : A →ₐ[R] R) (εB : B →ₐ[R] R)

/-- The coefficient map of the affine contraction, extending the identity of the retained
branch by the constant section on the contracted branch. -/
def branchContractionAlgHom : A →ₐ[R] εA.pullback εB :=
  εA.pullbackLift εB (AlgHom.id R A) ((Algebra.ofId R B).comp εA) (by
    ext a
    simp)

/-- The first projection splits the contraction's coefficient map. -/
@[simp]
theorem pullbackFst_branchContractionAlgHom (a : A) :
    εA.pullbackFst εB (branchContractionAlgHom εA εB a) = a := by
  simp [branchContractionAlgHom]

/-- The second projection of the coefficient map factors through the augmentation. -/
@[simp]
theorem pullbackSnd_branchContractionAlgHom (a : A) :
    εA.pullbackSnd εB (branchContractionAlgHom εA εB a) = algebraMap R B (εA a) := by
  simp [branchContractionAlgHom]

/-- The coefficient map carries the augmentation ideal onto the kernel of the second projection. -/
theorem map_ker_branchContractionAlgHom :
    Ideal.map (branchContractionAlgHom εA εB).toRingHom (RingHom.ker εA.toRingHom) =
      RingHom.ker (εA.pullbackSnd εB).toRingHom := by
  refine le_antisymm (Ideal.map_le_iff_le_comap.2 ?_) ?_
  · intro a ha
    rw [Ideal.mem_comap, RingHom.mem_ker]
    have ha' : εA a = 0 := RingHom.mem_ker.mp ha
    simp [ha']
  · intro x hx
    have hs : εA.pullbackSnd εB x = 0 := RingHom.mem_ker.mp hx
    have ha : εA (εA.pullbackFst εB x) = 0 := by
      have h := AlgHom.pullback_comm_sq_apply εA εB x
      rw [← AlgHom.pullbackFst_apply εA εB x, ← AlgHom.pullbackSnd_apply εA εB x,
        hs, map_zero] at h
      exact h
    have heq : branchContractionAlgHom εA εB (εA.pullbackFst εB x) = x := by
      apply AlgHom.pullback_ext
      · simp
      · rw [pullbackSnd_branchContractionAlgHom, ha, map_zero, hs]
    rw [← heq]
    exact Ideal.mem_map_of_mem _ (RingHom.mem_ker.mpr ha)

end Algebra

section Spectra

variable {R : Type u} {A : Type v} {B : Type w}
  [CommSemiring R] [CommSemiring A] [CommSemiring B] [Algebra R A] [Algebra R B]
  (εA : A →ₐ[R] R) (εB : B →ₐ[R] R)

/-- The inverse image of the augmentation ideal's zero locus is the zero locus of the second
projection's kernel. -/
theorem preimage_zeroLocus_branchContraction :
    PrimeSpectrum.comap (branchContractionAlgHom εA εB).toRingHom ⁻¹'
      PrimeSpectrum.zeroLocus (RingHom.ker εA.toRingHom : Set A) =
    PrimeSpectrum.zeroLocus (RingHom.ker (εA.pullbackSnd εB).toRingHom : Set (εA.pullback εB)) := by
  rw [PrimeSpectrum.preimage_comap_zeroLocus, ← PrimeSpectrum.zeroLocus_span,
    ← Ideal.map_span, Ideal.span_eq, map_ker_branchContractionAlgHom]

end Spectra

section Schemes

variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra R B] (εA : A →ₐ[R] R) (εB : B →ₐ[R] R)

/-- The affine contraction of the second branch onto the first branch's augmentation locus. -/
noncomputable def affineBranchContraction : Spec (.of (εA.pullback εB)) ⟶ Spec (.of A) :=
  Spec.map (CommRingCat.ofHom (branchContractionAlgHom εA εB).toRingHom)

/-- The affine contraction is induced by the coefficient algebra homomorphism. -/
theorem affineBranchContraction_def :
    affineBranchContraction εA εB =
      Spec.map (CommRingCat.ofHom (branchContractionAlgHom εA εB).toRingHom) := by
  rw [affineBranchContraction]

/-- The affine contraction restricts to the identity on the retained branch. -/
@[reassoc (attr := simp)]
theorem affineBranchContraction_fst :
    Spec.map (CommRingCat.ofHom (εA.pullbackFst εB : εA.pullback εB →+* A)) ≫
      affineBranchContraction εA εB = 𝟙 _ := by
  rw [affineBranchContraction, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have h : (εA.pullbackFst εB : εA.pullback εB →+* A).comp
      (branchContractionAlgHom εA εB).toRingHom =
      RingHom.id A := by
    ext a
    exact pullbackFst_branchContractionAlgHom εA εB a
  rw [h, CommRingCat.ofHom_id, Spec.map_id]

/-- The affine contraction restricted to the second branch factors through the augmentation. -/
@[reassoc (attr := simp)]
theorem affineBranchContraction_snd :
    Spec.map (CommRingCat.ofHom (εA.pullbackSnd εB : εA.pullback εB →+* B)) ≫
      affineBranchContraction εA εB =
      Spec.map (CommRingCat.ofHom (algebraMap R B)) ≫
        Spec.map (CommRingCat.ofHom (εA : A →+* R)) := by
  rw [affineBranchContraction, ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    ← CommRingCat.ofHom_comp]
  congr 2
  ext a
  exact pullbackSnd_branchContractionAlgHom εA εB a

end Schemes

end TauCeti.AlgebraicGeometry

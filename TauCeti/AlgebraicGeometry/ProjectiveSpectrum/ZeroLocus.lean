/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ClosedImmersion
public import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
public import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Quotient
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Integral

/-!
# Projective zero loci and homogeneous quotients

The projective zero locus of a relevant homogeneous prime is irreducible,
and the corresponding reduced closed subscheme is integral.
Homogeneous elements separate points from closed subsets
(`ProjectiveSpectrum.exists_homogeneous_mem_notMem_of_isClosed`).

For a homogeneous ideal `I`, the quotient map induces a closed immersion
`I.projι`. When the quotient ring is reduced, `HomogeneousIdeal.ker_projι`
identifies its kernel with the vanishing ideal of the projective zero locus.
`HomogeneousIdeal.range_projι` describes its image for every homogeneous ideal.
-/

public section

open AlgebraicGeometry CategoryTheory ProjectiveSpectrum HomogeneousIdeal

universe u

/-- The projective zero locus of a relevant homogeneous prime is irreducible. -/
theorem ProjectiveSpectrum.isIrreducible_zeroLocus_of_isPrime {A σ : Type*}
    [CommRing A] [SetLike σ A] [AddSubmonoidClass σ A] {𝒜 : ℕ → σ} [GradedRing 𝒜]
    (I : HomogeneousIdeal 𝒜) [I.toIdeal.IsPrime] (hI : ¬ irrelevant 𝒜 ≤ I) :
    IsIrreducible (zeroLocus 𝒜 I.toIdeal) := by
  let x : ProjectiveSpectrum 𝒜 := ⟨I, inferInstance, hI⟩
  have hc := (isIrreducible_singleton (x := x)).closure
  rw [← zeroLocus_vanishingIdeal_eq_closure, vanishingIdeal_singleton] at hc
  exact hc

/-- **Homogeneous elements separate points from closed sets.** If `x` does not lie in the closed
subset `Z` of `Proj 𝒜`, some homogeneous element vanishes on `Z` but not at `x`. -/
theorem ProjectiveSpectrum.exists_homogeneous_mem_notMem_of_isClosed {A σ : Type*}
    [CommRing A] [SetLike σ A] [AddSubmonoidClass σ A] {𝒜 : ℕ → σ} [GradedRing 𝒜]
    {Z : Set (ProjectiveSpectrum 𝒜)} (hZ : IsClosed Z) {x : ProjectiveSpectrum 𝒜} (hx : x ∉ Z) :
    ∃ i, ∃ s ∈ 𝒜 i, (∀ z ∈ Z, s ∈ z.asHomogeneousIdeal) ∧ s ∉ x.asHomogeneousIdeal := by
  classical
  obtain ⟨T, rfl⟩ := (ProjectiveSpectrum.isClosed_iff_zeroLocus 𝒜 Z).mp hZ
  rw [mem_zeroLocus, Set.not_subset] at hx
  obtain ⟨a, haT, hax⟩ := hx
  -- Some homogeneous component of an equation `a` of `Z` does not vanish at `x`.
  obtain ⟨i, hi⟩ : ∃ i, (DirectSum.decompose 𝒜 a i : A) ∉ x.asHomogeneousIdeal := by
    by_contra! h
    refine hax ?_
    rw [← DirectSum.sum_support_decompose 𝒜 a]
    exact x.asHomogeneousIdeal.toIdeal.sum_mem fun i _ ↦ h i
  exact ⟨i, _, SetLike.coe_mem _, fun z hz ↦ z.asHomogeneousIdeal.isHomogeneous i (hz haT), hi⟩

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

variable {A : Type u} {σ : Type*} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  (𝒜 : ℕ → σ) [GradedRing 𝒜]

/-- The projective zero locus of the equations in an ideal, bundled as a closed set. -/
noncomputable def projectiveZeroLocus (I : Ideal A) :
    TopologicalSpace.Closeds (Proj 𝒜) :=
  ⟨zeroLocus 𝒜 I, isClosed_zeroLocus _ _⟩

@[simp]
theorem coe_projectiveZeroLocus (I : Ideal A) :
    (projectiveZeroLocus 𝒜 I : Set (Proj 𝒜)) = zeroLocus 𝒜 I := (rfl)

/-- The ideal sheaf defining the reduced structure on the projective zero locus. -/
noncomputable def projectiveVanishingIdeal (I : Ideal A) : (Proj 𝒜).IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal (projectiveZeroLocus 𝒜 I)

/-- The projective vanishing ideal is the vanishing ideal sheaf of the closed zero locus. -/
theorem projectiveVanishingIdeal_def (I : Ideal A) :
    projectiveVanishingIdeal 𝒜 I =
      Scheme.IdealSheafData.vanishingIdeal (projectiveZeroLocus 𝒜 I) := (rfl)

/-- The support of the projective vanishing ideal is exactly the zero locus. -/
@[simp]
theorem support_projectiveVanishingIdeal (I : Ideal A) :
    (projectiveVanishingIdeal 𝒜 I).support = projectiveZeroLocus 𝒜 I := by
  rw [projectiveVanishingIdeal_def, Scheme.IdealSheafData.support_vanishingIdeal]

/-- The projective zero locus of a relevant homogeneous prime is integral
with its reduced structure. -/
theorem isIntegral_subscheme_projectiveVanishingIdeal
    (I : HomogeneousIdeal 𝒜) [I.toIdeal.IsPrime] (hI : ¬ irrelevant 𝒜 ≤ I) :
    IsIntegral (projectiveVanishingIdeal 𝒜 I.toIdeal).subscheme := by
  rw [projectiveVanishingIdeal_def]
  apply Scheme.IdealSheafData.isIntegral_subscheme_vanishingIdeal
  rw [coe_projectiveZeroLocus]
  exact ProjectiveSpectrum.isIrreducible_zeroLocus_of_isPrime I hI

end TauCeti.AlgebraicGeometry

open TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Proj

variable {A B σ τ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  [CommRing B] [SetLike τ B] [AddSubgroupClass τ B]
  {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]

/-- Inverse image of a projective zero locus, expressed as an equality of closed sets. -/
theorem preimage_map_projectiveZeroLocus (f : 𝒜 →+*ᵍ ℬ)
    (hf : irrelevant ℬ ≤ (irrelevant 𝒜).map f) (I : Ideal A) :
    TopologicalSpace.Closeds.preimage (X := Proj ℬ) (Y := Proj 𝒜)
      (projectiveZeroLocus 𝒜 I) (Scheme.Hom.continuous (Proj.map f hf)) =
      projectiveZeroLocus ℬ (I.map f.toRingHom) := by
  apply TopologicalSpace.Closeds.ext
  rw [TopologicalSpace.Closeds.coe_preimage, coe_projectiveZeroLocus, coe_projectiveZeroLocus]
  exact Proj.preimage_map_zeroLocus f hf I

end AlgebraicGeometry.Proj

namespace HomogeneousIdeal

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
  {𝒜 : ℕ → Submodule R A} [GradedAlgebra 𝒜] (I : HomogeneousIdeal 𝒜)

/-- The closed immersion of the projective spectrum of the homogeneous quotient. -/
noncomputable def projι : Proj I.quotientGrading ⟶ Proj 𝒜 :=
  Proj.map I.quotientGradingMk
    (irrelevant_le_map_of_surjective _ I.quotientGradingMk_surjective)

/-- The projective quotient embedding is the map induced by the graded quotient homomorphism. -/
theorem projι_def : I.projι = Proj.map I.quotientGradingMk
    (irrelevant_le_map_of_surjective _ I.quotientGradingMk_surjective) := (rfl)

/-- The projective quotient embedding contracts the homogeneous prime of a point. -/
@[simp]
theorem projι_asHomogeneousIdeal (x : ProjectiveSpectrum I.quotientGrading) :
    (I.projι x : ProjectiveSpectrum 𝒜).asHomogeneousIdeal =
      x.asHomogeneousIdeal.comap I.quotientGradingMk := by
  rw [projι, Proj.map_asHomogeneousIdeal]

/-- The projective quotient embedding lies over the common coefficient ring. -/
@[reassoc]
theorem projι_toSpecCoeff :
    I.projι ≫ Proj.toSpecCoeff 𝒜 = Proj.toSpecCoeff I.quotientGrading := by
  rw [projι]
  apply Proj.map_toSpecCoeff
  intro r
  apply Subtype.ext
  simp only [GradedRingHom.gradedZeroRingHom_apply_coe, SetLike.GradeZero.coe_algebraMap,
    quotientGradingMk_apply, Ideal.Quotient.mk_algebraMap]

instance : IsClosedImmersion I.projι :=
  Proj.isClosedImmersion_map I.quotientGradingMk _ I.quotientGradingMk_surjective

/-- The image of the projective spectrum of a homogeneous quotient is the
zero locus of the defining ideal, even if the quotient is nonreduced. -/
theorem range_projι : Set.range I.projι = zeroLocus 𝒜 I.toIdeal := by
  rw [projι, Proj.range_map_of_surjective I.quotientGradingMk I.quotientGradingMk_surjective,
    toRingHom_quotientGradingMk, Ideal.mk_ker]

/-- For a reduced homogeneous quotient, the kernel of the quotient embedding
is the vanishing ideal sheaf of its projective zero locus. -/
theorem ker_projι [_root_.IsReduced (A ⧸ I.toIdeal)] :
    I.projι.ker = projectiveVanishingIdeal 𝒜 I.toIdeal := by
  rw [Scheme.Hom.ker_eq_vanishingIdeal_closure_range, projectiveVanishingIdeal_def]
  refine congrArg _ (TopologicalSpace.Closeds.ext ?_)
  rw [TopologicalSpace.Closeds.coe_closure, coe_projectiveZeroLocus,
    I.projι.isClosedEmbedding.isClosed_range.closure_eq, I.range_projι]

end HomogeneousIdeal

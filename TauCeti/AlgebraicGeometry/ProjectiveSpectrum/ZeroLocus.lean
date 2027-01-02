/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ClosedImmersion
public import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
public import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Quotient
import TauCeti.AlgebraicGeometry.IdealSheaf.Affine
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Integral

/-!
# Projective zero loci and homogeneous quotients

The projective zero locus of a relevant homogeneous prime is irreducible,
and the corresponding reduced closed subscheme is integral.

For a homogeneous ideal `I`, the quotient map induces a closed immersion
`I.projι`. When the quotient ring is reduced, `HomogeneousIdeal.ker_projι`
identifies its kernel with the vanishing ideal of the projective zero locus.
On a standard open, `HomogeneousIdeal.awayToSection_mem_ker_projι_iff` describes the
kernel by homogeneous localization, also for nonreduced quotients.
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

/-- The images of the elements defining a basic-open cover of `Proj 𝒜` cover `Proj ℬ`
whenever the graded map induces a morphism on all of `Proj ℬ`. -/
theorem iSup_basicOpen_map_eq_top (f : 𝒜 →+*ᵍ ℬ) (hf : irrelevant ℬ ≤ (irrelevant 𝒜).map f)
    {ι : Type*} (a : ι → A) (hcover : ⨆ i, Proj.basicOpen 𝒜 (a i) = ⊤) :
    ⨆ i, Proj.basicOpen ℬ (f (a i)) = ⊤ := by
  simpa only [Proj.map_preimage_basicOpen] using (Proj.map f hf).iSup_preimage_eq_top hcover

/-- A graded map inducing a morphism on all of the source Proj is affine: the inverse image
of each positive-degree standard chart is again a standard affine chart. -/
instance isAffineHom_map (f : 𝒜 →+*ᵍ ℬ) (hf : irrelevant ℬ ≤ (irrelevant 𝒜).map f) :
    IsAffineHom (Proj.map f hf) := by
  apply isAffineHom_of_forall_exists_isAffineOpen
  intro x
  obtain ⟨i, hi, s, hs, hx⟩ := (x : ProjectiveSpectrum 𝒜).exists_le_mem_notMem 1
  refine ⟨basicOpen 𝒜 s, hx, isAffineOpen_basicOpen 𝒜 s hs hi, ?_⟩
  rw [map_preimage_basicOpen]
  exact isAffineOpen_basicOpen ℬ (f s) (Graded.map_mem f hs) hi

open HomogeneousLocalization in
/-- On a positive-degree standard chart, the kernel of a morphism induced by a
graded map is computed by the map on homogeneous localizations. -/
theorem awayToSection_mem_ker_map_iff (f : 𝒜 →+*ᵍ ℬ) (hf : irrelevant ℬ ≤ (irrelevant 𝒜).map f)
    {d : ℕ} {s : A} (hs : s ∈ 𝒜 d) (hd : 0 < d)
    (z : Away 𝒜 s) :
    awayToSection 𝒜 s z ∈ (Proj.map f hf).ker.ideal
      ⟨Proj.basicOpen 𝒜 s, Proj.isAffineOpen_basicOpen 𝒜 s hs hd⟩ ↔ Away.map f s z = 0 := by
  rw [Scheme.Hom.ker_ideal_eq_ker_appLE _ _ (Proj.map_preimage_basicOpen f hf s), RingHom.mem_ker]
  have hz := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
    (Proj.awayToSection_comp_appLE f hf hs)) z
  simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] at hz
  rw [hz]
  exact map_eq_zero_iff (awayToSection ℬ (f s)).hom
    (awayToSection_bijective ℬ (f s) (Graded.map_mem _ hs) hd).1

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

/-- The images of the elements defining a basic-open cover of `Proj 𝒜` cover the
projective spectrum of its homogeneous quotient. -/
theorem iSup_basicOpen_quotientGradingMk_eq_top {ι : Type*} (a : ι → A)
    (hcover : ⨆ i, Proj.basicOpen 𝒜 (a i) = ⊤) :
    ⨆ i, Proj.basicOpen I.quotientGrading (I.quotientGradingMk (a i)) = ⊤ :=
  Proj.iSup_basicOpen_map_eq_top I.quotientGradingMk
    (irrelevant_le_map_of_surjective _ I.quotientGradingMk_surjective) a hcover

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

open HomogeneousLocalization in
/-- On the standard affine chart of a positive-degree homogeneous element `f`, a section
belongs to the kernel of the projective quotient map exactly when its image in the
homogeneous localization of the quotient is zero. No reducedness is required. -/
theorem awayToSection_mem_ker_projι_iff {d : ℕ} {f : A} (hf : f ∈ 𝒜 d) (hd : 0 < d)
    (z : Away 𝒜 f) :
    AlgebraicGeometry.Proj.awayToSection 𝒜 f z ∈ I.projι.ker.ideal
      ⟨Proj.basicOpen 𝒜 f, Proj.isAffineOpen_basicOpen 𝒜 f hf hd⟩ ↔
      Away.map I.quotientGradingMk f z = 0 :=
  Proj.awayToSection_mem_ker_map_iff I.quotientGradingMk
    (irrelevant_le_map_of_surjective _ I.quotientGradingMk_surjective) hf hd z

/-- For a reduced homogeneous quotient, the kernel of the quotient embedding
is the vanishing ideal sheaf of its projective zero locus. -/
theorem ker_projι [_root_.IsReduced (A ⧸ I.toIdeal)] :
    I.projι.ker = projectiveVanishingIdeal 𝒜 I.toIdeal := by
  rw [Scheme.Hom.ker_eq_vanishingIdeal_closure_range, projectiveVanishingIdeal_def]
  refine congrArg _ (TopologicalSpace.Closeds.ext ?_)
  rw [TopologicalSpace.Closeds.coe_closure, coe_projectiveZeroLocus,
    I.projι.isClosedEmbedding.isClosed_range.closure_eq, I.range_projι]

end HomogeneousIdeal
